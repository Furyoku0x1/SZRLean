import LeanSVM
import SZRLean.U256
import SZRLean.AccountLayout
import SZRLean.FeeAccounting
import SZRLean.InstructionSysvar
import SZRLean.Accounts

/-!
LeanSVM Execute handler for the IndexPools Token-2022 share mint.

Execute is called after Token-2022 updates token balances. This handler reconstructs the prior
balances, validates the transfer-hook account flag and account bindings, then settles and moves
fees for every fee token in the pool.
-/

open LeanSVM
open LeanSVM.Math
open SZRLean.Accounts (acct)

namespace SZRLean.TransferHook

def errInvalid : UInt64 := Err.invalidAccountData
def errArithmetic : UInt64 := Err.arithmeticOverflow
-- Execute bytes are 1a 66 fb 4b c5 65 25 69; loadU64 reads little-endian.
def executeDiscriminator : UInt64 := 0x1a66fb4bc5652569 -- sha256("spl-transfer-hook-interface:execute")[..8], LE
def tagPool : UInt32 := 0x6c6f6f70
def tagHolder : UInt32 := 0x646c6f68
def tagVenueGuard : UInt32 := 0x64726776
def opBeginGuard : UInt8 := 19
def token2022Key0 : UInt64 := 0xde8f75eee1f6dd06
def token2022Key1 : UInt64 := 0xdacd6ce4bc5d4218
def token2022Key2 : UInt64 := 0x270db9834dfc1ab6
def token2022Key3 : UInt64 := 0xfc8ba1d828f9bdfe

private def bumpFeeEpoch (pool : AccountView) : SolanaM Unit := do
  let offset := SZRLean.AccountLayout.Pool.feeEpochOffset.toUInt64
  AccountView.writeDataU64 pool offset
    (← checkedAdd64 (← AccountView.readDataU64 pool offset) 1)

/-- Find the Token-2022 `TransferHookAccount` flag in the token account TLV area. -/
def findTransferring (account : AccountView) (offset : UInt64) (fuel : UInt64) :
    SolanaM Bool := do
  if h : fuel = 0 then return false
  let length ← AccountView.dataLen account
  if offset + 4 > length then return false
  let typeLow ← AccountView.readDataU8 account offset
  let typeHigh ← AccountView.readDataU8 account (offset + 1)
  let valueLengthLow ← AccountView.readDataU8 account (offset + 2)
  let valueLengthHigh ← AccountView.readDataU8 account (offset + 3)
  let extensionType := typeLow.toUInt64 ||| (typeHigh.toUInt64 <<< 8)
  let valueLength := valueLengthLow.toUInt64 ||| (valueLengthHigh.toUInt64 <<< 8)
  SolanaM.require (offset + 4 + valueLength <= length) errInvalid
  if extensionType == 15 then
    if valueLength != 1 then return false
    return (← AccountView.readDataU8 account (offset + 4)) == 1
  if extensionType == 0 then return false
  findTransferring account (offset + 4 + valueLength) (fuel - 1)
termination_by fuel.toNat
decreasing_by
  all_goals
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hpos : 0 < fuel.toNat := by
      have hne : fuel.toNat ≠ 0 := fun hz => h (UInt64.toNat_inj.mp (by rw [hz]; rfl))
      omega
    change (fuel - 1).toNat < fuel.toNat
    rw [UInt64.toNat_sub_of_le, h1]
    · omega
    · exact UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)

def findMintHook (mint : AccountView) (programId : Ptr) (offset fuel : UInt64)
    (hasHook usesThisHook hasUnsupportedExtension : Bool) :
    SolanaM (Bool × Bool × Bool) := do
  if h : fuel = 0 then return (hasHook, usesThisHook, hasUnsupportedExtension)
  let length ← AccountView.dataLen mint
  if offset + 4 > length then return (hasHook, usesThisHook, hasUnsupportedExtension)
  let typeLow ← AccountView.readDataU8 mint offset
  let typeHigh ← AccountView.readDataU8 mint (offset + 1)
  let sizeLow ← AccountView.readDataU8 mint (offset + 2)
  let sizeHigh ← AccountView.readDataU8 mint (offset + 3)
  let extensionType := typeLow.toUInt64 ||| (typeHigh.toUInt64 <<< 8)
  let valueLength := sizeLow.toUInt64 ||| (sizeHigh.toUInt64 <<< 8)
  SolanaM.require (offset + 4 + valueLength <= length) errInvalid
  if extensionType == 14 then
    SolanaM.require (valueLength == 64) errInvalid
    SolanaM.require (!hasHook) errInvalid
    let matchesProgram ← pubkeyEq (AccountView.dataPtr mint + offset + 4 + 32) programId
    findMintHook mint programId (offset + 4 + valueLength) (fuel - 1)
      true matchesProgram hasUnsupportedExtension
  else if extensionType == 6 then
    SolanaM.require (valueLength == 1) errInvalid
    let defaultAccountState ← AccountView.readDataU8 mint (offset + 4)
    let rejected := hasUnsupportedExtension || defaultAccountState != 1
    findMintHook mint programId (offset + 4 + valueLength) (fuel - 1)
      hasHook usesThisHook rejected
  else if extensionType == 1 || extensionType == 4 || extensionType == 9 ||
      extensionType == 10 || extensionType == 12 || extensionType == 16 ||
      extensionType == 24 then
    findMintHook mint programId (offset + 4 + valueLength) (fuel - 1)
      hasHook usesThisHook true
  else if extensionType == 0 then
    return (hasHook, usesThisHook, hasUnsupportedExtension)
  else
    findMintHook mint programId (offset + 4 + valueLength) (fuel - 1)
      hasHook usesThisHook hasUnsupportedExtension
termination_by fuel.toNat
decreasing_by
  all_goals
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hpos : 0 < fuel.toNat := by
      have hne : fuel.toNat ≠ 0 := fun hz => h (UInt64.toNat_inj.mp (by rw [hz]; rfl))
      omega
    change (fuel - 1).toNat < fuel.toNat
    rw [UInt64.toNat_sub_of_le, h1]
    · omega
    · exact UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)

/-- Verify the mint's TransferHook extension names this program as its hook. -/
def mintExtensionStatus (mint : AccountView) (programId : Ptr) :
    SolanaM (Bool × Bool × Bool) := do
  let length ← AccountView.dataLen mint
  if length < 166 then return (false, false, false)
  if (← AccountView.readDataU8 mint 165) != 1 then return (false, false, false)
  SolanaM.require (length >= 170) errInvalid
  findMintHook mint programId 166 64 false false false

def mintUsesThisHook (mint : AccountView) (programId : Ptr) : SolanaM Bool := do
  return (← mintExtensionStatus mint programId).2.1

def mintHasTransferHook (mint : AccountView) (programId : Ptr) : SolanaM Bool := do
  return (← mintExtensionStatus mint programId).1

def mintHasUnsupportedExtension (mint : AccountView) (programId : Ptr) : SolanaM Bool := do
  return (← mintExtensionStatus mint programId).2.2

def transferring (account : AccountView) : SolanaM Bool := do
  let length ← AccountView.dataLen account
  SolanaM.require (length >= 171) errInvalid
  SolanaM.require ((← AccountView.readDataU8 account 165) == 2) errInvalid
  findTransferring account 166 16

/-- Requires `account` to be the canonical PDA of `[tag, keySeed]`; returns its bump. -/
private def checkFoundProgramAddress
    (account : AccountView) (tag : UInt32) (keySeed : Ptr) (programId : Ptr) : SolanaM UInt8 := do
  let tagBytes ← stackAlloc 4
  let seeds ← stackAlloc 32
  let address ← stackAlloc 32
  let canonicalBump ← stackAlloc 8
  storeU32 tagBytes 0 tag
  storeU64 seeds 0 tagBytes
  storeU64 seeds 8 4
  storeU64 seeds 16 keySeed
  storeU64 seeds 24 32
  let status ← LeanSVM.tryFindProgramAddress seeds 2 programId address canonicalBump
  SolanaM.require (status == 0) Err.invalidSeeds
  SolanaM.require (← pubkeyEq (AccountView.keyPtr account) address) Err.invalidSeeds
  loadU8 canonicalBump 0

private def checkProgramAddress
    (account : AccountView) (tag : UInt32) (keySeed : Ptr) (bump : UInt8)
    (programId : Ptr) : SolanaM Unit := do
  SolanaM.require ((← checkFoundProgramAddress account tag keySeed programId) == bump)
    Err.invalidSeeds

private def checkCanonicalProgramAddress
    (account : AccountView) (tag : UInt32) (keySeed : Ptr) (bump : UInt8)
    (programId : Ptr) : SolanaM Unit :=
  checkProgramAddress account tag keySeed bump programId

private def checkTwoKeyProgramAddress
    (account : AccountView) (tag : UInt32) (firstKey secondKey : Ptr) (bump : UInt8)
    (programId : Ptr) : SolanaM Unit := do
  let tagBytes ← stackAlloc 4
  let seeds ← stackAlloc 48
  let address ← stackAlloc 32
  let canonicalBump ← stackAlloc 8
  storeU32 tagBytes 0 tag
  storeU64 seeds 0 tagBytes
  storeU64 seeds 8 4
  storeU64 seeds 16 firstKey
  storeU64 seeds 24 32
  storeU64 seeds 32 secondKey
  storeU64 seeds 40 32
  let status ← LeanSVM.tryFindProgramAddress seeds 3 programId address canonicalBump
  SolanaM.require (status == 0) Err.invalidSeeds
  SolanaM.require ((← loadU8 canonicalBump 0) == bump) Err.invalidSeeds
  SolanaM.require (← pubkeyEq (AccountView.keyPtr account) address) Err.invalidSeeds

-- Writes into a caller buffer: a stackAlloc'd result would dangle once this returns.
private def globalAuthorityKey (programId digest : Ptr) : SolanaM Unit := do
  let bytes ← stackAlloc 90
  let slices ← stackAlloc 16
  storeU32 bytes 0 0x626f6c67
  CPI.zeroWords (bytes + 4) 0 4
  storeU8 bytes 36 255
  pubkeyCopy (bytes + 37) programId
  storeU8 bytes 69 0x50
  storeU8 bytes 70 0x72
  storeU8 bytes 71 0x6f
  storeU8 bytes 72 0x67
  storeU8 bytes 73 0x72
  storeU8 bytes 74 0x61
  storeU8 bytes 75 0x6d
  storeU8 bytes 76 0x44
  storeU8 bytes 77 0x65
  storeU8 bytes 78 0x72
  storeU8 bytes 79 0x69
  storeU8 bytes 80 0x76
  storeU8 bytes 81 0x65
  storeU8 bytes 82 0x64
  storeU8 bytes 83 0x41
  storeU8 bytes 84 0x64
  storeU8 bytes 85 0x64
  storeU8 bytes 86 0x72
  storeU8 bytes 87 0x65
  storeU8 bytes 88 0x73
  storeU8 bytes 89 0x73
  storeU64 slices 0 bytes
  storeU64 slices 8 90
  SolanaM.require ((← sha256 slices 1 digest) == 0) Err.invalidSeeds

private def prepareVenueGuard
    (guard pool venue : AccountView) (nonce : UInt64) (programId : Ptr) : SolanaM Unit := do
  SolanaM.require (← AccountView.isWritable guard) errInvalid
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr guard) programId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen guard) ==
    SZRLean.AccountLayout.VenueGuard.size.toUInt64) errInvalid
  SolanaM.require ((← AccountView.readDataU8 guard
    SZRLean.AccountLayout.VenueGuard.versionOffset.toUInt64) == SZRLean.AccountLayout.version)
    errInvalid
  SolanaM.require (← pubkeyEq (AccountView.dataPtr guard +
    SZRLean.AccountLayout.VenueGuard.poolKeyOffset.toUInt64) (AccountView.keyPtr pool)) errInvalid
  SolanaM.require (← pubkeyEq (AccountView.dataPtr guard +
    SZRLean.AccountLayout.VenueGuard.venueKeyOffset.toUInt64) (AccountView.keyPtr venue)) errInvalid
  let bump ← AccountView.readDataU8 guard SZRLean.AccountLayout.VenueGuard.bumpOffset.toUInt64
  checkTwoKeyProgramAddress guard tagVenueGuard (AccountView.keyPtr pool)
    (AccountView.keyPtr venue) bump programId
  if (← AccountView.readDataU64 guard
      SZRLean.AccountLayout.VenueGuard.sessionNonceOffset.toUInt64) != nonce then
    AccountView.writeDataU64 guard
      SZRLean.AccountLayout.VenueGuard.sessionNonceOffset.toUInt64 nonce
    AccountView.writeDataU64 guard
      SZRLean.AccountLayout.VenueGuard.leaveEpochOffset.toUInt64 0
    AccountView.writeDataU64 guard
      SZRLean.AccountLayout.VenueGuard.outstandingSharesOffset.toUInt64 0

private def enterVenueGuard
    (guard : AccountView) (feeEpoch amount : UInt64) : SolanaM Unit := do
  let leaveEpoch ← AccountView.readDataU64 guard
    SZRLean.AccountLayout.VenueGuard.leaveEpochOffset.toUInt64
  let outstanding ← AccountView.readDataU64 guard
    SZRLean.AccountLayout.VenueGuard.outstandingSharesOffset.toUInt64
  if leaveEpoch != 0 then
    SolanaM.require (feeEpoch < leaveEpoch) errInvalid
    let remaining := if amount < outstanding then outstanding - amount else 0
    AccountView.writeDataU64 guard
      SZRLean.AccountLayout.VenueGuard.outstandingSharesOffset.toUInt64 remaining
    if remaining == 0 then
      AccountView.writeDataU64 guard SZRLean.AccountLayout.VenueGuard.leaveEpochOffset.toUInt64 0

private def leaveVenueGuard
    (guard : AccountView) (feeEpoch amount : UInt64) : SolanaM Unit := do
  let leaveEpoch ← AccountView.readDataU64 guard
    SZRLean.AccountLayout.VenueGuard.leaveEpochOffset.toUInt64
  let outstanding ← AccountView.readDataU64 guard
    SZRLean.AccountLayout.VenueGuard.outstandingSharesOffset.toUInt64
  if leaveEpoch == 0 then
    AccountView.writeDataU64 guard SZRLean.AccountLayout.VenueGuard.leaveEpochOffset.toUInt64
      (← checkedAdd64 feeEpoch 1)
  AccountView.writeDataU64 guard
    SZRLean.AccountLayout.VenueGuard.outstandingSharesOffset.toUInt64
    (← checkedAdd64 outstanding amount)

private def checkVenueAddress
    (account : AccountView) (ownerKey programId : Ptr) (bump : UInt8) : SolanaM Unit := do
  checkProgramAddress account 0x756e6576 ownerKey bump programId

private def keyIsZero (key : Ptr) : SolanaM Bool := do
  return (← rawLoadU64 key) == 0 && (← rawLoadU64 (key + 8)) == 0 &&
    (← rawLoadU64 (key + 16)) == 0 && (← rawLoadU64 (key + 24)) == 0

private def isRegisteredVenue
    (venue : AccountView) (ownerKey programId : Ptr) : SolanaM Bool := do
  let length ← AccountView.dataLen venue
  if length == 0 then
    SolanaM.require (← keyIsZero (AccountView.ownerPtr venue)) Err.illegalOwner
    -- An empty record means "not a venue" only at the owner's own venue address; otherwise a
    -- caller could hide a registered venue behind any empty account.
    let _ ← checkFoundProgramAddress venue 0x756e6576 ownerKey programId
    return false
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr venue) programId) Err.illegalOwner
  SolanaM.require (length == SZRLean.AccountLayout.Venue.size.toUInt64) errInvalid
  SolanaM.require (← pubkeyEq (AccountView.dataPtr venue +
    SZRLean.AccountLayout.Venue.ownerKeyOffset.toUInt64) ownerKey) errInvalid
  let bump ← AccountView.readDataU8 venue
    SZRLean.AccountLayout.Venue.bumpOffset.toUInt64
  checkVenueAddress venue ownerKey programId bump
  if (← AccountView.readDataU8 venue
      SZRLean.AccountLayout.Venue.isVenueOffset.toUInt64) != 1 then return false
  let activationSlot ← AccountView.readDataU64 venue
    SZRLean.AccountLayout.Venue.activationSlotOffset.toUInt64
  return (← SZRLean.FeeAccounting.slot) >= activationSlot

private def validationEntryOffset (index : UInt64) : UInt64 := 16 + index * 35

private def checkValidationMeta
    (validation : AccountView) (index discriminator writable : UInt64) : SolanaM UInt64 := do
  let offset := validationEntryOffset index
  SolanaM.require ((← AccountView.readDataU8 validation offset).toUInt64 == discriminator)
    errInvalid
  SolanaM.require ((← AccountView.readDataU8 validation (offset + 33)) == 0) errInvalid
  SolanaM.require ((← AccountView.readDataU8 validation (offset + 34)).toUInt64 == writable)
    errInvalid
  return offset + 1

private def checkSeedMetaTail
    (validation : AccountView) (configOffset : UInt64) (first second : UInt64) : SolanaM Unit := do
  SolanaM.require ((← AccountView.readDataU64 validation configOffset) == first) errInvalid
  SolanaM.require ((← AccountView.readDataU64 validation (configOffset + 8)) == second) errInvalid
  SolanaM.require ((← AccountView.readDataU64 validation (configOffset + 16)) == 0 &&
    (← AccountView.readDataU64 validation (configOffset + 24)) == 0) errInvalid

private def checkInnerPoolMetaEntries
    (validation pool : AccountView) (tokenIndex tokenCount innerIndex expectedInnerCount fuel : UInt64) :
    SolanaM Unit := do
  if h : fuel = 0 then return ()
  if tokenIndex >= tokenCount then
    SolanaM.require (innerIndex == expectedInnerCount) errInvalid
    return ()
  let poolKey := AccountView.dataPtr pool +
    (SZRLean.AccountLayout.Pool.innerPoolKeyOffset tokenIndex.toNat).toUInt64
  let nextInnerIndex ← if ← keyIsZero poolKey then pure innerIndex else do
    let metaIndex := 5 + innerIndex
    let configOffset ← checkValidationMeta validation metaIndex 0 1
    SolanaM.require (← pubkeyEq (AccountView.dataPtr validation + configOffset) poolKey)
      errInvalid
    pure (innerIndex + 1)
  checkInnerPoolMetaEntries validation pool (tokenIndex + 1) tokenCount nextInnerIndex
    expectedInnerCount (fuel - 1)
termination_by fuel.toNat
decreasing_by
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hpos : 0 < fuel.toNat := by
    have hne : fuel.toNat ≠ 0 := fun hz => h (UInt64.toNat_inj.mp (by rw [hz]; rfl))
    omega
  change (fuel - 1).toNat < fuel.toNat
  rw [UInt64.toNat_sub_of_le, h1]
  · omega
  · exact UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)

private def checkValidationList
    (validation pool global instructions : AccountView) (programId : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr validation) programId) Err.illegalOwner
  let tokenCount ← AccountView.readDataU8 pool
    SZRLean.AccountLayout.Pool.tokenCountOffset.toUInt64
  SolanaM.require (tokenCount >= 2 && tokenCount <= 8) errInvalid
  let innerCount ← AccountView.readDataU8 pool
    SZRLean.AccountLayout.Pool.innerPoolCountOffset.toUInt64
  SolanaM.require (innerCount.toUInt64 <= tokenCount.toUInt64) errInvalid
  SolanaM.require ((← AccountView.dataLen validation) == 331 + innerCount.toUInt64 * 35) errInvalid
  SolanaM.require (!(← AccountView.isWritable validation)) errInvalid
  SolanaM.require ((← AccountView.readDataU64 validation 0) == executeDiscriminator &&
    (← AccountView.readDataU32 validation 8) == 319 + innerCount.toUInt32 * 35 &&
    (← AccountView.readDataU32 validation 12) == 9 + innerCount.toUInt32) errInvalid

  let poolConfig ← checkValidationMeta validation 0 0 1
  SolanaM.require (← pubkeyEq (AccountView.dataPtr validation + poolConfig)
    (AccountView.keyPtr pool)) errInvalid

  let fromHolderConfig ← checkValidationMeta validation 1 1 1
  checkSeedMetaTail validation fromHolderConfig 0x0003646c6f680401 0
  let fromHolderIndex ← AccountView.readDataU8 validation (fromHolderConfig + 7)
  SolanaM.require (fromHolderIndex == 0) errInvalid

  let toHolderConfig ← checkValidationMeta validation 2 1 1
  checkSeedMetaTail validation toHolderConfig 0x0203646c6f680401 0
  let toHolderIndex ← AccountView.readDataU8 validation (toHolderConfig + 7)
  SolanaM.require (toHolderIndex == 2) errInvalid

  let sourceVenueConfig ← checkValidationMeta validation 3 1 0
  -- Seeds: literal "venu", then AccountData {account 0, offset 32, length 32} (the owner).
  checkSeedMetaTail validation sourceVenueConfig 0x0004756e65760401 0x0000000000002020
  let sourceVenueIndex ← AccountView.readDataU8 validation (sourceVenueConfig + 7)
  SolanaM.require (sourceVenueIndex == 0) errInvalid

  let destinationVenueConfig ← checkValidationMeta validation 4 1 0
  checkSeedMetaTail validation destinationVenueConfig 0x0204756e65760401
    0x0000000000002020
  let destinationVenueIndex ← AccountView.readDataU8 validation (destinationVenueConfig + 7)
  SolanaM.require (destinationVenueIndex == 2) errInvalid
  checkInnerPoolMetaEntries validation pool 0 tokenCount.toUInt64 0 innerCount.toUInt64
    tokenCount.toUInt64
  let sourceGuardConfig ← checkValidationMeta validation (5 + innerCount.toUInt64) 1 1
  checkSeedMetaTail validation sourceGuardConfig 0x0503647267760401 0x0000000000000803
  let destinationGuardConfig ← checkValidationMeta validation (6 + innerCount.toUInt64) 1 1
  checkSeedMetaTail validation destinationGuardConfig 0x0503647267760401 0x0000000000000903
  let globalMetaConfig ← checkValidationMeta validation (7 + innerCount.toUInt64) 0 0
  let globalKey ← stackAlloc 32
  globalAuthorityKey programId globalKey
  SolanaM.require (← pubkeyEq (AccountView.dataPtr validation + globalMetaConfig) globalKey)
    errInvalid
  let instructionsMetaConfig ← checkValidationMeta validation (8 + innerCount.toUInt64) 0 0
  let instructionsKey ← stackAlloc 32
  storeU64 instructionsKey 0 0x66d17b1817d5a706
  storeU64 instructionsKey 8 0xc0c2fd5504d4da35
  storeU64 instructionsKey 16 0xa57556218fc624c1
  storeU64 instructionsKey 24 0x000000085fcbbadb
  SolanaM.require (← pubkeyEq (AccountView.dataPtr validation + instructionsMetaConfig)
    instructionsKey) errInvalid
  SolanaM.require (← pubkeyEq (AccountView.keyPtr global) globalKey) errInvalid
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr global) programId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen global) == SZRLean.AccountLayout.Global.size.toUInt64)
    errInvalid
  SolanaM.require (← SZRLean.InstructionSysvar.isInstructionsSysvarAccount instructions) errInvalid

@[noinline] def settleHolder
    (pool holder : AccountView) (index : UInt64) (shares : UInt64) :
    SolanaM UInt64 := do
  let fpsOffset := SZRLean.AccountLayout.Pool.feesPerShareOffset.toUInt64 + index * 32
  let feeOffset := SZRLean.AccountLayout.Holder.feesOffset.toUInt64 + index * 40
  let f0 ← AccountView.readDataU64 pool fpsOffset
  let f1 ← AccountView.readDataU64 pool (fpsOffset + 8)
  let f2 ← AccountView.readDataU64 pool (fpsOffset + 16)
  let f3 ← AccountView.readDataU64 pool (fpsOffset + 24)
  let s0 ← AccountView.readDataU64 holder feeOffset
  let s1 ← AccountView.readDataU64 holder (feeOffset + 8)
  let s2 ← AccountView.readDataU64 holder (feeOffset + 16)
  let s3 ← AccountView.readDataU64 holder (feeOffset + 24)
  let d0 := f0 - s0
  let b0 := if f0 < s0 then 1 else 0
  let x1 := f1 - s1
  let b1a := if f1 < s1 then 1 else 0
  let d1 := x1 - b0
  let b1b := if x1 < b0 then 1 else 0
  let b1 := if b1a == 1 || b1b == 1 then 1 else 0
  let x2 := f2 - s2
  let b2a := if f2 < s2 then 1 else 0
  let d2 := x2 - b1
  let b2b := if x2 < b1 then 1 else 0
  let b2 := if b2a == 1 || b2b == 1 then 1 else 0
  let x3 := f3 - s3
  let b3a := if f3 < s3 then 1 else 0
  let d3 := x3 - b2
  let b3b := if x3 < b2 then 1 else 0
  SolanaM.require (!(b3a == 1 || b3b == 1)) errArithmetic
  let delta ← stackAlloc 32
  rawStoreU64 delta d0
  rawStoreU64 (delta + 8) d1
  rawStoreU64 (delta + 16) d2
  rawStoreU64 (delta + 24) d3
  let newlyEarned ← SZRLean.U256.mulShift128U64 delta shares
  let earned ← AccountView.readDataU64 holder (feeOffset + 32)
  let total ← checkedAdd64 earned newlyEarned
  AccountView.writeDataU64 holder (feeOffset + 32) total
  AccountView.writeDataU64 holder feeOffset f0
  AccountView.writeDataU64 holder (feeOffset + 8) f1
  AccountView.writeDataU64 holder (feeOffset + 16) f2
  AccountView.writeDataU64 holder (feeOffset + 24) f3
  return total

@[noinline] def settleAndMoveLoop
    (pool fromHolder toHolder : AccountView)
    (feeCount amount fromBalance toBalance : UInt64)
    (custodial settleFrom settleTo : Bool)
    (index fuel : UInt64) : SolanaM Unit := do
  if h : fuel = 0 then return
  if index >= feeCount then return
  let feeOffset := SZRLean.AccountLayout.Holder.feesOffset.toUInt64 + index * 40 + 32
  let fromEarned ← if settleFrom then
      settleHolder pool fromHolder index fromBalance
    else AccountView.readDataU64 fromHolder feeOffset
  let toEarned ← if settleTo then
      settleHolder pool toHolder index toBalance
    else AccountView.readDataU64 toHolder feeOffset
  let moved ← if custodial then pure 0 else mulDiv64 fromEarned amount fromBalance
  SolanaM.require (moved <= fromEarned) errArithmetic
  AccountView.writeDataU64 fromHolder feeOffset (fromEarned - moved)
  let toTotal ← checkedAdd64 toEarned moved
  AccountView.writeDataU64 toHolder feeOffset toTotal
  settleAndMoveLoop pool fromHolder toHolder feeCount amount fromBalance toBalance custodial
    settleFrom settleTo (index + 1) (fuel - 1)
termination_by fuel.toNat
decreasing_by
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hpos : 0 < fuel.toNat := by
    have hne : fuel.toNat ≠ 0 := fun hz => h (UInt64.toNat_inj.mp (by rw [hz]; rfl))
    omega
  change (fuel - 1).toNat < fuel.toNat
  rw [UInt64.toNat_sub_of_le, h1]
  · omega
  · exact UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)

@[noinline] def settleAndMove
    (pool fromHolder toHolder : AccountView)
    (feeCount amount fromBalance toBalance : UInt64)
    (custodial settleFrom settleTo : Bool) :
    SolanaM Unit := do
  settleAndMoveLoop pool fromHolder toHolder feeCount amount fromBalance toBalance custodial
    settleFrom settleTo 0 feeCount

private def validateHookInnerPool
    (outer inner : AccountView) (outerIndex : UInt64) (programId : Ptr) :
    SolanaM UInt64 := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr inner) programId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen inner) == SZRLean.AccountLayout.Pool.size.toUInt64)
    errInvalid
  SolanaM.require ((← AccountView.readDataU8 inner
    SZRLean.AccountLayout.Pool.versionOffset.toUInt64) == SZRLean.AccountLayout.version)
    errInvalid
  let outerRecord := AccountView.dataPtr outer +
    (SZRLean.AccountLayout.Pool.tokenMintOffset outerIndex.toNat).toUInt64
  SolanaM.require (← pubkeyEq (AccountView.dataPtr inner +
    SZRLean.AccountLayout.Pool.shareMintOffset.toUInt64) outerRecord) errInvalid
  let expectedInner := AccountView.dataPtr outer +
    (SZRLean.AccountLayout.Pool.innerPoolKeyOffset outerIndex.toNat).toUInt64
  SolanaM.require (← pubkeyEq expectedInner (AccountView.keyPtr inner)) errInvalid
  let innerCount ← AccountView.readDataU8 inner
    SZRLean.AccountLayout.Pool.tokenCountOffset.toUInt64
  SolanaM.require (innerCount >= 2 && innerCount <= 8) errInvalid
  SolanaM.require ((← AccountView.readDataU8 inner
    SZRLean.AccountLayout.Pool.feeCountOffset.toUInt64) == innerCount) errInvalid
  let poolId ← AccountView.readDataU64 inner SZRLean.AccountLayout.Pool.poolIdOffset.toUInt64
  let poolBump ← AccountView.readDataU8 inner
    SZRLean.AccountLayout.Pool.poolBumpOffset.toUInt64
  let seed ← stackAlloc 32
  CPI.zeroWords seed 0 4
  storeU64 seed 0 poolId
  checkProgramAddress inner tagPool seed poolBump programId
  SolanaM.require (← AccountView.isWritable inner) errInvalid
  return innerCount.toUInt64

private def syncHookInnerFeeTokens
    (outer inner : AccountView) (outerIndex innerCount innerIndex fuel held outerSupply : UInt64) :
    SolanaM Unit := do
  if h : fuel = 0 then return ()
  if innerIndex >= innerCount then return ()
  let innerFps := AccountView.dataPtr inner +
    SZRLean.AccountLayout.Pool.feesPerShareOffset.toUInt64 + innerIndex * 32
  let checkpoint := AccountView.dataPtr outer +
    (SZRLean.AccountLayout.Pool.innerCheckpointOffset outerIndex.toNat innerIndex.toNat).toUInt64
  if ← SZRLean.U256.isGreater innerFps checkpoint then
    let delta ← stackAlloc 32
    SZRLean.U256.subtractInto innerFps checkpoint delta
    if held > 0 && outerSupply > 0 then
      let mappedIndex ← AccountView.readDataU8 outer
        ((SZRLean.AccountLayout.Pool.innerFeeMapOffset outerIndex.toNat).toUInt64 + innerIndex)
      let feeCount ← AccountView.readDataU8 outer
        SZRLean.AccountLayout.Pool.feeCountOffset.toUInt64
      SolanaM.require (mappedIndex < feeCount) errInvalid
      let gain ← stackAlloc 32
      SZRLean.U256.mulDivU256ByU64Into delta held outerSupply gain
      let outerFps := AccountView.dataPtr outer +
        SZRLean.AccountLayout.Pool.feesPerShareOffset.toUInt64 + mappedIndex.toUInt64 * 32
      let nextFps ← stackAlloc 32
      SZRLean.U256.addInto outerFps gain nextFps
      pubkeyCopy outerFps nextFps
      let gain0 ← rawLoadU64 gain
      let gain1 ← rawLoadU64 (gain + 8)
      let gain2 ← rawLoadU64 (gain + 16)
      let gain3 ← rawLoadU64 (gain + 24)
      let gainNonzero := gain0 != 0 || gain1 != 0 || gain2 != 0 || gain3 != 0
      let innerEpoch ← AccountView.readDataU64 inner
        SZRLean.AccountLayout.Pool.feeEpochOffset.toUInt64
      let innerStartEpoch ← AccountView.readDataU64 inner
        SZRLean.AccountLayout.Pool.guardStartEpochOffset.toUInt64
      if gainNonzero && innerEpoch > innerStartEpoch then bumpFeeEpoch outer
      let movedOwed ← SZRLean.U256.mulShift128U64 gain outerSupply
      if movedOwed > 0 then
        let innerOwedOffset := SZRLean.AccountLayout.Pool.holderFeesOwedOffset innerIndex.toNat
        let innerOwed ← AccountView.readDataU64 inner innerOwedOffset.toUInt64
        SolanaM.require (movedOwed <= innerOwed) errInvalid
        AccountView.writeDataU64 inner innerOwedOffset.toUInt64 (innerOwed - movedOwed)
        let outerOwedOffset := SZRLean.AccountLayout.Pool.holderFeesOwedOffset mappedIndex.toNat
        let outerOwed ← AccountView.readDataU64 outer outerOwedOffset.toUInt64
        AccountView.writeDataU64 outer outerOwedOffset.toUInt64
          (← checkedAdd64 outerOwed movedOwed)
    pubkeyCopy checkpoint innerFps
  else
    SolanaM.require (!(← SZRLean.U256.isGreater checkpoint innerFps)) errInvalid
  syncHookInnerFeeTokens outer inner outerIndex innerCount (innerIndex + 1) (fuel - 1)
    held outerSupply
termination_by fuel.toNat
decreasing_by
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hpos : 0 < fuel.toNat := by
    have hne : fuel.toNat ≠ 0 := fun hz => h (UInt64.toNat_inj.mp (by rw [hz]; rfl))
    omega
  change (fuel - 1).toNat < fuel.toNat
  rw [UInt64.toNat_sub_of_le, h1]
  · omega
  · exact UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)

private def syncHookInnerPool
    (outer inner : AccountView) (outerIndex now outerSupply : UInt64)
    (programId : Ptr) : SolanaM Unit := do
  let innerCount ← validateHookInnerPool outer inner outerIndex programId
  let innerSupply ← AccountView.readDataU64 inner
    SZRLean.AccountLayout.Pool.supplyOffset.toUInt64
  let feeCount ← AccountView.readDataU8 inner
    SZRLean.AccountLayout.Pool.feeCountOffset.toUInt64
  SZRLean.FeeAccounting.releaseAll inner feeCount.toUInt64 now innerSupply
  let held ← AccountView.readDataU64 outer
    (SZRLean.AccountLayout.Pool.tokenReserveOffset outerIndex.toNat).toUInt64
  syncHookInnerFeeTokens outer inner outerIndex innerCount 0 innerCount held outerSupply

/-- `innerAt` is the account index of the next inner Pool, in outer token order. -/
private def syncHookInnerPoolsLoop
    (outer : AccountView) (innerAt index tokenCount fuel now outerSupply : UInt64)
    (programId : Ptr) : SolanaM Unit := do
  if h : fuel = 0 then return ()
  if index >= tokenCount then return ()
  let innerKey := AccountView.dataPtr outer +
    (SZRLean.AccountLayout.Pool.innerPoolKeyOffset index.toNat).toUInt64
  if ← keyIsZero innerKey then
    syncHookInnerPoolsLoop outer innerAt (index + 1) tokenCount (fuel - 1) now outerSupply
      programId
  else
    syncHookInnerPool outer (← acct innerAt) index now outerSupply programId
    syncHookInnerPoolsLoop outer (innerAt + 1) (index + 1) tokenCount (fuel - 1) now outerSupply
      programId
termination_by fuel.toNat
decreasing_by
  all_goals
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hpos : 0 < fuel.toNat := by
      have hne : fuel.toNat ≠ 0 := fun hz => h (UInt64.toNat_inj.mp (by rw [hz]; rfl))
      omega
    change (fuel - 1).toNat < fuel.toNat
    rw [UInt64.toNat_sub_of_le, h1]
    · omega
    · exact UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)

private def processTransfer
    (source mint destination validation pool fromHolder toHolder sourceVenue destinationVenue
      sourceGuard destinationGuard global instructions : AccountView) (innerAt : UInt64)
    (amount : UInt64) (programId : Ptr) (requireTransferring : Bool) : SolanaM Unit := do
  checkValidationList validation pool global instructions programId
  let writableFrom ← AccountView.isWritable fromHolder
  let writableTo ← AccountView.isWritable toHolder
  SolanaM.require (writableFrom && writableTo) errInvalid

  let tokenProgram ← stackAlloc 32
  storeU64 tokenProgram 0 token2022Key0
  storeU64 tokenProgram 8 token2022Key1
  storeU64 tokenProgram 16 token2022Key2
  storeU64 tokenProgram 24 token2022Key3
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mint) tokenProgram) Err.illegalOwner
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr source) tokenProgram) Err.illegalOwner
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr destination) tokenProgram) Err.illegalOwner
  SolanaM.require (← mintUsesThisHook mint programId) errInvalid
  SolanaM.require (← pubkeyEq (AccountView.dataPtr source) (AccountView.keyPtr mint)) errInvalid
  SolanaM.require (← pubkeyEq (AccountView.dataPtr destination) (AccountView.keyPtr mint)) errInvalid
  if requireTransferring then
    SolanaM.require (← transferring source) errInvalid
    SolanaM.require (← transferring destination) errInvalid

  let poolOwned ← pubkeyEq (AccountView.ownerPtr pool) programId
  let fromOwned ← pubkeyEq (AccountView.ownerPtr fromHolder) programId
  let toOwned ← pubkeyEq (AccountView.ownerPtr toHolder) programId
  SolanaM.require (poolOwned && fromOwned && toOwned) Err.illegalOwner
  SolanaM.require (← AccountView.isWritable pool) errInvalid
  let poolLen ← AccountView.dataLen pool
  SolanaM.require (poolLen == SZRLean.AccountLayout.Pool.size.toUInt64) errInvalid
  SolanaM.require ((← AccountView.readDataU8 pool SZRLean.AccountLayout.Pool.versionOffset.toUInt64) == SZRLean.AccountLayout.version) errInvalid
  SolanaM.require ((← AccountView.readDataU8 pool SZRLean.AccountLayout.Pool.startedOffset.toUInt64) == 1) errInvalid
  let poolSeed ← stackAlloc 32
  CPI.zeroWords poolSeed 0 4
  let poolId ← AccountView.readDataU64 pool SZRLean.AccountLayout.Pool.poolIdOffset.toUInt64
  storeU64 poolSeed 0 poolId
  let poolBump ← AccountView.readDataU8 pool SZRLean.AccountLayout.Pool.poolBumpOffset.toUInt64
  checkProgramAddress pool tagPool poolSeed poolBump programId
  let feeCount8 ← AccountView.readDataU8 pool SZRLean.AccountLayout.Pool.feeCountOffset.toUInt64
  SolanaM.require (feeCount8 > 0 && feeCount8 <= 16) errInvalid
  let feeCount := feeCount8.toUInt64
  let requiredPoolLen := SZRLean.AccountLayout.Pool.feesPerShareOffset.toUInt64 + feeCount * 32
  SolanaM.require (poolLen >= requiredPoolLen) Err.accountDataTooSmall
  SolanaM.require (← pubkeyEq (AccountView.dataPtr pool +
    SZRLean.AccountLayout.Pool.shareMintOffset.toUInt64) (AccountView.keyPtr mint)) errInvalid

  let sourceOwner := AccountView.dataPtr source + 32
  let destinationOwner := AccountView.dataPtr destination + 32
  SolanaM.require (!(← keyIsZero destinationOwner)) errInvalid
  let globalAuthority ← stackAlloc 32
  globalAuthorityKey programId globalAuthority
  let destinationIsGlobal ← pubkeyEq destinationOwner globalAuthority
  -- IndexShare rejects singleton custody before its zero-amount and self-transfer exits.
  if requireTransferring then
    SolanaM.require (!destinationIsGlobal) errInvalid
  -- EVM share transfers do not need holder records or fee settlement for these no-op cases.
  if amount == 0 || (← pubkeyEq (AccountView.keyPtr source) (AccountView.keyPtr destination)) then
    return

  let fromLen ← AccountView.dataLen fromHolder
  let toLen ← AccountView.dataLen toHolder
  let requiredHolderLen := SZRLean.AccountLayout.Holder.feesOffset.toUInt64 + feeCount * 40
  SolanaM.require (fromLen >= requiredHolderLen && toLen >= requiredHolderLen) Err.accountDataTooSmall
  SolanaM.require ((← AccountView.readDataU8 fromHolder SZRLean.AccountLayout.Holder.versionOffset.toUInt64) == SZRLean.AccountLayout.version) errInvalid
  SolanaM.require ((← AccountView.readDataU8 toHolder SZRLean.AccountLayout.Holder.versionOffset.toUInt64) == SZRLean.AccountLayout.version) errInvalid
  SolanaM.require ((← AccountView.readDataU8 fromHolder SZRLean.AccountLayout.Holder.feeCountOffset.toUInt64) == feeCount8) errInvalid
  SolanaM.require ((← AccountView.readDataU8 toHolder SZRLean.AccountLayout.Holder.feeCountOffset.toUInt64) == feeCount8) errInvalid
  SolanaM.require (fromLen == SZRLean.AccountLayout.Holder.size.toUInt64 &&
    toLen == SZRLean.AccountLayout.Holder.size.toUInt64) errInvalid
  let fromHolderBump ← AccountView.readDataU8 fromHolder
    SZRLean.AccountLayout.Holder.bumpOffset.toUInt64
  let toHolderBump ← AccountView.readDataU8 toHolder
    SZRLean.AccountLayout.Holder.bumpOffset.toUInt64
  checkCanonicalProgramAddress fromHolder tagHolder (AccountView.keyPtr source) fromHolderBump programId
  checkCanonicalProgramAddress toHolder tagHolder (AccountView.keyPtr destination) toHolderBump programId
  SolanaM.require (← pubkeyEq (AccountView.dataPtr fromHolder + SZRLean.AccountLayout.Holder.poolKeyOffset.toUInt64) (AccountView.keyPtr pool)) errInvalid
  SolanaM.require (← pubkeyEq (AccountView.dataPtr toHolder + SZRLean.AccountLayout.Holder.poolKeyOffset.toUInt64) (AccountView.keyPtr pool)) errInvalid
  SolanaM.require (← pubkeyEq (AccountView.dataPtr fromHolder + SZRLean.AccountLayout.Holder.tokenAccountKeyOffset.toUInt64) (AccountView.keyPtr source)) errInvalid
  SolanaM.require (← pubkeyEq (AccountView.dataPtr toHolder + SZRLean.AccountLayout.Holder.tokenAccountKeyOffset.toUInt64) (AccountView.keyPtr destination)) errInvalid

  let supply ← AccountView.readDataU64 pool SZRLean.AccountLayout.Pool.supplyOffset.toUInt64
  let now ← SZRLean.FeeAccounting.timestamp
  SZRLean.FeeAccounting.releaseAll pool feeCount now supply
  let tokenCount ← AccountView.readDataU8 pool
    SZRLean.AccountLayout.Pool.tokenCountOffset.toUInt64
  syncHookInnerPoolsLoop pool innerAt 0 tokenCount.toUInt64 tokenCount.toUInt64 now supply
    programId

  SolanaM.require (!(← AccountView.isWritable sourceVenue) &&
    !(← AccountView.isWritable destinationVenue)) errInvalid
  let sourceIsVenue ← isRegisteredVenue sourceVenue sourceOwner programId
  let destinationIsVenue ← isRegisteredVenue destinationVenue destinationOwner programId
  let sourceIsGlobal ← pubkeyEq sourceOwner globalAuthority
  -- EVM share tokens reject ordinary transfers into the singleton. Internal pool moves use
  -- processInternal after temporary hook suppression and are accounted by the calling handler.
  let custodial := sourceIsVenue || destinationIsVenue || sourceIsGlobal || destinationIsGlobal

  if sourceIsVenue || destinationIsVenue then
    let nonce ← AccountView.readDataU64 global
      SZRLean.AccountLayout.Global.guardNonceOffset.toUInt64
    SolanaM.require (nonce > 0) errInvalid
    SolanaM.require ((← AccountView.readDataU64 pool
      SZRLean.AccountLayout.Pool.guardNonceOffset.toUInt64) == nonce) errInvalid
    SolanaM.require (← SZRLean.InstructionSysvar.firstInstructionMatches instructions programId
      opBeginGuard nonce) errInvalid
    let feeEpoch ← AccountView.readDataU64 pool
      SZRLean.AccountLayout.Pool.feeEpochOffset.toUInt64
    if destinationIsVenue then
      prepareVenueGuard destinationGuard pool destinationVenue nonce programId
      enterVenueGuard destinationGuard feeEpoch amount
    if sourceIsVenue then
      prepareVenueGuard sourceGuard pool sourceVenue nonce programId
      leaveVenueGuard sourceGuard feeEpoch amount

  let sourceAfter ← AccountView.readDataU64 source 64
  let destinationAfter ← AccountView.readDataU64 destination 64
  let fromBalance ← checkedAdd64 sourceAfter amount
  let toBalance ← checkedSub64 destinationAfter amount errInvalid
  -- The singleton settles only the external party for its own pool-to-user moves.
  settleAndMove pool fromHolder toHolder feeCount amount fromBalance toBalance custodial
    (!sourceIsGlobal) (!destinationIsGlobal)

/-- Accounts (resolved by `SZRLean.Accounts`): source, mint, destination, authority, validation,
    then the ExtraAccountMetaList entries: pool, source/destination holder, source/destination
    venue, one inner Pool per nested token, source/destination guard, Global, Instructions. -/
def process (ixPtr ixLen : UInt64) (programId : Ptr) : SolanaM Unit := do
  let source ← acct 0
  let mint ← acct 1
  let destination ← acct 2
  let validation ← acct 4
  let pool ← acct 5
  let fromHolder ← acct 6
  let toHolder ← acct 7
  let sourceVenue ← acct 8
  let destinationVenue ← acct 9
  let innerCount := (← AccountView.readDataU8 pool
    SZRLean.AccountLayout.Pool.innerPoolCountOffset.toUInt64).toUInt64
  let sourceGuard ← acct (10 + innerCount)
  let destinationGuard ← acct (11 + innerCount)
  let global ← acct (12 + innerCount)
  let instructions ← acct (13 + innerCount)
  SolanaM.require (ixLen == 16) Err.invalidInstructionData
  SolanaM.require ((← loadU64 ixPtr 0) == executeDiscriminator) Err.invalidInstructionData
  let amount ← loadU64 ixPtr 8
  processTransfer source mint destination validation pool fromHolder toHolder sourceVenue
    destinationVenue sourceGuard destinationGuard global instructions 10 amount programId true

/-- Hook accounting for a program-made share move. Only depth-one inner pools' shares move
    through the singleton, and those pools have no inner pools, so no inner Pool is read. -/
def processInternal
    (source mint destination validation pool fromHolder toHolder sourceVenue destinationVenue
      sourceGuard destinationGuard global instructions : AccountView)
    (amount : UInt64) (programId : Ptr) : SolanaM Unit := do
  SolanaM.require ((← AccountView.readDataU8 pool
    SZRLean.AccountLayout.Pool.innerPoolCountOffset.toUInt64) == 0) errInvalid
  processTransfer source mint destination validation pool fromHolder toHolder sourceVenue
    destinationVenue sourceGuard destinationGuard global instructions 0 amount programId false

/-- Requires `SZRLean.Accounts.build` to have run. -/
def entrypoint (ixPtr ixLen : UInt64) (programId : Ptr) : SolanaM Unit := do
  let n ← SZRLean.Accounts.count
  SolanaM.require (n >= 14) Err.notEnoughAccountKeys
  let pool ← acct 5
  let innerCount ← AccountView.readDataU8 pool
    SZRLean.AccountLayout.Pool.innerPoolCountOffset.toUInt64
  SolanaM.require (n == 14 + innerCount.toUInt64) Err.notEnoughAccountKeys
  process ixPtr ixLen programId

end SZRLean.TransferHook
