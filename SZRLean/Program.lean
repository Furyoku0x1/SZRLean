import LeanSVM
import LeanSVM.CPI
import SZRLean.TransferHook
import SZRLean.AccountLayout
import SZRLean.BoundedIndexMath
import SZRLean.U256
import SZRLean.FeeAccounting
import SZRLean.OutflowAccounting
import SZRLean.InstructionSysvar
import SZRLean.Accounts

/-!
Singleton entrypoint and on-chain state lifecycle. Token-2022 Execute calls are routed to the
share-fee hook. Ordinary instructions initialize the singleton and hook metadata, create and start
pools, register holder fee records, handle pro-rata joins and exits, pay holder/protocol fees,
accept donations, collect venue fees, route stranded venue fees to protocol, and execute single-step
swaps plus bounded multi-step routes. Routes book all
steps first, then settle one net transfer per mint through singleton custody. Nested-share transfer
hooks are forwarded for pool start, liquidity changes, claims, swaps, donations, protocol payouts,
venue claims, and route settlement. Adapter approval, venue registry, and transaction-scoped
custodian guard instructions are implemented; exact weighted-math parity remains in progress.
-/

open LeanSVM
open LeanSVM.CPI
open SZRLean.Accounts (acct)

namespace SZRLean.Program

def tagGlobal : UInt32 := 0x626f6c67 -- "glob" little-endian
def tagPool : UInt32 := 0x6c6f6f70 -- "pool" little-endian
def tagAuthority : UInt32 := 0x68747561 -- "auth" little-endian
def tagHolder : UInt32 := 0x646c6f68 -- "hold" little-endian
def tagDeferred : UInt32 := 0x72666564 -- "defr" little-endian
def tagAsset : UInt32 := 0x74657361 -- "aset" little-endian
def tagVenue : UInt32 := 0x756e6576 -- "venu" little-endian
def tagAdapter : UInt32 := 0x74706461 -- "adpt" little-endian
def tagHook : UInt32 := 0x6b6f6f68 -- "hook" little-endian
def tagStakePool : UInt32 := 0x706b7473 -- "stkp" little-endian
def tagStaker : UInt32 := 0x726b7473 -- "stkr" little-endian
def opInitialize : UInt8 := 0
def opCreatePool : UInt8 := 1
def opStartPool : UInt8 := 2
def opRegisterHolder : UInt8 := 3
def opJoin : UInt8 := 4
def opExit : UInt8 := 5
def opClaimFees : UInt8 := 6
def opPayProtocol : UInt8 := 7
def opSwap : UInt8 := 8
def opDonate : UInt8 := 9
def opClaimDeferred : UInt8 := 10
def opSwapRoute : UInt8 := 11
def opInitializeHookMeta : UInt8 := 12
def opSetAdapter : UInt8 := 13
def opRegisterVenue : UInt8 := 14
def opSetVenueAdapter : UInt8 := 15
def opClaimVenueFees : UInt8 := 16
def opVenueFeesToProtocol : UInt8 := 17
def opSetHookApproved : UInt8 := 18
def opQuoteSwap : UInt8 := 21
def opNominateManager : UInt8 := 22
def opCancelManagerNomination : UInt8 := 23
def opAcceptManager : UInt8 := 24
def opInitStaking : UInt8 := 25
def opStake : UInt8 := 26
def opUnstake : UInt8 := 27
def opClaimStaked : UInt8 := 28
def opClaimStakedAmmFees : UInt8 := 29
def opOpenLeanAmmVenue : UInt8 := 30
def opSetEscrow : UInt8 := 31
def quoteLogTag : UInt64 := 0x535A5251 -- "SZRQ"
def eventMagic : UInt32 := 0x45525A53 -- "SZRE" little-endian
def eventVersion : UInt32 := 1
def eventSwap : UInt32 := 1
def eventStarted : UInt32 := 2
def eventJoined : UInt32 := 3
def eventExited : UInt32 := 4
def eventClaimed : UInt32 := 5
def eventDonated : UInt32 := 6
def eventProtocolPaid : UInt32 := 7
def eventCollected : UInt32 := 8
def eventSentToProtocol : UInt32 := 9
def eventPoolCreated : UInt32 := 10
def eventAdapterSet : UInt32 := 11
def eventHookApproved : UInt32 := 12
def eventVenueRegistered : UInt32 := 13
def eventVenueAdapterSet : UInt32 := 14
def eventManagerNominated : UInt32 := 15
def eventManagerChanged : UInt32 := 16
def minWeight : UInt64 := 10_000_000_000_000_000
def minSwapFee : UInt64 := 10_000_000_000_000
def maxSwapFee : UInt64 := 100_000_000_000_000_000
def minStartShares : UInt64 := 1_000_000_000_000
/-- Extra accounts a pool-hook callback may carry. 16 fits a nested swap CPI (about 11 accounts
beyond the callback's fixed five) issued from inside the callback. -/
def maxPoolHookExtras : UInt64 := 16
def deadShares : UInt64 := 1_000_000
def tagDead : UInt32 := 0x64616564 -- "dead" little-endian
def tokenMetadataInitializeDiscriminator : UInt64 := 0x8d4db858a21ee1d2

private def bswap64 (value : UInt64) : UInt64 :=
  ((value &&& 0x00000000000000FF) <<< 56) |||
  ((value &&& 0x000000000000FF00) <<< 40) |||
  ((value &&& 0x0000000000FF0000) <<< 24) |||
  ((value &&& 0x00000000FF000000) <<< 8) |||
  ((value &&& 0x000000FF00000000) >>> 8) |||
  ((value &&& 0x0000FF0000000000) >>> 24) |||
  ((value &&& 0x00FF000000000000) >>> 40) |||
  ((value &&& 0xFF00000000000000) >>> 56)

/-- Solana pubkeys are ordered lexicographically by their 32 serialized bytes. -/
private def pubkeyLess (left right : Ptr) : SolanaM Bool := do
  let a0 ← rawLoadU64 left
  let b0 ← rawLoadU64 right
  if a0 != b0 then return bswap64 a0 < bswap64 b0
  let a1 ← rawLoadU64 (left + 8)
  let b1 ← rawLoadU64 (right + 8)
  if a1 != b1 then return bswap64 a1 < bswap64 b1
  let a2 ← rawLoadU64 (left + 16)
  let b2 ← rawLoadU64 (right + 16)
  if a2 != b2 then return bswap64 a2 < bswap64 b2
  let a3 ← rawLoadU64 (left + 24)
  let b3 ← rawLoadU64 (right + 24)
  return bswap64 a3 < bswap64 b3

private def checkWritable (account : AccountView) : SolanaM Unit := do
  SolanaM.require (← AccountView.isWritable account) Err.invalidAccountData

private def bumpFeeEpoch (pool : AccountView) : SolanaM Unit := do
  let offset := SZRLean.AccountLayout.Pool.feeEpochOffset.toUInt64
  AccountView.writeDataU64 pool offset
    (← checkedAdd64 (← AccountView.readDataU64 pool offset) 1)

private def checkProgramOwned (account : AccountView) (programId : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr account) programId) Err.illegalOwner

def authorizeInitializer
    (payer programAccount programData : AccountView) (programId : Ptr) : SolanaM Unit := do
  SolanaM.require (← AccountView.isSigner payer) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isExecutable programAccount) Err.incorrectProgramId
  SolanaM.require (← pubkeyEq (AccountView.keyPtr programAccount) programId) Err.incorrectProgramId
  let programLen ← AccountView.dataLen programAccount
  let programDataLen ← AccountView.dataLen programData
  SolanaM.require (programLen >= 36 && programDataLen >= 45) Err.accountDataTooSmall
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr programAccount)
    (AccountView.ownerPtr programData)) Err.illegalOwner
  SolanaM.require ((← loadU32 (AccountView.dataPtr programAccount) 0) == 2)
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr programAccount + 4)
    (AccountView.keyPtr programData)) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr programData) 0) == 3)
    Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 programData 12) == 1) Err.missingRequiredSignature
  SolanaM.require (← pubkeyEq (AccountView.keyPtr payer)
    (AccountView.dataPtr programData + 13)) Err.missingRequiredSignature

def checkToken2022 (program : AccountView) : SolanaM Unit := do
  let key := AccountView.keyPtr program
  let w0 ← loadU64 key 0
  let w1 ← loadU64 key 8
  let w2 ← loadU64 key 16
  let w3 ← loadU64 key 24
  SolanaM.require (w0 == TOKEN_2022_W0 && w1 == TOKEN_2022_W1 &&
    w2 == TOKEN_2022_W2 && w3 == TOKEN_2022_W3) Err.incorrectProgramId

private def checkPoolMintExtensions
    (mint tokenProgram : AccountView) (programId : Ptr) : SolanaM Bool := do
  SolanaM.require ((← AccountView.dataLen mint) >= 82) Err.accountDataTooSmall
  let extensionStatus ← SZRLean.TransferHook.mintExtensionStatus mint programId
  let hasHook := extensionStatus.1
  let usesThisHook := extensionStatus.2.1
  let hasUnsupportedExtension := extensionStatus.2.2
  SolanaM.require (!hasUnsupportedExtension) Err.invalidAccountData
  SolanaM.require (!hasHook || usesThisHook) Err.invalidAccountData
  if usesThisHook then checkToken2022 tokenProgram
  return usesThisHook

private def pubkeyIsZero (key : Ptr) : SolanaM Bool := do
  let w0 ← rawLoadU64 key
  let w1 ← rawLoadU64 (key + 8)
  let w2 ← rawLoadU64 (key + 16)
  let w3 ← rawLoadU64 (key + 24)
  return w0 == 0 && w1 == 0 && w2 == 0 && w3 == 0

private def createCanonicalVault
    (associatedProgram payer vault global mint systemProgram tokenProgram : AccountView) :
    SolanaM Unit := do
  let key := AccountView.keyPtr associatedProgram
  SolanaM.require ((← rawLoadU64 key) == 0xf189244e8f25978c &&
    (← rawLoadU64 (key + 8)) == 0x830d8e1429103dbb &&
    (← rawLoadU64 (key + 16)) == 0x8410ffda99135a0b &&
    (← rawLoadU64 (key + 24)) == 0x59f8e9dbd87b8e04) Err.incorrectProgramId
  SolanaM.require (← AccountView.isExecutable associatedProgram) Err.incorrectProgramId
  let buf ← stackAlloc 480
  let metas := buf + 40
  let infos := buf + 136
  let data := buf + 472
  storeU8 data 0 1
  CPI.writeMeta metas payer 1 1
  CPI.writeMeta (metas + 16) vault 1 0
  CPI.writeMeta (metas + 32) global 0 0
  CPI.writeMeta (metas + 48) mint 0 0
  CPI.writeMeta (metas + 64) systemProgram 0 0
  CPI.writeMeta (metas + 80) tokenProgram 0 0
  CPI.writeAccountInfo infos payer
  CPI.writeAccountInfo (infos + 56) vault
  CPI.writeAccountInfo (infos + 112) global
  CPI.writeAccountInfo (infos + 168) mint
  CPI.writeAccountInfo (infos + 224) systemProgram
  CPI.writeAccountInfo (infos + 280) tokenProgram
  CPI.writeInstruction buf (AccountView.keyPtr associatedProgram) metas 6 data 1
  let rc ← sysInvokeSignedC buf infos 6 0 0
  SolanaM.require (rc == 0) rc

private def setShareHookEnabled
    (tokenProgram mint global : AccountView) (enabled : Bool) (programId : Ptr) : SolanaM Unit := do
  checkWritable mint
  let programField := AccountView.dataPtr mint + 202
  if enabled then
    SolanaM.require (← pubkeyIsZero programField) Err.invalidAccountData
  else
    SolanaM.require (← pubkeyEq programField programId) Err.invalidAccountData
  let buf ← stackAlloc 344
  let metas := buf + 40
  let infos := buf + 72
  let data := buf + 184
  let seedBuf := buf + 224
  let seeds := buf + 264
  let signers := buf + 312
  storeU8 data 0 36 -- TokenInstruction::TransferHookExtension
  storeU8 data 1 1 -- TransferHookInstruction::Update
  CPI.zeroWords (data + 2) 0 4
  if enabled then pubkeyCopy (data + 2) programId
  storeU32 seedBuf 0 tagGlobal
  CPI.zeroWords (seedBuf + 4) 0 4
  storeU8 (seedBuf + 36) 0 255
  CPI.writeMeta metas mint 1 0
  CPI.writeMeta (metas + 16) global 0 1
  CPI.writeAccountInfo infos mint
  CPI.writeAccountInfo (infos + 56) global
  CPI.writeInstruction buf (AccountView.keyPtr tokenProgram) metas 2 data 34
  storeU64 seeds 0 seedBuf
  storeU64 seeds 8 4
  storeU64 seeds 16 (seedBuf + 4)
  storeU64 seeds 24 32
  storeU64 seeds 32 (seedBuf + 36)
  storeU64 seeds 40 1
  storeU64 signers 0 seeds
  storeU64 signers 8 3
  let rc ← sysInvokeSignedC buf infos 2 signers 1
  SolanaM.require (rc == 0) rc

private def scale10Loop (fuel acc : UInt64) : UInt64 :=
  if h : fuel = 0 then acc else scale10Loop (fuel - 1) (acc * 10)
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

private def scale10 (fuel : UInt64) : UInt64 := SZRLean.BoundedIndexMath.pow10 fuel

private def minRaw (scaleExp : UInt8) : UInt64 := Id.run do
  let scale := scale10 scaleExp.toUInt64
  if scale >= 1_000_000 then return 1
  return 1_000_000 / scale

private def checkProgramAddressKey
    (key : Ptr) (tag : UInt32) (keySeed : Ptr) (bump : UInt8)
    (programId : Ptr) : SolanaM Unit := do
  if tag == tagGlobal then
    -- Global is deliberately derived with its fixed bump 255, not bump search.
    SZRLean.TransferHook.checkDerivedKey key tag keySeed bump programId
  else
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
    SolanaM.require ((← loadU8 canonicalBump 0) == bump) Err.invalidSeeds
    SolanaM.require (← pubkeyEq key address) Err.invalidSeeds

private def checkProgramAddress
    (account : AccountView) (tag : UInt32) (keySeed : Ptr) (bump : UInt8)
    (programId : Ptr) : SolanaM Unit :=
  checkProgramAddressKey (AccountView.keyPtr account) tag keySeed bump programId

private def checkCanonicalProgramAddress
    (account : AccountView) (tag : UInt32) (keySeed : Ptr) (bump : UInt8)
    (programId : Ptr) : SolanaM Unit :=
  checkProgramAddress account tag keySeed bump programId

/-- Global by address, not just owner and size: anyone can create a zeroed 128-byte account owned
by this program at a keypair address. -/
private def checkGlobalAddress (global : AccountView) (programId : Ptr) : SolanaM Unit := do
  let globalSeed ← stackAlloc 32
  CPI.zeroWords globalSeed 0 4
  checkProgramAddress global tagGlobal globalSeed 255 programId

/-- PDA check for a record this program already owns: one sha256 at the stored bump, no bump
search. Every creation path checks the canonical bump before signing for the address, so a
program-owned account at `hash(tag, seed, bump)` can only be the canonical one. -/
private def checkExistingProgramAddress
    (account : AccountView) (tag : UInt32) (keySeed : Ptr) (bump : UInt8)
    (programId : Ptr) : SolanaM Unit :=
  SZRLean.TransferHook.checkDerivedKey (AccountView.keyPtr account) tag keySeed bump programId

/-- Create the program account `[tag, keySeed, bump]`. An unfunded address takes one System
`CreateAccount` CPI; a pre-funded one (CreateAccount would reject it) keeps the
transfer + allocate + assign sequence. -/
@[noinline] def createProgramAccount
    (systemProgram payer account : AccountView) (topUp space : UInt64) (programId : Ptr)
    (tag : UInt32) (keySeed : Ptr) (bump : UInt8) : SolanaM Unit := do
  if topUp > 0 && (← AccountView.lamports account) == 0 then
    -- 40B ix + 32B metas + 112B infos + 56B data + 72B signer seeds
    let buf ← stackAlloc 312
    let metas := buf + 40
    let infos := buf + 72
    let data := buf + 184
    let sbuf := buf + 240
    let seedsArr := sbuf + 8
    let signers := sbuf + 56
    storeU32 data 0 0
    storeU64 data 4 topUp
    storeU64 data 12 space
    pubkeyCopy (data + 20) programId
    CPI.writeMeta metas payer 1 1
    CPI.writeMeta (metas + 16) account 1 1
    CPI.writeAccountInfo infos payer
    CPI.writeAccountInfo (infos + 56) account
    CPI.writeInstruction buf (AccountView.keyPtr systemProgram) metas 2 data 52
    storeU32 sbuf 0 tag
    storeU8 sbuf 4 bump
    storeU64 seedsArr 0 sbuf
    storeU64 seedsArr 8 4
    storeU64 seedsArr 16 keySeed
    storeU64 seedsArr 24 32
    storeU64 seedsArr 32 (sbuf + 4)
    storeU64 seedsArr 40 1
    storeU64 signers 0 seedsArr
    storeU64 signers 8 3
    let rc ← sysInvokeSignedC buf infos 2 signers 1
    SolanaM.require (rc == 0) rc
  else
    if topUp > 0 then CPI.systemTransfer systemProgram payer account topUp
    CPI.systemAllocateSigned systemProgram account space tag keySeed bump
    CPI.systemAssignSigned systemProgram account programId tag keySeed bump

private def deferredSeed (owner mint : AccountView) (digest : Ptr) : SolanaM Unit := do
  let bytes ← stackAlloc 64
  let slices ← stackAlloc 16
  pubkeyCopy bytes (AccountView.keyPtr owner)
  pubkeyCopy (bytes + 32) (AccountView.keyPtr mint)
  storeU64 slices 0 bytes
  storeU64 slices 8 64
  SolanaM.require ((← sha256 slices 1 digest) == 0) Err.invalidSeeds

private def initOrValidateDeferred
    (payer owner mint deferred systemProgram : AccountView) (bump : UInt8)
    (topUp : UInt64) (programId : Ptr) : SolanaM Unit := do
  checkWritable deferred
  CPI.checkSystemProg systemProgram
  let seed ← stackAlloc 32
  deferredSeed owner mint seed
  let dataLen ← AccountView.dataLen deferred
  if dataLen == 0 then
    SolanaM.require (← pubkeyEq (AccountView.ownerPtr deferred)
      (AccountView.keyPtr systemProgram)) Err.illegalOwner
    createProgramAccount systemProgram payer deferred topUp
      SZRLean.AccountLayout.Deferred.size.toUInt64 programId tagDeferred seed bump
    CPI.zeroWords (AccountView.dataPtr deferred) 0
      (SZRLean.AccountLayout.Deferred.size.toUInt64 >>> 3)
    AccountView.writeDataU8 deferred SZRLean.AccountLayout.Deferred.versionOffset.toUInt64
      SZRLean.AccountLayout.version
    AccountView.writeDataU8 deferred SZRLean.AccountLayout.Deferred.bumpOffset.toUInt64 bump
    pubkeyCopy (AccountView.dataPtr deferred + SZRLean.AccountLayout.Deferred.ownerOffset.toUInt64)
      (AccountView.keyPtr owner)
    pubkeyCopy (AccountView.dataPtr deferred + SZRLean.AccountLayout.Deferred.mintOffset.toUInt64)
      (AccountView.keyPtr mint)
  else
    SolanaM.require (topUp == 0) Err.invalidArgument
    checkProgramOwned deferred programId
    SolanaM.require (dataLen == SZRLean.AccountLayout.Deferred.size.toUInt64)
      Err.invalidAccountData
    SolanaM.require ((← AccountView.readDataU8 deferred
      SZRLean.AccountLayout.Deferred.versionOffset.toUInt64) == SZRLean.AccountLayout.version)
      Err.invalidAccountData
    SolanaM.require ((← AccountView.readDataU8 deferred
      SZRLean.AccountLayout.Deferred.bumpOffset.toUInt64) == bump) Err.invalidAccountData
    SolanaM.require (← pubkeyEq (AccountView.dataPtr deferred +
      SZRLean.AccountLayout.Deferred.ownerOffset.toUInt64) (AccountView.keyPtr owner))
      Err.invalidAccountData
    SolanaM.require (← pubkeyEq (AccountView.dataPtr deferred +
      SZRLean.AccountLayout.Deferred.mintOffset.toUInt64) (AccountView.keyPtr mint))
      Err.invalidAccountData
  checkProgramAddress deferred tagDeferred seed bump programId

private def writeValidationSigner (seedBuf mintKey : Ptr) : SolanaM Ptr := do
  -- Signer-seed descriptors are read as u64 pairs by the CPI syscall and must be 8-aligned.
  let seedsArr := seedBuf + 56
  let signer := seedBuf + 104
  storeU64 seedsArr 0 seedBuf
  storeU64 seedsArr 8 19
  storeU64 seedsArr 16 mintKey
  storeU64 seedsArr 24 32
  storeU64 seedsArr 32 (seedBuf + 51)
  storeU64 seedsArr 40 1
  storeU64 signer 0 seedsArr
  storeU64 signer 8 3
  return signer

private def writeValidationPrefix (seedBuf : Ptr) (bump : UInt8) : SolanaM Unit := do
  storeU8 seedBuf 0 0x65
  storeU8 seedBuf 1 0x78
  storeU8 seedBuf 2 0x74
  storeU8 seedBuf 3 0x72
  storeU8 seedBuf 4 0x61
  storeU8 seedBuf 5 0x2d
  storeU8 seedBuf 6 0x61
  storeU8 seedBuf 7 0x63
  storeU8 seedBuf 8 0x63
  storeU8 seedBuf 9 0x6f
  storeU8 seedBuf 10 0x75
  storeU8 seedBuf 11 0x6e
  storeU8 seedBuf 12 0x74
  storeU8 seedBuf 13 0x2d
  storeU8 seedBuf 14 0x6d
  storeU8 seedBuf 15 0x65
  storeU8 seedBuf 16 0x74
  storeU8 seedBuf 17 0x61
  storeU8 seedBuf 18 0x73
  storeU8 seedBuf 51 bump

private def checkValidationAddress
    (validation mint : AccountView) (bump : UInt8) (programId : Ptr) : SolanaM Unit := do
  let seed ← stackAlloc 19
  let seeds ← stackAlloc 32
  let address ← stackAlloc 32
  let canonicalBump ← stackAlloc 8
  storeU8 seed 0 0x65
  storeU8 seed 1 0x78
  storeU8 seed 2 0x74
  storeU8 seed 3 0x72
  storeU8 seed 4 0x61
  storeU8 seed 5 0x2d
  storeU8 seed 6 0x61
  storeU8 seed 7 0x63
  storeU8 seed 8 0x63
  storeU8 seed 9 0x6f
  storeU8 seed 10 0x75
  storeU8 seed 11 0x6e
  storeU8 seed 12 0x74
  storeU8 seed 13 0x2d
  storeU8 seed 14 0x6d
  storeU8 seed 15 0x65
  storeU8 seed 16 0x74
  storeU8 seed 17 0x61
  storeU8 seed 18 0x73
  storeU64 seeds 0 seed
  storeU64 seeds 8 19
  storeU64 seeds 16 (AccountView.keyPtr mint)
  storeU64 seeds 24 32
  let status ← LeanSVM.tryFindProgramAddress seeds 2 programId address canonicalBump
  SolanaM.require (status == 0) Err.invalidSeeds
  SolanaM.require ((← loadU8 canonicalBump 0) == bump) Err.invalidSeeds
  SolanaM.require (← pubkeyEq (AccountView.keyPtr validation) address) Err.invalidSeeds

private def allocateValidationSigned
    (systemProgram validation mint : AccountView) (bump : UInt8) (dataLen : UInt64) :
    SolanaM Unit := do
  let buf ← stackAlloc 256
  let metas := buf + 40
  let infos := buf + 56
  let data := buf + 112
  let seedBuf := buf + 128
  writeValidationPrefix seedBuf bump
  let signers ← writeValidationSigner seedBuf (AccountView.keyPtr mint)
  storeU32 data 0 8
  storeU64 data 4 dataLen
  CPI.writeMeta metas validation 1 1
  CPI.writeAccountInfo infos validation
  CPI.writeInstruction buf (AccountView.keyPtr systemProgram) metas 1 data 12
  let rc ← sysInvokeSignedC buf infos 1 signers 1
  SolanaM.require (rc == 0) rc

private def assignValidationSigned
    (systemProgram validation mint : AccountView) (programId : Ptr) (bump : UInt8) :
    SolanaM Unit := do
  let buf ← stackAlloc 280
  let metas := buf + 40
  let infos := buf + 56
  let data := buf + 112
  let seedBuf := buf + 152
  writeValidationPrefix seedBuf bump
  let signers ← writeValidationSigner seedBuf (AccountView.keyPtr mint)
  storeU32 data 0 1
  pubkeyCopy (data + 4) programId
  CPI.writeMeta metas validation 1 1
  CPI.writeAccountInfo infos validation
  CPI.writeInstruction buf (AccountView.keyPtr systemProgram) metas 1 data 36
  let rc ← sysInvokeSignedC buf infos 1 signers 1
  SolanaM.require (rc == 0) rc

private def transferFromGlobal
    (tokenProgram vault mint destination global : AccountView)
    (amount : UInt64) (decimals : UInt8) : SolanaM Unit := do
  let seed ← stackAlloc 32
  CPI.zeroWords seed 0 4
  CPI.tokenTransferCheckedSigned tokenProgram vault mint destination global amount decimals
    tagGlobal seed 255

private def writeTransferExtraAccounts
    (metas infos accounts : Ptr) (index count fuel : UInt64) : SolanaM Unit := do
  if h : fuel = 0 then return ()
  if index >= count then return ()
  let account ← loadU64 accounts (index * 8)
  let writable ← AccountView.isWritable account
  let metaIndex := 4 + index
  -- Never as a signer: a mint's hook could list any signer of ours (an admin, say) as an extra.
  writeMeta (metas + metaIndex * 16) account (if writable then 1 else 0) 0
  writeAccountInfo (infos + metaIndex * 56) account
  writeTransferExtraAccounts metas infos accounts (index + 1) count (fuel - 1)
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

/-- TransferChecked with Token-2022 transfer-hook accounts appended after the four standard
    accounts. `extraAccounts` is a stack array of `AccountView` pointers in the order required by
    the mint's ExtraAccountMetaList. The caller must supply the resolved accounts. -/
def transferCheckedWithExtras
    (tokenProgram source mint destination authority : AccountView)
    (amount : UInt64) (decimals : UInt8) (extraAccounts : Ptr) (extraCount : UInt64)
    (signersPtr : Ptr) : SolanaM Unit := do
  SolanaM.require (extraCount <= 15) Err.invalidArgument
  let buf ← stackAlloc 1424
  let metas := buf + 40
  let infos := buf + 344
  let data := buf + 1408
  storeU8 data 0 12
  storeU64 data 1 amount
  storeU8 data 9 decimals
  writeMeta metas source 1 0
  writeMeta (metas + 16) mint 0 0
  writeMeta (metas + 32) destination 1 0
  writeMeta (metas + 48) authority 0 1
  writeAccountInfo infos source
  writeAccountInfo (infos + 56) mint
  writeAccountInfo (infos + 112) destination
  writeAccountInfo (infos + 168) authority
  writeTransferExtraAccounts metas infos extraAccounts 0 extraCount extraCount
  let accountCount := 4 + extraCount
  writeInstruction buf (AccountView.keyPtr tokenProgram) metas accountCount data 10
  let signersLen : UInt64 := if signersPtr == 0 then 0 else 1
  let rc ← sysInvokeSignedC buf infos accountCount signersPtr signersLen
  SolanaM.require (rc == 0) rc

def transferCheckedWithExtrasSigned
    (tokenProgram source mint destination authority : AccountView)
    (amount : UInt64) (decimals : UInt8) (extraAccounts : Ptr) (extraCount : UInt64)
    (tagU32 : UInt32) (keySeedPtr : Ptr) (bump : UInt8) : SolanaM Unit := do
  let sbuf ← stackAlloc 72
  let seeds := sbuf + 8
  let signers := sbuf + 56
  storeU32 sbuf 0 tagU32
  storeU8 sbuf 4 bump
  storeU64 seeds 0 sbuf
  storeU64 seeds 8 4
  storeU64 seeds 16 keySeedPtr
  storeU64 seeds 24 32
  storeU64 seeds 32 (sbuf + 4)
  storeU64 seeds 40 1
  storeU64 signers 0 seeds
  storeU64 signers 8 3
  transferCheckedWithExtras tokenProgram source mint destination authority amount decimals
    extraAccounts extraCount signers

private def transferCheckedWithShareHook
    (tokenProgram source mint destination authority global innerPool sourceHolder destinationHolder
      validation hookProgram : AccountView)
    (amount : UInt64) (decimals : UInt8) (programId : Ptr) (signersPtr : Ptr) :
    SolanaM Unit := do
  checkProgramOwned validation programId
  checkProgramOwned innerPool programId
  checkProgramOwned sourceHolder programId
  checkProgramOwned destinationHolder programId
  SolanaM.require (← AccountView.isWritable sourceHolder) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable destinationHolder) Err.invalidAccountData
  SolanaM.require (!(← AccountView.isWritable validation)) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.keyPtr hookProgram) programId)
    Err.incorrectProgramId
  SolanaM.require (← AccountView.isExecutable hookProgram) Err.incorrectProgramId
  SolanaM.require (← pubkeyEq (AccountView.dataPtr innerPool +
    SZRLean.AccountLayout.Pool.shareMintOffset.toUInt64) (AccountView.keyPtr mint))
    Err.invalidAccountData
  let extras ← stackAlloc 40
  storeU64 extras 0 innerPool
  storeU64 extras 8 sourceHolder
  storeU64 extras 16 destinationHolder
  storeU64 extras 24 hookProgram
  storeU64 extras 32 validation
  setShareHookEnabled tokenProgram mint global false programId
  transferCheckedWithExtras tokenProgram source mint destination authority amount decimals
    extras 5 signersPtr
  setShareHookEnabled tokenProgram mint global true programId
  SZRLean.TransferHook.processInternal source mint destination validation innerPool sourceHolder
    destinationHolder amount programId

private def transferFromGlobalWithShareHook
    (tokenProgram vault mint destination global innerPool sourceHolder destinationHolder
      validation hookProgram : AccountView)
    (amount : UInt64) (decimals : UInt8) (programId : Ptr) : SolanaM Unit := do
  let seed ← stackAlloc 32
  CPI.zeroWords seed 0 4
  checkProgramOwned validation programId
  checkProgramOwned innerPool programId
  checkProgramOwned sourceHolder programId
  checkProgramOwned destinationHolder programId
  SolanaM.require (← AccountView.isWritable sourceHolder) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable destinationHolder) Err.invalidAccountData
  SolanaM.require (!(← AccountView.isWritable validation)) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.keyPtr hookProgram) programId)
    Err.incorrectProgramId
  SolanaM.require (← AccountView.isExecutable hookProgram) Err.incorrectProgramId
  SolanaM.require (← pubkeyEq (AccountView.dataPtr innerPool +
    SZRLean.AccountLayout.Pool.shareMintOffset.toUInt64) (AccountView.keyPtr mint))
    Err.invalidAccountData
  let extras ← stackAlloc 40
  storeU64 extras 0 innerPool
  storeU64 extras 8 sourceHolder
  storeU64 extras 16 destinationHolder
  storeU64 extras 24 hookProgram
  storeU64 extras 32 validation
  setShareHookEnabled tokenProgram mint global false programId
  transferCheckedWithExtrasSigned tokenProgram vault mint destination global amount decimals
    extras 5 tagGlobal seed 255
  setShareHookEnabled tokenProgram mint global true programId
  SZRLean.TransferHook.processInternal vault mint destination validation innerPool sourceHolder
    destinationHolder amount programId

/-- The five accounts from index `base`: inner Pool then its four-account hook bundle. -/
private def readShareHookBundle (base : UInt64) : SolanaM
    (AccountView × AccountView × AccountView × AccountView × AccountView) := do
  return (← acct base, ← acct (base + 1), ← acct (base + 2), ← acct (base + 3),
    ← acct (base + 4))

/-- The inner Pool among the `fuel` accounts from index `base` whose share mint is `mint`. -/
private def findInnerPoolForShare
    (base : UInt64) (mint : AccountView) (fuel : UInt64) : SolanaM AccountView := do
  if h : fuel = 0 then
    SolanaM.require false Err.invalidAccountData
    return 0
  let candidate ← acct base
  if ← pubkeyEq (AccountView.dataPtr candidate +
    SZRLean.AccountLayout.Pool.shareMintOffset.toUInt64) (AccountView.keyPtr mint) then
    return candidate
  findInnerPoolForShare (base + 1) mint (fuel - 1)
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

private def initOrValidateAsset
    (payer mint vault tokenProgram asset systemProgram : AccountView)
    (bump : UInt8) (topUp : UInt64) (programId : Ptr) : SolanaM Unit := do
  checkWritable asset
  let dataLen ← AccountView.dataLen asset
  if dataLen == 0 then
    SolanaM.require (← pubkeyEq (AccountView.ownerPtr asset) (AccountView.keyPtr systemProgram))
      Err.illegalOwner
    createProgramAccount systemProgram payer asset topUp
      SZRLean.AccountLayout.Asset.size.toUInt64 programId tagAsset (AccountView.keyPtr mint) bump
    CPI.zeroWords (AccountView.dataPtr asset) 0
      (SZRLean.AccountLayout.Asset.size.toUInt64 >>> 3)
    AccountView.writeDataU8 asset SZRLean.AccountLayout.Asset.versionOffset.toUInt64
      SZRLean.AccountLayout.version
    AccountView.writeDataU8 asset SZRLean.AccountLayout.Asset.bumpOffset.toUInt64 bump
    pubkeyCopy (AccountView.dataPtr asset + SZRLean.AccountLayout.Asset.mintOffset.toUInt64)
      (AccountView.keyPtr mint)
    pubkeyCopy (AccountView.dataPtr asset + SZRLean.AccountLayout.Asset.vaultOffset.toUInt64)
      (AccountView.keyPtr vault)
    pubkeyCopy (AccountView.dataPtr asset + SZRLean.AccountLayout.Asset.tokenProgramOffset.toUInt64)
      (AccountView.keyPtr tokenProgram)
    AccountView.writeDataU64 asset SZRLean.AccountLayout.Asset.liabilityOffset.toUInt64 0
  else
    SolanaM.require (topUp == 0) Err.invalidArgument
    checkProgramOwned asset programId
    SolanaM.require (dataLen == SZRLean.AccountLayout.Asset.size.toUInt64)
      Err.invalidAccountData
    SolanaM.require ((← AccountView.readDataU8 asset
      SZRLean.AccountLayout.Asset.versionOffset.toUInt64) == SZRLean.AccountLayout.version)
      Err.invalidAccountData
    SolanaM.require ((← AccountView.readDataU8 asset
      SZRLean.AccountLayout.Asset.bumpOffset.toUInt64) == bump) Err.invalidAccountData
    SolanaM.require (← pubkeyEq (AccountView.dataPtr asset +
      SZRLean.AccountLayout.Asset.mintOffset.toUInt64) (AccountView.keyPtr mint))
      Err.invalidAccountData
    SolanaM.require (← pubkeyEq (AccountView.dataPtr asset +
      SZRLean.AccountLayout.Asset.vaultOffset.toUInt64) (AccountView.keyPtr vault))
      Err.invalidAccountData
    SolanaM.require (← pubkeyEq (AccountView.dataPtr asset +
      SZRLean.AccountLayout.Asset.tokenProgramOffset.toUInt64) (AccountView.keyPtr tokenProgram))
      Err.invalidAccountData
  checkProgramAddress asset tagAsset (AccountView.keyPtr mint) bump programId

private def validateAssetRecord
    (asset mint vault tokenProgram : AccountView) (programId : Ptr) : SolanaM UInt64 := do
  checkProgramOwned asset programId
  SolanaM.require ((← AccountView.dataLen asset) == SZRLean.AccountLayout.Asset.size.toUInt64)
    Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 asset
    SZRLean.AccountLayout.Asset.versionOffset.toUInt64) == SZRLean.AccountLayout.version)
    Err.invalidAccountData
  let bump ← AccountView.readDataU8 asset SZRLean.AccountLayout.Asset.bumpOffset.toUInt64
  checkExistingProgramAddress asset tagAsset (AccountView.keyPtr mint) bump programId
  SolanaM.require (← pubkeyEq (AccountView.dataPtr asset +
    SZRLean.AccountLayout.Asset.mintOffset.toUInt64) (AccountView.keyPtr mint))
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr asset +
    SZRLean.AccountLayout.Asset.vaultOffset.toUInt64) (AccountView.keyPtr vault))
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr asset +
    SZRLean.AccountLayout.Asset.tokenProgramOffset.toUInt64) (AccountView.keyPtr tokenProgram))
    Err.invalidAccountData
  return ← AccountView.readDataU64 asset SZRLean.AccountLayout.Asset.liabilityOffset.toUInt64

private def requireAssetCovered (vault : AccountView) (liability : UInt64) : SolanaM Unit := do
  SolanaM.require ((← AccountView.readDataU64 vault 64) >= liability) Err.invalidAccountData

private def checkSwapInputCapacity
    (pool : AccountView) (index amountIn unreleased : UInt64) : SolanaM Unit := do
  let reserve ← AccountView.readDataU64 pool
    (SZRLean.AccountLayout.Pool.tokenReserveOffset index.toNat).toUInt64
  let held ← checkedAdd64 reserve unreleased
  let _ ← checkedAdd64 held amountIn
  pure ()

private def addAssetLiability (asset : AccountView) (amount : UInt64) : SolanaM Unit := do
  let liability ← AccountView.readDataU64 asset SZRLean.AccountLayout.Asset.liabilityOffset.toUInt64
  AccountView.writeDataU64 asset SZRLean.AccountLayout.Asset.liabilityOffset.toUInt64
    (← checkedAdd64 liability amount)

private def requireShareMintLength (pool shareMint : AccountView) : SolanaM Unit := do
  let expected ← AccountView.readDataU32 pool
    SZRLean.AccountLayout.Pool.shareMintLenOffset.toUInt64
  SolanaM.require ((← AccountView.dataLen shareMint) == expected.toUInt64)
    Err.invalidAccountData

@[noinline] private def initializeShareMetadata
    (tokenProgram shareMint global authority pool : AccountView)
    (ixPtr metadataStart metadataLen : UInt64) (authorityBump : UInt8) :
    SolanaM Unit := do
  let buf ← stackAlloc 400
  let metas := buf + 40
  let infos := metas + 64
  let signerBuf := infos + 224
  let seeds := signerBuf + 8
  let signers := seeds + 48
  CPI.writeMeta metas shareMint 1 0
  CPI.writeMeta (metas + 16) global 0 0
  CPI.writeMeta (metas + 32) shareMint 0 0
  CPI.writeMeta (metas + 48) authority 0 1
  CPI.writeAccountInfo infos shareMint
  CPI.writeAccountInfo (infos + 56) global
  CPI.writeAccountInfo (infos + 112) shareMint
  CPI.writeAccountInfo (infos + 168) authority
  CPI.writeInstruction buf (AccountView.keyPtr tokenProgram) metas 4
    (ixPtr + metadataStart) metadataLen
  storeU32 signerBuf 0 tagAuthority
  storeU8 signerBuf 4 authorityBump
  storeU64 seeds 0 signerBuf
  storeU64 seeds 8 4
  storeU64 seeds 16 (AccountView.keyPtr pool)
  storeU64 seeds 24 32
  storeU64 seeds 32 (signerBuf + 4)
  storeU64 seeds 40 1
  storeU64 signers 0 seeds
  storeU64 signers 8 3
  let result ← sysInvokeSignedC buf infos 4 signers 1
  SolanaM.require (result == 0) result

private def subtractAssetLiability (asset : AccountView) (amount : UInt64) : SolanaM Unit := do
  let liability ← AccountView.readDataU64 asset SZRLean.AccountLayout.Asset.liabilityOffset.toUInt64
  SolanaM.require (amount <= liability) Err.invalidAccountData
  AccountView.writeDataU64 asset SZRLean.AccountLayout.Asset.liabilityOffset.toUInt64
    (liability - amount)

private def initializeGlobal
    (payer : AccountView) (n : UInt64) (ixPtr : Ptr) (ixLen : UInt64)
    (programId : Ptr) : SolanaM Unit := do
  SolanaM.require (n == 6) Err.notEnoughAccountKeys
  SolanaM.require (ixLen == 9) Err.invalidInstructionData
  let global ← acct 1
  let protocol ← acct 2
  let programAccount ← acct 3
  let programData ← acct 4
  let systemProgram ← acct 5
  authorizeInitializer payer programAccount programData programId
  checkWritable global
  CPI.checkSystemProg systemProgram
  SolanaM.require ((← AccountView.dataLen global) == 0) Err.accountAlreadyInitialized
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr global) (AccountView.keyPtr systemProgram))
    Err.illegalOwner

  let bump : UInt8 := 255
  let topUp ← loadU64 ixPtr 1
  let seed ← stackAlloc 32
  CPI.zeroWords seed 0 4
  checkProgramAddress global tagGlobal seed bump programId
  if topUp > 0 then CPI.systemTransfer systemProgram payer global topUp
  CPI.systemAllocateSigned systemProgram global SZRLean.AccountLayout.Global.size.toUInt64
    tagGlobal seed bump
  CPI.systemAssignSigned systemProgram global programId tagGlobal
    seed bump

  CPI.zeroWords (AccountView.dataPtr global) 0
    (SZRLean.AccountLayout.Global.size.toUInt64 >>> 3)
  AccountView.writeDataU8 global SZRLean.AccountLayout.Global.versionOffset.toUInt64
    SZRLean.AccountLayout.version
  AccountView.writeDataU8 global SZRLean.AccountLayout.Global.bumpOffset.toUInt64 bump
  AccountView.writeDataU64 global SZRLean.AccountLayout.Global.poolCountOffset.toUInt64 0
  pubkeyCopy (AccountView.dataPtr global + SZRLean.AccountLayout.Global.managerOffset.toUInt64)
    (AccountView.keyPtr payer)
  pubkeyCopy (AccountView.dataPtr global + SZRLean.AccountLayout.Global.protocolOffset.toUInt64)
    (AccountView.keyPtr protocol)

private def validateAdapterRecord
    (adapterKey adapterRecord : AccountView) (programId : Ptr) : SolanaM Unit := do
  checkProgramOwned adapterRecord programId
  SolanaM.require ((← AccountView.dataLen adapterRecord) ==
    SZRLean.AccountLayout.Adapter.size.toUInt64) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr adapterRecord +
    SZRLean.AccountLayout.Adapter.keyOffset.toUInt64) (AccountView.keyPtr adapterKey))
    Err.invalidAccountData
  let bump ← AccountView.readDataU8 adapterRecord
    SZRLean.AccountLayout.Adapter.bumpOffset.toUInt64
  checkExistingProgramAddress adapterRecord tagAdapter (AccountView.keyPtr adapterKey) bump programId

private def emitTokenEvent
    (kind : UInt32) (poolKey actorKey mintKey destinationKey : Ptr)
    (amount auxiliary : UInt64) : SolanaM Unit := do
  let payload ← rawStackAlloc 160
  rawStoreU32 payload eventMagic
  rawStoreU32 (payload + 4) eventVersion
  rawStoreU32 (payload + 8) kind
  rawStoreU32 (payload + 12) 0
  sysMemcpy (payload + 16) poolKey 32
  sysMemcpy (payload + 48) actorKey 32
  sysMemcpy (payload + 80) mintKey 32
  sysMemcpy (payload + 112) destinationKey 32
  rawStoreU64 (payload + 144) amount
  rawStoreU64 (payload + 152) auxiliary
  let fields ← rawStackAlloc 16
  rawStoreU64 fields payload
  rawStoreU64 (fields + 8) 160
  LeanSVM.logData fields 1

private def nominateManager
    (manager : AccountView) (n : UInt64) (ixPtr : Ptr) (ixLen : UInt64)
    (programId : Ptr) : SolanaM Unit := do
  SolanaM.require (n == 2) Err.notEnoughAccountKeys
  SolanaM.require (ixLen == 33 && (← loadU8 ixPtr 0) == opNominateManager)
    Err.invalidInstructionData
  let global ← acct 1
  SolanaM.require (← AccountView.isSigner manager) Err.missingRequiredSignature
  checkProgramOwned global programId
  SolanaM.require ((← AccountView.dataLen global) == SZRLean.AccountLayout.Global.size.toUInt64)
    Err.invalidAccountData
  checkGlobalAddress global programId
  SolanaM.require ((← AccountView.readDataU8 global
    SZRLean.AccountLayout.Global.versionOffset.toUInt64) == SZRLean.AccountLayout.version)
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.keyPtr manager)
    (AccountView.dataPtr global + SZRLean.AccountLayout.Global.managerOffset.toUInt64))
    Err.missingRequiredSignature
  checkWritable global
  let nominee := ixPtr + 1
  SolanaM.require (!(← pubkeyIsZero nominee) &&
    !(← pubkeyEq nominee (AccountView.dataPtr global +
      SZRLean.AccountLayout.Global.managerOffset.toUInt64))) Err.invalidArgument
  pubkeyCopy (AccountView.dataPtr global +
    SZRLean.AccountLayout.Global.pendingManagerOffset.toUInt64) nominee
  let emptyKey ← stackAlloc 32
  CPI.zeroWords emptyKey 0 4
  emitTokenEvent eventManagerNominated emptyKey (AccountView.keyPtr manager) nominee emptyKey 0 0

private def cancelManagerNomination
    (manager : AccountView) (n : UInt64) (ixPtr : Ptr) (ixLen : UInt64)
    (programId : Ptr) : SolanaM Unit := do
  SolanaM.require (n == 2) Err.notEnoughAccountKeys
  SolanaM.require (ixLen == 1 && (← loadU8 ixPtr 0) == opCancelManagerNomination)
    Err.invalidInstructionData
  let global ← acct 1
  SolanaM.require (← AccountView.isSigner manager) Err.missingRequiredSignature
  checkProgramOwned global programId
  SolanaM.require ((← AccountView.dataLen global) == SZRLean.AccountLayout.Global.size.toUInt64)
    Err.invalidAccountData
  checkGlobalAddress global programId
  SolanaM.require ((← AccountView.readDataU8 global
    SZRLean.AccountLayout.Global.versionOffset.toUInt64) == SZRLean.AccountLayout.version)
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.keyPtr manager)
    (AccountView.dataPtr global + SZRLean.AccountLayout.Global.managerOffset.toUInt64))
    Err.missingRequiredSignature
  checkWritable global
  let pending := AccountView.dataPtr global +
    SZRLean.AccountLayout.Global.pendingManagerOffset.toUInt64
  CPI.zeroWords pending 0 4
  let emptyKey ← stackAlloc 32
  CPI.zeroWords emptyKey 0 4
  emitTokenEvent eventManagerNominated emptyKey (AccountView.keyPtr manager) emptyKey emptyKey 0 0

private def acceptManager
    (nominee : AccountView) (n : UInt64) (ixPtr : Ptr) (ixLen : UInt64)
    (programId : Ptr) : SolanaM Unit := do
  SolanaM.require (n == 2) Err.notEnoughAccountKeys
  SolanaM.require (ixLen == 1 && (← loadU8 ixPtr 0) == opAcceptManager)
    Err.invalidInstructionData
  let global ← acct 1
  SolanaM.require (← AccountView.isSigner nominee) Err.missingRequiredSignature
  checkProgramOwned global programId
  SolanaM.require ((← AccountView.dataLen global) == SZRLean.AccountLayout.Global.size.toUInt64)
    Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 global
    SZRLean.AccountLayout.Global.versionOffset.toUInt64) == SZRLean.AccountLayout.version)
    Err.invalidAccountData
  checkGlobalAddress global programId
  let pending := AccountView.dataPtr global +
    SZRLean.AccountLayout.Global.pendingManagerOffset.toUInt64
  SolanaM.require (← pubkeyEq (AccountView.keyPtr nominee) pending) Err.missingRequiredSignature
  checkWritable global
  let previous ← stackAlloc 32
  pubkeyCopy previous (AccountView.dataPtr global +
    SZRLean.AccountLayout.Global.managerOffset.toUInt64)
  pubkeyCopy (AccountView.dataPtr global +
    SZRLean.AccountLayout.Global.managerOffset.toUInt64) (AccountView.keyPtr nominee)
  CPI.zeroWords pending 0 4
  let emptyKey ← stackAlloc 32
  CPI.zeroWords emptyKey 0 4
  emitTokenEvent eventManagerChanged previous (AccountView.keyPtr nominee) emptyKey emptyKey 0 0

private def setAdapter
    (manager : AccountView) (n : UInt64) (ixPtr : Ptr) (ixLen : UInt64)
    (programId : Ptr) : SolanaM Unit := do
  SolanaM.require (n == 5) Err.notEnoughAccountKeys
  SolanaM.require (ixLen == 11) Err.invalidInstructionData
  let global ← acct 1
  let adapterKey ← acct 2
  let adapterRecord ← acct 3
  let systemProgram ← acct 4
  SolanaM.require (← AccountView.isSigner manager) Err.missingRequiredSignature
  checkProgramOwned global programId
  SolanaM.require ((← AccountView.dataLen global) == SZRLean.AccountLayout.Global.size.toUInt64)
    Err.invalidAccountData
  checkGlobalAddress global programId
  SolanaM.require (← pubkeyEq (AccountView.keyPtr manager)
    (AccountView.dataPtr global + SZRLean.AccountLayout.Global.managerOffset.toUInt64))
    Err.missingRequiredSignature
  SolanaM.require (!(← pubkeyIsZero (AccountView.keyPtr adapterKey))) Err.invalidArgument
  checkWritable adapterRecord
  CPI.checkSystemProg systemProgram
  let bump ← loadU8 ixPtr 1
  let approved ← loadU8 ixPtr 2
  let topUp ← loadU64 ixPtr 3
  SolanaM.require (approved <= 1) Err.invalidArgument
  let length ← AccountView.dataLen adapterRecord
  if length == 0 then
    SolanaM.require (approved == 1) Err.uninitializedAccount
    SolanaM.require (← pubkeyEq (AccountView.ownerPtr adapterRecord)
      (AccountView.keyPtr systemProgram)) Err.illegalOwner
    checkProgramAddress adapterRecord tagAdapter (AccountView.keyPtr adapterKey) bump programId
    if topUp > 0 then
      checkWritable manager
      CPI.systemTransfer systemProgram manager adapterRecord topUp
    CPI.systemAllocateSigned systemProgram adapterRecord SZRLean.AccountLayout.Adapter.size.toUInt64
      tagAdapter (AccountView.keyPtr adapterKey) bump
    CPI.systemAssignSigned systemProgram adapterRecord programId tagAdapter
      (AccountView.keyPtr adapterKey) bump
    CPI.zeroWords (AccountView.dataPtr adapterRecord) 0 5
    pubkeyCopy (AccountView.dataPtr adapterRecord + SZRLean.AccountLayout.Adapter.keyOffset.toUInt64)
      (AccountView.keyPtr adapterKey)
    AccountView.writeDataU8 adapterRecord SZRLean.AccountLayout.Adapter.bumpOffset.toUInt64 bump
  else
    SolanaM.require (topUp == 0) Err.invalidArgument
    validateAdapterRecord adapterKey adapterRecord programId
    SolanaM.require ((← AccountView.readDataU8 adapterRecord
      SZRLean.AccountLayout.Adapter.bumpOffset.toUInt64) == bump) Err.invalidAccountData
  AccountView.writeDataU8 adapterRecord SZRLean.AccountLayout.Adapter.approvedOffset.toUInt64
    approved
  let emptyKey ← stackAlloc 32
  CPI.zeroWords emptyKey 0 4
  emitTokenEvent eventAdapterSet emptyKey (AccountView.keyPtr manager)
    (AccountView.keyPtr adapterKey) emptyKey approved.toUInt64 0

private def validateHookRecord
    (hookProgram hookRecord : AccountView) (programId : Ptr) : SolanaM Unit := do
  checkProgramOwned hookRecord programId
  SolanaM.require ((← AccountView.dataLen hookRecord) == SZRLean.AccountLayout.Hook.size.toUInt64)
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr hookRecord +
    SZRLean.AccountLayout.Hook.keyOffset.toUInt64) (AccountView.keyPtr hookProgram))
    Err.invalidAccountData
  let bump ← AccountView.readDataU8 hookRecord SZRLean.AccountLayout.Hook.bumpOffset.toUInt64
  checkExistingProgramAddress hookRecord tagHook (AccountView.keyPtr hookProgram) bump programId

private def setHookApproved
    (manager : AccountView) (n : UInt64) (ixPtr : Ptr) (ixLen : UInt64)
    (programId : Ptr) : SolanaM Unit := do
  SolanaM.require (n == 5) Err.notEnoughAccountKeys
  SolanaM.require (ixLen == 12 && (← loadU8 ixPtr 0) == opSetHookApproved)
    Err.invalidInstructionData
  let global ← acct 1
  let hookProgram ← acct 2
  let hookRecord ← acct 3
  let systemProgram ← acct 4
  SolanaM.require (← AccountView.isSigner manager) Err.missingRequiredSignature
  checkProgramOwned global programId
  SolanaM.require ((← AccountView.dataLen global) == SZRLean.AccountLayout.Global.size.toUInt64)
    Err.invalidAccountData
  checkGlobalAddress global programId
  SolanaM.require (← pubkeyEq (AccountView.keyPtr manager)
    (AccountView.dataPtr global + SZRLean.AccountLayout.Global.managerOffset.toUInt64))
    Err.missingRequiredSignature
  SolanaM.require (!(← pubkeyIsZero (AccountView.keyPtr hookProgram))) Err.invalidArgument
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr hookProgram) programId)) Err.invalidArgument
  checkWritable hookRecord
  CPI.checkSystemProg systemProgram
  let bump ← loadU8 ixPtr 1
  let approved ← loadU8 ixPtr 2
  let mode ← loadU8 ixPtr 3
  let topUp ← loadU64 ixPtr 4
  SolanaM.require (approved <= 1 && mode <= 2) Err.invalidArgument
  if approved == 1 then
    SolanaM.require (← AccountView.isExecutable hookProgram) Err.incorrectProgramId
  let length ← AccountView.dataLen hookRecord
  if length == 0 then
    SolanaM.require (approved == 1) Err.uninitializedAccount
    SolanaM.require (← pubkeyEq (AccountView.ownerPtr hookRecord)
      (AccountView.keyPtr systemProgram)) Err.illegalOwner
    checkProgramAddress hookRecord tagHook (AccountView.keyPtr hookProgram) bump programId
    if topUp > 0 then
      checkWritable manager
      CPI.systemTransfer systemProgram manager hookRecord topUp
    CPI.systemAllocateSigned systemProgram hookRecord SZRLean.AccountLayout.Hook.size.toUInt64
      tagHook (AccountView.keyPtr hookProgram) bump
    CPI.systemAssignSigned systemProgram hookRecord programId tagHook
      (AccountView.keyPtr hookProgram) bump
    CPI.zeroWords (AccountView.dataPtr hookRecord) 0 5
    pubkeyCopy (AccountView.dataPtr hookRecord + SZRLean.AccountLayout.Hook.keyOffset.toUInt64)
      (AccountView.keyPtr hookProgram)
    AccountView.writeDataU8 hookRecord SZRLean.AccountLayout.Hook.bumpOffset.toUInt64 bump
  else
    SolanaM.require (topUp == 0) Err.invalidArgument
    validateHookRecord hookProgram hookRecord programId
    SolanaM.require ((← AccountView.readDataU8 hookRecord
      SZRLean.AccountLayout.Hook.bumpOffset.toUInt64) == bump) Err.invalidAccountData
  AccountView.writeDataU8 hookRecord SZRLean.AccountLayout.Hook.approvedOffset.toUInt64 approved
  AccountView.writeDataU8 hookRecord SZRLean.AccountLayout.Hook.modeOffset.toUInt64 mode
  let emptyKey ← stackAlloc 32
  CPI.zeroWords emptyKey 0 4
  emitTokenEvent eventHookApproved emptyKey (AccountView.keyPtr manager)
    (AccountView.keyPtr hookProgram) emptyKey approved.toUInt64 mode.toUInt64

/-- Every fee slot of a holder record (all 16, nested slots included) has nothing earned. -/
private def requireNothingEarned (holder : AccountView) (index fuel : UInt64) : SolanaM Unit := do
  if h : fuel = 0 then return ()
  if index >= SZRLean.AccountLayout.maxFeeTokens.toUInt64 then return ()
  SolanaM.require ((← AccountView.readDataU64 holder
    (SZRLean.AccountLayout.Holder.earnedOffset index.toNat).toUInt64) == 0) Err.invalidArgument
  requireNothingEarned holder (index + 1) (fuel - 1)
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

/-- Fill a freshly allocated Venue record for share account `ownerKey`; returns its activation slot. -/
private def writeVenueRecord (venue ownerKey : AccountView) (adapterKey : Ptr) (bump staked : UInt8) :
    SolanaM UInt64 := do
  CPI.zeroWords (AccountView.dataPtr venue) 0 10
  pubkeyCopy (AccountView.dataPtr venue + SZRLean.AccountLayout.Venue.ownerKeyOffset.toUInt64)
    (AccountView.keyPtr ownerKey)
  AccountView.writeDataU8 venue SZRLean.AccountLayout.Venue.isVenueOffset.toUInt64 1
  AccountView.writeDataU8 venue SZRLean.AccountLayout.Venue.bumpOffset.toUInt64 bump
  AccountView.writeDataU8 venue SZRLean.AccountLayout.Venue.stakedOffset.toUInt64 staked
  pubkeyCopy (AccountView.dataPtr venue + SZRLean.AccountLayout.Venue.adapterOffset.toUInt64) adapterKey
  let activation ← checkedAdd64 (← SZRLean.FeeAccounting.slot) 1
  AccountView.writeDataU64 venue SZRLean.AccountLayout.Venue.activationSlotOffset.toUInt64 activation
  return activation

/-- Opcode 14. Account 7 must sign: the share account's owner, or the manager (for a program's
vault, such as LeanAMM's), so an adapter cannot claim someone's account as its venue. -/
private def registerVenue
    (adapterKey : AccountView) (n : UInt64) (ixPtr : Ptr) (ixLen : UInt64)
    (programId : Ptr) : SolanaM Unit := do
  SolanaM.require (n == 8) Err.notEnoughAccountKeys
  SolanaM.require (ixLen == 10) Err.invalidInstructionData
  let global ← acct 1
  -- The venue is one share token account (a LeanAMM vault, say), not an owner.
  let ownerKey ← acct 2
  let venue ← acct 3
  let adapterRecord ← acct 4
  let systemProgram ← acct 5
  let holder ← acct 6
  SolanaM.require (← AccountView.isSigner adapterKey) Err.missingRequiredSignature
  SolanaM.require ((← AccountView.dataLen ownerKey) >= 165 &&
    (← AccountView.readDataU8 ownerKey 108) == 1) Err.uninitializedAccount
  -- Only an empty account becomes a venue: no balance has earned as an ordinary holder.
  SolanaM.require ((← AccountView.readDataU64 ownerKey 64) == 0) Err.invalidArgument
  checkProgramOwned holder programId
  checkWritable holder
  SolanaM.require ((← AccountView.dataLen holder) == SZRLean.AccountLayout.Holder.size.toUInt64 &&
    (← AccountView.readDataU8 holder SZRLean.AccountLayout.Holder.versionOffset.toUInt64) ==
      SZRLean.AccountLayout.version) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr holder +
    SZRLean.AccountLayout.Holder.tokenAccountKeyOffset.toUInt64) (AccountView.keyPtr ownerKey))
    Err.invalidAccountData
  checkCanonicalProgramAddress holder tagHolder (AccountView.keyPtr ownerKey)
    (← AccountView.readDataU8 holder SZRLean.AccountLayout.Holder.bumpOffset.toUInt64) programId
  -- Unclaimed earnings stay the account owner's: they would otherwise go to the adapter.
  requireNothingEarned holder 0 SZRLean.AccountLayout.maxFeeTokens.toUInt64
  AccountView.writeDataU8 holder SZRLean.AccountLayout.Holder.venueOffset.toUInt64 1
  -- A Token-2022 account whose owner is not Global custody, the protocol recipient or the adapter:
  -- the hook never settles Global's records, so a Global venue would pay out stale fees.
  let token2022 ← stackAlloc 32
  storeU64 token2022 0 SZRLean.TransferHook.token2022Key0
  storeU64 token2022 8 SZRLean.TransferHook.token2022Key1
  storeU64 token2022 16 SZRLean.TransferHook.token2022Key2
  storeU64 token2022 24 SZRLean.TransferHook.token2022Key3
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr ownerKey) token2022) Err.illegalOwner
  let tokenOwner := AccountView.dataPtr ownerKey + 32
  SolanaM.require (!(← pubkeyIsZero tokenOwner) &&
    !(← pubkeyEq tokenOwner (AccountView.keyPtr adapterKey)) &&
    !(← pubkeyEq tokenOwner programId)) Err.invalidArgument
  checkProgramOwned global programId
  SolanaM.require ((← AccountView.dataLen global) == SZRLean.AccountLayout.Global.size.toUInt64)
    Err.invalidAccountData
  checkGlobalAddress global programId
  let approver ← acct 7
  SolanaM.require (← AccountView.isSigner approver) Err.missingRequiredSignature
  SolanaM.require ((← pubkeyEq (AccountView.keyPtr approver) tokenOwner) ||
    (← pubkeyEq (AccountView.keyPtr approver) (AccountView.dataPtr global +
      SZRLean.AccountLayout.Global.managerOffset.toUInt64))) Err.missingRequiredSignature
  validateAdapterRecord adapterKey adapterRecord programId
  SolanaM.require ((← AccountView.readDataU8 adapterRecord
    SZRLean.AccountLayout.Adapter.approvedOffset.toUInt64) == 1) Err.invalidArgument
  checkWritable venue
  SolanaM.require ((← AccountView.dataLen venue) == 0) Err.accountAlreadyInitialized
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr venue) (AccountView.keyPtr systemProgram))
    Err.illegalOwner
  let bump ← loadU8 ixPtr 1
  let topUp ← loadU64 ixPtr 2
  SolanaM.require (!(← pubkeyEq tokenOwner (AccountView.keyPtr global))) Err.invalidArgument
  SolanaM.require (!(← pubkeyEq tokenOwner
    (AccountView.dataPtr global + SZRLean.AccountLayout.Global.protocolOffset.toUInt64)))
    Err.invalidArgument
  CPI.checkSystemProg systemProgram
  checkProgramAddress venue tagVenue (AccountView.keyPtr ownerKey) bump programId
  if topUp > 0 then
    checkWritable adapterKey
    CPI.systemTransfer systemProgram adapterKey venue topUp
  CPI.systemAllocateSigned systemProgram venue SZRLean.AccountLayout.Venue.size.toUInt64
    tagVenue (AccountView.keyPtr ownerKey) bump
  CPI.systemAssignSigned systemProgram venue programId tagVenue (AccountView.keyPtr ownerKey) bump
  let activationSlot ← writeVenueRecord venue ownerKey (AccountView.keyPtr adapterKey) bump 0
  let emptyKey ← stackAlloc 32
  CPI.zeroWords emptyKey 0 4
  emitTokenEvent eventVenueRegistered emptyKey (AccountView.keyPtr ownerKey)
    (AccountView.keyPtr adapterKey) (AccountView.keyPtr venue) activationSlot 0

private def setVenueAdapter
    (manager : AccountView) (n : UInt64) (_ixPtr : Ptr) (ixLen : UInt64)
    (programId : Ptr) : SolanaM Unit := do
  SolanaM.require (n == 6) Err.notEnoughAccountKeys
  SolanaM.require (ixLen == 1) Err.invalidInstructionData
  let global ← acct 1
  let ownerKey ← acct 2
  let venue ← acct 3
  let adapterKey ← acct 4
  let adapterRecord ← acct 5
  SolanaM.require (← AccountView.isSigner manager) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isSigner adapterKey) Err.missingRequiredSignature
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr ownerKey) (AccountView.keyPtr adapterKey)))
    Err.invalidArgument
  checkProgramOwned global programId
  SolanaM.require ((← AccountView.dataLen global) == SZRLean.AccountLayout.Global.size.toUInt64)
    Err.invalidAccountData
  checkGlobalAddress global programId
  SolanaM.require (← pubkeyEq (AccountView.keyPtr manager)
    (AccountView.dataPtr global + SZRLean.AccountLayout.Global.managerOffset.toUInt64))
    Err.missingRequiredSignature
  validateAdapterRecord adapterKey adapterRecord programId
  SolanaM.require ((← AccountView.readDataU8 adapterRecord
    SZRLean.AccountLayout.Adapter.approvedOffset.toUInt64) == 1) Err.invalidArgument
  checkProgramOwned venue programId
  SolanaM.require ((← AccountView.dataLen venue) == SZRLean.AccountLayout.Venue.size.toUInt64)
    Err.invalidAccountData
  let venueBump ← AccountView.readDataU8 venue SZRLean.AccountLayout.Venue.bumpOffset.toUInt64
  checkExistingProgramAddress venue tagVenue (AccountView.keyPtr ownerKey) venueBump programId
  SolanaM.require (← pubkeyEq (AccountView.dataPtr venue +
    SZRLean.AccountLayout.Venue.ownerKeyOffset.toUInt64) (AccountView.keyPtr ownerKey))
    Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 venue
    SZRLean.AccountLayout.Venue.isVenueOffset.toUInt64) == 1) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 venue
    SZRLean.AccountLayout.Venue.stakedOffset.toUInt64) == 0) Err.invalidArgument
  checkWritable venue
  pubkeyCopy (AccountView.dataPtr venue + SZRLean.AccountLayout.Venue.adapterOffset.toUInt64)
    (AccountView.keyPtr adapterKey)
  let emptyKey ← stackAlloc 32
  CPI.zeroWords emptyKey 0 4
  emitTokenEvent eventVenueAdapterSet emptyKey (AccountView.keyPtr ownerKey)
    (AccountView.keyPtr adapterKey) (AccountView.keyPtr venue) 0 0

private def checkInnerPoolDepth
    (innerPool : AccountView) (index count fuel : UInt64) : SolanaM Unit := do
  if h : fuel = 0 then return ()
  if index >= count then return ()
  let nestedKey := AccountView.dataPtr innerPool +
    (SZRLean.AccountLayout.Pool.innerPoolKeyOffset index.toNat).toUInt64
  SolanaM.require (← pubkeyIsZero nestedKey) Err.invalidAccountData
  checkInnerPoolDepth innerPool (index + 1) count (fuel - 1)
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

private def validateInnerPool
    (innerPool : AccountView) (shareMintKey programId : Ptr) : SolanaM UInt64 := do
  checkProgramOwned innerPool programId
  SolanaM.require ((← AccountView.dataLen innerPool) == SZRLean.AccountLayout.Pool.size.toUInt64)
    Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 innerPool
    SZRLean.AccountLayout.Pool.versionOffset.toUInt64) == SZRLean.AccountLayout.version)
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr innerPool +
    SZRLean.AccountLayout.Pool.shareMintOffset.toUInt64) shareMintKey)
    Err.invalidAccountData
  let innerCount ← AccountView.readDataU8 innerPool
    SZRLean.AccountLayout.Pool.tokenCountOffset.toUInt64
  SolanaM.require (innerCount >= 2 && innerCount <= 8) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 innerPool
    SZRLean.AccountLayout.Pool.feeCountOffset.toUInt64) == innerCount) Err.invalidAccountData
  let poolId ← AccountView.readDataU64 innerPool SZRLean.AccountLayout.Pool.poolIdOffset.toUInt64
  let poolBump ← AccountView.readDataU8 innerPool
    SZRLean.AccountLayout.Pool.poolBumpOffset.toUInt64
  let seed ← stackAlloc 32
  CPI.zeroWords seed 0 4
  storeU64 seed 0 poolId
  checkExistingProgramAddress innerPool tagPool seed poolBump programId
  checkInnerPoolDepth innerPool 0 innerCount.toUInt64 innerCount.toUInt64
  return innerCount.toUInt64

private def findOuterFeeToken
    (outer : AccountView) (mint : Ptr) (index count fuel : UInt64) : SolanaM UInt64 := do
  if h : fuel = 0 then return count
  if index >= count then return count
  let feeMint := AccountView.dataPtr outer +
    (SZRLean.AccountLayout.Pool.tokenMintOffset index.toNat).toUInt64
  if ← pubkeyEq feeMint mint then return index
  findOuterFeeToken outer mint (index + 1) count (fuel - 1)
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

private def mapInnerPoolFeeLoop
    (outer inner : AccountView) (outerIndex innerCount innerIndex fuel feeCount : UInt64) :
    SolanaM UInt64 := do
  if h : fuel = 0 then return feeCount
  if innerIndex >= innerCount then return feeCount
  let innerRecord := AccountView.dataPtr inner +
    (SZRLean.AccountLayout.Pool.tokenMintOffset innerIndex.toNat).toUInt64
  let foundIndex ← findOuterFeeToken outer innerRecord 0 feeCount feeCount
  let nextFeeCount ← if foundIndex < feeCount then pure feeCount else do
      SolanaM.require (feeCount < 16) Err.invalidAccountData
      let feeRecord := AccountView.dataPtr outer +
        (SZRLean.AccountLayout.Pool.tokenMintOffset feeCount.toNat).toUInt64
      pubkeyCopy feeRecord innerRecord
      pubkeyCopy (feeRecord + 32) (innerRecord + 32)
      pubkeyCopy (feeRecord + 64) (innerRecord + 64)
      storeU8 feeRecord 104 (← rawLoadU8 (innerRecord + 104))
      storeU8 feeRecord 105 (← rawLoadU8 (innerRecord + 105))
      storeU8 feeRecord 106 (← rawLoadU8 (innerRecord + 106))
      pure (feeCount + 1)
  let mappedIndex := if foundIndex < feeCount then foundIndex else feeCount
  storeU8 (AccountView.dataPtr outer)
    ((SZRLean.AccountLayout.Pool.innerFeeMapOffset outerIndex.toNat).toUInt64 + innerIndex)
    mappedIndex.toUInt8
  mapInnerPoolFeeLoop outer inner outerIndex innerCount (innerIndex + 1) (fuel - 1)
    nextFeeCount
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

private def mapInnerPoolFees
    (outer inner : AccountView) (outerIndex innerCount feeCount : UInt64) :
    SolanaM UInt64 := do
  let nextFeeCount ← mapInnerPoolFeeLoop outer inner outerIndex innerCount 0 innerCount feeCount
  let innerKey := AccountView.dataPtr outer +
    (SZRLean.AccountLayout.Pool.innerPoolKeyOffset outerIndex.toNat).toUInt64
  pubkeyCopy innerKey (AccountView.keyPtr inner)
  return nextFeeCount

private def registerTokenConfig
    (pool shareMint global associatedProgram payer systemProgram : AccountView) (base : UInt64)
    (ixPtr : Ptr) (index count fuel : UInt64) (weightTotal : UInt64)
    (previousMint programId : Ptr) : SolanaM UInt64 := do
  if h : fuel = 0 then return weightTotal
  if index >= count then return weightTotal
  let mint ← acct (base + index * 5)
  let vault ← acct (base + index * 5 + 1)
  let tokenProgram ← acct (base + index * 5 + 2)
  let asset ← acct (base + index * 5 + 3)
  let mintLen ← AccountView.dataLen mint
  let weight ← loadU64 ixPtr (28 + index * 8)
  let assetInfoOffset := 28 + count * 8 + index * 9
  let assetBump ← loadU8 ixPtr assetInfoOffset
  let assetTopUp ← loadU64 ixPtr (assetInfoOffset + 1)
  SolanaM.require (mintLen >= 82) Err.accountDataTooSmall
  SolanaM.require (weight >= minWeight) Err.invalidArgument
  CPI.checkTokenOr2022Prog tokenProgram
  SolanaM.require (← AccountView.isExecutable tokenProgram) Err.incorrectProgramId
  SolanaM.require ((← AccountView.readDataU8 mint 45) == 1) Err.uninitializedAccount
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mint) (AccountView.keyPtr tokenProgram))
    Err.illegalOwner
  let _ ← checkPoolMintExtensions mint tokenProgram programId
  createCanonicalVault associatedProgram payer vault global mint systemProgram tokenProgram
  SolanaM.require ((← AccountView.dataLen vault) >= 165) Err.accountDataTooSmall
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr vault) (AccountView.keyPtr tokenProgram))
    Err.illegalOwner
  SolanaM.require ((← AccountView.readDataU8 vault 108) == 1) Err.uninitializedAccount
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr mint) (AccountView.keyPtr shareMint)))
    Err.invalidArgument
  SolanaM.require (← pubkeyEq (AccountView.dataPtr vault) (AccountView.keyPtr mint))
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr vault + 32) (AccountView.keyPtr global))
    Err.invalidAccountData
  initOrValidateAsset payer mint vault tokenProgram asset systemProgram assetBump
    assetTopUp programId
  let assetLiability ← validateAssetRecord asset mint vault tokenProgram programId
  requireAssetCovered vault assetLiability
  if index > 0 then
    SolanaM.require (← pubkeyLess previousMint (AccountView.keyPtr mint)) Err.invalidArgument
  let decimals ← AccountView.readDataU8 mint 44
  SolanaM.require (decimals <= 18) Err.invalidArgument
  let nextTotal ← checkedAdd64 weightTotal weight
  let record := AccountView.dataPtr pool +
    (SZRLean.AccountLayout.Pool.tokenConfigOffset.toUInt64 +
      index * SZRLean.AccountLayout.Pool.tokenConfigSize.toUInt64)
  pubkeyCopy record (AccountView.keyPtr mint)
  pubkeyCopy (record + 32) (AccountView.keyPtr tokenProgram)
  pubkeyCopy (record + 64) (AccountView.keyPtr vault)
  storeU64 record 96 weight
  storeU8 record 104 decimals
  storeU8 record 105 (18 - decimals)
  storeU8 record 106 assetBump
  AccountView.writeDataU64 pool
    (SZRLean.AccountLayout.Pool.tokenReserveOffset index.toNat).toUInt64 0
  registerTokenConfig pool shareMint global associatedProgram payer systemProgram base ixPtr
    (index + 1) count (fuel - 1) nextTotal (AccountView.keyPtr mint) programId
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

private def registerNestedPools
    (pool systemProgram : AccountView) (base : UInt64)
    (index count fuel feeCount : UInt64) (programId : Ptr) : SolanaM UInt64 := do
  if h : fuel = 0 then return feeCount
  if index >= count then return feeCount
  let mint ← acct (base + index * 5)
  let innerPool ← acct (base + index * 5 + 4)
  let isInnerShare ← SZRLean.TransferHook.mintUsesThisHook mint programId
  let nextFeeCount ← if isInnerShare then do
      let innerCount ← validateInnerPool innerPool (AccountView.keyPtr mint) programId
      let registered ← AccountView.readDataU8 pool
        SZRLean.AccountLayout.Pool.innerPoolCountOffset.toUInt64
      AccountView.writeDataU8 pool SZRLean.AccountLayout.Pool.innerPoolCountOffset.toUInt64
        (registered + 1)
      mapInnerPoolFees pool innerPool index innerCount feeCount
    else do
      SolanaM.require (← pubkeyEq (AccountView.keyPtr innerPool)
        (AccountView.keyPtr systemProgram)) Err.invalidAccountData
      pure feeCount -- not `return`: that would exit registerNestedPools and skip later tokens
  registerNestedPools pool systemProgram base (index + 1) count (fuel - 1) nextFeeCount programId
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

private def checkNestedTokenLimit
    (systemProgram : AccountView) (base : UInt64)
    (index count fuel totalInnerTokens : UInt64) (programId : Ptr) : SolanaM Unit := do
  if h : fuel = 0 then return ()
  if index >= count then return ()
  let mint ← acct (base + index * 5)
  let innerPool ← acct (base + index * 5 + 4)
  let isInnerShare ← SZRLean.TransferHook.mintUsesThisHook mint programId
  let nextTotal ← if isInnerShare then do
      let innerCount ← validateInnerPool innerPool (AccountView.keyPtr mint) programId
      SolanaM.require (totalInnerTokens + innerCount <= 16) Err.invalidAccountData
      pure (totalInnerTokens + innerCount)
    else do
      SolanaM.require (← pubkeyEq (AccountView.keyPtr innerPool)
        (AccountView.keyPtr systemProgram)) Err.invalidAccountData
      pure totalInnerTokens
  checkNestedTokenLimit systemProgram base (index + 1) count (fuel - 1) nextTotal programId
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

private def syncInnerFeeTokens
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
      SolanaM.require (mappedIndex < feeCount) Err.invalidAccountData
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
        SolanaM.require (movedOwed <= innerOwed) Err.invalidAccountData
        AccountView.writeDataU64 inner innerOwedOffset.toUInt64 (innerOwed - movedOwed)
        let outerOwedOffset := SZRLean.AccountLayout.Pool.holderFeesOwedOffset mappedIndex.toNat
        let outerOwed ← AccountView.readDataU64 outer outerOwedOffset.toUInt64
        AccountView.writeDataU64 outer outerOwedOffset.toUInt64
          (← checkedAdd64 outerOwed movedOwed)
    pubkeyCopy checkpoint innerFps
  else
    SolanaM.require (!(← SZRLean.U256.isGreater checkpoint innerFps)) Err.invalidAccountData
  syncInnerFeeTokens outer inner outerIndex innerCount (innerIndex + 1) (fuel - 1) held outerSupply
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

private def syncInnerPool
    (outer inner : AccountView) (outerIndex : UInt64) (now outerSupply : UInt64)
    (programId : Ptr) : SolanaM Unit := do
  let outerRecord := AccountView.dataPtr outer +
    (SZRLean.AccountLayout.Pool.tokenMintOffset outerIndex.toNat).toUInt64
  let innerCount ← validateInnerPool inner outerRecord programId
  let expectedInner := AccountView.dataPtr outer +
    (SZRLean.AccountLayout.Pool.innerPoolKeyOffset outerIndex.toNat).toUInt64
  SolanaM.require (← pubkeyEq expectedInner (AccountView.keyPtr inner)) Err.invalidAccountData
  checkWritable inner
  let innerSupply ← AccountView.readDataU64 inner
    SZRLean.AccountLayout.Pool.supplyOffset.toUInt64
  let innerFeeCount ← AccountView.readDataU8 inner
    SZRLean.AccountLayout.Pool.feeCountOffset.toUInt64
  SZRLean.FeeAccounting.releaseAll inner innerFeeCount.toUInt64 now innerSupply
  let held ← AccountView.readDataU64 outer
    (SZRLean.AccountLayout.Pool.tokenReserveOffset outerIndex.toNat).toUInt64
  syncInnerFeeTokens outer inner outerIndex innerCount 0 innerCount held outerSupply

/-- `innerAt` is the account index of the next inner Pool, in outer token order. -/
private def syncInnerPoolsLoop
    (outer : AccountView) (innerAt index tokenCount fuel : UInt64)
    (now outerSupply : UInt64) (programId : Ptr) : SolanaM Unit := do
  if h : fuel = 0 then return ()
  if index >= tokenCount then return ()
  let innerKey := AccountView.dataPtr outer +
    (SZRLean.AccountLayout.Pool.innerPoolKeyOffset index.toNat).toUInt64
  if ← pubkeyIsZero innerKey then
    syncInnerPoolsLoop outer innerAt (index + 1) tokenCount (fuel - 1) now outerSupply
      programId
  else
    syncInnerPool outer (← acct innerAt) index now outerSupply programId
    syncInnerPoolsLoop outer (innerAt + 1) (index + 1) tokenCount (fuel - 1) now outerSupply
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

private def createPool
    (payer : AccountView) (n : UInt64) (ixPtr : Ptr) (ixLen : UInt64)
    (programId : Ptr) : SolanaM Unit := do
  SolanaM.require (n >= 20) Err.notEnoughAccountKeys
  SolanaM.require (ixLen >= 44) Err.invalidInstructionData
  let global ← acct 1
  let pool ← acct 2
  let systemProgram ← acct 3
  let shareMint ← acct 4
  let authority ← acct 5
  let shareTokenProgram ← acct 6
  let associatedProgram ← acct 7
  SolanaM.require (← AccountView.isSigner payer) Err.missingRequiredSignature
  checkWritable global
  checkWritable pool
  checkProgramOwned global programId
  CPI.checkSystemProg systemProgram
  checkToken2022 shareTokenProgram
  SolanaM.require (← AccountView.isExecutable shareTokenProgram) Err.incorrectProgramId
  SolanaM.require ((← AccountView.dataLen global) == SZRLean.AccountLayout.Global.size.toUInt64)
    Err.invalidAccountData
  let globalSeed ← stackAlloc 32
  CPI.zeroWords globalSeed 0 4
  SolanaM.require ((← AccountView.readDataU8 global
    SZRLean.AccountLayout.Global.bumpOffset.toUInt64) == 255) Err.invalidAccountData
  checkProgramAddress global tagGlobal globalSeed 255 programId
  SolanaM.require ((← AccountView.readDataU8 global
    SZRLean.AccountLayout.Global.versionOffset.toUInt64) == SZRLean.AccountLayout.version)
    Err.invalidAccountData

  let poolBump ← loadU8 ixPtr 1
  let authorityBump ← loadU8 ixPtr 2
  let poolTopUp ← loadU64 ixPtr 3
  let authorityTopUp ← loadU64 ixPtr 11
  let swapFee ← loadU64 ixPtr 19
  let tokenCount8 ← loadU8 ixPtr 27
  let tokenCount := tokenCount8.toUInt64
  SolanaM.require (tokenCount >= 2 && tokenCount <= 8) Err.invalidInstructionData
  let configLen := 28 + tokenCount * 17
  SolanaM.require (ixLen >= configLen + 22) Err.invalidInstructionData
  let metadataStart := configLen
  SolanaM.require ((← loadU64 ixPtr metadataStart) == tokenMetadataInitializeDiscriminator)
    Err.invalidInstructionData
  let nameLen := (← loadU32 ixPtr (metadataStart + 8)).toUInt64
  SolanaM.require (nameLen > 0 && nameLen <= 64) Err.invalidInstructionData
  let symbolLengthOffset := metadataStart + 12 + nameLen
  let symbolLen := (← loadU32 ixPtr symbolLengthOffset).toUInt64
  SolanaM.require (symbolLen > 0 && symbolLen <= 32) Err.invalidInstructionData
  let uriLengthOffset := symbolLengthOffset + 4 + symbolLen
  SolanaM.require ((← loadU32 ixPtr uriLengthOffset) == 0 &&
    ixLen == uriLengthOffset + 4) Err.invalidInstructionData
  let metadataLen := ixLen - metadataStart
  let expectedShareMintLen := 386 + nameLen + symbolLen
  SolanaM.require (n == 10 + 5 * tokenCount) Err.invalidInstructionData
  let hookProgram ← acct (8 + tokenCount * 5)
  let hookRecord ← acct (9 + tokenCount * 5)
  SolanaM.require (swapFee >= minSwapFee && swapFee <= maxSwapFee) Err.invalidArgument
  SolanaM.require ((← AccountView.dataLen pool) == 0) Err.accountAlreadyInitialized
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr pool) (AccountView.keyPtr systemProgram))
    Err.illegalOwner
  SolanaM.require (← AccountView.isWritable authority) Err.invalidAccountData
  SolanaM.require ((← AccountView.dataLen authority) == 0) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr authority) (AccountView.keyPtr systemProgram))
    Err.illegalOwner
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr authority) (AccountView.keyPtr pool)))
    Err.invalidArgument
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr authority) (AccountView.keyPtr shareMint)))
    Err.invalidArgument

  -- Token-2022 initializes a mint only at its exact fixed-extension size (TransferHook and
  -- MetadataPointer); the TokenMetadata CPI below reallocs it to `expectedShareMintLen`.
  let shareMintLen ← AccountView.dataLen shareMint
  SolanaM.require (shareMintLen == 302) Err.invalidAccountData
  checkWritable shareMint
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr shareMint) (AccountView.keyPtr shareTokenProgram))
    Err.illegalOwner
  SolanaM.require ((← loadU32 (AccountView.dataPtr shareMint) 0) == 1) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr shareMint + 4) (AccountView.keyPtr authority))
    Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 shareMint 45) == 1) Err.uninitializedAccount
  SolanaM.require ((← AccountView.readDataU64 shareMint 36) == 0) Err.accountAlreadyInitialized
  SolanaM.require ((← AccountView.readDataU8 shareMint 44) == 18) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr shareMint) 46) == 0) Err.invalidAccountData
  SolanaM.require (← SZRLean.TransferHook.mintUsesThisHook shareMint programId)
    Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 shareMint 234) == 18 &&
    (← AccountView.readDataU8 shareMint 235) == 0 &&
    (← AccountView.readDataU8 shareMint 236) == 64 &&
    (← AccountView.readDataU8 shareMint 237) == 0) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr shareMint + 238) (AccountView.keyPtr global))
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr shareMint + 270) (AccountView.keyPtr shareMint))
    Err.invalidAccountData
  -- The Global PDA controls temporary hook suppression for internal share CPIs.
  let hookAuthority := AccountView.dataPtr shareMint + 170
  SolanaM.require (← pubkeyEq hookAuthority (AccountView.keyPtr global)) Err.invalidAccountData

  let id ← checkedAdd64
    (← AccountView.readDataU64 global SZRLean.AccountLayout.Global.poolCountOffset.toUInt64) 1
  if poolTopUp > 0 then CPI.systemTransfer systemProgram payer pool poolTopUp
  if authorityTopUp > 0 then
    CPI.systemTransfer systemProgram payer authority authorityTopUp
  let idSeed ← stackAlloc 32
  CPI.zeroWords idSeed 0 4
  storeU64 idSeed 0 id
  -- Later validations hash at the stored bumps, so the canonical ones are required here.
  checkProgramAddress pool tagPool idSeed poolBump programId
  checkProgramAddress authority tagAuthority (AccountView.keyPtr pool) authorityBump programId
  CPI.systemAllocateSigned systemProgram pool SZRLean.AccountLayout.Pool.size.toUInt64
    tagPool idSeed poolBump
  CPI.systemAssignSigned systemProgram pool programId tagPool idSeed poolBump
  SolanaM.require ((← AccountView.lamports authority) > 0) Err.invalidAccountData
  CPI.systemAssignSigned systemProgram authority programId tagAuthority
    (AccountView.keyPtr pool) authorityBump
  CPI.zeroWords (AccountView.dataPtr pool) 0
    (SZRLean.AccountLayout.Pool.size.toUInt64 >>> 3)

  AccountView.writeDataU8 pool SZRLean.AccountLayout.Pool.versionOffset.toUInt64
    SZRLean.AccountLayout.version
  AccountView.writeDataU8 pool SZRLean.AccountLayout.Pool.startedOffset.toUInt64 0
  AccountView.writeDataU8 pool SZRLean.AccountLayout.Pool.tokenCountOffset.toUInt64 tokenCount8
  AccountView.writeDataU8 pool SZRLean.AccountLayout.Pool.feeCountOffset.toUInt64 tokenCount8
  AccountView.writeDataU8 pool SZRLean.AccountLayout.Pool.innerPoolCountOffset.toUInt64 0
  AccountView.writeDataU64 pool SZRLean.AccountLayout.Pool.poolIdOffset.toUInt64 id
  AccountView.writeDataU64 pool SZRLean.AccountLayout.Pool.swapFeeOffset.toUInt64 swapFee
  AccountView.writeDataU8 pool SZRLean.AccountLayout.Pool.poolBumpOffset.toUInt64 poolBump
  AccountView.writeDataU8 pool SZRLean.AccountLayout.Pool.authorityBumpOffset.toUInt64 authorityBump
  AccountView.writeDataU8 pool SZRLean.AccountLayout.Pool.shareDecimalsOffset.toUInt64
    (← AccountView.readDataU8 shareMint 44)
  let noHook ← pubkeyEq (AccountView.keyPtr hookProgram) (AccountView.keyPtr systemProgram)
  let hookFlags ← if noHook then do
      SolanaM.require (← pubkeyEq (AccountView.keyPtr hookRecord)
        (AccountView.keyPtr systemProgram)) Err.invalidAccountData
      pure 0
    else do
      SolanaM.require (!(← pubkeyEq (AccountView.keyPtr hookProgram) programId)) Err.invalidArgument
      SolanaM.require (← AccountView.isExecutable hookProgram) Err.incorrectProgramId
      validateHookRecord hookProgram hookRecord programId
      SolanaM.require ((← AccountView.readDataU8 hookRecord
        SZRLean.AccountLayout.Hook.approvedOffset.toUInt64) == 1) Err.invalidArgument
      let mode ← AccountView.readDataU8 hookRecord SZRLean.AccountLayout.Hook.modeOffset.toUInt64
      SolanaM.require (mode <= 2) Err.invalidAccountData
      pure (if mode == 0 then 3 else if mode == 1 then 1 else 2)
  if noHook then
    CPI.zeroWords (AccountView.dataPtr pool + SZRLean.AccountLayout.Pool.hookProgramOffset.toUInt64)
      0 4
  else
    pubkeyCopy (AccountView.dataPtr pool + SZRLean.AccountLayout.Pool.hookProgramOffset.toUInt64)
      (AccountView.keyPtr hookProgram)
  AccountView.writeDataU8 pool SZRLean.AccountLayout.Pool.hookFlagsOffset.toUInt64 hookFlags
  pubkeyCopy (AccountView.dataPtr pool + SZRLean.AccountLayout.Pool.shareMintOffset.toUInt64)
    (AccountView.keyPtr shareMint)
  pubkeyCopy (AccountView.dataPtr pool + SZRLean.AccountLayout.Pool.authorityOffset.toUInt64)
    (AccountView.keyPtr authority)
  pubkeyCopy (AccountView.dataPtr pool + SZRLean.AccountLayout.Pool.creatorOffset.toUInt64)
    (AccountView.keyPtr payer)

  let weightTotal ← registerTokenConfig pool shareMint global associatedProgram payer
    systemProgram 8 ixPtr 0 tokenCount tokenCount 0 0 programId
  SolanaM.require (weightTotal == 1_000_000_000_000_000_000) Err.invalidArgument
  checkNestedTokenLimit systemProgram 8 0 tokenCount tokenCount 0 programId
  let feeCount ← registerNestedPools pool systemProgram 8 0 tokenCount tokenCount tokenCount
    programId
  AccountView.writeDataU8 pool SZRLean.AccountLayout.Pool.feeCountOffset.toUInt64 feeCount.toUInt8
  initializeShareMetadata shareTokenProgram shareMint global authority pool ixPtr metadataStart
    metadataLen authorityBump
  SolanaM.require ((← AccountView.dataLen shareMint) == expectedShareMintLen)
    Err.invalidAccountData
  AccountView.writeDataU32 pool SZRLean.AccountLayout.Pool.shareMintLenOffset.toUInt64
    expectedShareMintLen.toUInt32
  AccountView.writeDataU64 global SZRLean.AccountLayout.Global.poolCountOffset.toUInt64 id
  let emptyKey ← stackAlloc 32
  CPI.zeroWords emptyKey 0 4
  let hookKey := if noHook then emptyKey else AccountView.keyPtr hookProgram
  emitTokenEvent eventPoolCreated (AccountView.keyPtr pool) (AccountView.keyPtr payer)
    (AccountView.keyPtr shareMint) hookKey id 0

private def writeInnerPoolMetas
    (pool validation : AccountView) (tokenIndex tokenCount innerIndex fuel : UInt64) :
    SolanaM Unit := do
  if h : fuel = 0 then return ()
  if tokenIndex >= tokenCount then return ()
  let innerKey := AccountView.dataPtr pool +
    (SZRLean.AccountLayout.Pool.innerPoolKeyOffset tokenIndex.toNat).toUInt64
  let nextIndex ← if ← pubkeyIsZero innerKey then pure innerIndex else do
    let entryOffset := 16 + (3 + innerIndex) * 35
    AccountView.writeDataU8 validation entryOffset 0
    pubkeyCopy (AccountView.dataPtr validation + entryOffset + 1) innerKey
    AccountView.writeDataU8 validation (entryOffset + 33) 0
    AccountView.writeDataU8 validation (entryOffset + 34) 1
    pure (innerIndex + 1)
  writeInnerPoolMetas pool validation (tokenIndex + 1) tokenCount nextIndex (fuel - 1)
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

private def initializeHookMetaList
    (payer : AccountView) (n : UInt64) (ixPtr : Ptr) (ixLen : UInt64)
    (programId : Ptr) : SolanaM Unit := do
  SolanaM.require (n == 7) Err.notEnoughAccountKeys
  SolanaM.require (ixLen == 10) Err.invalidInstructionData
  let pool ← acct 1
  let mint ← acct 2
  let validation ← acct 3
  let systemProgram ← acct 4
  let shareTokenProgram ← acct 5
  let global ← acct 6
  SolanaM.require (← AccountView.isSigner payer) Err.missingRequiredSignature
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr pool) programId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen pool) == SZRLean.AccountLayout.Pool.size.toUInt64)
    Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 pool
    SZRLean.AccountLayout.Pool.versionOffset.toUInt64) == SZRLean.AccountLayout.version)
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr pool +
    SZRLean.AccountLayout.Pool.shareMintOffset.toUInt64) (AccountView.keyPtr mint))
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mint)
    (AccountView.keyPtr shareTokenProgram)) Err.illegalOwner
  checkToken2022 shareTokenProgram
  SolanaM.require (← AccountView.isExecutable shareTokenProgram) Err.incorrectProgramId
  checkProgramOwned global programId
  SolanaM.require ((← AccountView.dataLen global) == SZRLean.AccountLayout.Global.size.toUInt64)
    Err.invalidAccountData
  let globalBump ← AccountView.readDataU8 global SZRLean.AccountLayout.Global.bumpOffset.toUInt64
  let zeroSeed ← stackAlloc 32
  CPI.zeroWords zeroSeed 0 4
  checkProgramAddress global tagGlobal zeroSeed globalBump programId
  SolanaM.require (← SZRLean.TransferHook.mintUsesThisHook mint programId)
    Err.invalidAccountData
  let validationBump ← loadU8 ixPtr 1
  checkValidationAddress validation mint validationBump programId
  SolanaM.require ((← AccountView.dataLen validation) == 0) Err.accountAlreadyInitialized
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr validation)
    (AccountView.keyPtr systemProgram)) Err.illegalOwner
  SolanaM.require (← AccountView.isWritable validation) Err.invalidAccountData
  CPI.checkSystemProg systemProgram
  let topUp ← loadU64 ixPtr 2
  let tokenCount ← AccountView.readDataU8 pool
    SZRLean.AccountLayout.Pool.tokenCountOffset.toUInt64
  SolanaM.require (tokenCount >= 2 && tokenCount <= 8) Err.invalidAccountData
  let innerCount ← AccountView.readDataU8 pool
    SZRLean.AccountLayout.Pool.innerPoolCountOffset.toUInt64
  SolanaM.require (innerCount <= tokenCount) Err.invalidAccountData
  let innerCount64 := innerCount.toUInt64
  let validationSize := 121 + innerCount64 * 35
  let metaValueLength := 109 + innerCount64 * 35
  let metaCount := 3 + innerCount64
  if topUp > 0 then CPI.systemTransfer systemProgram payer validation topUp
  allocateValidationSigned systemProgram validation mint validationBump validationSize
  assignValidationSigned systemProgram validation mint programId validationBump
  CPI.zeroWords (AccountView.dataPtr validation) 0 15
  AccountView.writeDataU64 validation 0 SZRLean.TransferHook.executeDiscriminator
  AccountView.writeDataU32 validation 8 metaValueLength.toUInt32
  AccountView.writeDataU32 validation 12 metaCount.toUInt32

  AccountView.writeDataU8 validation 16 0
  pubkeyCopy (AccountView.dataPtr validation + 17) (AccountView.keyPtr pool)
  AccountView.writeDataU8 validation 49 0
  AccountView.writeDataU8 validation 50 1

  AccountView.writeDataU8 validation 51 1
  AccountView.writeDataU64 validation 52 0x0003646c6f680401
  AccountView.writeDataU8 validation 84 0
  AccountView.writeDataU8 validation 85 1

  AccountView.writeDataU8 validation 86 1
  AccountView.writeDataU64 validation 87 0x0203646c6f680401
  AccountView.writeDataU8 validation 119 0
  AccountView.writeDataU8 validation 120 1

  writeInnerPoolMetas pool validation 0 tokenCount.toUInt64 0 tokenCount.toUInt64

private def emitLiquidityEvent
    (kind : UInt32) (pool user : AccountView) (shares deferMask count : UInt64)
    (amounts : Ptr) : SolanaM Unit := do
  let payload ← rawStackAlloc 168
  rawStoreU32 payload eventMagic
  rawStoreU32 (payload + 4) eventVersion
  rawStoreU32 (payload + 8) kind
  rawStoreU32 (payload + 12) count.toUInt32
  sysMemcpy (payload + 16) (AccountView.keyPtr pool) 32
  sysMemcpy (payload + 48) (AccountView.keyPtr user) 32
  rawStoreU64 (payload + 80) shares
  rawStoreU64 (payload + 88) deferMask
  rawStoreU64 (payload + 96) count
  sysMemcpy (payload + 104) amounts (count * 8)
  let fields ← rawStackAlloc 16
  rawStoreU64 fields payload
  rawStoreU64 (fields + 8) (104 + count * 8)
  LeanSVM.logData fields 1

/-- Token group `index` is `(mint, vault, source, token program, asset)` at
    `base + 5 * index`; `innerAt`/`hookAt` index the next nested share's inner Pool and its
    four-account hook bundle (holders, validation, hook program). -/
private def pullStartTokens
    (pool creator global : AccountView) (ixPtr : Ptr)
    (index count fuel : UInt64) (amounts : Ptr) (base innerAt hookAt : UInt64)
    (programId : Ptr) : SolanaM Unit := do
  if h : fuel = 0 then return ()
  if index >= count then return ()
  let mint ← acct (base + index * 5)
  let vault ← acct (base + index * 5 + 1)
  let source ← acct (base + index * 5 + 2)
  let tokenProgram ← acct (base + index * 5 + 3)
  let asset ← acct (base + index * 5 + 4)
  let mintLen ← AccountView.dataLen mint
  let vaultLen ← AccountView.dataLen vault
  let sourceLen ← AccountView.dataLen source
  SolanaM.require (mintLen >= 82 && vaultLen >= 165 && sourceLen >= 165)
    Err.accountDataTooSmall
  let record := AccountView.dataPtr pool +
    (SZRLean.AccountLayout.Pool.tokenMintOffset index.toNat).toUInt64
  SolanaM.require (← pubkeyEq record (AccountView.keyPtr mint))
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (record + 32) (AccountView.keyPtr tokenProgram))
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (record + 64) (AccountView.keyPtr vault))
    Err.invalidAccountData
  let liability ← validateAssetRecord asset mint vault tokenProgram programId
  requireAssetCovered vault liability
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mint) (AccountView.keyPtr tokenProgram))
    Err.illegalOwner
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr vault) (AccountView.keyPtr tokenProgram))
    Err.illegalOwner
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr source) (AccountView.keyPtr tokenProgram))
    Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen vault) >= 165 &&
    (← AccountView.dataLen source) >= 165) Err.accountDataTooSmall
  SolanaM.require ((← AccountView.readDataU8 mint 45) == 1) Err.uninitializedAccount
  SolanaM.require (← pubkeyEq (AccountView.dataPtr vault) (AccountView.keyPtr mint))
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr source) (AccountView.keyPtr mint))
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr vault + 32) (AccountView.keyPtr global))
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr source + 32) (AccountView.keyPtr creator))
    Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 vault 108) == 1 &&
    (← AccountView.readDataU8 source 108) == 1) Err.uninitializedAccount
  let amount ← loadU64 ixPtr (18 + index * 8)
  storeU64 amounts (index * 8) amount
  let scaleExp ← AccountView.readDataU8 pool
    (SZRLean.AccountLayout.Pool.tokenScaleExpOffset index.toNat).toUInt64
  SolanaM.require (amount >= 1000 * minRaw scaleExp) Err.invalidArgument
  checkWritable asset
  SolanaM.require (← AccountView.isWritable vault) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable source) Err.invalidAccountData
  let beforeVault ← AccountView.readDataU64 vault 64
  let decimals ← AccountView.readDataU8 pool
    (SZRLean.AccountLayout.Pool.tokenDecimalsOffset index.toNat).toUInt64
  CPI.checkTokenOr2022Prog tokenProgram
  SolanaM.require (← AccountView.isExecutable tokenProgram) Err.incorrectProgramId
  let isShareMint ← checkPoolMintExtensions mint tokenProgram programId
  let (nextInnerPool, nextHook) ← if isShareMint then do
    transferCheckedWithShareHook tokenProgram source mint vault creator global (← acct innerAt)
      (← acct hookAt) (← acct (hookAt + 1)) (← acct (hookAt + 2)) (← acct (hookAt + 3))
      amount decimals programId 0
    pure (innerAt + 1, hookAt + 4)
  else
    CPI.tokenTransferChecked tokenProgram source mint vault creator amount decimals
    pure (innerAt, hookAt)
  let afterVault ← AccountView.readDataU64 vault 64
  SolanaM.require (afterVault == (← checkedAdd64 beforeVault amount)) Err.invalidAccountData
  addAssetLiability asset amount
  requireAssetCovered vault (← AccountView.readDataU64 asset
    SZRLean.AccountLayout.Asset.liabilityOffset.toUInt64)
  AccountView.writeDataU64 pool
    (SZRLean.AccountLayout.Pool.tokenReserveOffset index.toNat).toUInt64 amount
  pullStartTokens pool creator global ixPtr (index + 1) count (fuel - 1)
    amounts base nextInnerPool nextHook programId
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

private def copyHolderCheckpoints
    (pool holder : AccountView) (index count fuel : UInt64) : SolanaM Unit := do
  if h : fuel = 0 then return ()
  if index >= count then return ()
  let source := AccountView.dataPtr pool +
    SZRLean.AccountLayout.Pool.feesPerShareOffset.toUInt64 + index * 32
  let destination := AccountView.dataPtr holder +
    SZRLean.AccountLayout.Holder.feesOffset.toUInt64 + index * 40
  pubkeyCopy destination source
  copyHolderCheckpoints pool holder (index + 1) count (fuel - 1)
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

private def accumulateStartGrowth
    (pool : AccountView) (index count fuel : UInt64) (workspace : Ptr) : SolanaM Unit := do
  if h : fuel = 0 then return ()
  if index >= count then return ()
  let reserve ← AccountView.readDataU64 pool
    (SZRLean.AccountLayout.Pool.tokenReserveOffset index.toNat).toUInt64
  let weight ← AccountView.readDataU64 pool
    (SZRLean.AccountLayout.Pool.tokenWeightOffset index.toNat).toUInt64
  let scaleExp ← AccountView.readDataU8 pool
    (SZRLean.AccountLayout.Pool.tokenScaleExpOffset index.toNat).toUInt64
  SolanaM.require (reserve > 0 && weight > 0 && weight <= 1_000_000_000_000_000_000)
    Err.invalidAccountData
  let value := workspace
  let scaled := workspace + 32
  let power := workspace + 64
  let product := workspace + 96
  let wadValue := workspace + 128
  let remainder := workspace + 160
  let scale := scale10 scaleExp.toUInt64
  CPI.zeroWords scaled 0 4
  rawStoreU64 scaled reserve
  SZRLean.U256.mulDivU256ByU64Into scaled scale 1 scaled
  SZRLean.SoladyMath.powDownU256WeightInto scaled weight power
  SZRLean.U256.mulCheckedInto value power product
  SZRLean.U256.divModU256Into product wadValue value remainder
  accumulateStartGrowth pool (index + 1) count (fuel - 1) workspace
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

private def checkStartGrowth (pool : AccountView) (shares count : UInt64) : SolanaM Unit := do
  -- Match `_growthIndex`: round each Solady `powDown`, then `mulWad` each factor down.
  -- Its final `divWad(value, shares) >= 1e12` check is equivalent to
  -- `value * WAD >= shares * 1e12`; both products fit in 256 bits for u64 reserves.
  let workspace ← stackAlloc 264
  let value := workspace
  let wadValue := workspace + 128
  CPI.zeroWords value 0 4
  rawStoreU64 value 1_000_000_000_000_000_000
  CPI.zeroWords wadValue 0 4
  rawStoreU64 wadValue 1_000_000_000_000_000_000
  accumulateStartGrowth pool 0 count count workspace
  let left := workspace + 200
  let right := workspace + 232
  SZRLean.U256.mulDivU256ByU64Into value 1_000_000_000_000_000_000 1 left
  CPI.zeroWords right 0 4
  rawStoreU64 right shares
  SZRLean.U256.mulDivU256ByU64Into right 1_000_000_000_000 1 right
  SolanaM.require (!(← SZRLean.U256.isGreater right left)) Err.invalidArgument

private def registerHolder
    (payer : AccountView) (n : UInt64) (ixPtr : Ptr) (ixLen : UInt64)
    (programId : Ptr) : SolanaM Unit := do
  SolanaM.require (n == 8) Err.notEnoughAccountKeys
  SolanaM.require (ixLen == 10) Err.invalidInstructionData
  let global ← acct 1
  let pool ← acct 2
  let shareMint ← acct 3
  let tokenAccount ← acct 4
  let holder ← acct 5
  let systemProgram ← acct 6
  let token2022Program ← acct 7
  SolanaM.require (← AccountView.isSigner payer) Err.missingRequiredSignature
  checkProgramOwned global programId
  checkProgramOwned pool programId
  checkWritable holder
  CPI.checkSystemProg systemProgram
  checkToken2022 token2022Program
  SolanaM.require (← AccountView.isExecutable token2022Program) Err.incorrectProgramId
  SolanaM.require ((← AccountView.dataLen global) == SZRLean.AccountLayout.Global.size.toUInt64)
    Err.invalidAccountData
  let zeroSeed ← stackAlloc 32
  CPI.zeroWords zeroSeed 0 4
  SolanaM.require ((← AccountView.readDataU8 global
    SZRLean.AccountLayout.Global.bumpOffset.toUInt64) == 255) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 global
    SZRLean.AccountLayout.Global.versionOffset.toUInt64) == SZRLean.AccountLayout.version)
    Err.invalidAccountData
  checkProgramAddress global tagGlobal zeroSeed 255 programId
  let seed ← stackAlloc 32
  pubkeyCopy seed (AccountView.keyPtr tokenAccount)
  SolanaM.require ((← AccountView.dataLen pool) == SZRLean.AccountLayout.Pool.size.toUInt64)
    Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 pool
    SZRLean.AccountLayout.Pool.versionOffset.toUInt64) == SZRLean.AccountLayout.version)
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr pool +
    SZRLean.AccountLayout.Pool.shareMintOffset.toUInt64) (AccountView.keyPtr shareMint))
    Err.invalidAccountData
  requireShareMintLength pool shareMint
  SolanaM.require (← SZRLean.TransferHook.mintUsesThisHook shareMint programId)
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr shareMint) (AccountView.keyPtr token2022Program))
    Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen tokenAccount) >= 165) Err.accountDataTooSmall
  SolanaM.require ((← AccountView.dataLen holder) == 0) Err.accountAlreadyInitialized
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr tokenAccount) (AccountView.ownerPtr shareMint))
    Err.illegalOwner
  SolanaM.require (← pubkeyEq (AccountView.dataPtr tokenAccount) (AccountView.keyPtr shareMint))
    Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 tokenAccount 108) == 1) Err.uninitializedAccount
  let bump ← loadU8 ixPtr 1
  let topUp ← loadU64 ixPtr 2
  checkCanonicalProgramAddress holder tagHolder seed bump programId
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr holder) (AccountView.keyPtr systemProgram))
    Err.illegalOwner
  createProgramAccount systemProgram payer holder topUp
    SZRLean.AccountLayout.Holder.size.toUInt64 programId tagHolder seed bump
  CPI.zeroWords (AccountView.dataPtr holder) 0
    (SZRLean.AccountLayout.Holder.size.toUInt64 >>> 3)
  let feeCount ← AccountView.readDataU8 pool
    SZRLean.AccountLayout.Pool.feeCountOffset.toUInt64
  SolanaM.require (feeCount > 0 && feeCount <= 16) Err.invalidAccountData
  AccountView.writeDataU8 holder SZRLean.AccountLayout.Holder.versionOffset.toUInt64
    SZRLean.AccountLayout.version
  AccountView.writeDataU8 holder SZRLean.AccountLayout.Holder.feeCountOffset.toUInt64 feeCount
  AccountView.writeDataU8 holder SZRLean.AccountLayout.Holder.bumpOffset.toUInt64 bump
  pubkeyCopy (AccountView.dataPtr holder + SZRLean.AccountLayout.Holder.poolKeyOffset.toUInt64)
    (AccountView.keyPtr pool)
  pubkeyCopy
    (AccountView.dataPtr holder + SZRLean.AccountLayout.Holder.tokenAccountKeyOffset.toUInt64)
    (AccountView.keyPtr tokenAccount)
  copyHolderCheckpoints pool holder 0 feeCount.toUInt64 feeCount.toUInt64

private def startPool
    (creator : AccountView) (n : UInt64) (ixPtr : Ptr) (ixLen : UInt64)
    (programId : Ptr) : SolanaM Unit := do
  SolanaM.require (n >= 17) Err.notEnoughAccountKeys
  let global ← acct 1
  let pool ← acct 2
  let shareMint ← acct 3
  let authority ← acct 4
  let deadAccount ← acct 5
  let creatorShares ← acct 6
  let creatorHolder ← acct 7
  let shareTokenProgram ← acct 8
  SolanaM.require (← AccountView.isSigner creator) Err.missingRequiredSignature
  checkProgramOwned global programId
  checkProgramOwned pool programId
  checkProgramOwned authority programId
  checkToken2022 shareTokenProgram
  SolanaM.require (← AccountView.isExecutable shareTokenProgram) Err.incorrectProgramId
  SolanaM.require ((← AccountView.dataLen global) == SZRLean.AccountLayout.Global.size.toUInt64)
    Err.invalidAccountData
  let globalSeed ← stackAlloc 32
  CPI.zeroWords globalSeed 0 4
  SolanaM.require ((← AccountView.readDataU8 global
    SZRLean.AccountLayout.Global.bumpOffset.toUInt64) == 255) Err.invalidAccountData
  checkProgramAddress global tagGlobal globalSeed 255 programId
  SolanaM.require ((← AccountView.readDataU8 global
    SZRLean.AccountLayout.Global.versionOffset.toUInt64) == SZRLean.AccountLayout.version)
    Err.invalidAccountData
  SolanaM.require ((← AccountView.dataLen pool) == SZRLean.AccountLayout.Pool.size.toUInt64)
    Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 pool
    SZRLean.AccountLayout.Pool.versionOffset.toUInt64) == SZRLean.AccountLayout.version)
    Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 pool
    SZRLean.AccountLayout.Pool.startedOffset.toUInt64) == 0) Err.accountAlreadyInitialized
  let count8 ← AccountView.readDataU8 pool
    SZRLean.AccountLayout.Pool.tokenCountOffset.toUInt64
  let count := count8.toUInt64
  SolanaM.require (count >= 2 && count <= 8) Err.invalidAccountData
  let feeCount ← AccountView.readDataU8 pool
    SZRLean.AccountLayout.Pool.feeCountOffset.toUInt64
  let innerPoolCount ← AccountView.readDataU8 pool
    SZRLean.AccountLayout.Pool.innerPoolCountOffset.toUInt64
  SolanaM.require (feeCount.toUInt64 >= count && feeCount <= 16 &&
    innerPoolCount.toUInt64 <= count) Err.invalidAccountData
  SolanaM.require (ixLen == 18 + count * 8) Err.invalidInstructionData
  let shares ← loadU64 ixPtr 1
  SolanaM.require (shares >= minStartShares) Err.invalidArgument
  let deadline ← loadU64 ixPtr 9
  let now ← SZRLean.FeeAccounting.timestamp
  SolanaM.require (now <= deadline) Err.invalidArgument
  SolanaM.require (← pubkeyEq (AccountView.dataPtr pool +
    SZRLean.AccountLayout.Pool.creatorOffset.toUInt64) (AccountView.keyPtr creator))
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr pool +
    SZRLean.AccountLayout.Pool.shareMintOffset.toUInt64) (AccountView.keyPtr shareMint))
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr pool +
    SZRLean.AccountLayout.Pool.authorityOffset.toUInt64) (AccountView.keyPtr authority))
    Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable pool) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable shareMint) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr shareMint) (AccountView.keyPtr shareTokenProgram))
    Err.illegalOwner
  requireShareMintLength pool shareMint
  SolanaM.require (← SZRLean.TransferHook.mintUsesThisHook shareMint programId)
    Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 shareMint 45) == 1) Err.uninitializedAccount
  SolanaM.require ((← AccountView.readDataU64 shareMint 36) == 0) Err.accountAlreadyInitialized
  SolanaM.require (← pubkeyEq (AccountView.dataPtr shareMint + 4) (AccountView.keyPtr authority))
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr deadAccount) (AccountView.keyPtr shareTokenProgram))
    Err.illegalOwner
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr creatorShares)
    (AccountView.keyPtr shareTokenProgram)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen deadAccount) >= 165 &&
    (← AccountView.dataLen creatorShares) >= 165) Err.accountDataTooSmall
  SolanaM.require (← pubkeyEq (AccountView.dataPtr deadAccount) (AccountView.keyPtr shareMint))
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr creatorShares) (AccountView.keyPtr shareMint))
    Err.invalidAccountData
  let deadSeed ← stackAlloc 32
  CPI.zeroWords deadSeed 0 4
  let deadBump ← loadU8 ixPtr 17
  checkProgramAddressKey (AccountView.dataPtr deadAccount + 32) tagDead deadSeed deadBump
    programId
  SolanaM.require (← pubkeyEq (AccountView.dataPtr creatorShares + 32)
    (AccountView.keyPtr creator)) Err.invalidAccountData
  checkProgramOwned creatorHolder programId
  SolanaM.require ((← AccountView.dataLen creatorHolder) ==
    SZRLean.AccountLayout.Holder.size.toUInt64) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 creatorHolder
    SZRLean.AccountLayout.Holder.versionOffset.toUInt64) == SZRLean.AccountLayout.version)
    Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 creatorHolder
    SZRLean.AccountLayout.Holder.feeCountOffset.toUInt64) == feeCount) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr creatorHolder +
    SZRLean.AccountLayout.Holder.poolKeyOffset.toUInt64) (AccountView.keyPtr pool))
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr creatorHolder +
    SZRLean.AccountLayout.Holder.tokenAccountKeyOffset.toUInt64) (AccountView.keyPtr creatorShares))
    Err.invalidAccountData
  let creatorHolderBump ← AccountView.readDataU8 creatorHolder
    SZRLean.AccountLayout.Holder.bumpOffset.toUInt64
  let creatorHolderSeed ← stackAlloc 32
  pubkeyCopy creatorHolderSeed (AccountView.keyPtr creatorShares)
  checkExistingProgramAddress creatorHolder tagHolder creatorHolderSeed creatorHolderBump programId
  SolanaM.require (← AccountView.isWritable creatorHolder) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable deadAccount) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable creatorShares) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 deadAccount 108) == 1 &&
    (← AccountView.readDataU8 creatorShares 108) == 1) Err.uninitializedAccount
  SolanaM.require ((← AccountView.readDataU64 deadAccount 64) == 0 &&
    (← AccountView.readDataU64 creatorShares 64) == 0) Err.invalidAccountData
  let authorityBump ← AccountView.readDataU8 pool
    SZRLean.AccountLayout.Pool.authorityBumpOffset.toUInt64
  SolanaM.require (n == 9 + 5 * count + 5 * innerPoolCount.toUInt64)
    Err.notEnoughAccountKeys
  let innerPools := 9 + 5 * count
  let hookAccounts := innerPools + innerPoolCount.toUInt64
  -- Match the EVM start order: nested-share transfer hooks must see a started pool and its
  -- chosen supply while the creator's initial tokens are pulled. Transaction failure rolls back
  -- these writes together with every token transfer.
  AccountView.writeDataU64 pool SZRLean.AccountLayout.Pool.supplyOffset.toUInt64 shares
  AccountView.writeDataU8 pool SZRLean.AccountLayout.Pool.startedOffset.toUInt64 1
  syncInnerPoolsLoop pool innerPools 0 count count now shares programId
  let startAmounts ← stackAlloc 64
  pullStartTokens pool creator global ixPtr 0 count count startAmounts 9 innerPools hookAccounts
    programId
  checkStartGrowth pool shares count
  CPI.tokenMintToSigned shareTokenProgram shareMint deadAccount authority deadShares tagAuthority
    (AccountView.keyPtr pool) authorityBump
  CPI.tokenMintToSigned shareTokenProgram shareMint creatorShares authority (shares - deadShares)
    tagAuthority (AccountView.keyPtr pool) authorityBump
  emitLiquidityEvent eventStarted pool creator shares 0 count startAmounts

private def settleLiquidityFees
    (pool holder : AccountView) (shareBalance feeCount index fuel : UInt64) : SolanaM Unit := do
  if h : fuel = 0 then return ()
  if index >= feeCount then return ()
  let _ ← SZRLean.TransferHook.settleHolder pool holder index shareBalance
  settleLiquidityFees pool holder shareBalance feeCount (index + 1) (fuel - 1)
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

private def joinTokens
    (user pool global : AccountView) (ixPtr : Ptr)
    (shares supply count index fuel : UInt64) (amounts : Ptr)
    (base innerAt hookAt : UInt64) (programId : Ptr) : SolanaM Unit := do
  if h : fuel = 0 then return ()
  if index >= count then return ()
  let mint ← acct (base + index * 5)
  let vault ← acct (base + index * 5 + 1)
  let source ← acct (base + index * 5 + 2)
  let tokenProgram ← acct (base + index * 5 + 3)
  let asset ← acct (base + index * 5 + 4)
  let config := AccountView.dataPtr pool +
    (SZRLean.AccountLayout.Pool.tokenConfigOffset.toUInt64 +
      index * SZRLean.AccountLayout.Pool.tokenConfigSize.toUInt64)
  let reserve ← AccountView.readDataU64 pool
    (SZRLean.AccountLayout.Pool.tokenReserveOffset index.toNat).toUInt64
  let amount ← SZRLean.U256.mulDiv64Ceil reserve shares supply
  storeU64 amounts (index * 8) amount
  let maxIn ← loadU64 ixPtr (9 + index * 8)
  SolanaM.require (amount <= maxIn) Err.invalidArgument
  let mintLen ← AccountView.dataLen mint
  SolanaM.require (mintLen >= 82) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.keyPtr mint) config) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.keyPtr tokenProgram) (config + 32))
    Err.incorrectProgramId
  SolanaM.require (← pubkeyEq (AccountView.keyPtr vault) (config + 64)) Err.invalidAccountData
  CPI.checkTokenOr2022Prog tokenProgram
  SolanaM.require (← AccountView.isExecutable tokenProgram) Err.incorrectProgramId
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mint) (AccountView.keyPtr tokenProgram))
    Err.illegalOwner
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr vault) (AccountView.keyPtr tokenProgram))
    Err.illegalOwner
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr source) (AccountView.keyPtr tokenProgram))
    Err.illegalOwner
  SolanaM.require (← pubkeyEq (AccountView.dataPtr vault) (AccountView.keyPtr mint))
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr vault + 32) (AccountView.keyPtr global))
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr source) (AccountView.keyPtr mint))
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr source + 32) (AccountView.keyPtr user))
    Err.invalidAccountData
  let assetLiability ← validateAssetRecord asset mint vault tokenProgram programId
  requireAssetCovered vault assetLiability
  checkWritable asset
  let holderOwed ← AccountView.readDataU64 pool
    (SZRLean.AccountLayout.Pool.holderFeesOwedOffset index.toNat).toUInt64
  let protocolOwed ← AccountView.readDataU64 pool
    (SZRLean.AccountLayout.Pool.protocolOwedOffset index.toNat).toUInt64
  let pending ← AccountView.readDataU64 pool
    (SZRLean.AccountLayout.Pool.donationAmountOffset index.toNat).toUInt64
  let custody ← checkedAdd64 reserve (← checkedAdd64 holderOwed
    (← checkedAdd64 protocolOwed pending))
  let beforeVault ← AccountView.readDataU64 vault 64
  SolanaM.require (beforeVault >= custody) Err.invalidAccountData
  let decimals ← rawLoadU8 (config + 104)
  let isShareMint ← checkPoolMintExtensions mint tokenProgram programId
  let (nextInnerPool, nextHook) ← if isShareMint then do
    transferCheckedWithShareHook tokenProgram source mint vault user global (← acct innerAt)
      (← acct hookAt) (← acct (hookAt + 1)) (← acct (hookAt + 2)) (← acct (hookAt + 3))
      amount decimals programId 0
    pure (innerAt + 1, hookAt + 4)
  else
    CPI.tokenTransferChecked tokenProgram source mint vault user amount decimals
    pure (innerAt, hookAt)
  -- As `pullStartTokens`: the vault received exactly what is booked.
  SolanaM.require ((← AccountView.readDataU64 vault 64) == (← checkedAdd64 beforeVault amount))
    Err.invalidAccountData
  addAssetLiability asset amount
  AccountView.writeDataU64 pool
    (SZRLean.AccountLayout.Pool.tokenReserveOffset index.toNat).toUInt64
    (← checkedAdd64 reserve amount)
  joinTokens user pool global ixPtr shares supply count (index + 1) (fuel - 1)
    amounts base nextInnerPool nextHook programId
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

private def bookExitTokens
    (user pool : AccountView) (ixPtr : Ptr) (amounts : Ptr)
    (shares supply count index fuel deferMask : UInt64)
    (base : UInt64) (systemProgram : AccountView) (programId : Ptr) : SolanaM Unit := do
  if h : fuel = 0 then return ()
  if index >= count then return ()
  let group ← acct (base + index * 6)
  let reserve ← AccountView.readDataU64 pool
    (SZRLean.AccountLayout.Pool.tokenReserveOffset index.toNat).toUInt64
  let amount ← SZRLean.U256.mulDiv64 reserve shares supply
  let minOut ← loadU64 ixPtr (9 + index * 8)
  SolanaM.require (amount >= minOut) Err.invalidArgument
  storeU64 amounts (index * 8) amount
  AccountView.writeDataU64 pool
    (SZRLean.AccountLayout.Pool.tokenReserveOffset index.toNat).toUInt64
    (reserve - amount)
  let deferToken := (deferMask &&& (1 <<< index)) != 0
  if amount > 0 && deferToken then
    let deferredRecord ← acct (base + index * 6 + 5)
    let initOffset := 9 + count * 8 + 9 + index * 9
    let bump ← loadU8 ixPtr initOffset
    let topUp ← loadU64 ixPtr (initOffset + 1)
    initOrValidateDeferred user user group deferredRecord systemProgram bump topUp programId
    let owed ← AccountView.readDataU64 deferredRecord
      SZRLean.AccountLayout.Deferred.amountOffset.toUInt64
    AccountView.writeDataU64 deferredRecord SZRLean.AccountLayout.Deferred.amountOffset.toUInt64
      (← checkedAdd64 owed amount)
  bookExitTokens user pool ixPtr amounts shares supply count (index + 1) (fuel - 1)
    deferMask base systemProgram programId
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

private def exitTokens
    (user pool holder global : AccountView) (amounts : Ptr)
    (count index fuel deferMask : UInt64)
    (base innerAt hookAt : UInt64) (programId : Ptr) : SolanaM Unit := do
  if h : fuel = 0 then return ()
  if index >= count then return ()
  let mint ← acct (base + index * 6)
  let vault ← acct (base + index * 6 + 1)
  let destination ← acct (base + index * 6 + 2)
  let tokenProgram ← acct (base + index * 6 + 3)
  let asset ← acct (base + index * 6 + 4)
  let config := AccountView.dataPtr pool +
    (SZRLean.AccountLayout.Pool.tokenConfigOffset.toUInt64 +
      index * SZRLean.AccountLayout.Pool.tokenConfigSize.toUInt64)
  let amount ← loadU64 amounts (index * 8)
  let deferToken := (deferMask &&& (1 <<< index)) != 0
  let reserve ← AccountView.readDataU64 pool
    (SZRLean.AccountLayout.Pool.tokenReserveOffset index.toNat).toUInt64
  SolanaM.require (← pubkeyEq (AccountView.keyPtr mint) config) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.keyPtr tokenProgram) (config + 32))
    Err.incorrectProgramId
  SolanaM.require (← pubkeyEq (AccountView.keyPtr vault) (config + 64)) Err.invalidAccountData
  CPI.checkTokenOr2022Prog tokenProgram
  SolanaM.require (← AccountView.isExecutable tokenProgram) Err.incorrectProgramId
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mint) (AccountView.keyPtr tokenProgram))
    Err.illegalOwner
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr vault) (AccountView.keyPtr tokenProgram))
    Err.illegalOwner
  let isShareMint ← checkPoolMintExtensions mint tokenProgram programId
  if deferToken then SolanaM.require (!isShareMint) Err.invalidArgument
  SolanaM.require (← pubkeyEq (AccountView.dataPtr vault) (AccountView.keyPtr mint))
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr vault + 32) (AccountView.keyPtr global))
    Err.invalidAccountData
  if amount > 0 && !deferToken then do
    SolanaM.require ((← AccountView.dataLen destination) >= 165) Err.accountDataTooSmall
    checkWritable destination
    SolanaM.require (← pubkeyEq (AccountView.ownerPtr destination) (AccountView.keyPtr tokenProgram))
      Err.illegalOwner
    SolanaM.require (← pubkeyEq (AccountView.dataPtr destination) (AccountView.keyPtr mint))
      Err.invalidAccountData
    SolanaM.require (← pubkeyEq (AccountView.dataPtr destination + 32) (AccountView.keyPtr user))
      Err.invalidAccountData
  let assetLiability ← validateAssetRecord asset mint vault tokenProgram programId
  requireAssetCovered vault assetLiability
  checkWritable asset
  let holderOwed ← AccountView.readDataU64 pool
    (SZRLean.AccountLayout.Pool.holderFeesOwedOffset index.toNat).toUInt64
  let protocolOwed ← AccountView.readDataU64 pool
    (SZRLean.AccountLayout.Pool.protocolOwedOffset index.toNat).toUInt64
  let pending ← AccountView.readDataU64 pool
    (SZRLean.AccountLayout.Pool.donationAmountOffset index.toNat).toUInt64
  let custody ← checkedAdd64 reserve (← checkedAdd64 holderOwed
    (← checkedAdd64 protocolOwed pending))
  SolanaM.require ((← AccountView.readDataU64 vault 64) >= custody) Err.invalidAccountData
  let decimals ← rawLoadU8 (config + 104)
  let (nextInnerPool, nextHook) ← if isShareMint then do
    if amount > 0 && !deferToken then
      SolanaM.require (← SZRLean.TransferHook.mintUsesThisHook mint programId)
        Err.invalidAccountData
      transferFromGlobalWithShareHook tokenProgram vault mint destination global (← acct innerAt)
        (← acct hookAt) (← acct (hookAt + 1)) (← acct (hookAt + 2)) (← acct (hookAt + 3))
        amount decimals programId
    pure (innerAt + 1, hookAt + 4)
  else
    if amount > 0 && !deferToken then
      transferFromGlobal tokenProgram vault mint destination global amount decimals
    pure (innerAt, hookAt)
  if amount > 0 && !deferToken then
    subtractAssetLiability asset amount
  exitTokens user pool holder global amounts count (index + 1) (fuel - 1)
    deferMask base nextInnerPool nextHook programId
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

private def liquidityContext
    (user : AccountView) (n : UInt64) (isExit : Bool) (programId : Ptr)
    : SolanaM (AccountView × AccountView × AccountView × AccountView × AccountView ×
      AccountView × AccountView × UInt64 × UInt64 × UInt64 × UInt64) := do
  let global ← acct 1
  let pool ← acct 2
  let shareMint ← acct 3
  let authority ← acct 4
  let shareAccount ← acct 5
  let holder ← acct 6
  let shareProgram ← acct 7
  SolanaM.require (← AccountView.isSigner user) Err.missingRequiredSignature
  checkProgramOwned global programId
  checkProgramOwned pool programId
  checkProgramOwned authority programId
  checkProgramOwned holder programId
  SolanaM.require ((← AccountView.dataLen global) == SZRLean.AccountLayout.Global.size.toUInt64)
    Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 global
    SZRLean.AccountLayout.Global.versionOffset.toUInt64) == SZRLean.AccountLayout.version)
    Err.invalidAccountData
  let globalSeed ← stackAlloc 32
  CPI.zeroWords globalSeed 0 4
  SolanaM.require ((← AccountView.readDataU8 global
    SZRLean.AccountLayout.Global.bumpOffset.toUInt64) == 255) Err.invalidAccountData
  checkProgramAddress global tagGlobal globalSeed 255 programId
  SolanaM.require ((← AccountView.dataLen pool) == SZRLean.AccountLayout.Pool.size.toUInt64)
    Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 pool
    SZRLean.AccountLayout.Pool.versionOffset.toUInt64) == SZRLean.AccountLayout.version)
    Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 pool
    SZRLean.AccountLayout.Pool.startedOffset.toUInt64) == 1) Err.uninitializedAccount
  let poolSeed ← stackAlloc 32
  CPI.zeroWords poolSeed 0 4
  let poolId ← AccountView.readDataU64 pool SZRLean.AccountLayout.Pool.poolIdOffset.toUInt64
  storeU64 poolSeed 0 poolId
  let poolBump ← AccountView.readDataU8 pool
    SZRLean.AccountLayout.Pool.poolBumpOffset.toUInt64
  checkExistingProgramAddress pool tagPool poolSeed poolBump programId
  SolanaM.require ((← AccountView.dataLen holder) == SZRLean.AccountLayout.Holder.size.toUInt64)
    Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 holder
    SZRLean.AccountLayout.Holder.versionOffset.toUInt64) == SZRLean.AccountLayout.version)
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr holder +
    SZRLean.AccountLayout.Holder.poolKeyOffset.toUInt64) (AccountView.keyPtr pool))
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr holder +
    SZRLean.AccountLayout.Holder.tokenAccountKeyOffset.toUInt64) (AccountView.keyPtr shareAccount))
    Err.invalidAccountData
  let holderBump ← AccountView.readDataU8 holder SZRLean.AccountLayout.Holder.bumpOffset.toUInt64
  let holderSeed ← stackAlloc 32
  pubkeyCopy holderSeed (AccountView.keyPtr shareAccount)
  checkExistingProgramAddress holder tagHolder holderSeed holderBump programId
  SolanaM.require (← pubkeyEq (AccountView.dataPtr pool +
    SZRLean.AccountLayout.Pool.shareMintOffset.toUInt64) (AccountView.keyPtr shareMint))
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr pool +
    SZRLean.AccountLayout.Pool.authorityOffset.toUInt64) (AccountView.keyPtr authority))
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr shareMint) (AccountView.keyPtr shareProgram))
    Err.illegalOwner
  requireShareMintLength pool shareMint
  SolanaM.require ((← AccountView.readDataU8 shareMint 45) == 1) Err.uninitializedAccount
  SolanaM.require ((← AccountView.readDataU8 shareMint 44) == 18) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr shareMint + 4) (AccountView.keyPtr authority))
    Err.invalidAccountData
  SolanaM.require (← SZRLean.TransferHook.mintUsesThisHook shareMint programId)
    Err.invalidAccountData
  let tokenCount := (← AccountView.readDataU8 pool
    SZRLean.AccountLayout.Pool.tokenCountOffset.toUInt64).toUInt64
  let feeCount := (← AccountView.readDataU8 pool
    SZRLean.AccountLayout.Pool.feeCountOffset.toUInt64).toUInt64
  let innerPoolCount ← AccountView.readDataU8 pool
    SZRLean.AccountLayout.Pool.innerPoolCountOffset.toUInt64
  SolanaM.require (tokenCount >= 2 && tokenCount <= 8 && feeCount >= tokenCount && feeCount <= 16 &&
    innerPoolCount.toUInt64 <= tokenCount)
    Err.invalidAccountData
  SolanaM.require (n == 8 + (5 + if isExit then 1 else 0) * tokenCount +
    5 * innerPoolCount.toUInt64 + if isExit then 1 else 0)
    Err.notEnoughAccountKeys
  SolanaM.require ((← AccountView.readDataU8 holder
    SZRLean.AccountLayout.Holder.feeCountOffset.toUInt64).toUInt64 == feeCount)
    Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable pool) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable shareMint) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable shareAccount) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable holder) Err.invalidAccountData
  checkToken2022 shareProgram
  SolanaM.require (← AccountView.isExecutable shareProgram) Err.incorrectProgramId
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr shareMint) (AccountView.keyPtr shareProgram))
    Err.illegalOwner
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr shareAccount) (AccountView.keyPtr shareProgram))
    Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen shareAccount) >= 165) Err.accountDataTooSmall
  SolanaM.require (← pubkeyEq (AccountView.dataPtr shareAccount) (AccountView.keyPtr shareMint))
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr shareAccount + 32) (AccountView.keyPtr user))
    Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 shareAccount 108) == 1) Err.uninitializedAccount
  let supply ← AccountView.readDataU64 pool SZRLean.AccountLayout.Pool.supplyOffset.toUInt64
  let balance ← AccountView.readDataU64 shareAccount 64
  -- `<=`: a holder can burn shares directly through Token-2022 (no hook runs); those shares
  -- then count like dead shares instead of locking every join, exit and claim.
  SolanaM.require ((← AccountView.readDataU64 shareMint 36) <= supply) Err.invalidAccountData
  return (global, pool, shareMint, authority, shareAccount, holder, shareProgram,
    tokenCount, feeCount, supply, balance)

private def joinPool
    (user : AccountView) (n : UInt64) (ixPtr : Ptr) (ixLen : UInt64)
    (programId : Ptr) : SolanaM Unit := do
  let (global, pool, shareMint, authority, shareAccount, holder, shareProgram,
    count, feeCount, supply, balance) ← liquidityContext user n false programId
  SolanaM.require (ixLen == 17 + count * 8) Err.invalidInstructionData
  let shares ← loadU64 ixPtr 1
  SolanaM.require (shares > 0 && supply > 0) Err.invalidArgument
  let deadline ← loadU64 ixPtr (9 + count * 8)
  let nextSupply ← checkedAdd64 supply shares
  let now ← SZRLean.FeeAccounting.timestamp
  SolanaM.require (now <= deadline) Err.invalidArgument
  SZRLean.FeeAccounting.releaseAll pool feeCount now supply
  let innerPools := 8 + 5 * count
  let innerCount ← AccountView.readDataU8 pool
    SZRLean.AccountLayout.Pool.innerPoolCountOffset.toUInt64
  let hookAccounts := innerPools + innerCount.toUInt64
  syncInnerPoolsLoop pool innerPools 0 count count now supply programId
  settleLiquidityFees pool holder balance feeCount 0 feeCount
  let amounts ← stackAlloc 64
  joinTokens user pool global ixPtr shares supply count 0 count
    amounts 8 innerPools hookAccounts programId
  AccountView.writeDataU64 pool SZRLean.AccountLayout.Pool.supplyOffset.toUInt64 nextSupply
  let authorityBump ← AccountView.readDataU8 pool
    SZRLean.AccountLayout.Pool.authorityBumpOffset.toUInt64
  CPI.tokenMintToSigned shareProgram shareMint shareAccount authority shares tagAuthority
    (AccountView.keyPtr pool) authorityBump
  emitLiquidityEvent eventJoined pool user shares 0 count amounts

private def exitPool
    (user : AccountView) (n : UInt64) (ixPtr : Ptr) (ixLen : UInt64)
    (programId : Ptr) : SolanaM Unit := do
  let (global, pool, shareMint, authority, shareAccount, holder, shareProgram,
    count, feeCount, supply, balance) ← liquidityContext user n true programId
  let baseLen := 9 + count * 8
  SolanaM.require (ixLen == baseLen + 9 + count * 9) Err.invalidInstructionData
  let deferMask := (← loadU8 ixPtr baseLen).toUInt64
  SolanaM.require ((deferMask >>> count) == 0) Err.invalidArgument
  let now ← SZRLean.FeeAccounting.timestamp
  let deadline ← loadU64 ixPtr (baseLen + 1)
  SolanaM.require (now <= deadline) Err.invalidArgument
  let shares ← loadU64 ixPtr 1
  SolanaM.require (shares > 0 && shares <= balance && shares <= supply) Err.invalidArgument
  SZRLean.FeeAccounting.releaseAll pool feeCount now supply
  let innerPools := 8 + 6 * count
  let innerCount ← AccountView.readDataU8 pool
    SZRLean.AccountLayout.Pool.innerPoolCountOffset.toUInt64
  let hookAccounts := innerPools + innerCount.toUInt64
  let systemProgram ← acct (hookAccounts + innerCount.toUInt64 * 4)
  CPI.checkSystemProg systemProgram
  syncInnerPoolsLoop pool innerPools 0 count count now supply programId
  settleLiquidityFees pool holder balance feeCount 0 feeCount
  CPI.tokenBurn shareProgram shareAccount shareMint user shares
  AccountView.writeDataU64 pool SZRLean.AccountLayout.Pool.supplyOffset.toUInt64
    (supply - shares)
  let amounts ← stackAlloc 64
  bookExitTokens user pool ixPtr amounts shares supply count 0 count deferMask
    8 systemProgram programId
  exitTokens user pool holder global amounts count 0 count deferMask
    8 innerPools hookAccounts programId
  emitLiquidityEvent eventExited pool user shares deferMask count amounts

private def claimFeesCore
    (owner : AccountView) (shareOwnerKey : Ptr) (hookAccounts : UInt64) (eventKind : UInt32)
    (extraAccountCount : UInt64)
    (n : UInt64) (ixPtr : Ptr) (ixLen : UInt64)
    (programId : Ptr) : SolanaM Unit := do
  SolanaM.require (n >= 13) Err.notEnoughAccountKeys
  -- Callers check the opcode (6 for holders, 16 for venues).
  SolanaM.require (ixLen == 2) Err.invalidInstructionData
  let global ← acct 1
  let pool ← acct 2
  let shareMint ← acct 3
  let authority ← acct 4
  let shareAccount ← acct 5
  let holder ← acct 6
  let mint ← acct 7
  let vault ← acct 8
  let destination ← acct 9
  let tokenProgram ← acct 10
  let asset ← acct 11
  let mintLen ← AccountView.dataLen mint
  let isHooked ← checkPoolMintExtensions mint tokenProgram programId
  SolanaM.require (mintLen >= 82) Err.invalidAccountData
  SolanaM.require ((← AccountView.dataLen vault) >= 165 &&
    (← AccountView.dataLen destination) >= 165) Err.accountDataTooSmall
  let shareProgram ← acct 12
  let innerPools : UInt64 := 13
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  checkProgramOwned global programId
  checkProgramOwned pool programId
  checkProgramOwned authority programId
  checkProgramOwned holder programId
  SolanaM.require ((← AccountView.dataLen global) == SZRLean.AccountLayout.Global.size.toUInt64)
    Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 global
    SZRLean.AccountLayout.Global.versionOffset.toUInt64) == SZRLean.AccountLayout.version)
    Err.invalidAccountData
  let globalSeed ← stackAlloc 32
  CPI.zeroWords globalSeed 0 4
  SolanaM.require ((← AccountView.readDataU8 global
    SZRLean.AccountLayout.Global.bumpOffset.toUInt64) == 255) Err.invalidAccountData
  checkProgramAddress global tagGlobal globalSeed 255 programId
  SolanaM.require ((← AccountView.dataLen pool) == SZRLean.AccountLayout.Pool.size.toUInt64)
    Err.invalidAccountData
  let innerPoolCount ← AccountView.readDataU8 pool
    SZRLean.AccountLayout.Pool.innerPoolCountOffset.toUInt64
  SolanaM.require (innerPoolCount <= 8) Err.invalidAccountData
  SolanaM.require (n == 13 + innerPoolCount.toUInt64 +
    (if isHooked then 4 else 0) + extraAccountCount) Err.notEnoughAccountKeys
  SolanaM.require ((← AccountView.readDataU8 pool
    SZRLean.AccountLayout.Pool.versionOffset.toUInt64) == SZRLean.AccountLayout.version)
    Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 pool
    SZRLean.AccountLayout.Pool.startedOffset.toUInt64) == 1) Err.uninitializedAccount
  let poolId ← AccountView.readDataU64 pool SZRLean.AccountLayout.Pool.poolIdOffset.toUInt64
  let poolSeed ← stackAlloc 32
  CPI.zeroWords poolSeed 0 4
  storeU64 poolSeed 0 poolId
  let poolBump ← AccountView.readDataU8 pool
    SZRLean.AccountLayout.Pool.poolBumpOffset.toUInt64
  checkExistingProgramAddress pool tagPool poolSeed poolBump programId
  SolanaM.require (← pubkeyEq (AccountView.dataPtr pool +
    SZRLean.AccountLayout.Pool.authorityOffset.toUInt64) (AccountView.keyPtr authority))
    Err.invalidAccountData
  let index8 ← loadU8 ixPtr 1
  let index := index8.toUInt64
  let tokenCount ← AccountView.readDataU8 pool
    SZRLean.AccountLayout.Pool.tokenCountOffset.toUInt64
  let feeCount ← AccountView.readDataU8 pool
    SZRLean.AccountLayout.Pool.feeCountOffset.toUInt64
  SolanaM.require (index < feeCount.toUInt64) Err.invalidArgument
  SolanaM.require ((← AccountView.dataLen holder) == SZRLean.AccountLayout.Holder.size.toUInt64)
    Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 holder
    SZRLean.AccountLayout.Holder.versionOffset.toUInt64) == SZRLean.AccountLayout.version)
    Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 holder
    SZRLean.AccountLayout.Holder.feeCountOffset.toUInt64) == feeCount) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr holder +
    SZRLean.AccountLayout.Holder.poolKeyOffset.toUInt64) (AccountView.keyPtr pool))
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr holder +
    SZRLean.AccountLayout.Holder.tokenAccountKeyOffset.toUInt64) (AccountView.keyPtr shareAccount))
    Err.invalidAccountData
  let holderBump ← AccountView.readDataU8 holder SZRLean.AccountLayout.Holder.bumpOffset.toUInt64
  let holderSeed ← stackAlloc 32
  pubkeyCopy holderSeed (AccountView.keyPtr shareAccount)
  checkExistingProgramAddress holder tagHolder holderSeed holderBump programId
  SolanaM.require (← pubkeyEq (AccountView.dataPtr pool +
    SZRLean.AccountLayout.Pool.shareMintOffset.toUInt64) (AccountView.keyPtr shareMint))
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr shareMint) (AccountView.keyPtr shareProgram))
    Err.illegalOwner
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr shareAccount) (AccountView.keyPtr shareProgram))
    Err.illegalOwner
  checkToken2022 shareProgram
  SolanaM.require (← AccountView.isExecutable shareProgram) Err.incorrectProgramId
  requireShareMintLength pool shareMint
  SolanaM.require ((← AccountView.readDataU8 shareMint 45) == 1) Err.uninitializedAccount
  SolanaM.require (← SZRLean.TransferHook.mintUsesThisHook shareMint programId)
    Err.invalidAccountData
  SolanaM.require ((← AccountView.dataLen shareAccount) >= 165) Err.accountDataTooSmall
  SolanaM.require (← pubkeyEq (AccountView.dataPtr shareAccount) (AccountView.keyPtr shareMint))
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr shareAccount + 32) shareOwnerKey)
    Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 shareAccount 108) == 1) Err.uninitializedAccount
  let shareBalance ← AccountView.readDataU64 shareAccount 64
  let supply ← AccountView.readDataU64 pool SZRLean.AccountLayout.Pool.supplyOffset.toUInt64
  let now ← SZRLean.FeeAccounting.timestamp
  SZRLean.FeeAccounting.releaseAll pool feeCount.toUInt64 now supply
  syncInnerPoolsLoop pool innerPools 0 tokenCount.toUInt64 tokenCount.toUInt64 now supply programId
  -- `<=`: a holder can burn shares directly through Token-2022 (no hook runs); those shares
  -- then count like dead shares instead of locking every join, exit and claim.
  SolanaM.require ((← AccountView.readDataU64 shareMint 36) <= supply) Err.invalidAccountData
  let config := AccountView.dataPtr pool +
    (SZRLean.AccountLayout.Pool.tokenConfigOffset.toUInt64 +
      index * SZRLean.AccountLayout.Pool.tokenConfigSize.toUInt64)
  SolanaM.require (← pubkeyEq (AccountView.keyPtr mint) config) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.keyPtr tokenProgram) (config + 32))
    Err.incorrectProgramId
  SolanaM.require (← pubkeyEq (AccountView.keyPtr vault) (config + 64)) Err.invalidAccountData
  SolanaM.require (mintLen >= 82) Err.invalidAccountData
  SolanaM.require ((← AccountView.dataLen vault) >= 165 &&
    (← AccountView.dataLen destination) >= 165) Err.accountDataTooSmall
  CPI.checkTokenOr2022Prog tokenProgram
  SolanaM.require (← AccountView.isExecutable tokenProgram) Err.incorrectProgramId
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mint) (AccountView.keyPtr tokenProgram))
    Err.illegalOwner
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr vault) (AccountView.keyPtr tokenProgram))
    Err.illegalOwner
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr destination) (AccountView.keyPtr tokenProgram))
    Err.illegalOwner
  let isHooked ← checkPoolMintExtensions mint tokenProgram programId
  SolanaM.require (← pubkeyEq (AccountView.dataPtr vault) (AccountView.keyPtr mint))
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr vault + 32) (AccountView.keyPtr global))
    Err.invalidAccountData
  let assetLiability ← validateAssetRecord asset mint vault tokenProgram programId
  requireAssetCovered vault assetLiability
  SolanaM.require (← pubkeyEq (AccountView.dataPtr destination) (AccountView.keyPtr mint))
    Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 vault 108) == 1 &&
    (← AccountView.readDataU8 destination 108) == 1) Err.uninitializedAccount
  let destinationOwner := AccountView.dataPtr destination + 32
  SolanaM.require (← pubkeyEq destinationOwner (AccountView.keyPtr owner)) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable pool) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable holder) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable vault) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable asset) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable destination) Err.invalidAccountData
  let earnedAll ← SZRLean.TransferHook.settleHolder pool holder index shareBalance
  let feeReserveOffset := SZRLean.AccountLayout.Pool.holderFeesOwedOffset index.toNat
  let feeReserve ← AccountView.readDataU64 pool feeReserveOffset.toUInt64
  -- Inner-fee syncs floor twice (fee per share, then the bucket), so on nested slots the bucket
  -- can trail holders' earnings by dust: pay what the bucket holds and keep the rest earned.
  let earned := if earnedAll <= feeReserve then earnedAll else feeReserve
  let protocolOwed ← AccountView.readDataU64 pool
    (SZRLean.AccountLayout.Pool.protocolOwedOffset index.toNat).toUInt64
  let reserve ← AccountView.readDataU64 pool
    (SZRLean.AccountLayout.Pool.tokenReserveOffset index.toNat).toUInt64
  let totalOwed ← checkedAdd64 feeReserve protocolOwed
  let pending ← AccountView.readDataU64 pool
    (SZRLean.AccountLayout.Pool.donationAmountOffset index.toNat).toUInt64
  let totalCustody ← checkedAdd64 reserve
    (← checkedAdd64 totalOwed pending)
  SolanaM.require ((← AccountView.readDataU64 vault 64) >= totalCustody)
    Err.invalidAccountData
  if earned > 0 then
    AccountView.writeDataU64 holder
      (SZRLean.AccountLayout.Holder.earnedOffset index.toNat).toUInt64 (earnedAll - earned)
    AccountView.writeDataU64 pool feeReserveOffset.toUInt64 (feeReserve - earned)
    let decimals ← rawLoadU8 (config + 104)
    if isHooked then do
      let innerPool ← findInnerPoolForShare innerPools mint innerPoolCount.toUInt64
      let h := hookAccounts
      transferFromGlobalWithShareHook tokenProgram vault mint destination global innerPool
        (← acct h) (← acct (h + 1)) (← acct (h + 2)) (← acct (h + 3))
        earned decimals programId
    else
      transferFromGlobal tokenProgram vault mint destination global earned decimals
    subtractAssetLiability asset earned
    requireAssetCovered vault (← AccountView.readDataU64 asset
      SZRLean.AccountLayout.Asset.liabilityOffset.toUInt64)
    emitTokenEvent eventKind (AccountView.keyPtr pool) shareOwnerKey
      (AccountView.keyPtr mint) (AccountView.keyPtr destination) earned 0

private def claimFees
    (owner : AccountView) (n : UInt64) (ixPtr : Ptr) (ixLen : UInt64)
    (programId : Ptr) : SolanaM Unit := do
  SolanaM.require (n >= 13) Err.notEnoughAccountKeys
  let opcode ← loadU8 ixPtr 0
  SolanaM.require (opcode == opClaimFees) Err.invalidInstructionData
  let global ← acct 1
  let pool ← acct 2
  let shareMint ← acct 3
  let authority ← acct 4
  let shareAccount ← acct 5
  let holder ← acct 6
  let mint ← acct 7
  let vault ← acct 8
  let destination ← acct 9
  let tokenProgram ← acct 10
  let asset ← acct 11
  checkProgramOwned pool programId
  SolanaM.require ((← AccountView.dataLen pool) == SZRLean.AccountLayout.Pool.size.toUInt64)
    Err.invalidAccountData
  let innerCount ← AccountView.readDataU8 pool
    SZRLean.AccountLayout.Pool.innerPoolCountOffset.toUInt64
  SolanaM.require (innerCount <= 8) Err.invalidAccountData
  SolanaM.require (n >= 13 + innerCount.toUInt64) Err.notEnoughAccountKeys
  let hookAccounts := 13 + innerCount.toUInt64
  -- EVM `collect` emits `Collected`; `Claimed` is only for deferred claims.
  claimFeesCore owner (AccountView.keyPtr owner) hookAccounts eventCollected 0 n ixPtr ixLen
    programId
  -- EVM `collect` reverts for venues (VenueCollect): their fees leave through opcodes 16/17/28.
  -- `claimFeesCore` validated the holder record; a failure here undoes its payout.
  SolanaM.require ((← AccountView.readDataU8 holder
    SZRLean.AccountLayout.Holder.venueOffset.toUInt64) != 1) Err.invalidArgument

private def claimDeferred
    (owner : AccountView) (n : UInt64) (ixPtr : Ptr) (ixLen : UInt64)
    (programId : Ptr) : SolanaM Unit := do
  SolanaM.require (n == 8) Err.notEnoughAccountKeys
  SolanaM.require (ixLen == 1 && (← loadU8 ixPtr 0) == opClaimDeferred)
    Err.invalidInstructionData
  let global ← acct 1
  let mint ← acct 2
  let vault ← acct 3
  let destination ← acct 4
  let tokenProgram ← acct 5
  let asset ← acct 6
  let deferred ← acct 7
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  checkProgramOwned global programId
  SolanaM.require ((← AccountView.dataLen global) == SZRLean.AccountLayout.Global.size.toUInt64)
    Err.invalidAccountData
  let globalSeed ← stackAlloc 32
  CPI.zeroWords globalSeed 0 4
  checkProgramAddress global tagGlobal globalSeed 255 programId
  let isHooked ← checkPoolMintExtensions mint tokenProgram programId
  SolanaM.require (!isHooked) Err.invalidArgument
  SolanaM.require ((← AccountView.dataLen vault) >= 165 &&
    (← AccountView.dataLen destination) >= 165) Err.accountDataTooSmall
  CPI.checkTokenOr2022Prog tokenProgram
  SolanaM.require (← AccountView.isExecutable tokenProgram) Err.incorrectProgramId
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mint) (AccountView.keyPtr tokenProgram))
    Err.illegalOwner
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr vault) (AccountView.keyPtr tokenProgram))
    Err.illegalOwner
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr destination) (AccountView.keyPtr tokenProgram))
    Err.illegalOwner
  SolanaM.require (← pubkeyEq (AccountView.dataPtr vault) (AccountView.keyPtr mint))
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr vault + 32) (AccountView.keyPtr global))
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr destination) (AccountView.keyPtr mint))
    Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 vault 108) == 1 &&
    (← AccountView.readDataU8 destination 108) == 1) Err.uninitializedAccount
  let destinationOwner := AccountView.dataPtr destination + 32
  SolanaM.require (!(← pubkeyIsZero destinationOwner) &&
    !(← pubkeyEq destinationOwner (AccountView.keyPtr global))) Err.invalidArgument
  let liability ← validateAssetRecord asset mint vault tokenProgram programId
  requireAssetCovered vault liability
  checkWritable asset
  checkProgramOwned deferred programId
  SolanaM.require ((← AccountView.dataLen deferred) == SZRLean.AccountLayout.Deferred.size.toUInt64)
    Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 deferred
    SZRLean.AccountLayout.Deferred.versionOffset.toUInt64) == SZRLean.AccountLayout.version)
    Err.invalidAccountData
  let bump ← AccountView.readDataU8 deferred SZRLean.AccountLayout.Deferred.bumpOffset.toUInt64
  let seed ← stackAlloc 32
  deferredSeed owner mint seed
  checkExistingProgramAddress deferred tagDeferred seed bump programId
  SolanaM.require (← pubkeyEq (AccountView.dataPtr deferred +
    SZRLean.AccountLayout.Deferred.ownerOffset.toUInt64) (AccountView.keyPtr owner))
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr deferred +
    SZRLean.AccountLayout.Deferred.mintOffset.toUInt64) (AccountView.keyPtr mint))
    Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable deferred) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable vault) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable destination) Err.invalidAccountData
  let amount ← AccountView.readDataU64 deferred
    SZRLean.AccountLayout.Deferred.amountOffset.toUInt64
  if amount > 0 then
    SolanaM.require (amount <= liability) Err.invalidAccountData
    let decimals ← AccountView.readDataU8 mint 44
    AccountView.writeDataU64 deferred SZRLean.AccountLayout.Deferred.amountOffset.toUInt64 0
    transferFromGlobal tokenProgram vault mint destination global amount decimals
    subtractAssetLiability asset amount
    requireAssetCovered vault (← AccountView.readDataU64 asset
      SZRLean.AccountLayout.Asset.liabilityOffset.toUInt64)
    let emptyKey ← stackAlloc 32
    CPI.zeroWords emptyKey 0 4
    emitTokenEvent eventClaimed emptyKey (AccountView.keyPtr owner)
      (AccountView.keyPtr mint) (AccountView.keyPtr destination) amount 0

private def claimVenueFees
    (adapterKey : AccountView) (n : UInt64) (ixPtr : Ptr) (ixLen : UInt64)
    (programId : Ptr) : SolanaM Unit := do
  SolanaM.require (n >= 16) Err.notEnoughAccountKeys
  SolanaM.require ((← loadU8 ixPtr 0) == opClaimVenueFees) Err.invalidInstructionData
  let global ← acct 1
  let pool ← acct 2
  let shareMint ← acct 3
  let authority ← acct 4
  let shareAccount ← acct 5
  let holder ← acct 6
  let mint ← acct 7
  let vault ← acct 8
  let destination ← acct 9
  let tokenProgram ← acct 10
  let asset ← acct 11
  checkProgramOwned pool programId
  SolanaM.require ((← AccountView.dataLen pool) == SZRLean.AccountLayout.Pool.size.toUInt64)
    Err.invalidAccountData
  let innerCount ← AccountView.readDataU8 pool
    SZRLean.AccountLayout.Pool.innerPoolCountOffset.toUInt64
  SolanaM.require (innerCount <= 8) Err.invalidAccountData
  SolanaM.require (n >= 16 + innerCount.toUInt64) Err.notEnoughAccountKeys
  let afterInnerPools := 13 + innerCount.toUInt64
  let venueOwnerKey ← acct afterInnerPools
  let venueRecord ← acct (afterInnerPools + 1)
  let adapterRecord ← acct (afterInnerPools + 2)
  validateAdapterRecord adapterKey adapterRecord programId
  SolanaM.require ((← AccountView.readDataU8 adapterRecord
    SZRLean.AccountLayout.Adapter.approvedOffset.toUInt64) == 1) Err.invalidArgument
  checkProgramOwned venueRecord programId
  SolanaM.require ((← AccountView.dataLen venueRecord) ==
    SZRLean.AccountLayout.Venue.size.toUInt64) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr venueRecord +
    SZRLean.AccountLayout.Venue.ownerKeyOffset.toUInt64) (AccountView.keyPtr venueOwnerKey))
    Err.invalidAccountData
  let venueBump ← AccountView.readDataU8 venueRecord
    SZRLean.AccountLayout.Venue.bumpOffset.toUInt64
  checkExistingProgramAddress venueRecord tagVenue (AccountView.keyPtr venueOwnerKey) venueBump programId
  SolanaM.require ((← AccountView.readDataU8 venueRecord
    SZRLean.AccountLayout.Venue.isVenueOffset.toUInt64) == 1) Err.invalidArgument
  SolanaM.require ((← AccountView.readDataU64 venueRecord
    SZRLean.AccountLayout.Venue.activationSlotOffset.toUInt64) <=
    (← SZRLean.FeeAccounting.slot)) Err.invalidArgument
  SolanaM.require (← pubkeyEq (AccountView.dataPtr venueRecord +
    SZRLean.AccountLayout.Venue.adapterOffset.toUInt64) (AccountView.keyPtr adapterKey))
    Err.invalidArgument
  let hookAccounts := afterInnerPools + 3
  SolanaM.require (← pubkeyEq (AccountView.keyPtr (← acct 5)) (AccountView.keyPtr venueOwnerKey))
    Err.invalidAccountData
  claimFeesCore adapterKey (AccountView.dataPtr (← acct 5) + 32) hookAccounts eventCollected 3 n
    ixPtr ixLen programId

@[noinline] private def venueFeesToProtocol
    (caller : AccountView) (n : UInt64) (ixPtr : Ptr) (ixLen : UInt64)
    (programId : Ptr) : SolanaM Unit := do
  SolanaM.require (ixLen == 2) Err.invalidInstructionData
  SolanaM.require (n >= 10) Err.notEnoughAccountKeys
  let global ← acct 1
  let pool ← acct 2
  let shareMint ← acct 3
  let shareAccount ← acct 4
  let holder ← acct 5
  let venueOwnerKey ← acct 6
  let venueRecord ← acct 7
  let adapterRecord ← acct 8
  let shareProgram ← acct 9
  let innerPools : UInt64 := 10
  checkProgramOwned global programId
  checkProgramOwned pool programId
  checkProgramOwned holder programId
  SolanaM.require ((← AccountView.dataLen global) == SZRLean.AccountLayout.Global.size.toUInt64)
    Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 global
    SZRLean.AccountLayout.Global.versionOffset.toUInt64) == SZRLean.AccountLayout.version)
    Err.invalidAccountData
  let globalSeed ← stackAlloc 32
  CPI.zeroWords globalSeed 0 4
  SolanaM.require ((← AccountView.readDataU8 global
    SZRLean.AccountLayout.Global.bumpOffset.toUInt64) == 255) Err.invalidAccountData
  checkProgramAddress global tagGlobal globalSeed 255 programId
  SolanaM.require ((← AccountView.dataLen pool) == SZRLean.AccountLayout.Pool.size.toUInt64)
    Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 pool
    SZRLean.AccountLayout.Pool.versionOffset.toUInt64) == SZRLean.AccountLayout.version)
    Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 pool
    SZRLean.AccountLayout.Pool.startedOffset.toUInt64) == 1) Err.uninitializedAccount
  let poolId ← AccountView.readDataU64 pool SZRLean.AccountLayout.Pool.poolIdOffset.toUInt64
  let poolSeed ← stackAlloc 32
  CPI.zeroWords poolSeed 0 4
  storeU64 poolSeed 0 poolId
  let poolBump ← AccountView.readDataU8 pool
    SZRLean.AccountLayout.Pool.poolBumpOffset.toUInt64
  checkExistingProgramAddress pool tagPool poolSeed poolBump programId
  let innerCount ← AccountView.readDataU8 pool
    SZRLean.AccountLayout.Pool.innerPoolCountOffset.toUInt64
  SolanaM.require (innerCount <= 8 && n == 10 + innerCount.toUInt64)
    Err.notEnoughAccountKeys
  let feeCount ← AccountView.readDataU8 pool SZRLean.AccountLayout.Pool.feeCountOffset.toUInt64
  let tokenCount ← AccountView.readDataU8 pool
    SZRLean.AccountLayout.Pool.tokenCountOffset.toUInt64
  SolanaM.require (feeCount > 0 && feeCount <= 16 && innerCount <= tokenCount) Err.invalidAccountData
  let index := (← loadU8 ixPtr 1).toUInt64
  SolanaM.require (index < feeCount.toUInt64) Err.invalidArgument
  SolanaM.require ((← AccountView.dataLen venueRecord) ==
    SZRLean.AccountLayout.Venue.size.toUInt64) Err.invalidAccountData
  checkProgramOwned venueRecord programId
  SolanaM.require (← pubkeyEq (AccountView.dataPtr venueRecord +
    SZRLean.AccountLayout.Venue.ownerKeyOffset.toUInt64) (AccountView.keyPtr venueOwnerKey))
    Err.invalidAccountData
  let venueBump ← AccountView.readDataU8 venueRecord
    SZRLean.AccountLayout.Venue.bumpOffset.toUInt64
  checkExistingProgramAddress venueRecord tagVenue (AccountView.keyPtr venueOwnerKey) venueBump programId
  SolanaM.require ((← AccountView.readDataU8 venueRecord
    SZRLean.AccountLayout.Venue.isVenueOffset.toUInt64) == 1) Err.invalidArgument
  SolanaM.require ((← AccountView.readDataU64 venueRecord
    SZRLean.AccountLayout.Venue.activationSlotOffset.toUInt64) <=
    (← SZRLean.FeeAccounting.slot)) Err.invalidArgument
  let adapterKey := AccountView.dataPtr venueRecord +
    SZRLean.AccountLayout.Venue.adapterOffset.toUInt64
  checkProgramOwned adapterRecord programId
  SolanaM.require ((← AccountView.dataLen adapterRecord) ==
    SZRLean.AccountLayout.Adapter.size.toUInt64) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr adapterRecord +
    SZRLean.AccountLayout.Adapter.keyOffset.toUInt64) adapterKey) Err.invalidAccountData
  let adapterBump ← AccountView.readDataU8 adapterRecord
    SZRLean.AccountLayout.Adapter.bumpOffset.toUInt64
  checkExistingProgramAddress adapterRecord tagAdapter adapterKey adapterBump programId
  SolanaM.require ((← AccountView.readDataU8 adapterRecord
    SZRLean.AccountLayout.Adapter.approvedOffset.toUInt64) == 0) Err.invalidArgument
  SolanaM.require ((← AccountView.readDataU8 venueRecord
    SZRLean.AccountLayout.Venue.stakedOffset.toUInt64) == 0) Err.invalidArgument
  requireShareMintLength pool shareMint
  SolanaM.require ((← AccountView.readDataU8 shareMint 45) == 1) Err.uninitializedAccount
  SolanaM.require ((← AccountView.readDataU8 shareMint 44) == 18) Err.invalidAccountData
  SolanaM.require (← SZRLean.TransferHook.mintUsesThisHook shareMint programId)
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr shareMint) (AccountView.keyPtr shareProgram))
    Err.illegalOwner
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr shareAccount) (AccountView.keyPtr shareProgram))
    Err.illegalOwner
  checkToken2022 shareProgram
  SolanaM.require (← AccountView.isExecutable shareProgram) Err.incorrectProgramId
  SolanaM.require (← pubkeyEq (AccountView.dataPtr pool +
    SZRLean.AccountLayout.Pool.shareMintOffset.toUInt64) (AccountView.keyPtr shareMint))
    Err.invalidAccountData
  SolanaM.require ((← AccountView.dataLen shareAccount) >= 165) Err.accountDataTooSmall
  SolanaM.require (← pubkeyEq (AccountView.dataPtr shareAccount) (AccountView.keyPtr shareMint))
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.keyPtr shareAccount)
    (AccountView.keyPtr venueOwnerKey)) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 shareAccount 108) == 1) Err.uninitializedAccount
  SolanaM.require ((← AccountView.dataLen holder) == SZRLean.AccountLayout.Holder.size.toUInt64)
    Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 holder
    SZRLean.AccountLayout.Holder.versionOffset.toUInt64) == SZRLean.AccountLayout.version)
    Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 holder
    SZRLean.AccountLayout.Holder.feeCountOffset.toUInt64) == feeCount) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr holder +
    SZRLean.AccountLayout.Holder.poolKeyOffset.toUInt64) (AccountView.keyPtr pool))
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr holder +
    SZRLean.AccountLayout.Holder.tokenAccountKeyOffset.toUInt64) (AccountView.keyPtr shareAccount))
    Err.invalidAccountData
  let holderBump ← AccountView.readDataU8 holder SZRLean.AccountLayout.Holder.bumpOffset.toUInt64
  let holderSeed ← stackAlloc 32
  pubkeyCopy holderSeed (AccountView.keyPtr shareAccount)
  checkExistingProgramAddress holder tagHolder holderSeed holderBump programId
  SolanaM.require ((← AccountView.readDataU64 shareMint 36) <=
    (← AccountView.readDataU64 pool SZRLean.AccountLayout.Pool.supplyOffset.toUInt64))
    Err.invalidAccountData
  let shareBalance ← AccountView.readDataU64 shareAccount 64
  let supply ← AccountView.readDataU64 pool SZRLean.AccountLayout.Pool.supplyOffset.toUInt64
  checkWritable pool
  checkWritable holder
  let now ← SZRLean.FeeAccounting.timestamp
  SZRLean.FeeAccounting.releaseAll pool feeCount.toUInt64 now supply
  syncInnerPoolsLoop pool innerPools 0 tokenCount.toUInt64 tokenCount.toUInt64 now supply programId
  let earnedAll ← SZRLean.TransferHook.settleHolder pool holder index shareBalance
  let holderOwedOffset := SZRLean.AccountLayout.Pool.holderFeesOwedOffset index.toNat
  let holderOwed ← AccountView.readDataU64 pool holderOwedOffset.toUInt64
  let earned := if earnedAll <= holderOwed then earnedAll else holderOwed
  AccountView.writeDataU64 holder
    (SZRLean.AccountLayout.Holder.earnedOffset index.toNat).toUInt64 (earnedAll - earned)
  AccountView.writeDataU64 pool holderOwedOffset.toUInt64 (holderOwed - earned)
  let protocolOffset := SZRLean.AccountLayout.Pool.protocolOwedOffset index.toNat
  let protocolOwed ← AccountView.readDataU64 pool protocolOffset.toUInt64
  AccountView.writeDataU64 pool protocolOffset.toUInt64 (← checkedAdd64 protocolOwed earned)
  if earned > 0 then do
    -- EVM SentToProtocol(id, venue, token, amount): every fee index keeps its mint record.
    emitTokenEvent eventSentToProtocol (AccountView.keyPtr pool)
      (AccountView.keyPtr venueOwnerKey)
      (AccountView.dataPtr pool + (SZRLean.AccountLayout.Pool.tokenMintOffset index.toNat).toUInt64)
      (AccountView.dataPtr global + SZRLean.AccountLayout.Global.protocolOffset.toUInt64)
      earned index

private def payProtocol
    (payer : AccountView) (n : UInt64) (ixPtr : Ptr) (ixLen : UInt64)
    (programId : Ptr) : SolanaM Unit := do
  SolanaM.require (ixLen == 2) Err.invalidInstructionData
  let global ← acct 1
  let pool ← acct 2
  let authority ← acct 3
  let mint ← acct 4
  let vault ← acct 5
  let destination ← acct 6
  let tokenProgram ← acct 7
  let asset ← acct 8
  let mintLen ← AccountView.dataLen mint
  let isHooked ← checkPoolMintExtensions mint tokenProgram programId
  SolanaM.require (mintLen >= 82) Err.invalidAccountData
  SolanaM.require (n == if isHooked then 14 else 9) Err.notEnoughAccountKeys
  SolanaM.require ((← AccountView.dataLen vault) >= 165 &&
    (← AccountView.dataLen destination) >= 165) Err.accountDataTooSmall
  checkProgramOwned global programId
  checkProgramOwned pool programId
  checkProgramOwned authority programId
  SolanaM.require ((← AccountView.dataLen global) == SZRLean.AccountLayout.Global.size.toUInt64)
    Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 global
    SZRLean.AccountLayout.Global.versionOffset.toUInt64) == SZRLean.AccountLayout.version)
    Err.invalidAccountData
  let globalSeed ← stackAlloc 32
  CPI.zeroWords globalSeed 0 4
  SolanaM.require ((← AccountView.readDataU8 global
    SZRLean.AccountLayout.Global.bumpOffset.toUInt64) == 255) Err.invalidAccountData
  checkProgramAddress global tagGlobal globalSeed 255 programId
  SolanaM.require ((← AccountView.dataLen pool) == SZRLean.AccountLayout.Pool.size.toUInt64)
    Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 pool
    SZRLean.AccountLayout.Pool.startedOffset.toUInt64) == 1) Err.uninitializedAccount
  let index8 ← loadU8 ixPtr 1
  let index := index8.toUInt64
  -- Any fee slot: venue and staking fallbacks also book protocol debt on nested-only slots.
  let tokenCount ← AccountView.readDataU8 pool
    SZRLean.AccountLayout.Pool.feeCountOffset.toUInt64
  SolanaM.require (index < tokenCount.toUInt64) Err.invalidArgument
  let config := AccountView.dataPtr pool +
    (SZRLean.AccountLayout.Pool.tokenConfigOffset.toUInt64 +
      index * SZRLean.AccountLayout.Pool.tokenConfigSize.toUInt64)
  SolanaM.require (← pubkeyEq (AccountView.keyPtr mint) config) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.keyPtr tokenProgram) (config + 32))
    Err.incorrectProgramId
  SolanaM.require (← pubkeyEq (AccountView.keyPtr vault) (config + 64)) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr pool +
    SZRLean.AccountLayout.Pool.authorityOffset.toUInt64) (AccountView.keyPtr authority))
    Err.invalidAccountData
  let poolId ← AccountView.readDataU64 pool SZRLean.AccountLayout.Pool.poolIdOffset.toUInt64
  let poolSeed ← stackAlloc 32
  CPI.zeroWords poolSeed 0 4
  storeU64 poolSeed 0 poolId
  let poolBump ← AccountView.readDataU8 pool
    SZRLean.AccountLayout.Pool.poolBumpOffset.toUInt64
  checkExistingProgramAddress pool tagPool poolSeed poolBump programId
  SolanaM.require (← pubkeyEq (AccountView.dataPtr destination + 32)
    (AccountView.dataPtr global + SZRLean.AccountLayout.Global.protocolOffset.toUInt64))
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mint) (AccountView.keyPtr tokenProgram))
    Err.illegalOwner
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr vault) (AccountView.keyPtr tokenProgram))
    Err.illegalOwner
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr destination) (AccountView.keyPtr tokenProgram))
    Err.illegalOwner
  SolanaM.require (← pubkeyEq (AccountView.dataPtr vault) (AccountView.keyPtr mint))
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr vault + 32) (AccountView.keyPtr global))
    Err.invalidAccountData
  let assetLiability ← validateAssetRecord asset mint vault tokenProgram programId
  requireAssetCovered vault assetLiability
  SolanaM.require (← pubkeyEq (AccountView.dataPtr destination) (AccountView.keyPtr mint))
    Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 vault 108) == 1 &&
    (← AccountView.readDataU8 destination 108) == 1) Err.uninitializedAccount
  CPI.checkTokenOr2022Prog tokenProgram
  SolanaM.require (← AccountView.isExecutable tokenProgram) Err.incorrectProgramId
  SolanaM.require (← AccountView.isWritable pool) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable vault) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable asset) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable destination) Err.invalidAccountData
  let owedOffset := SZRLean.AccountLayout.Pool.protocolOwedOffset index.toNat
  let owed ← AccountView.readDataU64 pool owedOffset.toUInt64
  if owed > 0 then
    let holderOwed ← AccountView.readDataU64 pool
      (SZRLean.AccountLayout.Pool.holderFeesOwedOffset index.toNat).toUInt64
    let reserve ← AccountView.readDataU64 pool
      (SZRLean.AccountLayout.Pool.tokenReserveOffset index.toNat).toUInt64
    let pending ← AccountView.readDataU64 pool
      (SZRLean.AccountLayout.Pool.donationAmountOffset index.toNat).toUInt64
    let totalCustody ← checkedAdd64 reserve
      (← checkedAdd64 (← checkedAdd64 holderOwed owed)
        pending)
    SolanaM.require ((← AccountView.readDataU64 vault 64) >= totalCustody)
      Err.invalidAccountData
    AccountView.writeDataU64 pool owedOffset.toUInt64 0
    let decimals ← rawLoadU8 (config + 104)
    if isHooked then
      SolanaM.require (← SZRLean.TransferHook.mintUsesThisHook mint programId)
        Err.invalidAccountData
      let innerPool ← acct 9
      let sourceHolder ← acct 10
      let destinationHolder ← acct 11
      let validation ← acct 12
      let hookProgram ← acct 13
      let now ← SZRLean.FeeAccounting.timestamp
      let supply ← AccountView.readDataU64 pool SZRLean.AccountLayout.Pool.supplyOffset.toUInt64
      syncInnerPool pool innerPool index now supply programId
      transferFromGlobalWithShareHook tokenProgram vault mint destination global innerPool
        sourceHolder destinationHolder validation hookProgram
        owed decimals programId
    else
      transferFromGlobal tokenProgram vault mint destination global owed decimals
    subtractAssetLiability asset owed
    requireAssetCovered vault (← AccountView.readDataU64 asset
      SZRLean.AccountLayout.Asset.liabilityOffset.toUInt64)
    emitTokenEvent eventProtocolPaid (AccountView.keyPtr pool)
      (AccountView.dataPtr global + SZRLean.AccountLayout.Global.protocolOffset.toUInt64)
      (AccountView.keyPtr mint) (AccountView.keyPtr destination) owed 0

private def validateSwapGlobal (global : AccountView) (programId : Ptr) : SolanaM Unit := do
  checkProgramOwned global programId
  SolanaM.require ((← AccountView.dataLen global) == SZRLean.AccountLayout.Global.size.toUInt64)
    Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 global
    SZRLean.AccountLayout.Global.versionOffset.toUInt64) == SZRLean.AccountLayout.version)
    Err.invalidAccountData
  let globalSeed ← stackAlloc 32
  CPI.zeroWords globalSeed 0 4
  SolanaM.require ((← AccountView.readDataU8 global
    SZRLean.AccountLayout.Global.bumpOffset.toUInt64) == 255) Err.invalidAccountData
  checkProgramAddress global tagGlobal globalSeed 255 programId

/-- `validateSwapPool` minus the Global checks, for callers that already validated Global. -/
private def validateSwapPoolOnly
    (global pool authority : AccountView) (programId : Ptr) : SolanaM Unit := do
  checkProgramOwned pool programId
  checkProgramOwned authority programId
  SolanaM.require ((← AccountView.dataLen pool) == SZRLean.AccountLayout.Pool.size.toUInt64)
    Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 pool
    SZRLean.AccountLayout.Pool.versionOffset.toUInt64) == SZRLean.AccountLayout.version)
    Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 pool
    SZRLean.AccountLayout.Pool.startedOffset.toUInt64) == 1) Err.uninitializedAccount
  let poolId ← AccountView.readDataU64 pool SZRLean.AccountLayout.Pool.poolIdOffset.toUInt64
  let poolSeed ← stackAlloc 32
  CPI.zeroWords poolSeed 0 4
  storeU64 poolSeed 0 poolId
  let poolBump ← AccountView.readDataU8 pool
    SZRLean.AccountLayout.Pool.poolBumpOffset.toUInt64
  checkExistingProgramAddress pool tagPool poolSeed poolBump programId
  SolanaM.require (← pubkeyEq (AccountView.dataPtr pool +
    SZRLean.AccountLayout.Pool.authorityOffset.toUInt64) (AccountView.keyPtr authority))
    Err.invalidAccountData

private def validateSwapPool
    (global pool authority : AccountView) (programId : Ptr) : SolanaM Unit := do
  validateSwapGlobal global programId
  validateSwapPoolOnly global pool authority programId

private def accrueSwapFees
    (pool : AccountView) (index fee holderFee protocolCut supply : UInt64) : SolanaM Unit := do
  let holderOffset := SZRLean.AccountLayout.Pool.holderFeesOwedOffset index.toNat
  let protocolOffset := SZRLean.AccountLayout.Pool.protocolOwedOffset index.toNat
  let oldHolder ← AccountView.readDataU64 pool holderOffset.toUInt64
  let oldProtocol ← AccountView.readDataU64 pool protocolOffset.toUInt64
  AccountView.writeDataU64 pool holderOffset.toUInt64 (← checkedAdd64 oldHolder holderFee)
  AccountView.writeDataU64 pool protocolOffset.toUInt64 (← checkedAdd64 oldProtocol protocolCut)
  if holderFee > 0 then
    SolanaM.require (supply > 0 && protocolCut + holderFee == fee) Err.invalidAccountData
    let delta ← stackAlloc 32
    SZRLean.U256.mulQ128DivInto holderFee supply delta
    let fpsOffset := SZRLean.AccountLayout.Pool.feesPerShareOffset.toUInt64 + index * 32
    let current0 ← AccountView.readDataU64 pool fpsOffset
    let current1 ← AccountView.readDataU64 pool (fpsOffset + 8)
    let current2 ← AccountView.readDataU64 pool (fpsOffset + 16)
    let current3 ← AccountView.readDataU64 pool (fpsOffset + 24)
    let delta0 ← rawLoadU64 delta
    let delta1 ← rawLoadU64 (delta + 8)
    let delta2 ← rawLoadU64 (delta + 16)
    let delta3 ← rawLoadU64 (delta + 24)
    let next0a := current0 + delta0
    let carry0a : UInt64 := if next0a < current0 then 1 else 0
    let next0 := next0a
    let next1a := current1 + delta1
    let carry1a : UInt64 := if next1a < current1 then 1 else 0
    let next1 := next1a + carry0a
    let carry1b : UInt64 := if next1 < next1a then 1 else 0
    let carry1 : UInt64 := if carry1a == 1 || carry1b == 1 then 1 else 0
    let next2a := current2 + delta2
    let carry2a : UInt64 := if next2a < current2 then 1 else 0
    let next2 := next2a + carry1
    let carry2b : UInt64 := if next2 < next2a then 1 else 0
    let carry2 : UInt64 := if carry2a == 1 || carry2b == 1 then 1 else 0
    let next3a := current3 + delta3
    let carry3a : UInt64 := if next3a < current3 then 1 else 0
    let next3 := next3a + carry2
    let carry3b : UInt64 := if next3 < next3a then 1 else 0
    let carry3 : UInt64 := if carry3a == 1 || carry3b == 1 then 1 else 0
    SolanaM.require (carry3 == 0) Err.arithmeticOverflow
    AccountView.writeDataU64 pool fpsOffset next0
    AccountView.writeDataU64 pool (fpsOffset + 8) next1
    AccountView.writeDataU64 pool (fpsOffset + 16) next2
    AccountView.writeDataU64 pool (fpsOffset + 24) next3

private def clockTimestamp : SolanaM UInt64 := do
  let clock ← stackAlloc 40
  SolanaM.require ((← getClock clock) == 0) Err.invalidAccountData
  loadU64 clock 32

private def releaseDonation
    (pool : AccountView) (index now supply : UInt64) : SolanaM Unit := do
  let amountOffset := SZRLean.AccountLayout.Pool.donationAmountOffset index.toNat
  let amount ← AccountView.readDataU64 pool amountOffset.toUInt64
  if amount == 0 then return
  let last ← AccountView.readDataU64 pool
    (SZRLean.AccountLayout.Pool.donationLastOffset index.toNat).toUInt64
  let releaseEnd ← AccountView.readDataU64 pool
    (SZRLean.AccountLayout.Pool.donationEndOffset index.toNat).toUInt64
  SolanaM.require (now >= last && releaseEnd > last) Err.invalidAccountData
  let due ← if now >= releaseEnd then pure amount else
    SZRLean.U256.mulDiv64 amount (now - last) (releaseEnd - last)
  if due == 0 then return
  AccountView.writeDataU64 pool amountOffset.toUInt64 (amount - due)
  AccountView.writeDataU64 pool
    (SZRLean.AccountLayout.Pool.donationLastOffset index.toNat).toUInt64 now
  accrueSwapFees pool index due due 0 supply

private def releaseDonations
    (pool : AccountView) (count index fuel now supply : UInt64) : SolanaM Unit := do
  if h : fuel = 0 then return
  if index >= count then return
  releaseDonation pool index now supply
  releaseDonations pool count (index + 1) (fuel - 1) now supply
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

private def donate
    (donor : AccountView) (n : UInt64) (ixPtr : Ptr) (ixLen : UInt64)
    (programId : Ptr) : SolanaM Unit := do
  SolanaM.require (ixLen == 10) Err.invalidInstructionData
  let global ← acct 1
  let pool ← acct 2
  let authority ← acct 3
  let mint ← acct 4
  let vault ← acct 5
  let source ← acct 6
  let tokenProgram ← acct 7
  let asset ← acct 8
  let mintLen ← AccountView.dataLen mint
  let isHooked ← checkPoolMintExtensions mint tokenProgram programId
  SolanaM.require (mintLen >= 82) Err.invalidAccountData
  SolanaM.require (n == if isHooked then 14 else 9) Err.notEnoughAccountKeys
  SolanaM.require (← AccountView.isSigner donor) Err.missingRequiredSignature
  validateSwapPool global pool authority programId
  SolanaM.require (← AccountView.isWritable pool) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable vault) Err.invalidAccountData
  let index := (← loadU8 ixPtr 1).toUInt64
  let amount ← loadU64 ixPtr 2
  let count ← AccountView.readDataU8 pool
    SZRLean.AccountLayout.Pool.tokenCountOffset.toUInt64
  SolanaM.require (index < count.toUInt64 && amount > 0) Err.invalidArgument
  let config := AccountView.dataPtr pool + SZRLean.AccountLayout.Pool.tokenConfigOffset.toUInt64 +
    index * SZRLean.AccountLayout.Pool.tokenConfigSize.toUInt64
  SolanaM.require (← pubkeyEq (AccountView.keyPtr mint) config) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.keyPtr tokenProgram) (config + 32))
    Err.incorrectProgramId
  SolanaM.require (← pubkeyEq (AccountView.keyPtr vault) (config + 64)) Err.invalidAccountData
  CPI.checkTokenOr2022Prog tokenProgram
  SolanaM.require (← AccountView.isExecutable tokenProgram) Err.incorrectProgramId
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mint) (AccountView.keyPtr tokenProgram))
    Err.illegalOwner
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr vault) (AccountView.keyPtr tokenProgram))
    Err.illegalOwner
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr source) (AccountView.keyPtr tokenProgram))
    Err.illegalOwner
  SolanaM.require (← pubkeyEq (AccountView.dataPtr vault) (AccountView.keyPtr mint))
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr vault + 32) (AccountView.keyPtr global))
    Err.invalidAccountData
  let assetLiability ← validateAssetRecord asset mint vault tokenProgram programId
  requireAssetCovered vault assetLiability
  SolanaM.require (← pubkeyEq (AccountView.dataPtr source) (AccountView.keyPtr mint))
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr source + 32) (AccountView.keyPtr donor))
    Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 vault 108) == 1 &&
    (← AccountView.readDataU8 source 108) == 1) Err.uninitializedAccount
  SolanaM.require (← AccountView.isWritable source) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable asset) Err.invalidAccountData
  let reserve ← AccountView.readDataU64 pool
    (SZRLean.AccountLayout.Pool.tokenReserveOffset index.toNat).toUInt64
  let holderOwed ← AccountView.readDataU64 pool
    (SZRLean.AccountLayout.Pool.holderFeesOwedOffset index.toNat).toUInt64
  let protocolOwed ← AccountView.readDataU64 pool
    (SZRLean.AccountLayout.Pool.protocolOwedOffset index.toNat).toUInt64
  let outstanding ← AccountView.readDataU64 pool
    (SZRLean.AccountLayout.Pool.donationAmountOffset index.toNat).toUInt64
  let custody ← checkedAdd64 reserve (← checkedAdd64 holderOwed
    (← checkedAdd64 protocolOwed outstanding))
  SolanaM.require ((← AccountView.readDataU64 vault 64) >= custody) Err.invalidAccountData
  let now ← SZRLean.FeeAccounting.timestamp
  let supply ← AccountView.readDataU64 pool SZRLean.AccountLayout.Pool.supplyOffset.toUInt64
  let innerPool ← if isHooked then do
      SolanaM.require (← SZRLean.TransferHook.mintUsesThisHook mint programId)
        Err.invalidAccountData
      let innerPool ← acct 9
      syncInnerPool pool innerPool index now supply programId
      pure innerPool
    else pure asset
  SZRLean.FeeAccounting.release pool index now supply
  let current ← AccountView.readDataU64 pool
    (SZRLean.AccountLayout.Pool.donationAmountOffset index.toNat).toUInt64
  let releaseEnd ← AccountView.readDataU64 pool
    (SZRLean.AccountLayout.Pool.donationEndOffset index.toNat).toUInt64
  let cut ← SZRLean.U256.mulDiv64 amount 3_000 10_000
  let added := amount - cut
  let total ← checkedAdd64 current added
  let duration ← if current == 0 then pure 86_400 else do
    let left := if releaseEnd > now then releaseEnd - now else 0
    SolanaM.require (left <= 86_400) Err.invalidAccountData
    let extra ← SZRLean.U256.mulDiv64 added (86_400 - left) total
    checkedAdd64 left extra
  SolanaM.require (duration > 0) Err.invalidArgument
  let newEnd ← checkedAdd64 now duration
  let decimals ← rawLoadU8 (config + 104)
  -- EVM _pullToken: balance after == before + amount. The vault is shared by every pool listing
  -- this mint (and holds deferred exits), so it is compared with itself, not this pool's books.
  let vaultBefore ← AccountView.readDataU64 vault 64
  if isHooked then
    let sourceHolder ← acct 10
    let destinationHolder ← acct 11
    let validation ← acct 12
    let hookProgram ← acct 13
    transferCheckedWithShareHook tokenProgram source mint vault donor global innerPool sourceHolder
      destinationHolder validation hookProgram amount decimals
      programId 0
  else
    CPI.tokenTransferChecked tokenProgram source mint vault donor amount decimals
  addAssetLiability asset amount
  requireAssetCovered vault (← AccountView.readDataU64 asset
    SZRLean.AccountLayout.Asset.liabilityOffset.toUInt64)
  AccountView.writeDataU64 pool
    (SZRLean.AccountLayout.Pool.protocolOwedOffset index.toNat).toUInt64
    (← checkedAdd64 protocolOwed cut)
  AccountView.writeDataU64 pool
    (SZRLean.AccountLayout.Pool.donationAmountOffset index.toNat).toUInt64 total
  AccountView.writeDataU64 pool
    (SZRLean.AccountLayout.Pool.donationLastOffset index.toNat).toUInt64 now
  AccountView.writeDataU64 pool
    (SZRLean.AccountLayout.Pool.donationEndOffset index.toNat).toUInt64 newEnd
  SolanaM.require ((← AccountView.readDataU64 vault 64) ==
    (← checkedAdd64 vaultBefore amount)) Err.invalidAccountData
  let emptyKey ← stackAlloc 32
  CPI.zeroWords emptyKey 0 4
  emitTokenEvent eventDonated (AccountView.keyPtr pool) (AccountView.keyPtr donor)
    (AccountView.keyPtr mint) emptyKey amount cut

private def routeNetSlot
    (buffer : Ptr) (mint : AccountView) (index fuel : UInt64) : SolanaM Ptr := do
  if h : fuel = 0 then
    SolanaM.require false Err.invalidArgument
    return buffer
  let count ← rawLoadU64 buffer
  if index >= count then
    SolanaM.require (count < 16) Err.invalidArgument
    let slot := buffer + 8 + count * 184
    storeU64 slot 0 mint
    CPI.zeroWords (slot + 8) 0 22
    storeU64 buffer 0 (count + 1)
    return slot
  let slot := buffer + 8 + index * 184
  let storedMint : AccountView ← rawLoadU64 slot
  -- The account table gives one record per key, so equal keys are equal record pointers.
  if storedMint == mint then return slot
  routeNetSlot buffer mint (index + 1) (fuel - 1)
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

private def recordRouteDelta
    (buffer mint vault source destination tokenProgram asset : AccountView)
    (amount : UInt64) (isInput : Bool) : SolanaM Unit := do
  let slot ← routeNetSlot buffer mint 0 16
  let storedVault ← rawLoadU64 (slot + 8)
  if storedVault != 0 then
    SolanaM.require (storedVault == vault) Err.invalidAccountData
  let storedProgram ← rawLoadU64 (slot + 32)
  if storedProgram != 0 then
    SolanaM.require (storedProgram == tokenProgram) Err.incorrectProgramId
  storeU64 slot 8 vault
  storeU64 slot 32 tokenProgram
  let storedAsset ← rawLoadU64 (slot + 40)
  if storedAsset != 0 then
    SolanaM.require (storedAsset == asset) Err.invalidAccountData
  storeU64 slot 40 asset
  if isInput then
    let storedSource ← rawLoadU64 (slot + 16)
    if storedSource != 0 then
      SolanaM.require (storedSource == source) Err.invalidAccountData
    storeU64 slot 16 source
    let low ← rawLoadU64 (slot + 48)
    let high ← rawLoadU64 (slot + 56)
    let nextLow := low + amount
    let carry := if nextLow < low then 1 else 0
    let nextHigh ← checkedAdd64 high carry
    storeU64 slot 48 nextLow
    storeU64 slot 56 nextHigh
  else
    let storedDestination ← rawLoadU64 (slot + 24)
    if storedDestination != 0 then
      SolanaM.require (storedDestination == destination) Err.invalidAccountData
    storeU64 slot 24 destination
    let low ← rawLoadU64 (slot + 64)
    let high ← rawLoadU64 (slot + 72)
    let nextLow := low + amount
    let carry := if nextLow < low then 1 else 0
    let nextHigh ← checkedAdd64 high carry
    storeU64 slot 64 nextLow
    storeU64 slot 72 nextHigh

/-- The liability of a route step's asset record. A mint already netted in this route with the
same vault, token program and asset records was validated by an earlier step (slots are written
only after `validateAssetRecord` passed, and nothing it checks changes during the steps), so the
PDA hash runs once per mint instead of once per step. -/
private def routeAssetLiability
    (buffer : Ptr) (asset mint vault tokenProgram : AccountView) (index fuel : UInt64)
    (programId : Ptr) : SolanaM UInt64 := do
  if h : fuel = 0 then return ← validateAssetRecord asset mint vault tokenProgram programId
  if index >= (← rawLoadU64 buffer) then
    return ← validateAssetRecord asset mint vault tokenProgram programId
  let slot := buffer + 8 + index * 184
  if (← rawLoadU64 slot) == mint then
    if (← rawLoadU64 (slot + 8)) == vault && (← rawLoadU64 (slot + 32)) == tokenProgram &&
        (← rawLoadU64 (slot + 40)) == asset then
      return ← AccountView.readDataU64 asset SZRLean.AccountLayout.Asset.liabilityOffset.toUInt64
    return ← validateAssetRecord asset mint vault tokenProgram programId
  routeAssetLiability buffer asset mint vault tokenProgram (index + 1) (fuel - 1) programId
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

private def ensureRouteHookBundle
    (buffer : Ptr) (pool mint : AccountView) (index : UInt64) (hookState : Ptr)
    (now supply : UInt64) (programId : Ptr) : SolanaM Ptr := do
  let slot ← routeNetSlot buffer mint 0 16
  let storedInner ← rawLoadU64 (slot + 80)
  if storedInner != 0 then
    let innerPool : AccountView ← rawLoadU64 (slot + 80)
    syncInnerPool pool innerPool index now supply programId
    return slot + 80
  let hookRemaining ← loadU64 hookState 8
  SolanaM.require (hookRemaining >= 6) Err.notEnoughAccountKeys
  let h ← loadU64 hookState 0
  let innerPool ← acct h
  let traderHolder ← acct (h + 1)
  let recipientHolder ← acct (h + 2)
  let globalHolder ← acct (h + 3)
  let validation ← acct (h + 4)
  let hookProgram ← acct (h + 5)
  let next := h + 6
  SolanaM.require (← SZRLean.TransferHook.mintUsesThisHook mint programId)
    Err.invalidAccountData
  storeU64 slot 80 innerPool
  storeU64 slot 88 traderHolder
  storeU64 slot 96 recipientHolder
  storeU64 slot 104 globalHolder
  storeU64 slot 112 validation
  storeU64 slot 120 hookProgram
  storeU64 hookState 0 next
  storeU64 hookState 8 (hookRemaining - 6)
  syncInnerPool pool innerPool index now supply programId
  return slot + 80

/-- Each route step has 12 fixed accounts starting at account index `firstPool`. -/
private def routeStepPool (firstPool stepIndex : UInt64) : SolanaM AccountView :=
  acct (firstPool + stepIndex * 12)

private def checkRoutePriorSteps
    (firstPool : UInt64) (currentPool : AccountView) (ixPtr : Ptr)
    (currentIndex priorIndex fuel : UInt64) : SolanaM Unit := do
  if h : fuel = 0 then return ()
  if priorIndex >= currentIndex then return ()
  let priorPool ← routeStepPool firstPool priorIndex
  SolanaM.require ((← AccountView.dataLen priorPool) == SZRLean.AccountLayout.Pool.size.toUInt64)
    Err.invalidAccountData
  let dataOffset := 10 + priorIndex * 28
  let indexIn := (← loadU8 ixPtr (dataOffset + 8)).toUInt64
  let indexOut := (← loadU8 ixPtr (dataOffset + 9)).toUInt64
  let tokenCount ← AccountView.readDataU8 priorPool
    SZRLean.AccountLayout.Pool.tokenCountOffset.toUInt64
  SolanaM.require (indexIn < tokenCount.toUInt64 && indexOut < tokenCount.toUInt64 &&
    indexIn != indexOut) Err.invalidArgument
  let currentKey := AccountView.keyPtr currentPool
  SolanaM.require (!(← pubkeyEq (AccountView.dataPtr priorPool +
    (SZRLean.AccountLayout.Pool.innerPoolKeyOffset indexIn.toNat).toUInt64) currentKey) &&
    !(← pubkeyEq (AccountView.dataPtr priorPool +
      (SZRLean.AccountLayout.Pool.innerPoolKeyOffset indexOut.toNat).toUInt64) currentKey))
    Err.invalidArgument
  checkRoutePriorSteps firstPool currentPool ixPtr currentIndex (priorIndex + 1) (fuel - 1)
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

private def validateRouteInnerOrder
    (global : AccountView) (firstPool : UInt64) (ixPtr : Ptr)
    (callbackCountState : Ptr) (stepIndex stepCount fuel : UInt64)
    (programId : Ptr) : SolanaM Unit := do
  if h : fuel = 0 then return ()
  if stepIndex >= stepCount then return ()
  let base := firstPool + stepIndex * 12
  let pool ← acct base
  let authority ← acct (base + 1)
  let mintIn ← acct (base + 2)
  let mintOut ← acct (base + 7)
  if stepIndex == 0 then validateSwapGlobal global programId
  validateSwapPoolOnly global pool authority programId
  let dataOffset := 10 + stepIndex * 28
  SolanaM.require ((← loadU64 ixPtr dataOffset) ==
    (← AccountView.readDataU64 pool SZRLean.AccountLayout.Pool.poolIdOffset.toUInt64))
    Err.invalidAccountData
  let indexIn := (← loadU8 ixPtr (dataOffset + 8)).toUInt64
  let indexOut := (← loadU8 ixPtr (dataOffset + 9)).toUInt64
  let tokenCount ← AccountView.readDataU8 pool
    SZRLean.AccountLayout.Pool.tokenCountOffset.toUInt64
  SolanaM.require (indexIn < tokenCount.toUInt64 && indexOut < tokenCount.toUInt64 &&
    indexIn != indexOut) Err.invalidArgument
  let configIn := AccountView.dataPtr pool + SZRLean.AccountLayout.Pool.tokenConfigOffset.toUInt64 +
    indexIn * SZRLean.AccountLayout.Pool.tokenConfigSize.toUInt64
  let configOut := AccountView.dataPtr pool + SZRLean.AccountLayout.Pool.tokenConfigOffset.toUInt64 +
    indexOut * SZRLean.AccountLayout.Pool.tokenConfigSize.toUInt64
  SolanaM.require (← pubkeyEq (AccountView.keyPtr mintIn) configIn) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.keyPtr mintOut) configOut) Err.invalidAccountData
  let exactTag ← loadU8 ixPtr (dataOffset + 10)
  SolanaM.require (exactTag <= 1) Err.invalidInstructionData
  let encodedAmount ← loadU64 ixPtr (dataOffset + 11)
  if encodedAmount == 0xFFFFFFFFFFFFFFFF then do
    SolanaM.require (stepIndex > 0 && exactTag == 1) Err.invalidInstructionData
    let priorMintOut ← acct (firstPool + (stepIndex - 1) * 12 + 7)
    SolanaM.require (← pubkeyEq (AccountView.keyPtr mintIn) (AccountView.keyPtr priorMintOut))
      Err.invalidArgument
  let hookFlags ← AccountView.readDataU8 pool
    SZRLean.AccountLayout.Pool.hookFlagsOffset.toUInt64
  SolanaM.require (hookFlags <= 3) Err.invalidAccountData
  let extraCount := (← loadU8 ixPtr (dataOffset + 27)).toUInt64
  SolanaM.require (extraCount <= maxPoolHookExtras && (hookFlags != 0 || extraCount == 0))
    Err.invalidInstructionData
  checkRoutePriorSteps firstPool pool ixPtr stepIndex 0 stepIndex
  let previousCount ← rawLoadU64 callbackCountState
  storeU64 callbackCountState 0
    (previousCount + if hookFlags == 0 then 0 else 1 + extraCount)
  if (hookFlags &&& 1) != 0 then
    let beforeCount ← rawLoadU64 (callbackCountState + 8)
    storeU64 callbackCountState 8 (beforeCount + 1)
  if (hookFlags &&& 2) != 0 then
    let afterCount ← rawLoadU64 (callbackCountState + 16)
    storeU64 callbackCountState 16 (afterCount + 1)
  validateRouteInnerOrder global firstPool ixPtr callbackCountState
    (stepIndex + 1) stepCount (fuel - 1) programId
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

private def emitSwapEvent
    (pool trader mintIn mintOut : AccountView)
    (amountIn amountOut feePaid : UInt64) : SolanaM Unit := do
  let payload ← rawStackAlloc 168
  rawStoreU32 payload eventMagic
  rawStoreU32 (payload + 4) eventVersion
  rawStoreU32 (payload + 8) eventSwap
  rawStoreU32 (payload + 12) 0
  sysMemcpy (payload + 16) (AccountView.keyPtr pool) 32
  sysMemcpy (payload + 48) (AccountView.keyPtr trader) 32
  sysMemcpy (payload + 80) (AccountView.keyPtr mintIn) 32
  sysMemcpy (payload + 112) (AccountView.keyPtr mintOut) 32
  rawStoreU64 (payload + 144) amountIn
  rawStoreU64 (payload + 152) amountOut
  rawStoreU64 (payload + 160) feePaid
  let fields ← rawStackAlloc 16
  rawStoreU64 fields payload
  rawStoreU64 (fields + 8) 168
  LeanSVM.logData fields 1

private def swapOne
    (trader global pool authority mintIn vaultIn assetIn sourceIn programIn mintOut vaultOut
      assetOut destinationOut programOut : AccountView) (recipientOwner : Ptr)
    (exactIn : Bool) (indexIn indexOut amount limit : UInt64)
    (netBuffer hookState resultBuffer : Ptr) (stepIndex : UInt64)
    (programId : Ptr) : SolanaM UInt64 := do
  -- `validateRouteInnerOrder` validated global, pool and authority for every step.
  SolanaM.require (indexIn != indexOut) Err.invalidArgument
  let tokenCount ← AccountView.readDataU8 pool
    SZRLean.AccountLayout.Pool.tokenCountOffset.toUInt64
  SolanaM.require (indexIn < tokenCount.toUInt64 && indexOut < tokenCount.toUInt64)
    Err.invalidArgument
  SolanaM.require (← AccountView.isWritable pool) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable vaultIn) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable assetIn) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable sourceIn) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable vaultOut) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable assetOut) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable destinationOut) Err.invalidAccountData
  -- Read once per route by `executeRoute`.
  let now ← rawLoadU64 (netBuffer + 2952)
  let supply ← AccountView.readDataU64 pool SZRLean.AccountLayout.Pool.supplyOffset.toUInt64
  let mintInLen ← AccountView.dataLen mintIn
  let mintOutLen ← AccountView.dataLen mintOut
  let inputHook ← checkPoolMintExtensions mintIn programIn programId
  let outputHook ← checkPoolMintExtensions mintOut programOut programId
  SolanaM.require (mintInLen >= 82 && mintOutLen >= 82) Err.invalidAccountData
  SZRLean.FeeAccounting.release pool indexIn now supply
  SZRLean.FeeAccounting.release pool indexOut now supply
  if inputHook then
    let _ ← ensureRouteHookBundle netBuffer pool mintIn indexIn hookState now supply programId
    pure ()
  if outputHook then
    let _ ← ensureRouteHookBundle netBuffer pool mintOut indexOut hookState now supply programId
    pure ()
  let configIn := AccountView.dataPtr pool + SZRLean.AccountLayout.Pool.tokenConfigOffset.toUInt64 +
    indexIn * SZRLean.AccountLayout.Pool.tokenConfigSize.toUInt64
  let configOut := AccountView.dataPtr pool + SZRLean.AccountLayout.Pool.tokenConfigOffset.toUInt64 +
    indexOut * SZRLean.AccountLayout.Pool.tokenConfigSize.toUInt64
  SolanaM.require (← pubkeyEq (AccountView.keyPtr mintIn) configIn) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.keyPtr programIn) (configIn + 32))
    Err.incorrectProgramId
  SolanaM.require (← pubkeyEq (AccountView.keyPtr vaultIn) (configIn + 64)) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.keyPtr mintOut) configOut) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.keyPtr programOut) (configOut + 32))
    Err.incorrectProgramId
  SolanaM.require (← pubkeyEq (AccountView.keyPtr vaultOut) (configOut + 64)) Err.invalidAccountData
  CPI.checkTokenOr2022Prog programIn
  CPI.checkTokenOr2022Prog programOut
  SolanaM.require (← AccountView.isExecutable programIn) Err.incorrectProgramId
  SolanaM.require (← AccountView.isExecutable programOut) Err.incorrectProgramId
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mintIn) (AccountView.keyPtr programIn))
    Err.illegalOwner
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mintOut) (AccountView.keyPtr programOut))
    Err.illegalOwner
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr vaultIn) (AccountView.keyPtr programIn))
    Err.illegalOwner
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr vaultOut) (AccountView.keyPtr programOut))
    Err.illegalOwner
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr sourceIn) (AccountView.keyPtr programIn))
    Err.illegalOwner
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr destinationOut) (AccountView.keyPtr programOut))
    Err.illegalOwner
  SolanaM.require ((← AccountView.readDataU8 mintIn 45) == 1 &&
    (← AccountView.readDataU8 mintOut 45) == 1) Err.uninitializedAccount
  SolanaM.require ((← AccountView.dataLen vaultIn) >= 165 &&
    (← AccountView.dataLen sourceIn) >= 165 && (← AccountView.dataLen vaultOut) >= 165 &&
    (← AccountView.dataLen destinationOut) >= 165) Err.accountDataTooSmall
  SolanaM.require (← pubkeyEq (AccountView.dataPtr vaultIn) (AccountView.keyPtr mintIn))
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr vaultIn + 32) (AccountView.keyPtr global))
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr sourceIn) (AccountView.keyPtr mintIn))
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr sourceIn + 32) (AccountView.keyPtr trader))
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr vaultOut) (AccountView.keyPtr mintOut))
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr vaultOut + 32) (AccountView.keyPtr global))
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr destinationOut) (AccountView.keyPtr mintOut))
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr destinationOut + 32) recipientOwner)
    Err.invalidAccountData
  SolanaM.require (!(← pubkeyEq recipientOwner (AccountView.keyPtr global))) Err.invalidArgument
  SolanaM.require ((← AccountView.readDataU8 vaultIn 108) == 1 &&
    (← AccountView.readDataU8 sourceIn 108) == 1 && (← AccountView.readDataU8 vaultOut 108) == 1 &&
    (← AccountView.readDataU8 destinationOut 108) == 1) Err.uninitializedAccount
  let liabilityIn ← routeAssetLiability netBuffer assetIn mintIn vaultIn programIn 0 16 programId
  let liabilityOut ← routeAssetLiability netBuffer assetOut mintOut vaultOut programOut 0 16 programId
  requireAssetCovered vaultIn liabilityIn
  requireAssetCovered vaultOut liabilityOut
  let reserveInOffset := SZRLean.AccountLayout.Pool.tokenReserveOffset indexIn.toNat
  let reserveOutOffset := SZRLean.AccountLayout.Pool.tokenReserveOffset indexOut.toNat
  let reserveIn ← AccountView.readDataU64 pool reserveInOffset.toUInt64
  let reserveOut ← AccountView.readDataU64 pool reserveOutOffset.toUInt64
  let weightIn ← AccountView.readDataU64 pool
    (SZRLean.AccountLayout.Pool.tokenWeightOffset indexIn.toNat).toUInt64
  let weightOut ← AccountView.readDataU64 pool
    (SZRLean.AccountLayout.Pool.tokenWeightOffset indexOut.toNat).toUInt64
  let scaleIn ← AccountView.readDataU8 pool
    (SZRLean.AccountLayout.Pool.tokenScaleExpOffset indexIn.toNat).toUInt64
  let scaleOut ← AccountView.readDataU8 pool
    (SZRLean.AccountLayout.Pool.tokenScaleExpOffset indexOut.toNat).toUInt64
  let fee ← AccountView.readDataU64 pool SZRLean.AccountLayout.Pool.swapFeeOffset.toUInt64
  let quote ← stackAlloc 24
  if exactIn then
    SZRLean.BoundedIndexMath.exactIn reserveIn reserveOut amount fee weightIn weightOut
      scaleIn scaleOut quote
  else
    SZRLean.BoundedIndexMath.exactOut reserveIn reserveOut amount fee weightIn weightOut
      scaleIn scaleOut quote
  let amountIn ← rawLoadU64 quote
  let amountOut ← rawLoadU64 (quote + 8)
  let paidFee ← rawLoadU64 (quote + 16)
  let unreleased ← AccountView.readDataU64 pool
    (SZRLean.AccountLayout.Pool.donationAmountOffset indexIn.toNat).toUInt64
  checkSwapInputCapacity pool indexIn amountIn unreleased
  storeU64 resultBuffer (stepIndex * 16) amountIn
  storeU64 resultBuffer (stepIndex * 16 + 8) amountOut
  if exactIn then SolanaM.require (amountOut >= limit) Err.invalidArgument
  else SolanaM.require (amountIn <= limit) Err.invalidArgument
  let reserveInNext ← checkedAdd64 reserveIn (amountIn - paidFee)
  let reserveOutNext := reserveOut - amountOut
  SZRLean.OutflowAccounting.touch pool indexIn reserveIn now supply
  SZRLean.OutflowAccounting.touch pool indexOut reserveOut now supply
  SZRLean.OutflowAccounting.check pool indexOut reserveOutNext supply
  let protocolCut ← SZRLean.U256.mulDiv64 paidFee 1_500 10_000
  let holderFee := paidFee - protocolCut
  recordRouteDelta netBuffer mintIn vaultIn sourceIn destinationOut programIn assetIn amountIn true
  recordRouteDelta netBuffer mintOut vaultOut sourceIn destinationOut programOut assetOut amountOut false
  AccountView.writeDataU64 pool reserveInOffset.toUInt64 reserveInNext
  AccountView.writeDataU64 pool reserveOutOffset.toUInt64 reserveOutNext
  SZRLean.FeeAccounting.accrue pool indexIn paidFee holderFee protocolCut supply
  if holderFee > 0 then bumpFeeEpoch pool
  emitSwapEvent pool trader mintIn mintOut amountIn amountOut paidFee
  return amountOut

private def settleRouteNet
    (buffer trader recipient global : AccountView) (index fuel : UInt64) (pulls : Bool)
    (programId : Ptr) :
    SolanaM Unit := do
  if h : fuel = 0 then return ()
  let count ← rawLoadU64 buffer
  if index >= count then return ()
  let slot := buffer + 8 + index * 184
  let mint : AccountView ← rawLoadU64 slot
  let vault : AccountView ← rawLoadU64 (slot + 8)
  let source : AccountView ← rawLoadU64 (slot + 16)
  let destination : AccountView ← rawLoadU64 (slot + 24)
  let tokenProgram : AccountView ← rawLoadU64 (slot + 32)
  let asset : AccountView ← rawLoadU64 (slot + 40)
  let positiveLow ← rawLoadU64 (slot + 48)
  let positiveHigh ← rawLoadU64 (slot + 56)
  let negativeLow ← rawLoadU64 (slot + 64)
  let negativeHigh ← rawLoadU64 (slot + 72)
  -- `swapOne` validated every slot; revalidate only the ones that move tokens in this pass.
  if pulls && (positiveHigh > negativeHigh ||
      (positiveHigh == negativeHigh && positiveLow > negativeLow)) then
    let isHooked ← checkPoolMintExtensions mint tokenProgram programId
    let decimals ← AccountView.readDataU8 mint 44
    CPI.checkTokenOr2022Prog tokenProgram
    SolanaM.require (← AccountView.isExecutable tokenProgram) Err.incorrectProgramId
    let liability ← validateAssetRecord asset mint vault tokenProgram programId
    requireAssetCovered vault liability
    let borrow := if positiveLow < negativeLow then 1 else 0
    let amountLow := positiveLow - negativeLow
    let amountHigh := positiveHigh - negativeHigh - borrow
    SolanaM.require (amountHigh == 0 && source != 0) Err.arithmeticOverflow
    SolanaM.require (← AccountView.isWritable asset) Err.invalidAccountData
    let actualBefore ← AccountView.readDataU64 vault 64
    if isHooked then
      let bundle := slot + 80
      let innerPool : AccountView ← rawLoadU64 bundle
      let traderHolder : AccountView ← rawLoadU64 (bundle + 8)
      let globalHolder : AccountView ← rawLoadU64 (bundle + 24)
      let validation : AccountView ← rawLoadU64 (bundle + 32)
      let hookProgram : AccountView ← rawLoadU64 (bundle + 40)
      transferCheckedWithShareHook tokenProgram source mint vault trader global innerPool
        traderHolder globalHolder validation hookProgram
        amountLow decimals programId 0
    else
      CPI.tokenTransferChecked tokenProgram source mint vault trader amountLow decimals
    addAssetLiability asset amountLow
    SolanaM.require ((← AccountView.readDataU64 vault 64) ==
      (← checkedAdd64 actualBefore amountLow)) Err.invalidAccountData
    requireAssetCovered vault (← AccountView.readDataU64 asset
      SZRLean.AccountLayout.Asset.liabilityOffset.toUInt64)
  else if !pulls && (negativeHigh > positiveHigh ||
      (negativeHigh == positiveHigh && negativeLow > positiveLow)) then
    let isHooked ← checkPoolMintExtensions mint tokenProgram programId
    let decimals ← AccountView.readDataU8 mint 44
    CPI.checkTokenOr2022Prog tokenProgram
    SolanaM.require (← AccountView.isExecutable tokenProgram) Err.incorrectProgramId
    let liability ← validateAssetRecord asset mint vault tokenProgram programId
    requireAssetCovered vault liability
    let borrow := if negativeLow < positiveLow then 1 else 0
    let amountLow := negativeLow - positiveLow
    let amountHigh := negativeHigh - positiveHigh - borrow
    SolanaM.require (amountHigh == 0 && destination != 0) Err.arithmeticOverflow
    SolanaM.require (← pubkeyEq (AccountView.dataPtr destination + 32)
      (AccountView.keyPtr recipient)) Err.invalidAccountData
    SolanaM.require (← AccountView.isWritable asset) Err.invalidAccountData
    let actualBefore ← AccountView.readDataU64 vault 64
    SolanaM.require (amountLow <= actualBefore) Err.invalidAccountData
    SolanaM.require (amountLow <= liability) Err.invalidAccountData
    if isHooked then
      let bundle := slot + 80
      let innerPool : AccountView ← rawLoadU64 bundle
      let recipientHolder : AccountView ← rawLoadU64 (bundle + 16)
      let globalHolder : AccountView ← rawLoadU64 (bundle + 24)
      let validation : AccountView ← rawLoadU64 (bundle + 32)
      let hookProgram : AccountView ← rawLoadU64 (bundle + 40)
      transferFromGlobalWithShareHook tokenProgram vault mint destination global innerPool
        globalHolder recipientHolder validation hookProgram
        amountLow decimals programId
    else
      transferFromGlobal tokenProgram vault mint destination global amountLow decimals
    subtractAssetLiability asset amountLow
    SolanaM.require ((← AccountView.readDataU64 vault 64) == actualBefore - amountLow)
      Err.invalidAccountData
    requireAssetCovered vault (← AccountView.readDataU64 asset
      SZRLean.AccountLayout.Asset.liabilityOffset.toUInt64)
  settleRouteNet buffer trader recipient global (index + 1) (fuel - 1) pulls programId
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

private def routeSwapSteps
    (trader global : AccountView) (cursor : UInt64) (ixPtr : Ptr)
    (recipientOwner netBuffer hookState resultBuffer : Ptr)
    (stepIndex stepCount fuel : UInt64)
    (previousAmount : UInt64) (previousMint : Ptr) (programId : Ptr) : SolanaM Unit := do
  if h : fuel = 0 then return ()
  if stepIndex >= stepCount then return ()
  let pool ← acct cursor
  let authority ← acct (cursor + 1)
  let mintIn ← acct (cursor + 2)
  let vaultIn ← acct (cursor + 3)
  let assetIn ← acct (cursor + 4)
  let sourceIn ← acct (cursor + 5)
  let programIn ← acct (cursor + 6)
  let mintOut ← acct (cursor + 7)
  let vaultOut ← acct (cursor + 8)
  let assetOut ← acct (cursor + 9)
  let destinationOut ← acct (cursor + 10)
  let programOut ← acct (cursor + 11)
  let dataOffset := 10 + stepIndex * 28
  let poolId ← loadU64 ixPtr dataOffset
  let indexIn := (← loadU8 ixPtr (dataOffset + 8)).toUInt64
  let indexOut := (← loadU8 ixPtr (dataOffset + 9)).toUInt64
  let exactTag ← loadU8 ixPtr (dataOffset + 10)
  SolanaM.require (exactTag <= 1) Err.invalidInstructionData
  let exactIn := exactTag == 1
  let encodedAmount ← loadU64 ixPtr (dataOffset + 11)
  let limit ← loadU64 ixPtr (dataOffset + 19)
  let storedPoolId ← AccountView.readDataU64 pool
    SZRLean.AccountLayout.Pool.poolIdOffset.toUInt64
  SolanaM.require (storedPoolId == poolId) Err.invalidAccountData
  let chained := encodedAmount == 0xFFFFFFFFFFFFFFFF
  if chained then
    SolanaM.require (stepIndex > 0 && exactIn) Err.invalidInstructionData
    SolanaM.require (← pubkeyEq (AccountView.keyPtr mintIn) previousMint) Err.invalidArgument
  let amount := if chained then previousAmount else encodedAmount
  let output ← swapOne trader global pool authority mintIn vaultIn assetIn sourceIn programIn
    mintOut vaultOut assetOut destinationOut programOut recipientOwner exactIn indexIn indexOut
    amount limit netBuffer hookState resultBuffer stepIndex programId
  routeSwapSteps trader global (cursor + 12) ixPtr recipientOwner netBuffer hookState resultBuffer
    (stepIndex + 1) stepCount (fuel - 1) output
    (AccountView.keyPtr mintOut) programId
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

@[noinline] private def requirePoolHookCallbackAt
    (instructions hookProgram pool global trader mintIn mintOut : AccountView)
    (extraCount instructionIndex : UInt64) (isBefore : Bool)
    (amountIn amountOut : UInt64) : SolanaM Unit := do
  let callbackData ← stackAlloc 121
  storeU8 callbackData 0 (if isBefore then 0 else 1)
  storeU64 callbackData 1 (← AccountView.readDataU64 pool
    SZRLean.AccountLayout.Pool.poolIdOffset.toUInt64)
  pubkeyCopy (callbackData + 9) (AccountView.keyPtr trader)
  pubkeyCopy (callbackData + 41) (AccountView.keyPtr mintIn)
  pubkeyCopy (callbackData + 73) (AccountView.keyPtr mintOut)
  if !isBefore then
    storeU64 callbackData 105 amountIn
    storeU64 callbackData 113 amountOut
  let callbackMatches ← SZRLean.InstructionSysvar.instructionAtMatchesData instructions
    instructionIndex (AccountView.keyPtr hookProgram) callbackData
    (if isBefore then 105 else 121) (5 + extraCount)
  let poolMatches ← SZRLean.InstructionSysvar.instructionAtAccountKeyMatches instructions
    instructionIndex 0 (AccountView.keyPtr pool)
  let globalMatches ← SZRLean.InstructionSysvar.instructionAtAccountKeyMatches instructions
    instructionIndex 1 (AccountView.keyPtr global)
  let traderMatches ← SZRLean.InstructionSysvar.instructionAtAccountKeyMatches instructions
    instructionIndex 2 (AccountView.keyPtr trader)
  let mintInMatches ← SZRLean.InstructionSysvar.instructionAtAccountKeyMatches instructions
    instructionIndex 3 (AccountView.keyPtr mintIn)
  let mintOutMatches ← SZRLean.InstructionSysvar.instructionAtAccountKeyMatches instructions
    instructionIndex 4 (AccountView.keyPtr mintOut)
  SolanaM.require
    (callbackMatches && poolMatches && globalMatches && traderMatches &&
      mintInMatches && mintOutMatches) Err.invalidInstructionData

/-- The running top-level instruction is this program's `opcode` (not a CPI from a wrapper). -/
@[noinline] private def requireTopLevel (instructions : AccountView) (programId : Ptr) (opcode : UInt8) :
    SolanaM Unit := do
  SolanaM.require (← SZRLean.InstructionSysvar.currentInstructionMatches instructions programId opcode)
    Err.invalidInstructionData

@[noinline] private def requirePoolHookCallback
    (instructions hookProgram pool global trader mintIn mintOut : AccountView)
    (extraCount : UInt64) (isBefore : Bool) (amountIn amountOut : UInt64) (programId : Ptr) :
    SolanaM Unit := do
  -- Callbacks sit beside the top-level instruction, so that instruction must be this swap:
  -- a wrapper CPI-ing N swaps would otherwise run the hook once for all of them.
  requireTopLevel instructions programId opSwap
  let current ← SZRLean.InstructionSysvar.currentInstructionIndex instructions
  if isBefore then
    SolanaM.require (current > 0 && current != 0xFFFFFFFFFFFFFFFF)
      Err.invalidInstructionData
    requirePoolHookCallbackAt instructions hookProgram pool global trader mintIn mintOut
      extraCount (current - 1) true 0 0
  else
    SolanaM.require (current != 0xFFFFFFFFFFFFFFFF) Err.invalidInstructionData
    requirePoolHookCallbackAt instructions hookProgram pool global trader mintIn mintOut
      extraCount (current + 1) false amountIn amountOut

@[noinline] private def nestedHookCallbackForPool
    (instructions hookProgram trader : AccountView) : SolanaM Bool := do
  let callerProgram := AccountView.ownerPtr trader
  let sameProgram ← pubkeyEq callerProgram (AccountView.keyPtr hookProgram)
  let isActiveCallback ← SZRLean.InstructionSysvar.currentInstructionIsPoolHookCallback
    instructions callerProgram
  if isActiveCallback then
    -- EVM `_inHook`: inside a callback, only unhooked pools or pools with the same hook.
    SolanaM.require sameProgram Err.invalidArgument
    return true
  -- EVM `hook == msg.sender` skips the callbacks outside `_inHook` as well: here the hook
  -- program's own top-level instruction is running and the signer trader is an account it owns.
  if !sameProgram then return false
  SZRLean.InstructionSysvar.currentInstructionProgramIs instructions callerProgram

private def routeBeforeHooks
    (trader global : AccountView) (fixedCursor callbackCursor : UInt64)
    (instructions : AccountView) (ixPtr : Ptr)
    (available : UInt64) (stepIndex stepCount fuel : UInt64)
    (totalBeforeCount : UInt64) (countState beforeOrdinal : Ptr)
    (programId : Ptr) : SolanaM UInt64 := do
  if h : fuel = 0 then return callbackCursor
  if stepIndex >= stepCount then return callbackCursor
  let pool ← acct fixedCursor
  let authority ← acct (fixedCursor + 1)
  let mintIn ← acct (fixedCursor + 2)
  let vaultIn ← acct (fixedCursor + 3)
  let assetIn ← acct (fixedCursor + 4)
  let sourceIn ← acct (fixedCursor + 5)
  let tokenProgramIn ← acct (fixedCursor + 6)
  let mintOut ← acct (fixedCursor + 7)
  let vaultOut ← acct (fixedCursor + 8)
  let assetOut ← acct (fixedCursor + 9)
  let destinationOut ← acct (fixedCursor + 10)
  let tokenProgramOut ← acct (fixedCursor + 11)
  let nextFixed := fixedCursor + 12
  let dataOffset := 10 + stepIndex * 28
  SolanaM.require ((← loadU64 ixPtr dataOffset) ==
    (← AccountView.readDataU64 pool SZRLean.AccountLayout.Pool.poolIdOffset.toUInt64))
    Err.invalidAccountData
  let indexIn := (← loadU8 ixPtr (dataOffset + 8)).toUInt64
  let indexOut := (← loadU8 ixPtr (dataOffset + 9)).toUInt64
  SolanaM.require (indexIn != indexOut) Err.invalidArgument
  let tokenCount ← AccountView.readDataU8 pool
    SZRLean.AccountLayout.Pool.tokenCountOffset.toUInt64
  SolanaM.require (indexIn < tokenCount.toUInt64 && indexOut < tokenCount.toUInt64)
    Err.invalidArgument
  let configIn := AccountView.dataPtr pool + SZRLean.AccountLayout.Pool.tokenConfigOffset.toUInt64 +
    indexIn * SZRLean.AccountLayout.Pool.tokenConfigSize.toUInt64
  let configOut := AccountView.dataPtr pool + SZRLean.AccountLayout.Pool.tokenConfigOffset.toUInt64 +
    indexOut * SZRLean.AccountLayout.Pool.tokenConfigSize.toUInt64
  SolanaM.require (← pubkeyEq (AccountView.keyPtr mintIn) configIn) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.keyPtr mintOut) configOut) Err.invalidAccountData
  let hookFlags ← AccountView.readDataU8 pool
    SZRLean.AccountLayout.Pool.hookFlagsOffset.toUInt64
  SolanaM.require (hookFlags <= 3) Err.invalidAccountData
  let extraCount := (← loadU8 ixPtr (dataOffset + 27)).toUInt64
  SolanaM.require (extraCount <= maxPoolHookExtras) Err.invalidInstructionData
  if hookFlags != 0 then
    SolanaM.require (available >= 1 + extraCount) Err.notEnoughAccountKeys
  let nextCallback ← if hookFlags == 0 then do
      SolanaM.require (extraCount == 0) Err.invalidInstructionData
      pure callbackCursor
    else do
      let hookProgram ← acct callbackCursor
      SolanaM.require (← pubkeyEq (AccountView.keyPtr hookProgram)
        (AccountView.dataPtr pool + SZRLean.AccountLayout.Pool.hookProgramOffset.toUInt64))
        Err.invalidAccountData
      SolanaM.require (← AccountView.isExecutable hookProgram) Err.incorrectProgramId
      if (hookFlags &&& 1) != 0 then
        let sameHookOwner ← nestedHookCallbackForPool instructions hookProgram trader
        let ordinal ← rawLoadU64 beforeOrdinal
        if !sameHookOwner then do
          -- One route per top-level instruction (see the single-swap check).
          requireTopLevel instructions programId opSwapRoute
          let current ← SZRLean.InstructionSysvar.currentInstructionIndex instructions
          SolanaM.require (current >= totalBeforeCount &&
            current != 0xFFFFFFFFFFFFFFFF) Err.invalidInstructionData
          let callbackIndex ← checkedAdd64 (current - totalBeforeCount) ordinal
          requirePoolHookCallbackAt instructions hookProgram pool global trader mintIn mintOut
            extraCount callbackIndex true 0 0
        storeU64 beforeOrdinal 0 (ordinal + 1)
      pure (callbackCursor + 1 + extraCount)
  if hookFlags != 0 then
    let consumed ← rawLoadU64 countState
    storeU64 countState 0 (consumed + 1 + extraCount)
  return ← routeBeforeHooks trader global nextFixed nextCallback instructions ixPtr
    (available - (if hookFlags == 0 then 0 else 1 + extraCount))
    (stepIndex + 1) stepCount (fuel - 1) totalBeforeCount countState beforeOrdinal programId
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

private def routeAfterHooks
    (trader global : AccountView) (fixedCursor callbackCursor : UInt64)
    (instructions : AccountView)
    (ixPtr resultBuffer : Ptr) (stepIndex stepCount fuel totalAfterCount : UInt64)
    (afterOrdinal : Ptr) (programId : Ptr) : SolanaM Unit := do
  if h : fuel = 0 then return ()
  if stepIndex >= stepCount then return ()
  let pool ← acct fixedCursor
  let authority ← acct (fixedCursor + 1)
  let mintIn ← acct (fixedCursor + 2)
  let vaultIn ← acct (fixedCursor + 3)
  let assetIn ← acct (fixedCursor + 4)
  let sourceIn ← acct (fixedCursor + 5)
  let tokenProgramIn ← acct (fixedCursor + 6)
  let mintOut ← acct (fixedCursor + 7)
  let vaultOut ← acct (fixedCursor + 8)
  let assetOut ← acct (fixedCursor + 9)
  let destinationOut ← acct (fixedCursor + 10)
  let tokenProgramOut ← acct (fixedCursor + 11)
  let nextFixed := fixedCursor + 12
  let dataOffset := 10 + stepIndex * 28
  let hookFlags ← AccountView.readDataU8 pool
    SZRLean.AccountLayout.Pool.hookFlagsOffset.toUInt64
  let extraCount := (← loadU8 ixPtr (dataOffset + 27)).toUInt64
  let nextCallback ← if hookFlags == 0 then
      pure callbackCursor
    else do
      let hookProgram ← acct callbackCursor
      SolanaM.require (← pubkeyEq (AccountView.keyPtr hookProgram)
        (AccountView.dataPtr pool + SZRLean.AccountLayout.Pool.hookProgramOffset.toUInt64))
        Err.invalidAccountData
      SolanaM.require (← AccountView.isExecutable hookProgram) Err.incorrectProgramId
      if (hookFlags &&& 2) != 0 then
        let sameHookOwner ← nestedHookCallbackForPool instructions hookProgram trader
        let ordinal ← rawLoadU64 afterOrdinal
        if !sameHookOwner then do
          requireTopLevel instructions programId opSwapRoute
          let amountIn ← rawLoadU64 (resultBuffer + stepIndex * 16)
          let amountOut ← rawLoadU64 (resultBuffer + stepIndex * 16 + 8)
          let current ← SZRLean.InstructionSysvar.currentInstructionIndex instructions
          SolanaM.require (current != 0xFFFFFFFFFFFFFFFF) Err.invalidInstructionData
          let callbackIndex ← checkedAdd64 (current + 1) ordinal
          requirePoolHookCallbackAt instructions hookProgram pool global trader mintIn mintOut
            extraCount callbackIndex false amountIn amountOut
        storeU64 afterOrdinal 0 (ordinal + 1)
      pure (callbackCursor + 1 + extraCount)
  routeAfterHooks trader global nextFixed nextCallback instructions ixPtr resultBuffer
    (stepIndex + 1) stepCount (fuel - 1) totalAfterCount afterOrdinal programId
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

private def executeRoute
    (trader global recipient : AccountView) (firstPool callbackStart : UInt64)
    (instructions : AccountView)
    (ixPtr callbackState : Ptr) (available stepCount : UInt64)
    (programId : Ptr) : SolanaM Unit := do
  let accountState ← stackAlloc 8
  let beforeOrdinal ← stackAlloc 8
  storeU64 accountState 0 0
  storeU64 beforeOrdinal 0 0
  let beforeCount ← rawLoadU64 (callbackState + 8)
  let afterCount ← rawLoadU64 (callbackState + 16)
  let hookStart ← routeBeforeHooks trader global firstPool callbackStart instructions
    ixPtr available 0 stepCount stepCount beforeCount accountState beforeOrdinal programId
  SolanaM.require ((← rawLoadU64 beforeOrdinal) == beforeCount)
    Err.invalidInstructionData
  let callbackCount ← rawLoadU64 accountState
  let hookState ← stackAlloc 16
  -- The Instructions sysvar sits between callback and transfer-hook accounts.
  let transferHookStart := if beforeCount != 0 || afterCount != 0 then hookStart + 1
    else hookStart
  storeU64 hookState 0 transferHookStart
  storeU64 hookState 8 (available - callbackCount)
  -- 16 slots of 184 bytes: kept on the heap, past the account table, to spare the stack frame.
  let netBuffer : Ptr := SZRLean.Accounts.routeNetBase
  let resultBuffer ← stackAlloc 128
  -- Only the slot count: `routeNetSlot` zeroes each slot as it hands it out.
  storeU64 netBuffer 0 0
  -- The clock, read once for every step, sits after the 16 slots.
  storeU64 netBuffer 2952 (← SZRLean.FeeAccounting.timestamp)
  CPI.zeroWords resultBuffer 0 16
  routeSwapSteps trader global firstPool ixPtr (AccountView.keyPtr recipient) netBuffer
    hookState resultBuffer 0 stepCount stepCount 0 (AccountView.keyPtr trader) programId
  let hooksRemaining ← loadU64 hookState 8
  SolanaM.require (hooksRemaining == 0) Err.notEnoughAccountKeys
  settleRouteNet netBuffer trader recipient global 0 16 true programId
  settleRouteNet netBuffer trader recipient global 0 16 false programId
  let afterOrdinal ← stackAlloc 8
  storeU64 afterOrdinal 0 0
  routeAfterHooks trader global firstPool callbackStart instructions ixPtr resultBuffer
    0 stepCount stepCount afterCount afterOrdinal programId
  SolanaM.require ((← rawLoadU64 afterOrdinal) == afterCount) Err.invalidInstructionData

private def swapRoute
    (trader : AccountView) (n : UInt64) (ixPtr : Ptr) (ixLen : UInt64)
    (programId : Ptr) : SolanaM Unit := do
  SolanaM.require (← AccountView.isSigner trader) Err.missingRequiredSignature
  SolanaM.require (ixLen >= 38) Err.invalidInstructionData
  let stepCount := (← loadU8 ixPtr 1).toUInt64
  SolanaM.require (stepCount > 0 && stepCount <= 8) Err.invalidArgument
  SolanaM.require (ixLen == 10 + stepCount * 28) Err.invalidInstructionData
  let fixedCount := 3 + stepCount * 12
  SolanaM.require (n >= fixedCount) Err.notEnoughAccountKeys
  let deadline ← loadU64 ixPtr 2
  let now ← SZRLean.FeeAccounting.timestamp
  SolanaM.require (now <= deadline) Err.invalidArgument
  let global ← acct 1
  let recipient ← acct 2
  SolanaM.require (!(← pubkeyIsZero (AccountView.keyPtr recipient))) Err.invalidArgument
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr recipient) (AccountView.keyPtr global)))
    Err.invalidArgument
  let firstPool : UInt64 := 3
  let callbackCountState ← stackAlloc 24
  CPI.zeroWords callbackCountState 0 3
  validateRouteInnerOrder global firstPool ixPtr callbackCountState 0 stepCount stepCount programId
  let requiredCallbackAccounts ← rawLoadU64 callbackCountState
  let beforeCallbackCount ← rawLoadU64 (callbackCountState + 8)
  let afterCallbackCount ← rawLoadU64 (callbackCountState + 16)
  let hasCallbacks := beforeCallbackCount != 0 || afterCallbackCount != 0
  let callbackSysvarCount := if hasCallbacks then 1 else 0
  SolanaM.require (n - fixedCount >= requiredCallbackAccounts + callbackSysvarCount)
    Err.notEnoughAccountKeys
  let callbackStart := firstPool + stepCount * 12
  let instructions ← if hasCallbacks then acct (callbackStart + requiredCallbackAccounts)
    else pure trader
  if hasCallbacks then
    SolanaM.require (← SZRLean.InstructionSysvar.isInstructionsSysvarAccount instructions)
      Err.invalidAccountData
  executeRoute trader global recipient firstPool callbackStart instructions ixPtr callbackCountState
    (n - fixedCount - callbackSysvarCount) stepCount programId

private def validateQuoteAsset
    (pool asset : AccountView) (index : UInt64) (programId : Ptr) : SolanaM UInt64 := do
  checkProgramOwned asset programId
  SolanaM.require ((← AccountView.dataLen asset) == SZRLean.AccountLayout.Asset.size.toUInt64)
    Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 asset
    SZRLean.AccountLayout.Asset.versionOffset.toUInt64) == SZRLean.AccountLayout.version)
    Err.invalidAccountData
  let config := AccountView.dataPtr pool +
    SZRLean.AccountLayout.Pool.tokenConfigOffset.toUInt64 +
      index * SZRLean.AccountLayout.Pool.tokenConfigSize.toUInt64
  let mint := config
  let tokenProgram := config + 32
  let vault := config + 64
  let bump ← AccountView.readDataU8 asset SZRLean.AccountLayout.Asset.bumpOffset.toUInt64
  checkExistingProgramAddress asset tagAsset mint bump programId
  SolanaM.require (← pubkeyEq (AccountView.dataPtr asset +
    SZRLean.AccountLayout.Asset.mintOffset.toUInt64) mint) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr asset +
    SZRLean.AccountLayout.Asset.vaultOffset.toUInt64) vault) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr asset +
    SZRLean.AccountLayout.Asset.tokenProgramOffset.toUInt64) tokenProgram)
    Err.invalidAccountData
  return ← AccountView.readDataU64 asset
    SZRLean.AccountLayout.Asset.liabilityOffset.toUInt64

private def quoteSwap
    (global : AccountView) (n : UInt64) (ixPtr : Ptr) (ixLen : UInt64)
    (programId : Ptr) : SolanaM Unit := do
  SolanaM.require (n == 5) Err.notEnoughAccountKeys
  SolanaM.require (ixLen == 12 && (← loadU8 ixPtr 0) == opQuoteSwap)
    Err.invalidInstructionData
  let pool ← acct 1
  let authority ← acct 2
  let inputAsset ← acct 3
  let instructions ← acct 4
  validateSwapPool global pool authority programId
  SolanaM.require (!(← AccountView.isWritable global) && !(← AccountView.isWritable pool) &&
    !(← AccountView.isWritable authority) && !(← AccountView.isWritable inputAsset) &&
    !(← AccountView.isWritable instructions)) Err.invalidAccountData
  SolanaM.require (← SZRLean.InstructionSysvar.currentInstructionMatches instructions
    programId opQuoteSwap) Err.invalidArgument
  let exactTag ← loadU8 ixPtr 1
  SolanaM.require (exactTag <= 1) Err.invalidInstructionData
  let exactIn := exactTag == 1
  let indexIn := (← loadU8 ixPtr 2).toUInt64
  let indexOut := (← loadU8 ixPtr 3).toUInt64
  let tokenCount ← AccountView.readDataU8 pool
    SZRLean.AccountLayout.Pool.tokenCountOffset.toUInt64
  SolanaM.require (indexIn < tokenCount.toUInt64 && indexOut < tokenCount.toUInt64 &&
    indexIn != indexOut) Err.invalidArgument
  let reserveIn ← AccountView.readDataU64 pool
    (SZRLean.AccountLayout.Pool.tokenReserveOffset indexIn.toNat).toUInt64
  let reserveOut ← AccountView.readDataU64 pool
    (SZRLean.AccountLayout.Pool.tokenReserveOffset indexOut.toNat).toUInt64
  let weightIn ← AccountView.readDataU64 pool
    (SZRLean.AccountLayout.Pool.tokenWeightOffset indexIn.toNat).toUInt64
  let weightOut ← AccountView.readDataU64 pool
    (SZRLean.AccountLayout.Pool.tokenWeightOffset indexOut.toNat).toUInt64
  let scaleIn ← AccountView.readDataU8 pool
    (SZRLean.AccountLayout.Pool.tokenScaleExpOffset indexIn.toNat).toUInt64
  let scaleOut ← AccountView.readDataU8 pool
    (SZRLean.AccountLayout.Pool.tokenScaleExpOffset indexOut.toNat).toUInt64
  let fee ← AccountView.readDataU64 pool SZRLean.AccountLayout.Pool.swapFeeOffset.toUInt64
  let amount ← loadU64 ixPtr 4
  let supply ← AccountView.readDataU64 pool SZRLean.AccountLayout.Pool.supplyOffset.toUInt64
  let quote ← stackAlloc 24
  if exactIn then
    SZRLean.BoundedIndexMath.exactIn reserveIn reserveOut amount fee weightIn weightOut
      scaleIn scaleOut quote
  else
    SZRLean.BoundedIndexMath.exactOut reserveIn reserveOut amount fee weightIn weightOut
      scaleIn scaleOut quote
  let amountIn ← rawLoadU64 quote
  let amountOut ← rawLoadU64 (quote + 8)
  let paidFee ← rawLoadU64 (quote + 16)
  let now ← SZRLean.FeeAccounting.timestamp
  let liability ← validateQuoteAsset pool inputAsset indexIn programId
  let _ ← checkedAdd64 liability amountIn
  let unreleased ← SZRLean.FeeAccounting.unreleased pool indexIn now
  checkSwapInputCapacity pool indexIn amountIn unreleased
  let _ ← checkedAdd64 reserveIn (amountIn - paidFee)
  let reserveOutNext := reserveOut - amountOut
  SZRLean.OutflowAccounting.checkProjected pool indexOut reserveOut reserveOutNext supply now
  LeanSVM.log64 quoteLogTag amountIn amountOut paidFee 0

@[noinline] private def prepareSwapAccounting
    (pool innerIn innerOut : AccountView) (inputHook outputHook : Bool)
    (indexIn indexOut now supply : UInt64) (programId : Ptr) : SolanaM Unit := do
  SZRLean.FeeAccounting.release pool indexIn now supply
  SZRLean.FeeAccounting.release pool indexOut now supply
  if inputHook then syncInnerPool pool innerIn indexIn now supply programId
  if outputHook then syncInnerPool pool innerOut indexOut now supply programId

private def swapPool
    (trader : AccountView) (n : UInt64) (ixPtr : Ptr) (ixLen : UInt64)
    (programId : Ptr) : SolanaM Unit := do
  SolanaM.require (n >= 14) Err.notEnoughAccountKeys
  SolanaM.require (ixLen == 29) Err.invalidInstructionData
  let global ← acct 1
  let pool ← acct 2
  let authority ← acct 3
  let mintIn ← acct 4
  let vaultIn ← acct 5
  let assetIn ← acct 6
  let sourceIn ← acct 7
  let programIn ← acct 8
  let mintOut ← acct 9
  let vaultOut ← acct 10
  let assetOut ← acct 11
  let destinationOut ← acct 12
  let programOut ← acct 13
  let mintInLen ← AccountView.dataLen mintIn
  let mintOutLen ← AccountView.dataLen mintOut
  SolanaM.require (mintInLen >= 82 && mintOutLen >= 82) Err.invalidAccountData
  let inputHook ← checkPoolMintExtensions mintIn programIn programId
  let outputHook ← checkPoolMintExtensions mintOut programOut programId
  let hookAccountCount := (if inputHook then 5 else 0) + (if outputHook then 5 else 0)
  let poolHookExtraCount := (← loadU8 ixPtr 28).toUInt64
  SolanaM.require (poolHookExtraCount <= maxPoolHookExtras) Err.invalidInstructionData
  let hookStart : UInt64 := 14
  let afterInputBundle := hookStart + if inputHook then 5 else 0
  let afterTransferHooks := afterInputBundle + if outputHook then 5 else 0
  let (innerIn, sourceHolderIn, destinationHolderIn, validationIn, hookProgramIn) ←
    if inputHook then readShareHookBundle hookStart
    else pure (trader, trader, trader, trader, trader)
  let (innerOut, sourceHolderOut, destinationHolderOut, validationOut, hookProgramOut) ←
    if outputHook then readShareHookBundle afterInputBundle
    else pure (trader, trader, trader, trader, trader)
  let poolHookFlags ← AccountView.readDataU8 pool
    SZRLean.AccountLayout.Pool.hookFlagsOffset.toUInt64
  SolanaM.require (poolHookFlags <= 3) Err.invalidAccountData
  let hasPoolHook := poolHookFlags != 0
  SolanaM.require (n == 14 + hookAccountCount +
    (if hasPoolHook then 2 + poolHookExtraCount else 0)) Err.notEnoughAccountKeys
  SolanaM.require (hasPoolHook || poolHookExtraCount == 0) Err.invalidInstructionData
  let poolHookProgram ← if hasPoolHook then acct afterTransferHooks else pure trader
  let poolHookInstructions ← if hasPoolHook then
      acct (afterTransferHooks + 1 + poolHookExtraCount)
    else pure trader
  if hasPoolHook then
    SolanaM.require (← SZRLean.InstructionSysvar.isInstructionsSysvarAccount
      poolHookInstructions) Err.invalidAccountData
  SolanaM.require (← AccountView.isSigner trader) Err.missingRequiredSignature
  validateSwapPool global pool authority programId
  if hasPoolHook then
    SolanaM.require (← pubkeyEq (AccountView.keyPtr poolHookProgram)
      (AccountView.dataPtr pool + SZRLean.AccountLayout.Pool.hookProgramOffset.toUInt64))
      Err.invalidAccountData
    SolanaM.require (← AccountView.isExecutable poolHookProgram) Err.incorrectProgramId
  let exactInTag ← loadU8 ixPtr 1
  SolanaM.require (exactInTag <= 1) Err.invalidInstructionData
  let exactIn := exactInTag == 1
  let indexIn := (← loadU8 ixPtr 2).toUInt64
  let indexOut := (← loadU8 ixPtr 3).toUInt64
  let tokenCount ← AccountView.readDataU8 pool
    SZRLean.AccountLayout.Pool.tokenCountOffset.toUInt64
  SolanaM.require (indexIn < tokenCount.toUInt64 && indexOut < tokenCount.toUInt64 &&
    indexIn != indexOut) Err.invalidArgument
  let supply ← AccountView.readDataU64 pool SZRLean.AccountLayout.Pool.supplyOffset.toUInt64
  let now ← SZRLean.FeeAccounting.timestamp
  let deadline ← loadU64 ixPtr 20
  SolanaM.require (now <= deadline) Err.invalidArgument
  if inputHook then
    SolanaM.require (← SZRLean.TransferHook.mintUsesThisHook mintIn programId)
      Err.invalidAccountData
  if outputHook then
    SolanaM.require (← SZRLean.TransferHook.mintUsesThisHook mintOut programId)
      Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable pool) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable vaultIn) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable assetIn) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable sourceIn) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable vaultOut) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable assetOut) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable destinationOut) Err.invalidAccountData
  let configIn := AccountView.dataPtr pool +
    (SZRLean.AccountLayout.Pool.tokenConfigOffset.toUInt64 +
      indexIn * SZRLean.AccountLayout.Pool.tokenConfigSize.toUInt64)
  let configOut := AccountView.dataPtr pool +
    (SZRLean.AccountLayout.Pool.tokenConfigOffset.toUInt64 +
      indexOut * SZRLean.AccountLayout.Pool.tokenConfigSize.toUInt64)
  SolanaM.require (← pubkeyEq (AccountView.keyPtr mintIn) configIn) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.keyPtr programIn) (configIn + 32))
    Err.incorrectProgramId
  SolanaM.require (← pubkeyEq (AccountView.keyPtr vaultIn) (configIn + 64)) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.keyPtr mintOut) configOut) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.keyPtr programOut) (configOut + 32))
    Err.incorrectProgramId
  SolanaM.require (← pubkeyEq (AccountView.keyPtr vaultOut) (configOut + 64)) Err.invalidAccountData
  let assetLiabilityIn ← validateAssetRecord assetIn mintIn vaultIn programIn programId
  let assetLiabilityOut ← validateAssetRecord assetOut mintOut vaultOut programOut programId
  requireAssetCovered vaultIn assetLiabilityIn
  requireAssetCovered vaultOut assetLiabilityOut
  CPI.checkTokenOr2022Prog programIn
  CPI.checkTokenOr2022Prog programOut
  SolanaM.require (← AccountView.isExecutable programIn) Err.incorrectProgramId
  SolanaM.require (← AccountView.isExecutable programOut) Err.incorrectProgramId
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mintIn) (AccountView.keyPtr programIn))
    Err.illegalOwner
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mintOut) (AccountView.keyPtr programOut))
    Err.illegalOwner
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr vaultIn) (AccountView.keyPtr programIn))
    Err.illegalOwner
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr vaultOut) (AccountView.keyPtr programOut))
    Err.illegalOwner
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr sourceIn) (AccountView.keyPtr programIn))
    Err.illegalOwner
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr destinationOut) (AccountView.keyPtr programOut))
    Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen vaultIn) >= 165 &&
    (← AccountView.dataLen sourceIn) >= 165 && (← AccountView.dataLen vaultOut) >= 165 &&
    (← AccountView.dataLen destinationOut) >= 165) Err.accountDataTooSmall
  SolanaM.require ((← AccountView.readDataU8 mintIn 45) == 1 &&
    (← AccountView.readDataU8 mintOut 45) == 1) Err.uninitializedAccount
  SolanaM.require (← pubkeyEq (AccountView.dataPtr vaultIn) (AccountView.keyPtr mintIn))
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr vaultIn + 32) (AccountView.keyPtr global))
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr sourceIn) (AccountView.keyPtr mintIn))
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr sourceIn + 32) (AccountView.keyPtr trader))
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr vaultOut) (AccountView.keyPtr mintOut))
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr vaultOut + 32) (AccountView.keyPtr global))
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr destinationOut) (AccountView.keyPtr mintOut))
    Err.invalidAccountData
  let recipientOwner := AccountView.dataPtr destinationOut + 32
  SolanaM.require (!(← pubkeyIsZero recipientOwner) &&
    !(← pubkeyEq recipientOwner (AccountView.keyPtr global))) Err.invalidArgument
  SolanaM.require ((← AccountView.readDataU8 vaultIn 108) == 1 &&
    (← AccountView.readDataU8 sourceIn 108) == 1 &&
    (← AccountView.readDataU8 vaultOut 108) == 1 &&
    (← AccountView.readDataU8 destinationOut 108) == 1) Err.uninitializedAccount
  let nestedHookCaller ← if hasPoolHook then
      nestedHookCallbackForPool poolHookInstructions poolHookProgram trader
    else pure false
  if hasPoolHook && (poolHookFlags &&& 1) != 0 && !nestedHookCaller then
    requirePoolHookCallback poolHookInstructions poolHookProgram pool global trader mintIn mintOut
      poolHookExtraCount true 0 0 programId
  -- EVM calls beforeSwap before _bookStep releases donations and synchronizes inner shares.
  prepareSwapAccounting pool innerIn innerOut inputHook outputHook indexIn indexOut now supply
    programId
  let reserveInOffset := SZRLean.AccountLayout.Pool.tokenReserveOffset indexIn.toNat
  let reserveOutOffset := SZRLean.AccountLayout.Pool.tokenReserveOffset indexOut.toNat
  let reserveIn ← AccountView.readDataU64 pool reserveInOffset.toUInt64
  let reserveOut ← AccountView.readDataU64 pool reserveOutOffset.toUInt64
  let holderIn ← AccountView.readDataU64 pool
    (SZRLean.AccountLayout.Pool.holderFeesOwedOffset indexIn.toNat).toUInt64
  let protocolIn ← AccountView.readDataU64 pool
    (SZRLean.AccountLayout.Pool.protocolOwedOffset indexIn.toNat).toUInt64
  let holderOut ← AccountView.readDataU64 pool
    (SZRLean.AccountLayout.Pool.holderFeesOwedOffset indexOut.toNat).toUInt64
  let protocolOut ← AccountView.readDataU64 pool
    (SZRLean.AccountLayout.Pool.protocolOwedOffset indexOut.toNat).toUInt64
  let actualIn ← AccountView.readDataU64 vaultIn 64
  let actualOut ← AccountView.readDataU64 vaultOut 64
  let inputFees ← checkedAdd64 holderIn protocolIn
  let outputFees ← checkedAdd64 holderOut protocolOut
  let inputPending ← AccountView.readDataU64 pool
    (SZRLean.AccountLayout.Pool.donationAmountOffset indexIn.toNat).toUInt64
  let outputPending ← AccountView.readDataU64 pool
    (SZRLean.AccountLayout.Pool.donationAmountOffset indexOut.toNat).toUInt64
  let inputCustody ← checkedAdd64 reserveIn
    (← checkedAdd64 inputFees inputPending)
  let outputCustody ← checkedAdd64 reserveOut
    (← checkedAdd64 outputFees outputPending)
  SolanaM.require (actualIn >= inputCustody) Err.invalidAccountData
  SolanaM.require (actualOut >= outputCustody) Err.invalidAccountData
  let amount ← loadU64 ixPtr 4
  let limit ← loadU64 ixPtr 12
  let weightIn ← AccountView.readDataU64 pool
    (SZRLean.AccountLayout.Pool.tokenWeightOffset indexIn.toNat).toUInt64
  let weightOut ← AccountView.readDataU64 pool
    (SZRLean.AccountLayout.Pool.tokenWeightOffset indexOut.toNat).toUInt64
  let scaleIn ← AccountView.readDataU8 pool
    (SZRLean.AccountLayout.Pool.tokenScaleExpOffset indexIn.toNat).toUInt64
  let scaleOut ← AccountView.readDataU8 pool
    (SZRLean.AccountLayout.Pool.tokenScaleExpOffset indexOut.toNat).toUInt64
  let fee ← AccountView.readDataU64 pool SZRLean.AccountLayout.Pool.swapFeeOffset.toUInt64
  let quoteData ← stackAlloc 24
  if exactIn then
    SZRLean.BoundedIndexMath.exactIn reserveIn reserveOut amount fee weightIn weightOut
      scaleIn scaleOut quoteData
  else
    SZRLean.BoundedIndexMath.exactOut reserveIn reserveOut amount fee weightIn weightOut
      scaleIn scaleOut quoteData
  let quoteAmountIn ← rawLoadU64 quoteData
  let quoteAmountOut ← rawLoadU64 (quoteData + 8)
  let quotePaidFee ← rawLoadU64 (quoteData + 16)
  if exactIn then
    SolanaM.require (quoteAmountOut >= limit) Err.invalidArgument
  else
    SolanaM.require (quoteAmountIn <= limit) Err.invalidArgument
  let unreleased ← AccountView.readDataU64 pool
    (SZRLean.AccountLayout.Pool.donationAmountOffset indexIn.toNat).toUInt64
  checkSwapInputCapacity pool indexIn quoteAmountIn unreleased
  let minOut := SZRLean.BoundedIndexMath.minimumRaw scaleOut
  SolanaM.require (reserveOut - quoteAmountOut >= minOut) Err.invalidArgument
  let protocolCut ← SZRLean.U256.mulDiv64 quotePaidFee 1_500 10_000
  let holderFee := quotePaidFee - protocolCut
  let reserveInNext ← checkedAdd64 reserveIn (quoteAmountIn - quotePaidFee)
  let reserveOutNext := reserveOut - quoteAmountOut
  SZRLean.OutflowAccounting.touch pool indexIn reserveIn now supply
  SZRLean.OutflowAccounting.touch pool indexOut reserveOut now supply
  SZRLean.OutflowAccounting.check pool indexOut reserveOutNext supply
  -- The EVM books reserves and swap fees before token movement. Do the same here so
  -- Token-2022 hooks observe the settled pool state during either transfer CPI.
  AccountView.writeDataU64 pool reserveInOffset.toUInt64 reserveInNext
  AccountView.writeDataU64 pool reserveOutOffset.toUInt64 reserveOutNext
  SZRLean.FeeAccounting.accrue pool indexIn quotePaidFee holderFee protocolCut supply
  if holderFee > 0 then bumpFeeEpoch pool
  let decimalsIn ← rawLoadU8 (configIn + 104)
  let decimalsOut ← rawLoadU8 (configOut + 104)
  if inputHook then
    transferCheckedWithShareHook programIn sourceIn mintIn vaultIn trader global innerIn
      sourceHolderIn destinationHolderIn validationIn hookProgramIn quoteAmountIn decimalsIn programId 0
  else
    CPI.tokenTransferChecked programIn sourceIn mintIn vaultIn trader quoteAmountIn decimalsIn
  addAssetLiability assetIn quoteAmountIn
  if outputHook then
    transferFromGlobalWithShareHook programOut vaultOut mintOut destinationOut global innerOut
      sourceHolderOut destinationHolderOut validationOut hookProgramOut quoteAmountOut decimalsOut programId
  else
    transferFromGlobal programOut vaultOut mintOut destinationOut global quoteAmountOut decimalsOut
  subtractAssetLiability assetOut quoteAmountOut
  SolanaM.require ((← AccountView.readDataU64 vaultIn 64) ==
    (← checkedAdd64 actualIn quoteAmountIn)) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU64 vaultOut 64) == actualOut - quoteAmountOut)
    Err.invalidAccountData
  requireAssetCovered vaultIn (← AccountView.readDataU64 assetIn
    SZRLean.AccountLayout.Asset.liabilityOffset.toUInt64)
  requireAssetCovered vaultOut (← AccountView.readDataU64 assetOut
    SZRLean.AccountLayout.Asset.liabilityOffset.toUInt64)
  -- EVM `Swapped`, as routes already emit per step.
  emitSwapEvent pool trader mintIn mintOut quoteAmountIn quoteAmountOut quotePaidFee
  if hasPoolHook && (poolHookFlags &&& 2) != 0 && !nestedHookCaller then
    requirePoolHookCallback poolHookInstructions poolHookProgram pool global trader mintIn mintOut
      poolHookExtraCount false quoteAmountIn quoteAmountOut programId

/-! ## LeanAMM V2 position staking (opcodes 25–29)

A venue's index-pool fees go to the LPs of the LeanAMM pool whose vault it is, by staked
liquidity. Stakers hand their position NFT to the stake pool. Only opcode 29 calls LeanAMM (its
ClaimFees, signed by the stake pool), so a LeanAMM upgrade cannot trap staked NFTs or index fees.
Before staked liquidity changes, every fee slot is harvested: the venue's newly earned fees are
added to the per-liquidity accumulator, or go to the protocol when nothing is staked. The fees
stay booked as the venue holder's until a staker claims them.

Accounts 0–8 are shared: signer, Global, Pool (w), share mint, venue share account, venue
holder (w), Venue record (w), stake pool (w), LeanAMM pool; inner Pools come last. -/

def leanAmmKey0 : UInt64 := 0x66ff2f90e637ebc2 -- E7t84KhzNoYonT5UmzYKPVvW3WJKazj2Q34A1fhiCDJs
def leanAmmKey1 : UInt64 := 0xc75182373f509181
def leanAmmKey2 : UInt64 := 0x3377b53e8fdaebd6
def leanAmmKey3 : UInt64 := 0x842e4232a7b1de85
def leanAmmPoolMagic : UInt64 := 0x324d4d414e41454c
def leanAmmPositionMagic : UInt64 := 0x32534f504e41454c

@[noinline] private def requireLeanAmmOwned (account : AccountView) (size : UInt64) (magic : UInt64) :
    SolanaM Unit := do
  let amm ← stackAlloc 32
  storeU64 amm 0 leanAmmKey0
  storeU64 amm 8 leanAmmKey1
  storeU64 amm 16 leanAmmKey2
  storeU64 amm 24 leanAmmKey3
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr account) amm) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen account) == size) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU64 account 0) == magic) Err.invalidAccountData

/-- Validate accounts 1–8 (and the inner Pools at `innerAt`), then release donations and sync
inner pools so the venue's fees are current. -/
@[noinline] private def checkStakeHead (innerAt n : UInt64) (readAmm : Bool) (programId : Ptr) :
    SolanaM Unit := do
  let global ← acct 1
  let pool ← acct 2
  let shareMint ← acct 3
  let venue ← acct 4
  let holder ← acct 5
  let venueRecord ← acct 6
  let ammPool ← acct 8
  checkProgramOwned global programId
  SolanaM.require ((← AccountView.dataLen global) == SZRLean.AccountLayout.Global.size.toUInt64)
    Err.invalidAccountData
  let globalSeed ← stackAlloc 32
  CPI.zeroWords globalSeed 0 4
  checkProgramAddress global tagGlobal globalSeed 255 programId
  checkProgramOwned pool programId
  checkWritable pool
  SolanaM.require ((← AccountView.dataLen pool) == SZRLean.AccountLayout.Pool.size.toUInt64 &&
    (← AccountView.readDataU8 pool SZRLean.AccountLayout.Pool.versionOffset.toUInt64) ==
      SZRLean.AccountLayout.version &&
    (← AccountView.readDataU8 pool SZRLean.AccountLayout.Pool.startedOffset.toUInt64) == 1)
    Err.invalidAccountData
  let poolSeed ← stackAlloc 32
  CPI.zeroWords poolSeed 0 4
  storeU64 poolSeed 0 (← AccountView.readDataU64 pool SZRLean.AccountLayout.Pool.poolIdOffset.toUInt64)
  checkExistingProgramAddress pool tagPool poolSeed
    (← AccountView.readDataU8 pool SZRLean.AccountLayout.Pool.poolBumpOffset.toUInt64) programId
  let innerCount ← AccountView.readDataU8 pool
    SZRLean.AccountLayout.Pool.innerPoolCountOffset.toUInt64
  SolanaM.require (innerCount <= 8 && n == innerAt + innerCount.toUInt64) Err.notEnoughAccountKeys
  SolanaM.require (← pubkeyEq (AccountView.dataPtr pool +
    SZRLean.AccountLayout.Pool.shareMintOffset.toUInt64) (AccountView.keyPtr shareMint))
    Err.invalidAccountData
  -- The venue: a share token account with its own holder record flagged as a venue.
  let token2022 ← stackAlloc 32
  storeU64 token2022 0 SZRLean.TransferHook.token2022Key0
  storeU64 token2022 8 SZRLean.TransferHook.token2022Key1
  storeU64 token2022 16 SZRLean.TransferHook.token2022Key2
  storeU64 token2022 24 SZRLean.TransferHook.token2022Key3
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr venue) token2022) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen venue) >= 165 &&
    (← AccountView.readDataU8 venue 108) == 1) Err.uninitializedAccount
  SolanaM.require (← pubkeyEq (AccountView.dataPtr venue) (AccountView.keyPtr shareMint))
    Err.invalidAccountData
  checkProgramOwned holder programId
  checkWritable holder
  SolanaM.require ((← AccountView.dataLen holder) == SZRLean.AccountLayout.Holder.size.toUInt64 &&
    (← AccountView.readDataU8 holder SZRLean.AccountLayout.Holder.versionOffset.toUInt64) ==
      SZRLean.AccountLayout.version &&
    (← AccountView.readDataU8 holder SZRLean.AccountLayout.Holder.feeCountOffset.toUInt64) ==
      (← AccountView.readDataU8 pool SZRLean.AccountLayout.Pool.feeCountOffset.toUInt64) &&
    (← AccountView.readDataU8 holder SZRLean.AccountLayout.Holder.venueOffset.toUInt64) == 1)
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr holder +
    SZRLean.AccountLayout.Holder.poolKeyOffset.toUInt64) (AccountView.keyPtr pool))
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr holder +
    SZRLean.AccountLayout.Holder.tokenAccountKeyOffset.toUInt64) (AccountView.keyPtr venue))
    Err.invalidAccountData
  checkExistingProgramAddress holder tagHolder (AccountView.keyPtr venue)
    (← AccountView.readDataU8 holder SZRLean.AccountLayout.Holder.bumpOffset.toUInt64) programId
  checkProgramOwned venueRecord programId
  SolanaM.require ((← AccountView.dataLen venueRecord) == SZRLean.AccountLayout.Venue.size.toUInt64 &&
    (← AccountView.readDataU8 venueRecord SZRLean.AccountLayout.Venue.isVenueOffset.toUInt64) == 1)
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr venueRecord +
    SZRLean.AccountLayout.Venue.ownerKeyOffset.toUInt64) (AccountView.keyPtr venue))
    Err.invalidAccountData
  checkExistingProgramAddress venueRecord tagVenue (AccountView.keyPtr venue)
    (← AccountView.readDataU8 venueRecord SZRLean.AccountLayout.Venue.bumpOffset.toUInt64) programId
  -- The LeanAMM V2 pool whose A or B vault is this venue. Unstake and claim compare keys with
  -- our own records only, so a LeanAMM upgrade cannot lock staked NFTs or fees.
  if readAmm then
    requireLeanAmmOwned ammPool 1024 leanAmmPoolMagic
    SolanaM.require ((← pubkeyEq (AccountView.dataPtr ammPool + 80) (AccountView.keyPtr venue)) ||
      (← pubkeyEq (AccountView.dataPtr ammPool + 112) (AccountView.keyPtr venue))) Err.invalidArgument
  let supply ← AccountView.readDataU64 pool SZRLean.AccountLayout.Pool.supplyOffset.toUInt64
  let feeCount ← AccountView.readDataU8 pool SZRLean.AccountLayout.Pool.feeCountOffset.toUInt64
  let tokenCount ← AccountView.readDataU8 pool SZRLean.AccountLayout.Pool.tokenCountOffset.toUInt64
  let now ← SZRLean.FeeAccounting.timestamp
  SZRLean.FeeAccounting.releaseAll pool feeCount.toUInt64 now supply
  syncInnerPoolsLoop pool innerAt 0 tokenCount.toUInt64 tokenCount.toUInt64 now supply programId

/-- The stake pool must be the one this venue's record hands its fees to. -/
@[noinline] private def checkStakePool (programId : Ptr) : SolanaM Unit := do
  let stakePool ← acct 7
  let venueRecord ← acct 6
  checkProgramOwned stakePool programId
  checkWritable stakePool
  SolanaM.require ((← AccountView.dataLen stakePool) == SZRLean.AccountLayout.StakePool.size.toUInt64 &&
    (← AccountView.readDataU8 venueRecord SZRLean.AccountLayout.Venue.stakedOffset.toUInt64) == 1)
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr venueRecord +
    SZRLean.AccountLayout.Venue.adapterOffset.toUInt64) (AccountView.keyPtr stakePool))
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr stakePool +
    SZRLean.AccountLayout.StakePool.ammPoolOffset.toUInt64) (AccountView.keyPtr (← acct 8)))
    Err.invalidAccountData

/-- Book the venue's fees in slot `index` earned since the last harvest. -/
@[noinline] private def harvestSlot (stakePool pool holder : AccountView) (index balance : UInt64) :
    SolanaM Unit := do
  let earned ← SZRLean.TransferHook.settleHolder pool holder index balance
  let reservedOffset := SZRLean.AccountLayout.StakePool.reservedOffset.toUInt64 + index * 8
  let reserved ← AccountView.readDataU64 stakePool reservedOffset
  SolanaM.require (earned >= reserved) Err.invalidAccountData
  let fresh := earned - reserved
  if fresh > 0 then
    let liquidity ← AccountView.readDataU64 stakePool
      SZRLean.AccountLayout.StakePool.liquidityOffset.toUInt64
    if liquidity == 0 then do
      -- Nothing staked: the protocol takes it, as with a venue whose adapter is revoked.
      let owedOffset := (SZRLean.AccountLayout.Pool.holderFeesOwedOffset index.toNat).toUInt64
      let owed ← AccountView.readDataU64 pool owedOffset
      let all := fresh
      let fresh := if all <= owed then all else owed
      AccountView.writeDataU64 holder
        (SZRLean.AccountLayout.Holder.earnedOffset index.toNat).toUInt64 (reserved + (all - fresh))
      AccountView.writeDataU64 pool owedOffset (owed - fresh)
      let protocolOffset := (SZRLean.AccountLayout.Pool.protocolOwedOffset index.toNat).toUInt64
      AccountView.writeDataU64 pool protocolOffset
        (← checkedAdd64 (← AccountView.readDataU64 pool protocolOffset) fresh)
      emitTokenEvent eventSentToProtocol (AccountView.keyPtr pool) (AccountView.keyPtr (← acct 4))
        (AccountView.dataPtr pool + (SZRLean.AccountLayout.Pool.tokenMintOffset index.toNat).toUInt64)
        (AccountView.dataPtr (← acct 1) + SZRLean.AccountLayout.Global.protocolOffset.toUInt64)
        fresh index
    else do
      let delta ← stackAlloc 32
      SZRLean.U256.mulQ128DivInto fresh liquidity delta
      let acc := AccountView.dataPtr stakePool +
        (SZRLean.AccountLayout.StakePool.accOffset.toUInt64 + index * 32)
      SZRLean.U256.addInto acc delta acc
      AccountView.writeDataU64 stakePool reservedOffset earned

private def harvestLoop (stakePool pool holder : AccountView) (index count balance fuel : UInt64) :
    SolanaM Unit := do
  if h : fuel = 0 then return ()
  if index >= count then return ()
  harvestSlot stakePool pool holder index balance
  harvestLoop stakePool pool holder (index + 1) count balance (fuel - 1)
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

/-- Settle a staker's every fee slot at `liquidity`; returns the sum of what it is owed. -/
private def settleStakerLoop (stakePool staker : AccountView) (index count liquidity total fuel : UInt64) :
    SolanaM UInt64 := do
  if h : fuel = 0 then return total
  if index >= count then return total
  let owed ← SZRLean.TransferHook.settleHolder stakePool staker index liquidity
  settleStakerLoop stakePool staker (index + 1) count liquidity (total ||| owed) (fuel - 1)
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

@[noinline] private def harvestAll : SolanaM Unit := do
  let pool ← acct 2
  let feeCount ← AccountView.readDataU8 pool SZRLean.AccountLayout.Pool.feeCountOffset.toUInt64
  harvestLoop (← acct 7) pool (← acct 5) 0 feeCount.toUInt64
    (← AccountView.readDataU64 (← acct 4) 64) 16

/-- Fill a freshly allocated StakePool for `venue` of index `pool` and LeanAMM pool `ammPool`. -/
private def writeStakePoolRecord (stakePool pool venue ammPool : AccountView) (bump : UInt8) :
    SolanaM Unit := do
  CPI.zeroWords (AccountView.dataPtr stakePool) 0 (SZRLean.AccountLayout.StakePool.size.toUInt64 >>> 3)
  AccountView.writeDataU8 stakePool SZRLean.AccountLayout.StakePool.versionOffset.toUInt64
    SZRLean.AccountLayout.version
  AccountView.writeDataU8 stakePool SZRLean.AccountLayout.StakePool.bumpOffset.toUInt64 bump
  pubkeyCopy (AccountView.dataPtr stakePool + SZRLean.AccountLayout.StakePool.poolKeyOffset.toUInt64)
    (AccountView.keyPtr pool)
  pubkeyCopy (AccountView.dataPtr stakePool + SZRLean.AccountLayout.StakePool.venueKeyOffset.toUInt64)
    (AccountView.keyPtr venue)
  pubkeyCopy (AccountView.dataPtr stakePool + SZRLean.AccountLayout.StakePool.ammPoolOffset.toUInt64)
    (AccountView.keyPtr ammPool)

/-- Opcode 25: the venue's adapter hands its fees to the stakers of its LeanAMM pool, for good.
Data `[25, bump, rent_top_up:u64]`; account 9 System Program, 10 the signer's Adapter record
(approved); inner Pools from 11. -/
private def initStaking
    (adapterKey : AccountView) (n : UInt64) (ixPtr : Ptr) (ixLen : UInt64)
    (programId : Ptr) : SolanaM Unit := do
  SolanaM.require (ixLen == 10) Err.invalidInstructionData
  SolanaM.require (n >= 11) Err.notEnoughAccountKeys
  checkStakeHead 11 n true programId
  SolanaM.require (← AccountView.isSigner adapterKey) Err.missingRequiredSignature
  -- A revoked adapter cannot hand the venue to stakers.
  let adapterRecord ← acct 10
  validateAdapterRecord adapterKey adapterRecord programId
  SolanaM.require ((← AccountView.readDataU8 adapterRecord
    SZRLean.AccountLayout.Adapter.approvedOffset.toUInt64) == 1) Err.invalidArgument
  let venue ← acct 4
  let venueRecord ← acct 6
  let stakePool ← acct 7
  let systemProgram ← acct 9
  checkWritable venueRecord
  SolanaM.require ((← AccountView.readDataU8 venueRecord
    SZRLean.AccountLayout.Venue.stakedOffset.toUInt64) == 0) Err.accountAlreadyInitialized
  SolanaM.require (← pubkeyEq (AccountView.dataPtr venueRecord +
    SZRLean.AccountLayout.Venue.adapterOffset.toUInt64) (AccountView.keyPtr adapterKey))
    Err.invalidArgument
  CPI.checkSystemProg systemProgram
  checkWritable stakePool
  SolanaM.require ((← AccountView.dataLen stakePool) == 0) Err.accountAlreadyInitialized
  let bump ← loadU8 ixPtr 1
  checkProgramAddress stakePool tagStakePool (AccountView.keyPtr venue) bump programId
  let topUp ← loadU64 ixPtr 2
  if topUp > 0 then
    checkWritable adapterKey
    CPI.systemTransfer systemProgram adapterKey stakePool topUp
  CPI.systemAllocateSigned systemProgram stakePool SZRLean.AccountLayout.StakePool.size.toUInt64
    tagStakePool (AccountView.keyPtr venue) bump
  CPI.systemAssignSigned systemProgram stakePool programId tagStakePool (AccountView.keyPtr venue) bump
  writeStakePoolRecord stakePool (← acct 2) venue (← acct 8) bump
  -- The adapter can no longer collect: its key is replaced by the stake pool's, which never signs.
  pubkeyCopy (AccountView.dataPtr venueRecord + SZRLean.AccountLayout.Venue.adapterOffset.toUInt64)
    (AccountView.keyPtr stakePool)
  AccountView.writeDataU8 venueRecord SZRLean.AccountLayout.Venue.stakedOffset.toUInt64 1
  -- Fees the venue earned before staking opened go to the protocol.
  harvestAll

/-- A LeanAMM position of this stake pool's AMM pool for `nftMint`; returns its liquidity. -/
@[noinline] private def positionLiquidity (position nftMint : AccountView) : SolanaM UInt64 := do
  requireLeanAmmOwned position 320 leanAmmPositionMagic
  SolanaM.require (← pubkeyEq (AccountView.dataPtr position + 8) (AccountView.keyPtr (← acct 8)))
    Err.invalidArgument
  SolanaM.require (← pubkeyEq (AccountView.dataPtr position + 40) (AccountView.keyPtr nftMint))
    Err.invalidArgument
  -- Unlocked + locked for ever + vesting: only the NFT holder can change the sum.
  return ← checkedAdd64 (← AccountView.readDataU64 position 72)
    (← checkedAdd64 (← AccountView.readDataU64 position 80) (← AccountView.readDataU64 position 88))

/-- Stake/unstake accounts 9–15: System Program, position, NFT mint, the staker's NFT account (w),
the stake pool's NFT account (w), Staker record (w), SPL Token; inner Pools from 16. -/
@[noinline] private def checkCustody (programId : Ptr) : SolanaM Unit := do
  let nftMint ← acct 11
  let custody ← acct 13
  let tokenProgram ← acct 15
  CPI.checkTokenOr2022Prog tokenProgram
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr nftMint) (AccountView.keyPtr tokenProgram))
    Err.illegalOwner
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr custody) (AccountView.keyPtr tokenProgram))
    Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen custody) >= 165) Err.accountDataTooSmall
  SolanaM.require (← pubkeyEq (AccountView.dataPtr custody) (AccountView.keyPtr nftMint))
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr custody + 32) (AccountView.keyPtr (← acct 7)))
    Err.invalidAccountData
  let _ := programId

/-- An existing Staker record of this stake pool and position. -/
@[noinline] private def checkStaker (staker position : AccountView) (programId : Ptr) : SolanaM Unit := do
  checkProgramOwned staker programId
  checkWritable staker
  SolanaM.require ((← AccountView.dataLen staker) == SZRLean.AccountLayout.Staker.size.toUInt64)
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr staker +
    SZRLean.AccountLayout.Holder.poolKeyOffset.toUInt64) (AccountView.keyPtr (← acct 7)))
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr staker +
    SZRLean.AccountLayout.Staker.positionOffset.toUInt64) (AccountView.keyPtr position))
    Err.invalidAccountData

/-- Move a Staker record's unclaimed fees (account 14) to protocol debt, slot by slot. -/
@[noinline] private def forfeitSlot (index : UInt64) : SolanaM Unit := do
  let pool ← acct 2
  let holder ← acct 5
  let stakePool ← acct 7
  let staker ← acct 14
  let earnedOffset := (SZRLean.AccountLayout.Holder.earnedOffset index.toNat).toUInt64
  let amount ← AccountView.readDataU64 staker earnedOffset
  if amount > 0 then
    AccountView.writeDataU64 staker earnedOffset 0
    let earned ← AccountView.readDataU64 holder earnedOffset
    let reservedOffset := SZRLean.AccountLayout.StakePool.reservedOffset.toUInt64 + index * 8
    let reserved ← AccountView.readDataU64 stakePool reservedOffset
    let owedOffset := (SZRLean.AccountLayout.Pool.holderFeesOwedOffset index.toNat).toUInt64
    let owed ← AccountView.readDataU64 pool owedOffset
    SolanaM.require (amount <= reserved && reserved <= earned) Err.invalidAccountData
    AccountView.writeDataU64 holder earnedOffset (earned - amount)
    AccountView.writeDataU64 stakePool reservedOffset (reserved - amount)
    -- Nested-sync dust can leave the bucket short of what was earned: move what it holds.
    let moved := if amount <= owed then amount else owed
    AccountView.writeDataU64 pool owedOffset (owed - moved)
    let protocolOffset := (SZRLean.AccountLayout.Pool.protocolOwedOffset index.toNat).toUInt64
    AccountView.writeDataU64 pool protocolOffset
      (← checkedAdd64 (← AccountView.readDataU64 pool protocolOffset) moved)

private def forfeitLoop (index count fuel : UInt64) : SolanaM Unit := do
  if h : fuel = 0 then return ()
  if index >= count then return ()
  forfeitSlot index
  forfeitLoop (index + 1) count (fuel - 1)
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

/-- Opcode 26: stake a position NFT. Data `[26, staker_bump, rent_top_up:u64]`. -/
private def stakePosition
    (signer : AccountView) (n : UInt64) (ixPtr : Ptr) (ixLen : UInt64)
    (programId : Ptr) : SolanaM Unit := do
  SolanaM.require (ixLen == 10) Err.invalidInstructionData
  SolanaM.require (n >= 16) Err.notEnoughAccountKeys
  SolanaM.require (← AccountView.isSigner signer) Err.missingRequiredSignature
  checkStakeHead 16 n true programId
  checkStakePool programId
  checkCustody programId
  let stakePool ← acct 7
  let systemProgram ← acct 9
  let position ← acct 10
  let nftMint ← acct 11
  let staker ← acct 14
  -- One indivisible NFT: with a second unit the staker could keep control of the position (and
  -- pull its liquidity) while the staked unit keeps earning.
  SolanaM.require ((← AccountView.dataLen nftMint) >= 82 &&
    (← AccountView.readDataU64 nftMint 36) == 1 && (← AccountView.readDataU8 nftMint 44) == 0)
    Err.invalidArgument
  -- Classic SPL only: a Token-2022 NFT could carry a permanent delegate that pulls it from custody.
  checkTokenProg (← acct 15)
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr nftMint) (AccountView.keyPtr (← acct 15)))
    Err.incorrectProgramId
  -- Nobody but LeanAMM can mint a second unit later (LeanAMM revokes the authority).
  let mintAuthTag ← AccountView.readDataU32 nftMint 0
  SolanaM.require (mintAuthTag == 0 || (mintAuthTag == 1 &&
    (← pubkeyEq (AccountView.dataPtr nftMint + 4) (AccountView.dataPtr (← acct 8) + 144))))
    Err.invalidAccountData
  let liquidity ← positionLiquidity position nftMint
  SolanaM.require (liquidity > 0) Err.invalidArgument
  harvestAll
  let feeCount := (← AccountView.readDataU8 (← acct 2)
    SZRLean.AccountLayout.Pool.feeCountOffset.toUInt64).toUInt64
  if (← AccountView.dataLen staker) == 0 then do
    CPI.checkSystemProg systemProgram
    checkWritable staker
    let bump ← loadU8 ixPtr 1
    checkProgramAddress staker tagStaker (AccountView.keyPtr position) bump programId
    let topUp ← loadU64 ixPtr 2
    if topUp > 0 then
      checkWritable signer
      CPI.systemTransfer systemProgram signer staker topUp
    CPI.systemAllocateSigned systemProgram staker SZRLean.AccountLayout.Staker.size.toUInt64
      tagStaker (AccountView.keyPtr position) bump
    CPI.systemAssignSigned systemProgram staker programId tagStaker (AccountView.keyPtr position) bump
    CPI.zeroWords (AccountView.dataPtr staker) 0 (SZRLean.AccountLayout.Staker.size.toUInt64 >>> 3)
    AccountView.writeDataU8 staker SZRLean.AccountLayout.Holder.versionOffset.toUInt64
      SZRLean.AccountLayout.version
    AccountView.writeDataU8 staker SZRLean.AccountLayout.Holder.feeCountOffset.toUInt64
      feeCount.toUInt8
    AccountView.writeDataU8 staker SZRLean.AccountLayout.Holder.bumpOffset.toUInt64 bump
    pubkeyCopy (AccountView.dataPtr staker + SZRLean.AccountLayout.Holder.poolKeyOffset.toUInt64)
      (AccountView.keyPtr stakePool)
    pubkeyCopy (AccountView.dataPtr staker + SZRLean.AccountLayout.Staker.positionOffset.toUInt64)
      (AccountView.keyPtr position)
    pubkeyCopy (AccountView.dataPtr staker + SZRLean.AccountLayout.Staker.nftMintOffset.toUInt64)
      (AccountView.keyPtr nftMint)
  else
    checkStaker staker position programId
  SolanaM.require ((← AccountView.readDataU64 staker
    SZRLean.AccountLayout.Staker.liquidityOffset.toUInt64) == 0) Err.accountAlreadyInitialized
  -- Checkpoints to now. A new holder of the NFT takes the record over; what the previous
  -- owner left unclaimed goes to the protocol.
  let _ ← settleStakerLoop stakePool staker 0 feeCount 0 0 16
  let ownerPtr := AccountView.dataPtr staker + SZRLean.AccountLayout.Staker.ownerOffset.toUInt64
  if !(← pubkeyEq ownerPtr (AccountView.keyPtr signer)) then
    forfeitLoop 0 feeCount 16
    pubkeyCopy ownerPtr (AccountView.keyPtr signer)
  AccountView.writeDataU64 staker SZRLean.AccountLayout.Staker.liquidityOffset.toUInt64 liquidity
  let totalOffset := SZRLean.AccountLayout.StakePool.liquidityOffset.toUInt64
  AccountView.writeDataU64 stakePool totalOffset
    (← checkedAdd64 (← AccountView.readDataU64 stakePool totalOffset) liquidity)
  CPI.tokenTransferChecked (← acct 15) (← acct 12) nftMint (← acct 13) signer 1 0

/-- Opcode 27: unstake; the NFT goes to account 12. Data `[27]`. -/
private def unstakePosition
    (signer : AccountView) (n : UInt64) (_ixPtr : Ptr) (ixLen : UInt64)
    (programId : Ptr) : SolanaM Unit := do
  SolanaM.require (ixLen == 1) Err.invalidInstructionData
  SolanaM.require (n >= 16) Err.notEnoughAccountKeys
  SolanaM.require (← AccountView.isSigner signer) Err.missingRequiredSignature
  checkStakeHead 16 n false programId
  checkStakePool programId
  checkCustody programId
  let stakePool ← acct 7
  let position ← acct 10
  let nftMint ← acct 11
  let staker ← acct 14
  checkStaker staker position programId
  SolanaM.require (← pubkeyEq (AccountView.dataPtr staker +
    SZRLean.AccountLayout.Staker.nftMintOffset.toUInt64) (AccountView.keyPtr nftMint))
    Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr staker +
    SZRLean.AccountLayout.Staker.ownerOffset.toUInt64) (AccountView.keyPtr signer))
    Err.missingRequiredSignature
  let liquidity ← AccountView.readDataU64 staker SZRLean.AccountLayout.Staker.liquidityOffset.toUInt64
  SolanaM.require (liquidity > 0) Err.uninitializedAccount
  harvestAll
  let feeCount := (← AccountView.readDataU8 (← acct 2)
    SZRLean.AccountLayout.Pool.feeCountOffset.toUInt64).toUInt64
  let _ ← settleStakerLoop stakePool staker 0 feeCount liquidity 0 16
  AccountView.writeDataU64 staker SZRLean.AccountLayout.Staker.liquidityOffset.toUInt64 0
  let totalOffset := SZRLean.AccountLayout.StakePool.liquidityOffset.toUInt64
  let total ← AccountView.readDataU64 stakePool totalOffset
  SolanaM.require (liquidity <= total) Err.invalidAccountData
  AccountView.writeDataU64 stakePool totalOffset (total - liquidity)
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr (← acct 12)) (AccountView.keyPtr (← acct 13))))
    Err.invalidArgument
  CPI.tokenTransferCheckedSigned (← acct 15) (← acct 13) nftMint (← acct 12) stakePool 1 0
    tagStakePool (AccountView.keyPtr (← acct 4))
    (← AccountView.readDataU8 stakePool SZRLean.AccountLayout.StakePool.bumpOffset.toUInt64)

/-- Pay `amount` of fee slot `index` from Global custody (accounts 11–15: mint, vault (w),
destination (w), token program, Asset record (w)). `hookAt`: when the fee mint is an inner pool's share, the four hook accounts (the Global
vault's holder, the destination's holder, validation, hook program) start there, after the
`innerCount` inner Pools from 16. -/
@[noinline] private def payStakerFees (index amount innerCount hookAt : UInt64) (hooked : Bool)
    (programId : Ptr) : SolanaM Unit := do
  let global ← acct 1
  let pool ← acct 2
  let mint ← acct 11
  let vault ← acct 12
  let destination ← acct 13
  let tokenProgram ← acct 14
  let asset ← acct 15
  let config := AccountView.dataPtr pool + (SZRLean.AccountLayout.Pool.tokenMintOffset index.toNat).toUInt64
  SolanaM.require (← pubkeyEq (AccountView.keyPtr mint) config) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.keyPtr tokenProgram) (config + 32)) Err.incorrectProgramId
  SolanaM.require (← pubkeyEq (AccountView.keyPtr vault) (config + 64)) Err.invalidAccountData
  CPI.checkTokenOr2022Prog tokenProgram
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mint) (AccountView.keyPtr tokenProgram))
    Err.illegalOwner
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr vault) (AccountView.keyPtr tokenProgram))
    Err.illegalOwner
  SolanaM.require ((← checkPoolMintExtensions mint tokenProgram programId) == hooked)
    Err.invalidArgument
  SolanaM.require ((← AccountView.dataLen vault) >= 165) Err.accountDataTooSmall
  SolanaM.require (← pubkeyEq (AccountView.dataPtr vault + 32) (AccountView.keyPtr global))
    Err.invalidAccountData
  let _ ← validateAssetRecord asset mint vault tokenProgram programId
  checkWritable asset
  SolanaM.require ((← AccountView.dataLen destination) >= 165) Err.accountDataTooSmall
  SolanaM.require (← pubkeyEq (AccountView.dataPtr destination + 32) (AccountView.keyPtr (← acct 0)))
    Err.invalidAccountData
  let owedOffset := (SZRLean.AccountLayout.Pool.holderFeesOwedOffset index.toNat).toUInt64
  let owed ← AccountView.readDataU64 pool owedOffset
  SolanaM.require (amount <= owed) Err.invalidAccountData
  AccountView.writeDataU64 pool owedOffset (owed - amount)
  let decimals ← rawLoadU8 (config + 104)
  if hooked then
    let innerPool ← findInnerPoolForShare 16 mint innerCount
    transferFromGlobalWithShareHook tokenProgram vault mint destination global innerPool
      (← acct hookAt) (← acct (hookAt + 1)) (← acct (hookAt + 2)) (← acct (hookAt + 3))
      amount decimals programId
  else
    transferFromGlobal tokenProgram vault mint destination global amount decimals
  subtractAssetLiability asset amount
  requireAssetCovered vault (← AccountView.readDataU64 asset
    SZRLean.AccountLayout.Asset.liabilityOffset.toUInt64)
  emitTokenEvent eventCollected (AccountView.keyPtr pool) (AccountView.keyPtr (← acct 0))
    (AccountView.keyPtr mint) (AccountView.keyPtr destination) amount 0

/-- Opcode 28: claim a staker's fees in one slot. Data `[28, index]`. Accounts 9 position,
10 Staker record (w), 11–15 as `payStakerFees`; inner Pools from 16, then, when the fee mint is
an inner pool's share, its four hook accounts. -/
private def claimStakerFees
    (signer : AccountView) (n : UInt64) (ixPtr : Ptr) (ixLen : UInt64)
    (programId : Ptr) : SolanaM Unit := do
  SolanaM.require (ixLen == 2) Err.invalidInstructionData
  SolanaM.require (n >= 16) Err.notEnoughAccountKeys
  SolanaM.require (← AccountView.isSigner signer) Err.missingRequiredSignature
  let hooked ← checkPoolMintExtensions (← acct 11) (← acct 14) programId
  SolanaM.require (!hooked || n >= 20) Err.notEnoughAccountKeys
  let headN := if hooked then n - 4 else n
  checkStakeHead 16 headN false programId
  checkStakePool programId
  let pool ← acct 2
  let holder ← acct 5
  let stakePool ← acct 7
  let staker ← acct 10
  checkStaker staker (← acct 9) programId
  SolanaM.require (← pubkeyEq (AccountView.dataPtr staker +
    SZRLean.AccountLayout.Staker.ownerOffset.toUInt64) (AccountView.keyPtr signer))
    Err.missingRequiredSignature
  let index := (← loadU8 ixPtr 1).toUInt64
  SolanaM.require (index < (← AccountView.readDataU8 pool
    SZRLean.AccountLayout.Pool.feeCountOffset.toUInt64).toUInt64) Err.invalidArgument
  harvestSlot stakePool pool holder index (← AccountView.readDataU64 (← acct 4) 64)
  let amount ← SZRLean.TransferHook.settleHolder stakePool staker index
    (← AccountView.readDataU64 staker SZRLean.AccountLayout.Staker.liquidityOffset.toUInt64)
  -- Pay at most the pool's holder-fee bucket (nested-sync dust can leave it short, as in opcode 6);
  -- the rest stays owed to the staker.
  let owed ← AccountView.readDataU64 pool
    (SZRLean.AccountLayout.Pool.holderFeesOwedOffset index.toNat).toUInt64
  let paid := if amount <= owed then amount else owed
  if paid > 0 then
    let earnedOffset := (SZRLean.AccountLayout.Holder.earnedOffset index.toNat).toUInt64
    AccountView.writeDataU64 staker earnedOffset (amount - paid)
    let reservedOffset := SZRLean.AccountLayout.StakePool.reservedOffset.toUInt64 + index * 8
    let earned ← AccountView.readDataU64 holder earnedOffset
    let reserved ← AccountView.readDataU64 stakePool reservedOffset
    SolanaM.require (paid <= reserved && reserved <= earned) Err.invalidAccountData
    AccountView.writeDataU64 holder earnedOffset (earned - paid)
    AccountView.writeDataU64 stakePool reservedOffset (reserved - paid)
    payStakerFees index paid (headN - 16) headN hooked programId

/-- LeanAMM V2 ClaimFees (op 4, no hook accounts) for the staked position, signed by the stake
pool that holds its NFT: `accs` are the 13 accounts in LeanAMM's order. -/
@[noinline] private def invokeAmmClaim (accs : Ptr) (stakePool venue : AccountView) : SolanaM Unit := do
  let buf ← stackAlloc 1112
  let metas := buf + 40
  let infos := buf + 40 + 13 * 16
  let data := buf + 40 + 13 * 16 + 13 * 56
  let sbuf := data + 8
  storeU8 data 0 4
  storeU8 data 1 0
  storeU8 data 2 0
  -- payer (stake pool, signs), pool, authority, position, custody NFT account (read-only), mint A,
  -- mint B, vault A, vault B, destination A, destination B, program A, program B.
  let writable : UInt64 := 0x078A -- bits 1, 3, 7, 8, 9, 10
  writeLoop metas infos accs writable 0 13
  CPI.writeMeta metas stakePool 0 1
  CPI.writeInstruction buf (AccountView.keyPtr (← acct 9)) metas 13 data 3
  let seeds := sbuf + 8
  let signers := sbuf + 56
  storeU32 sbuf 0 tagStakePool
  storeU8 sbuf 4 (← AccountView.readDataU8 stakePool SZRLean.AccountLayout.StakePool.bumpOffset.toUInt64)
  storeU64 seeds 0 sbuf
  storeU64 seeds 8 4
  storeU64 seeds 16 (AccountView.keyPtr venue)
  storeU64 seeds 24 32
  storeU64 seeds 32 (sbuf + 4)
  storeU64 seeds 40 1
  storeU64 signers 0 seeds
  storeU64 signers 8 3
  let rc ← sysInvokeSignedC buf infos 13 signers 1
  SolanaM.require (rc == 0) rc
where
  writeLoop (metas infos accs writable i fuel : UInt64) : SolanaM Unit := do
    if h : fuel = 0 then return ()
    let a ← loadU64 accs (i * 8)
    CPI.writeMeta (metas + i * 16) a (if (writable >>> i) &&& 1 == 1 then 1 else 0) 0
    CPI.writeAccountInfo (infos + i * 56) a
    writeLoop metas infos accs writable (i + 1) (fuel - 1)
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

/-- Opcode 29: the staker of a LeanAMM position claims its LeanAMM LP fees while the NFT stays
staked. Data `[29]`. Accounts 0–8 as staking (8 the LeanAMM pool, writable; 3 the share mint,
writable), 9 LeanAMM V2, 10 position (w), 11 position NFT mint, 12 LeanAMM pool authority, 13 the
stake pool's NFT account, 14 Staker record, 15 SPL Token, 16 Token-2022, 17 the pool's other mint,
18 its token program, 19 LeanAMM's vault of it (w), 20 the staker's share account (w), 21 its
holder record (w), 22 the staker's account of the other mint (w), 23 the share mint's validation
account, then the pool's writable inner Pool PDAs (in token order). The stake pool signs LeanAMM's ClaimFees with the share hook switched off (the hook is
this program, which cannot be re-entered through LeanAMM and Token-2022), then the share leg's
holder fees are settled here, as the hook would have, for exactly the shares that moved. -/
private def claimStakedAmmFees
    (signer : AccountView) (n : UInt64) (_ixPtr : Ptr) (ixLen : UInt64)
    (programId : Ptr) : SolanaM Unit := do
  SolanaM.require (ixLen == 1) Err.invalidInstructionData
  SolanaM.require (n >= 24) Err.notEnoughAccountKeys
  SolanaM.require (← AccountView.isSigner signer) Err.missingRequiredSignature
  checkStakeHead 24 n true programId
  checkStakePool programId
  checkCustody programId
  let global ← acct 1
  let pool ← acct 2
  let shareMint ← acct 3
  let venue ← acct 4
  let venueHolder ← acct 5
  let stakePool ← acct 7
  let ammPool ← acct 8
  let amm ← acct 9
  let position ← acct 10
  let nftMint ← acct 11
  let staker ← acct 14
  let token2022 ← acct 16
  let otherMint ← acct 17
  let otherProgram ← acct 18
  let otherVault ← acct 19
  let shareDest ← acct 20
  let shareHolder ← acct 21
  let otherDest ← acct 22
  let validation ← acct 23
  checkStaker staker position programId
  SolanaM.require (← pubkeyEq (AccountView.dataPtr staker +
    SZRLean.AccountLayout.Staker.ownerOffset.toUInt64) (AccountView.keyPtr signer))
    Err.missingRequiredSignature
  SolanaM.require (← pubkeyEq (AccountView.dataPtr staker +
    SZRLean.AccountLayout.Staker.nftMintOffset.toUInt64) (AccountView.keyPtr nftMint))
    Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU64 staker
    SZRLean.AccountLayout.Staker.liquidityOffset.toUInt64) > 0) Err.uninitializedAccount
  -- LeanAMM itself, this position of this pool, and this NFT.
  let k := AccountView.keyPtr amm
  SolanaM.require ((← loadU64 k 0) == leanAmmKey0 && (← loadU64 k 8) == leanAmmKey1 &&
    (← loadU64 k 16) == leanAmmKey2 && (← loadU64 k 24) == leanAmmKey3) Err.incorrectProgramId
  requireLeanAmmOwned position 320 leanAmmPositionMagic
  let q := AccountView.dataPtr position
  SolanaM.require ((← pubkeyEq (q + 8) (AccountView.keyPtr ammPool)) &&
    (← pubkeyEq (q + 40) (AccountView.keyPtr nftMint))) Err.invalidAccountData
  -- Which side is the share: the venue is vault A (80) or vault B (112).
  let d := AccountView.dataPtr ammPool
  let shareIsA ← pubkeyEq (d + 80) (AccountView.keyPtr venue)
  let (shareMintAt, otherMintAt, otherVaultAt) :=
    if shareIsA then ((16 : UInt64), (48 : UInt64), (112 : UInt64)) else (48, 16, 80)
  SolanaM.require ((← pubkeyEq (d + shareMintAt) (AccountView.keyPtr shareMint)) &&
    (← pubkeyEq (d + otherMintAt) (AccountView.keyPtr otherMint)) &&
    (← pubkeyEq (d + otherVaultAt) (AccountView.keyPtr otherVault)) &&
    (← pubkeyEq (d + 144) (AccountView.keyPtr (← acct 12)))) Err.invalidAccountData
  checkToken2022 token2022
  CPI.checkTokenOr2022Prog otherProgram
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr otherMint) (AccountView.keyPtr otherProgram))
    Err.illegalOwner
  -- Another share of this program would run this hook inside LeanAMM: refused.
  SolanaM.require (!(← checkPoolMintExtensions otherMint otherProgram programId)) Err.invalidArgument
  -- Both destinations are the staker's own accounts of the right mints.
  SolanaM.require ((← pubkeyEq (AccountView.ownerPtr shareDest) (AccountView.keyPtr token2022)) &&
    (← AccountView.dataLen shareDest) >= 165 &&
    (← pubkeyEq (AccountView.dataPtr shareDest) (AccountView.keyPtr shareMint)) &&
    (← pubkeyEq (AccountView.dataPtr shareDest + 32) (AccountView.keyPtr signer))) Err.invalidAccountData
  SolanaM.require ((← pubkeyEq (AccountView.ownerPtr otherDest) (AccountView.keyPtr otherProgram)) &&
    (← AccountView.dataLen otherDest) >= 165 &&
    (← pubkeyEq (AccountView.dataPtr otherDest) (AccountView.keyPtr otherMint)) &&
    (← pubkeyEq (AccountView.dataPtr otherDest + 32) (AccountView.keyPtr signer))) Err.invalidAccountData
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr shareDest) (AccountView.keyPtr venue))) Err.invalidArgument
  let venueBefore ← AccountView.readDataU64 venue 64
  let destBefore ← AccountView.readDataU64 shareDest 64
  let liq0 ← loadU64 q 72
  let liq1 ← loadU64 q 80
  let liq2 ← loadU64 q 88
  let accs ← stackAlloc (13 * 8)
  storeU64 accs 0 stakePool
  storeU64 accs 8 ammPool
  storeU64 accs 16 (← acct 12)
  storeU64 accs 24 position
  storeU64 accs 32 (← acct 13)
  storeU64 accs (if shareIsA then 40 else 48) shareMint
  storeU64 accs (if shareIsA then 48 else 40) otherMint
  storeU64 accs (if shareIsA then 56 else 64) venue
  storeU64 accs (if shareIsA then 64 else 56) otherVault
  storeU64 accs (if shareIsA then 72 else 80) shareDest
  storeU64 accs (if shareIsA then 80 else 72) otherDest
  storeU64 accs (if shareIsA then 88 else 96) token2022
  storeU64 accs (if shareIsA then 96 else 88) otherProgram
  setShareHookEnabled token2022 shareMint global false programId
  invokeAmmClaim accs stakePool venue
  setShareHookEnabled token2022 shareMint global true programId
  -- LeanAMM ran with the hook off: settle exactly the shares that moved, and nothing else may have.
  let moved ← checkedSub64 venueBefore (← AccountView.readDataU64 venue 64)
  let got ← checkedSub64 (← AccountView.readDataU64 shareDest 64) destBefore
  SolanaM.require (moved == got) Err.invalidAccountData
  SolanaM.require ((← loadU64 q 72) == liq0 && (← loadU64 q 80) == liq1 && (← loadU64 q 88) == liq2)
    Err.invalidAccountData
  if got > 0 then
    SZRLean.TransferHook.processInternalAt venue shareMint shareDest validation pool venueHolder
      shareHolder 24 got programId

/-- Opcode 30: anyone opens a LeanAMM V2 pool's share vault as a staked venue, before the pool
exists. Data `[30, venue bump, stake pool bump, LeanAMM authority bump, venue top-up:u64,
stake pool top-up:u64]` (20 bytes). Accounts: 0 payer (S,W), 1 Global, 2 Pool, 3 share mint,
4 the vault: an empty Token-2022 account of the share mint, owned by LeanAMM's `["auth", 8]`,
5 its Holder (w), 6 Venue PDA (w, new), 7 StakePool PDA (w, new), 8 the LeanAMM pool's key (its
account need not exist yet), 9 System Program. Replaces opcodes 13 + 14 + 25 for LeanAMM vaults:
no adapter and no manager, because only LeanAMM can sign for that vault and its index fees can
only go to stakers of that pool's positions (opcode 26 checks the live pool holds this vault).
Run it in the transaction that creates the vault and the LeanAMM pool: the vault must be empty. -/
private def openLeanAmmVenue
    (payer : AccountView) (n : UInt64) (ixPtr : Ptr) (ixLen : UInt64)
    (programId : Ptr) : SolanaM Unit := do
  SolanaM.require (n == 10) Err.notEnoughAccountKeys
  SolanaM.require (ixLen == 20) Err.invalidInstructionData
  SolanaM.require (← AccountView.isSigner payer) Err.missingRequiredSignature
  let global ← acct 1
  let pool ← acct 2
  let shareMint ← acct 3
  let vault ← acct 4
  let holder ← acct 5
  let venue ← acct 6
  let stakePool ← acct 7
  let ammPool ← acct 8
  let systemProgram ← acct 9
  CPI.checkSystemProg systemProgram
  -- Global, and a started-or-not Pool of this program whose share mint is account 3.
  checkProgramOwned global programId
  SolanaM.require ((← AccountView.dataLen global) == SZRLean.AccountLayout.Global.size.toUInt64)
    Err.invalidAccountData
  checkGlobalAddress global programId
  checkProgramOwned pool programId
  SolanaM.require ((← AccountView.dataLen pool) == SZRLean.AccountLayout.Pool.size.toUInt64 &&
    (← AccountView.readDataU8 pool SZRLean.AccountLayout.Pool.versionOffset.toUInt64) ==
      SZRLean.AccountLayout.version) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr pool +
    SZRLean.AccountLayout.Pool.shareMintOffset.toUInt64) (AccountView.keyPtr shareMint))
    Err.invalidAccountData
  -- The vault: an initialized, empty Token-2022 account of this share.
  let token2022 ← stackAlloc 32
  storeU64 token2022 0 SZRLean.TransferHook.token2022Key0
  storeU64 token2022 8 SZRLean.TransferHook.token2022Key1
  storeU64 token2022 16 SZRLean.TransferHook.token2022Key2
  storeU64 token2022 24 SZRLean.TransferHook.token2022Key3
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr vault) token2022) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen vault) >= 165 &&
    (← AccountView.readDataU8 vault 108) == 1) Err.uninitializedAccount
  SolanaM.require (← pubkeyEq (AccountView.dataPtr vault) (AccountView.keyPtr shareMint))
    Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU64 vault 64) == 0) Err.invalidArgument
  -- No delegate and no close authority: the owner below is the only key that can move or close it.
  SolanaM.require ((← AccountView.readDataU32 vault 72) == 0 &&
    (← AccountView.readDataU32 vault 129) == 0) Err.invalidArgument
  -- Its owner is LeanAMM V2's authority for `ammPool`: nobody else can sign for it.
  let amm ← stackAlloc 32
  storeU64 amm 0 leanAmmKey0
  storeU64 amm 8 leanAmmKey1
  storeU64 amm 16 leanAmmKey2
  storeU64 amm 24 leanAmmKey3
  let authority ← stackAlloc 32
  let authorityTag ← stackAlloc 8
  let authoritySeeds ← stackAlloc 32
  let authorityBump ← stackAlloc 8
  storeU32 authorityTag 0 tagAuthority
  storeU64 authoritySeeds 0 authorityTag
  storeU64 authoritySeeds 8 4
  storeU64 authoritySeeds 16 (AccountView.keyPtr ammPool)
  storeU64 authoritySeeds 24 32
  -- The canonical bump only: the address LeanAMM itself signs for.
  SolanaM.require ((← LeanSVM.tryFindProgramAddress authoritySeeds 2 amm authority authorityBump) == 0)
    Err.invalidSeeds
  SolanaM.require ((← loadU8 authorityBump 0) == (← loadU8 ixPtr 3)) Err.invalidSeeds
  SolanaM.require (← pubkeyEq (AccountView.dataPtr vault + 32) authority) Err.invalidArgument
  -- Its holder record: canonical, of this pool, nothing earned (as opcode 14).
  checkProgramOwned holder programId
  checkWritable holder
  SolanaM.require ((← AccountView.dataLen holder) == SZRLean.AccountLayout.Holder.size.toUInt64 &&
    (← AccountView.readDataU8 holder SZRLean.AccountLayout.Holder.versionOffset.toUInt64) ==
      SZRLean.AccountLayout.version) Err.invalidAccountData
  SolanaM.require ((← pubkeyEq (AccountView.dataPtr holder +
      SZRLean.AccountLayout.Holder.tokenAccountKeyOffset.toUInt64) (AccountView.keyPtr vault)) &&
    (← pubkeyEq (AccountView.dataPtr holder +
      SZRLean.AccountLayout.Holder.poolKeyOffset.toUInt64) (AccountView.keyPtr pool)))
    Err.invalidAccountData
  checkCanonicalProgramAddress holder tagHolder (AccountView.keyPtr vault)
    (← AccountView.readDataU8 holder SZRLean.AccountLayout.Holder.bumpOffset.toUInt64) programId
  requireNothingEarned holder 0 SZRLean.AccountLayout.maxFeeTokens.toUInt64
  SolanaM.require ((← AccountView.readDataU8 holder
    SZRLean.AccountLayout.Holder.venueOffset.toUInt64) == 0) Err.accountAlreadyInitialized
  -- The Venue and StakePool records, new, at their PDAs.
  checkWritable venue
  checkWritable stakePool
  SolanaM.require ((← AccountView.dataLen venue) == 0 && (← AccountView.dataLen stakePool) == 0)
    Err.accountAlreadyInitialized
  let venueBump ← loadU8 ixPtr 1
  let stakeBump ← loadU8 ixPtr 2
  checkProgramAddress venue tagVenue (AccountView.keyPtr vault) venueBump programId
  checkProgramAddress stakePool tagStakePool (AccountView.keyPtr vault) stakeBump programId
  checkWritable payer
  createProgramAccount systemProgram payer venue (← loadU64 ixPtr 4)
    SZRLean.AccountLayout.Venue.size.toUInt64 programId tagVenue (AccountView.keyPtr vault) venueBump
  createProgramAccount systemProgram payer stakePool (← loadU64 ixPtr 12)
    SZRLean.AccountLayout.StakePool.size.toUInt64 programId tagStakePool (AccountView.keyPtr vault)
    stakeBump
  AccountView.writeDataU8 holder SZRLean.AccountLayout.Holder.venueOffset.toUInt64 1
  -- Staked from the start: its adapter is the stake pool, which never signs opcode 16.
  let activationSlot ← writeVenueRecord venue vault (AccountView.keyPtr stakePool) venueBump 1
  writeStakePoolRecord stakePool pool vault ammPool stakeBump
  let emptyKey ← stackAlloc 32
  CPI.zeroWords emptyKey 0 4
  emitTokenEvent eventVenueRegistered emptyKey (AccountView.keyPtr vault)
    (AccountView.keyPtr stakePool) (AccountView.keyPtr venue) activationSlot 0

/-- Opcode 31: the owner of an empty share account makes it an escrow, for good. Shares sent into
an escrow leave their earned fees with the sender (the hook moves none), so a pooled vault holds
only the fees it earned itself; shares it sends out carry those as usual. Data `[31]`. Accounts:
0 the share account's owner (S), 1 the share account, 2 its Holder (w). -/
private def setEscrow
    (owner : AccountView) (n : UInt64) (_ixPtr : Ptr) (ixLen : UInt64)
    (programId : Ptr) : SolanaM Unit := do
  SolanaM.require (n == 3) Err.notEnoughAccountKeys
  SolanaM.require (ixLen == 1) Err.invalidInstructionData
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  let account ← acct 1
  let holder ← acct 2
  let token2022 ← stackAlloc 32
  storeU64 token2022 0 SZRLean.TransferHook.token2022Key0
  storeU64 token2022 8 SZRLean.TransferHook.token2022Key1
  storeU64 token2022 16 SZRLean.TransferHook.token2022Key2
  storeU64 token2022 24 SZRLean.TransferHook.token2022Key3
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr account) token2022) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen account) >= 165 &&
    (← AccountView.readDataU8 account 108) == 1) Err.uninitializedAccount
  SolanaM.require (← pubkeyEq (AccountView.dataPtr account + 32) (AccountView.keyPtr owner))
    Err.missingRequiredSignature
  -- Empty and nothing earned, as a venue: no balance has been an ordinary holder's.
  SolanaM.require ((← AccountView.readDataU64 account 64) == 0) Err.invalidArgument
  checkProgramOwned holder programId
  checkWritable holder
  SolanaM.require ((← AccountView.dataLen holder) == SZRLean.AccountLayout.Holder.size.toUInt64 &&
    (← AccountView.readDataU8 holder SZRLean.AccountLayout.Holder.versionOffset.toUInt64) ==
      SZRLean.AccountLayout.version) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr holder +
    SZRLean.AccountLayout.Holder.tokenAccountKeyOffset.toUInt64) (AccountView.keyPtr account))
    Err.invalidAccountData
  checkExistingProgramAddress holder tagHolder (AccountView.keyPtr account)
    (← AccountView.readDataU8 holder SZRLean.AccountLayout.Holder.bumpOffset.toUInt64) programId
  requireNothingEarned holder 0 SZRLean.AccountLayout.maxFeeTokens.toUInt64
  SolanaM.require ((← AccountView.readDataU8 holder
    SZRLean.AccountLayout.Holder.venueOffset.toUInt64) == 0) Err.accountAlreadyInitialized
  AccountView.writeDataU8 holder SZRLean.AccountLayout.Holder.venueOffset.toUInt64 2

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (n, first, instruction, programId) ← Input.parseIxOnly input
  SZRLean.Accounts.build first n
  SolanaM.require (instruction.len >= 1) Err.invalidInstructionData
  if instruction.len >= 8 then
    let discriminator ← loadU64 instruction.ptr 0
    if discriminator == SZRLean.TransferHook.executeDiscriminator then
      return ← SZRLean.TransferHook.entrypoint instruction.ptr instruction.len programId
  let opcode ← loadU8 instruction.ptr 0
  if opcode == opInitialize then
    initializeGlobal first n instruction.ptr instruction.len programId
  else if opcode == opCreatePool then
    createPool first n instruction.ptr instruction.len programId
  else if opcode == opInitializeHookMeta then
    initializeHookMetaList first n instruction.ptr instruction.len programId
  else if opcode == opSetAdapter then
    setAdapter first n instruction.ptr instruction.len programId
  else if opcode == opSetHookApproved then
    setHookApproved first n instruction.ptr instruction.len programId
  else if opcode == opRegisterVenue then
    registerVenue first n instruction.ptr instruction.len programId
  else if opcode == opSetVenueAdapter then
    setVenueAdapter first n instruction.ptr instruction.len programId
  else if opcode == opStartPool then
    startPool first n instruction.ptr instruction.len programId
  else if opcode == opRegisterHolder then
    registerHolder first n instruction.ptr instruction.len programId
  else if opcode == opJoin then
    joinPool first n instruction.ptr instruction.len programId
  else if opcode == opExit then
    exitPool first n instruction.ptr instruction.len programId
  else if opcode == opClaimFees then
    claimFees first n instruction.ptr instruction.len programId
  else if opcode == opClaimDeferred then
    claimDeferred first n instruction.ptr instruction.len programId
  else if opcode == opClaimVenueFees then
    claimVenueFees first n instruction.ptr instruction.len programId
  else if opcode == opVenueFeesToProtocol then
    venueFeesToProtocol first n instruction.ptr instruction.len programId
  else if opcode == opPayProtocol then
    payProtocol first n instruction.ptr instruction.len programId
  else if opcode == opSwap then
    swapPool first n instruction.ptr instruction.len programId
  else if opcode == opSwapRoute then
    swapRoute first n instruction.ptr instruction.len programId
  else if opcode == opDonate then
    donate first n instruction.ptr instruction.len programId
  else if opcode == opQuoteSwap then
    quoteSwap first n instruction.ptr instruction.len programId
  else if opcode == opNominateManager then
    nominateManager first n instruction.ptr instruction.len programId
  else if opcode == opCancelManagerNomination then
    cancelManagerNomination first n instruction.ptr instruction.len programId
  else if opcode == opAcceptManager then
    acceptManager first n instruction.ptr instruction.len programId
  else if opcode == opInitStaking then
    initStaking first n instruction.ptr instruction.len programId
  else if opcode == opStake then
    stakePosition first n instruction.ptr instruction.len programId
  else if opcode == opUnstake then
    unstakePosition first n instruction.ptr instruction.len programId
  else if opcode == opClaimStaked then
    claimStakerFees first n instruction.ptr instruction.len programId
  else if opcode == opClaimStakedAmmFees then
    claimStakedAmmFees first n instruction.ptr instruction.len programId
  else if opcode == opOpenLeanAmmVenue then
    openLeanAmmVenue first n instruction.ptr instruction.len programId
  else if opcode == opSetEscrow then
    setEscrow first n instruction.ptr instruction.len programId
  else
    SolanaM.require false Err.invalidInstructionData

end SZRLean.Program
