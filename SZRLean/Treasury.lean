import LeanSVM
import LeanSVM.CPI
import SZRLean.Program

/-!
# Treasury

Holds the index program's protocol fees: set the index Global's protocol recipient (opcode 0
there) to this program's treasury PDA `["trsy", 0³²]`, and opcode 7 there pays every fee slot into
token accounts this PDA owns. Only the admin moves them out; the admin hands over in two steps.

Treasury record (72 bytes): admin 0..32, pending admin 32..64, bump 64.

The treasury's share accounts are ordinary holders: shares it withdraws carry their earned index
fees with them, so the fees ride along to wherever the admin sends the shares.
-/

open LeanSVM
open LeanSVM.CPI
open SZRLean.Accounts (acct)

namespace SZRLean.Treasury

def tag : UInt32 := 0x79737274 -- "trsy"
def size : UInt64 := 72
def oAdmin : UInt64 := 0
def oPending : UInt64 := 32
def oBump : UInt64 := 64
def maxExtras : UInt64 := 13 -- a share of an index with 8 nested pools: 5 + 8

@[inline] private def key (a : AccountView) : Ptr := AccountView.keyPtr a

/-- The treasury record, owned here, at its canonical PDA; returns its bump. -/
private def loadTreasury (treasury : AccountView) (programId : Ptr) : SolanaM UInt8 := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr treasury) programId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen treasury) == size) Err.invalidAccountData
  let bump ← AccountView.readDataU8 treasury oBump
  let seed ← stackAlloc 32
  CPI.zeroWords seed 0 4
  SZRLean.TransferHook.checkDerivedKey (key treasury) tag seed bump programId
  return bump

private def requireAdmin (signer treasury : AccountView) (at_ : UInt64) : SolanaM Unit := do
  SolanaM.require (← AccountView.isSigner signer) Err.missingRequiredSignature
  SolanaM.require (← pubkeyEq (key signer) (AccountView.dataPtr treasury + at_))
    Err.missingRequiredSignature

/-! ## 0 Initialize
Data `[0]`. Accounts: upgrade authority (S,W), treasury PDA (W), this program, its ProgramData,
the first admin (S), System Program. Only the upgrade authority can run it, so nobody can claim
the treasury first; the admin signs, so a mistyped key cannot lock it. -/
private def init (n : UInt64) (len : UInt64) (programId : Ptr) : SolanaM Unit := do
  SolanaM.require (n == 6) Err.notEnoughAccountKeys
  SolanaM.require (len == 1) Err.invalidInstructionData
  let payer ← acct 0
  let treasury ← acct 1
  let system ← acct 5
  SZRLean.Program.authorizeInitializer payer (← acct 2) (← acct 3) programId
  SolanaM.require (← AccountView.isSigner (← acct 4)) Err.missingRequiredSignature
  checkSystemProg system
  SolanaM.require (← AccountView.isWritable treasury) Err.invalidAccountData
  SolanaM.require ((← AccountView.dataLen treasury) == 0) Err.accountAlreadyInitialized
  let seed ← stackAlloc 32
  CPI.zeroWords seed 0 4
  let tagBytes ← stackAlloc 8
  let seeds ← stackAlloc 32
  let address ← stackAlloc 32
  let bump ← stackAlloc 8
  storeU32 tagBytes 0 tag
  storeU64 seeds 0 tagBytes
  storeU64 seeds 8 4
  storeU64 seeds 16 seed
  storeU64 seeds 24 32
  SolanaM.require ((← tryFindProgramAddress seeds 2 programId address bump) == 0) Err.invalidSeeds
  SolanaM.require (← pubkeyEq (key treasury) address) Err.invalidSeeds
  let b ← loadU8 bump 0
  SZRLean.Program.createProgramAccount system payer treasury ((size + 128) * 6960) size programId
    tag seed b
  pubkeyCopy (AccountView.dataPtr treasury + oAdmin) (key (← acct 4))
  CPI.zeroWords (AccountView.dataPtr treasury) oPending 4
  AccountView.writeDataU8 treasury oBump b

/-- Accounts `6 ..< 6 + count` into `arr`. -/
private def fill (arr i count fuel : UInt64) : SolanaM Unit := do
  if h : fuel = 0 then return ()
  if i >= count then return ()
  storeU64 arr (i * 8) (← acct (6 + i))
  fill arr (i + 1) count (fuel - 1)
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

/-! ## 1 Withdraw
Data `[1, amount:u64]`. Accounts: admin (S), treasury PDA, mint, source (W, owned by the
treasury), destination (W), token program (SPL Token or Token-2022), then up to 13 transfer-hook
accounts, forwarded without their signatures (for index shares: Pool, source holder, destination
holder, index program, validation PDA, then the index's inner Pools). -/
private def withdraw (n : UInt64) (ix : Ptr) (len : UInt64) (programId : Ptr) : SolanaM Unit := do
  SolanaM.require (n >= 6 && n - 6 <= maxExtras) Err.notEnoughAccountKeys
  SolanaM.require (len == 9) Err.invalidInstructionData
  let admin ← acct 0
  let treasury ← acct 1
  let mint ← acct 2
  let source ← acct 3
  let dest ← acct 4
  let tokenProg ← acct 5
  let bump ← loadTreasury treasury programId
  requireAdmin admin treasury oAdmin
  -- The treasury signs this CPI: only ever into a token program.
  checkTokenOr2022Prog tokenProg
  SolanaM.require ((← AccountView.dataLen mint) >= 82) Err.accountDataTooSmall
  let extras ← stackAlloc 104
  let count := n - 6
  fill extras 0 count count
  let seed ← stackAlloc 32
  CPI.zeroWords seed 0 4
  SZRLean.Program.transferCheckedWithExtrasSigned tokenProg source mint dest treasury
    (← loadU64 ix 1) (← AccountView.readDataU8 mint 44) extras count tag seed bump

/-! ## 2 Propose admin
Data `[2]`. Accounts: admin (S), treasury PDA (W), the new admin. Proposing the current admin or
zero cancels a pending hand-over. -/
private def propose (n : UInt64) (len : UInt64) (programId : Ptr) : SolanaM Unit := do
  SolanaM.require (n == 3) Err.notEnoughAccountKeys
  SolanaM.require (len == 1) Err.invalidInstructionData
  let admin ← acct 0
  let treasury ← acct 1
  let _ ← loadTreasury treasury programId
  requireAdmin admin treasury oAdmin
  SolanaM.require (← AccountView.isWritable treasury) Err.invalidAccountData
  pubkeyCopy (AccountView.dataPtr treasury + oPending) (key (← acct 2))

/-! ## 3 Accept admin
Data `[3]`. Accounts: pending admin (S), treasury PDA (W). -/
private def accept (n : UInt64) (len : UInt64) (programId : Ptr) : SolanaM Unit := do
  SolanaM.require (n == 2) Err.notEnoughAccountKeys
  SolanaM.require (len == 1) Err.invalidInstructionData
  let pending ← acct 0
  let treasury ← acct 1
  let _ ← loadTreasury treasury programId
  -- A cleared hand-over is all zeros: no signer has that key.
  requireAdmin pending treasury oPending
  SolanaM.require (← AccountView.isWritable treasury) Err.invalidAccountData
  pubkeyCopy (AccountView.dataPtr treasury + oAdmin) (key pending)
  CPI.zeroWords (AccountView.dataPtr treasury) oPending 4

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (n, first, ix, programId) ← Input.parseIxOnly input
  SZRLean.Accounts.build first n
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then init n ix.len programId
  else if op == 1 then withdraw n ix.ptr ix.len programId
  else if op == 2 then propose n ix.len programId
  else if op == 3 then accept n ix.len programId
  else SolanaM.fail Err.invalidInstructionData

end SZRLean.Treasury
