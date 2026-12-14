import LeanSVM
import LeanSVM.CPI
import SZRLean.Program
import SZRLean.U256

/-!
Share Launch: a fair launch quoted in an index pool share, settled on LeanAMM V2.

A creator deposits `sale + pool` tokens. Between `start` and `end`, anyone commits shares (up to
the hard cap). From `end` (or once the hard cap is reached) until `end + grace`, the creator
finalizes if the soft cap was met: the committed shares (less 0.01%) and the `pool` tokens open a
LeanAMM V2 pool (share = side A, token = side B, 1% fee), its liquidity is locked for good and the
position NFT (fee rights) goes to the creator. Contributors then claim `sale × committed / raised`
tokens and the same fraction of the 0.01% kept back, which carries that fraction of every index fee
the share vault earned in escrow. The vault is an index escrow (index opcode 31, set at announce):
shares committed leave the fees they had already earned with the contributor.
If the soft cap is missed, or nobody finalizes before `end + grace`, contributors take their
shares back and the creator takes the tokens back. Zap (op 6) lets a buyer pay in USDC or wSOL:
it buys the shares on a LeanAMM V2 share pool and commits them in the same instruction. For any
other exchange (Jupiter, say) the client puts the swap between Mark (op 7) and Commit gained
(op 8), which commits the shares the wallet gained since the mark.

Finalize refuses an AMM share vault that is not a registered index venue (its index fees would
be stranded); index opcode 30 opens it without the manager. One transaction should create the
AMM vaults, open the share vault as a venue and finalize: the pool key is not fixed in advance,
because LeanAMM refuses to open on a vault that already holds dust and a vault address known
early can be dusted by anyone. Only the creator finalizes, and should stake the position NFT in
the same transaction (a dust LP staked first would take every index fee until then).

Launch record (264 bytes, a program-owned keypair account that signs announce):
  0 state (1 open, 2 finalized, 3 failed), 1 authority bump, 2 share decimals, 3 token decimals,
  8 creator, 40 share mint, 72 token mint, 104 share vault, 136 token vault, 168 AMM pool (once finalized),
  200 start, 208 end, 216 soft cap, 224 hard cap, 232 sale tokens, 240 pool tokens, 248 raised.
Authority PDA `["auth", launch]` owns both vaults. Receipt PDA `["rcpt", sha256(launch ‖ wallet)]`
(56 bytes): committed shares u64 at 0, the marked share balance u64 at 8, armed flag at 16, the
marked share account at 24.

ponytail: fees the vault earns in escrow are shared by committed shares, not by time in escrow,
so a late committer gets a slice of the sale-period yield (refunds included); weight by time if
that yield ever matters. Nothing here claims them directly (the owner is the authority PDA).
-/

open LeanSVM
open LeanSVM.CPI
open SZRLean.Accounts (acct)

namespace SZRLean.Launcher

def tagAuth : UInt32 := 0x68747561 -- "auth"
def tagReceipt : UInt32 := 0x74706372 -- "rcpt"
def launchSize : UInt64 := 264
def receiptSize : UInt64 := 56
-- ponytail: mainnet rent (3480 lamports/byte-year × 2 years); read the Rent sysvar if it changes.
def receiptRent : UInt64 := (128 + receiptSize) * 6960
def grace : UInt64 := 172_800 -- 48 h to finalize after the close
def ammFee : UInt64 := 10_000_000 -- 1%, parts per billion
def maxExtras : UInt64 := 8 -- LeanAMM forwards at most 8 hook accounts per transfer
/-- Finalize keeps `raised / keptDiv` shares (0.01%) in the share vault, with every index fee
the vault earned in escrow; each claim pays `vault balance × committed / unclaimed` of them
(so shares anyone else sends in go to contributors too), and the share transfer carries that
fraction of the fees along. -/
def keptDiv : UInt64 := 10_000

-- LeanAMM V2, E7t84KhzNoYonT5UmzYKPVvW3WJKazj2Q34A1fhiCDJs
def amm0 : UInt64 := 0x66ff2f90e637ebc2
def amm1 : UInt64 := 0xc75182373f509181
def amm2 : UInt64 := 0x3377b53e8fdaebd6
def amm3 : UInt64 := 0x842e4232a7b1de85

def stOpen : UInt8 := 1
def stFinalized : UInt8 := 2
def stFailed : UInt8 := 3

-- Launch record offsets.
def oState : UInt64 := 0
def oBump : UInt64 := 1
def oShareDec : UInt64 := 2
def oTokenDec : UInt64 := 3
def oCreator : UInt64 := 8
def oShareMint : UInt64 := 40
def oTokenMint : UInt64 := 72
def oShareVault : UInt64 := 104
def oTokenVault : UInt64 := 136
def oAmmPool : UInt64 := 168
def oStart : UInt64 := 200
def oEnd : UInt64 := 208
def oSoft : UInt64 := 216
def oHard : UInt64 := 224
def oSale : UInt64 := 232
def oPool : UInt64 := 240
def oRaised : UInt64 := 248
def oUnclaimed : UInt64 := 256 -- committed shares not yet claimed, from finalize

-- Custom errors.
def eState : UInt64 := Err.custom 1
def eTime : UInt64 := Err.custom 2
def eCap : UInt64 := Err.custom 3
def eParams : UInt64 := Err.custom 4
def eVault : UInt64 := Err.custom 5
def eVenue : UInt64 := Err.custom 6
def ePool : UInt64 := Err.custom 7
def eNothing : UInt64 := Err.custom 8

@[inline] private def key (a : AccountView) : Ptr := AccountView.keyPtr a
@[inline] private def field (launch : AccountView) (off : UInt64) : Ptr := AccountView.dataPtr launch + off

private def requireKeyAt (a : AccountView) (p : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (key a) p) Err.invalidArgument

private def now : SolanaM UInt64 := do
  let clock ← stackAlloc 40
  SolanaM.require ((← getClock clock) == 0) Err.invalidAccountData
  loadU64 clock 32

/-- An empty, undelegated, initialized token account of `mint`, owned by `owner`, under the mint's
program. -/
private def checkVault (vault mint : AccountView) (owner : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr vault) (AccountView.ownerPtr mint)) eVault
  SolanaM.require ((← AccountView.dataLen vault) >= 165) eVault
  SolanaM.require (← pubkeyEq (AccountView.dataPtr vault) (key mint)) eVault
  SolanaM.require (← pubkeyEq (AccountView.dataPtr vault + 32) owner) eVault
  SolanaM.require ((← AccountView.readDataU64 vault 64) == 0 &&
    (← AccountView.readDataU32 vault 72) == 0 && (← AccountView.readDataU8 vault 108) == 1 &&
    (← AccountView.readDataU32 vault 129) == 0) eVault

/-- The launch record, owned here, at a stored state. -/
private def loadLaunch (launch : AccountView) (programId : Ptr) (state : UInt8) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr launch) programId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen launch) == launchSize) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 launch oState) == state) eState

/-- Refunds open when the sale closed short of the soft cap, or was never finalized in time. -/
private def failedNow (launch : AccountView) : SolanaM Bool := do
  let st ← AccountView.readDataU8 launch oState
  let t ← now
  let close ← AccountView.readDataU64 launch oEnd
  let short := (← AccountView.readDataU64 launch oRaised) < (← AccountView.readDataU64 launch oSoft)
  return st == stFailed || (st == stOpen && t >= close && (short || t >= close + grace))

private def receiptDigest (launch wallet : AccountView) (digest : Ptr) : SolanaM Unit := do
  let bytes ← stackAlloc 64
  let slices ← stackAlloc 16
  pubkeyCopy bytes (key launch)
  pubkeyCopy (bytes + 32) (key wallet)
  storeU64 slices 0 bytes
  storeU64 slices 8 64
  SolanaM.require ((← sha256 slices 1 digest) == 0) Err.invalidSeeds

/-- Canonical bump of `[tag, seed]`, failing unless `account` is that address. -/
private def canonicalBump (account : AccountView) (tag : UInt32) (seed programId : Ptr) :
    SolanaM UInt8 := do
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
  SolanaM.require (← pubkeyEq (key account) address) Err.invalidSeeds
  loadU8 bump 0

/-- The receipt of `wallet`, created on first use. -/
private def openReceipt (system wallet launch receipt : AccountView) (programId : Ptr) :
    SolanaM Unit := do
  let digest ← stackAlloc 32
  receiptDigest launch wallet digest
  let bump ← canonicalBump receipt tagReceipt digest programId
  -- By owner, not lamports: anyone can pre-fund the address.
  if (← pubkeyEq (AccountView.ownerPtr receipt) (key system)) then
    checkSystemProg system
    let funded ← AccountView.lamports receipt
    SZRLean.Program.createProgramAccount system wallet receipt
      (if funded >= receiptRent then 0 else receiptRent - funded) receiptSize programId
      tagReceipt digest bump
    AccountView.writeDataU64 receipt 0 0
    AccountView.writeDataU64 receipt 8 0
    AccountView.writeDataU64 receipt 16 0
    CPI.zeroWords (AccountView.dataPtr receipt) 24 4
  else
    SolanaM.require (← pubkeyEq (AccountView.ownerPtr receipt) programId) Err.illegalOwner
    SolanaM.require ((← AccountView.dataLen receipt) == receiptSize) Err.invalidAccountData

private def checkReceipt (wallet launch receipt : AccountView) (programId : Ptr) : SolanaM Unit := do
  let digest ← stackAlloc 32
  receiptDigest launch wallet digest
  let _ ← canonicalBump receipt tagReceipt digest programId
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr receipt) programId) Err.illegalOwner
  SolanaM.require (← AccountView.isWritable receipt) Err.invalidAccountData

/-- Accounts `from .. from + count` as a stack array of `AccountView`s (hook accounts). -/
private def fillExtras (arr : Ptr) (fromIdx i count fuel : UInt64) : SolanaM Unit := do
  if h : fuel = 0 then return ()
  if i >= count then return ()
  storeU64 arr (i * 8) (← acct (fromIdx + i))
  fillExtras arr fromIdx (i + 1) count (fuel - 1)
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

/-- `arr` must be the caller's 64-byte stack buffer: a callee's frame is gone on return. -/
private def extras (arr fromIdx count : UInt64) : SolanaM Unit := do
  SolanaM.require (count <= maxExtras) Err.notEnoughAccountKeys
  fillExtras arr fromIdx 0 count count

/-- Pay `amount` of the launch's shares from its vault, signed by the authority. -/
private def payShares (shareProg vault mint dest auth launch : AccountView) (amount : UInt64)
    (fromIdx count : UInt64) : SolanaM Unit := do
  -- The authority signs this CPI: only ever into Token-2022 itself.
  SZRLean.Program.checkToken2022 shareProg
  let ex ← stackAlloc 64
  extras ex fromIdx count
  SZRLean.Program.transferCheckedWithExtrasSigned shareProg vault mint dest auth amount
    (← AccountView.readDataU8 launch oShareDec) ex count tagAuth (key launch)
    (← AccountView.readDataU8 launch oBump)

private def payTokens (tokenProg vault mint dest auth launch : AccountView) (amount : UInt64) :
    SolanaM Unit := do
  -- The authority signs this CPI: only ever into SPL Token itself (sale tokens are classic).
  checkTokenProg tokenProg
  tokenTransferCheckedSigned tokenProg vault mint dest auth amount
    (← AccountView.readDataU8 launch oTokenDec) tagAuth (key launch)
    (← AccountView.readDataU8 launch oBump)

/-- One CPI signed by the launch authority: `count` accounts from `accs` (AccountView array) with
`flags` bytes (bit 0 writable, bit 1 signer). -/
@[noinline] private def invokeAuth (prog launch : AccountView) (accs flags count data dataLen : UInt64) :
    SolanaM Unit := do
  let buf ← stackAlloc 1984
  let metas := buf + 40
  let infos := buf + 40 + 24 * 16
  let sbuf := buf + 40 + 24 * 16 + 24 * 56
  writeMetas metas infos accs flags 0 count count
  writeInstruction buf (key prog) metas count data dataLen
  let seeds := sbuf + 8
  let signers := sbuf + 56
  storeU32 sbuf 0 tagAuth
  storeU8 sbuf 4 (← AccountView.readDataU8 launch oBump)
  storeU64 seeds 0 sbuf
  storeU64 seeds 8 4
  storeU64 seeds 16 (key launch)
  storeU64 seeds 24 32
  storeU64 seeds 32 (sbuf + 4)
  storeU64 seeds 40 1
  storeU64 signers 0 seeds
  storeU64 signers 8 3
  let rc ← sysInvokeSignedC buf infos count signers 1
  SolanaM.require (rc == 0) rc
where
  writeMetas (metas infos accs flags i count fuel : UInt64) : SolanaM Unit := do
    if h : fuel = 0 then return ()
    if i >= count then return ()
    let a ← loadU64 accs (i * 8)
    let f ← loadU8 flags i
    writeMeta (metas + i * 16) a (if f == 1 || f == 3 then 1 else 0) (if f >= 2 then 1 else 0)
    writeAccountInfo (infos + i * 56) a
    writeMetas metas infos accs flags (i + 1) count (fuel - 1)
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

private def push (accs flags : Ptr) (i : UInt64) (a : AccountView) (f : UInt8) : SolanaM Unit := do
  storeU64 accs (i * 8) a
  storeU8 flags i f

/-! ## 0 Announce
Data `[0, authBump, _×6, start, end, soft, hard, sale, pool]` (u64s at 8..56). Accounts: creator (S,W),
launch (S,W), authority, share mint, share vault, token mint, token vault (W), creator's token
account (W), token program, the index program (the share mint's hook), the share vault's Holder (W). -/
private def announce (n : UInt64) (ix : Ptr) (len : UInt64) (programId : Ptr) : SolanaM Unit := do
  SolanaM.require (n == 11) Err.notEnoughAccountKeys
  SolanaM.require (len == 56) Err.invalidInstructionData
  let creator ← acct 0
  let launch ← acct 1
  let auth ← acct 2
  let shareMint ← acct 3
  let shareVault ← acct 4
  let tokenMint ← acct 5
  let tokenVault ← acct 6
  let creatorTokens ← acct 7
  let tokenProg ← acct 8
  SolanaM.require (← AccountView.isSigner creator) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isSigner launch) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable launch) Err.invalidAccountData
  loadLaunch launch programId 0
  let bump ← canonicalBump auth tagAuth (key launch) programId
  SolanaM.require (bump == (← loadU8 ix 1)) Err.invalidSeeds
  let start ← loadU64 ix 8
  let close ← loadU64 ix 16
  let soft ← loadU64 ix 24
  let hard ← loadU64 ix 32
  let sale ← loadU64 ix 40
  let pool ← loadU64 ix 48
  -- `soft >= keptDiv`: finalize always keeps at least one share for the escrowed fees.
  SolanaM.require (start < close && keptDiv <= soft && soft <= hard && sale > 0 && pool > 0) eParams
  let _ ← checkedAdd64 close grace
  -- A fixed-supply, unfreezable classic token: a live mint authority could mint after finalize
  -- and sell into the locked pool for every committed share. ponytail: classic only; Token-2022
  -- sale tokens need their extensions vetted (permanent delegate, hooks, fees) first.
  checkTokenProg tokenProg
  SolanaM.require (← pubkeyEq (key tokenProg) (AccountView.ownerPtr tokenMint)) Err.incorrectProgramId
  SolanaM.require ((← AccountView.readDataU32 tokenMint 0) == 0 &&
    (← AccountView.readDataU32 tokenMint 46) == 0) eParams
  SolanaM.require (!(← pubkeyEq (key shareMint) (key tokenMint))) eParams
  -- The quote is an index share: a Token-2022 mint with a transfer hook set.
  SolanaM.require ((← AccountView.dataLen shareMint) >= 234) eParams
  let t22 ← stackAlloc 32
  storeU64 t22 0 SZRLean.TransferHook.token2022Key0
  storeU64 t22 8 SZRLean.TransferHook.token2022Key1
  storeU64 t22 16 SZRLean.TransferHook.token2022Key2
  storeU64 t22 24 SZRLean.TransferHook.token2022Key3
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr shareMint) t22) Err.illegalOwner
  -- Its first extension is TransferHook (type 14, 64 bytes), so its hook program is at 202.
  SolanaM.require ((← AccountView.readDataU8 shareMint 165) == 1 &&
    (← AccountView.readDataU8 shareMint 166) == 14 && (← AccountView.readDataU8 shareMint 167) == 0 &&
    (← AccountView.readDataU8 shareMint 168) == 64 && (← AccountView.readDataU8 shareMint 169) == 0)
    eParams
  let zero ← stackAlloc 32
  CPI.zeroWords zero 0 4
  SolanaM.require (!(← pubkeyEq (AccountView.dataPtr shareMint + 202) zero)) eParams
  -- The share vault becomes an index escrow (index opcode 31, signed by the authority for its
  -- empty vault): committed shares leave their earned fees with the contributor, so the vault
  -- holds only what it earns itself and a late committer cannot take fees others carried in.
  -- The call goes to the mint's own hook program with these three accounts and no token program;
  -- the vaults are checked after it.
  let hookProg := AccountView.dataPtr shareMint + 202
  let index ← acct 9
  let holder ← acct 10
  requireKeyAt index hookProg
  AccountView.writeDataU8 launch oBump bump
  let accs ← stackAlloc 24
  let flags ← stackAlloc 8
  let data ← stackAlloc 8
  storeU8 data 0 31
  push accs flags 0 auth 2
  push accs flags 1 shareVault 0
  push accs flags 2 holder 1
  invokeAuth index launch accs flags 3 data 1
  let _ ← canonicalBump holder SZRLean.Program.tagHolder (key shareVault) hookProg
  SolanaM.require ((← pubkeyEq (AccountView.ownerPtr holder) hookProg) &&
    (← AccountView.dataLen holder) >= 72 && (← AccountView.readDataU8 holder 3) == 2) eVault
  checkVault shareVault shareMint (key auth)
  checkVault tokenVault tokenMint (key auth)
  let total ← checkedAdd64 sale pool
  let tokenDec ← AccountView.readDataU8 tokenMint 44
  tokenTransferChecked tokenProg creatorTokens tokenMint tokenVault creator total tokenDec
  -- A transfer fee would leave less than promised.
  SolanaM.require ((← AccountView.readDataU64 tokenVault 64) == total) eVault
  let d := AccountView.dataPtr launch
  storeU8 d oState stOpen
  storeU8 d oBump bump
  storeU8 d oShareDec (← AccountView.readDataU8 shareMint 44)
  storeU8 d oTokenDec tokenDec
  pubkeyCopy (d + oCreator) (key creator)
  pubkeyCopy (d + oShareMint) (key shareMint)
  pubkeyCopy (d + oTokenMint) (key tokenMint)
  pubkeyCopy (d + oShareVault) (key shareVault)
  pubkeyCopy (d + oTokenVault) (key tokenVault)
  storeU64 d oStart start
  storeU64 d oEnd close
  storeU64 d oSoft soft
  storeU64 d oHard hard
  storeU64 d oSale sale
  storeU64 d oPool pool
  storeU64 d oRaised 0
  storeU64 d oUnclaimed 0

/-- The sale is open now, and these are its share mint and vault. -/
private def openSale (wallet launch shareMint vault shareProg : AccountView) (programId : Ptr) :
    SolanaM Unit := do
  SolanaM.require (← AccountView.isSigner wallet) Err.missingRequiredSignature
  loadLaunch launch programId stOpen
  SolanaM.require (← AccountView.isWritable launch) Err.invalidAccountData
  requireKeyAt shareMint (field launch oShareMint)
  requireKeyAt vault (field launch oShareVault)
  SolanaM.require (← pubkeyEq (key shareProg) (AccountView.ownerPtr shareMint)) Err.incorrectProgramId
  let t ← now
  SolanaM.require (t >= (← AccountView.readDataU64 launch oStart) &&
    t < (← AccountView.readDataU64 launch oEnd)) eTime

/-- Move `amount` shares from the wallet's account to the vault and book what arrived. The share
hook's accounts are instruction accounts `hookFrom ..< hookFrom + hookCount`. -/
private def commit (wallet launch receipt source shareMint vault shareProg system : AccountView)
    (amount hookFrom hookCount : UInt64) (programId : Ptr) : SolanaM Unit := do
  SolanaM.require (amount > 0) eParams
  openReceipt system wallet launch receipt programId
  let before ← AccountView.readDataU64 vault 64
  let ex ← stackAlloc 64
  extras ex hookFrom hookCount
  SZRLean.Program.transferCheckedWithExtras shareProg source shareMint vault wallet amount
    (← AccountView.readDataU8 launch oShareDec) ex hookCount 0
  -- Credit what arrived, not what was asked.
  let got ← checkedSub64 (← AccountView.readDataU64 vault 64) before
  let raised ← checkedAdd64 (← AccountView.readDataU64 launch oRaised) got
  SolanaM.require (raised <= (← AccountView.readDataU64 launch oHard)) eCap
  AccountView.writeDataU64 launch oRaised raised
  AccountView.writeDataU64 receipt 0 (← checkedAdd64 (← AccountView.readDataU64 receipt 0) got)

/-! ## 1 Contribute
Data `[1, amount u64]`. Accounts: contributor (S,W), launch (W), receipt (W), contributor's share
account (W), share mint, share vault (W), share token program, System program, then the share
mint's transfer-hook accounts (contributor account → vault). -/
private def contribute (n : UInt64) (ix : Ptr) (len : UInt64) (programId : Ptr) : SolanaM Unit := do
  SolanaM.require (n >= 8) Err.notEnoughAccountKeys
  SolanaM.require (len == 9) Err.invalidInstructionData
  let wallet ← acct 0
  let launch ← acct 1
  let shareMint ← acct 4
  let vault ← acct 5
  let shareProg ← acct 6
  openSale wallet launch shareMint vault shareProg programId
  commit wallet launch (← acct 2) (← acct 3) shareMint vault shareProg (← acct 7) (← loadU64 ix 1)
    8 (n - 8) programId

/-- Instruction accounts `from ..< from + count` into CPI slots `dst ..`, keeping each one's
writability (never its signature). -/
private def pushAccts (accs flags : Ptr) (dst fromIdx i count fuel : UInt64) : SolanaM Unit := do
  if h : fuel = 0 then return ()
  if i >= count then return ()
  let a ← acct (fromIdx + i)
  push accs flags (dst + i) a (if (← AccountView.isWritable a) then 1 else 0)
  pushAccts accs flags dst fromIdx (i + 1) count (fuel - 1)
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

private def requireAmm (amm : AccountView) : SolanaM Unit := do
  let k := key amm
  SolanaM.require ((← loadU64 k 0) == amm0 && (← loadU64 k 8) == amm1 &&
    (← loadU64 k 16) == amm2 && (← loadU64 k 24) == amm3) Err.incorrectProgramId

/-- LeanAMM V2 CreatePool: share (A) / token (B), all raised shares and the pool tokens. -/
@[noinline] private def createAmmPool (amm launch auth shareMint tokenMint shareVault tokenVault
    shareProg tokenProg spl pool ammAuth vaultA vaultB position nft nftHeld : AccountView)
    (ammBump : UInt8) (raised poolTokens hookCount : UInt64) : SolanaM Unit := do
  let accs ← stackAlloc (8 * 23)
  let flags ← stackAlloc 24
  let data ← stackAlloc 96
  zeroWords data 0 12
  storeU8 data 1 ammBump
  storeU8 data 6 hookCount.toUInt8
  storeU64 data 8 ammFee
  storeU64 data 64 raised
  storeU64 data 72 poolTokens
  push accs flags 0 auth 2
  push accs flags 1 pool 3
  push accs flags 2 ammAuth 0
  push accs flags 3 shareMint 0
  push accs flags 4 tokenMint 0
  push accs flags 5 vaultA 1
  push accs flags 6 vaultB 1
  push accs flags 7 position 3
  push accs flags 8 nft 1
  push accs flags 9 nftHeld 1
  push accs flags 10 shareVault 1
  push accs flags 11 tokenVault 1
  push accs flags 12 spl 0
  push accs flags 13 shareProg 0
  push accs flags 14 tokenProg 0
  pushAccts accs flags 15 19 0 hookCount hookCount
  invokeAuth amm launch accs flags (15 + hookCount) data 96

/-- LeanAMM V2 op 5: lock `liq` of the position for good. -/
@[noinline] private def lockAll (amm launch auth pool position nftHeld : AccountView) (liq : UInt64) :
    SolanaM Unit := do
  let accs ← stackAlloc 32
  let flags ← stackAlloc 8
  let data ← stackAlloc 56
  zeroWords data 0 7
  storeU8 data 0 5
  storeU64 data 1 liq
  push accs flags 0 auth 2
  push accs flags 1 pool 1
  push accs flags 2 position 1
  push accs flags 3 nftHeld 0
  invokeAuth amm launch accs flags 4 data 49

/-! ## 7 Mark
Data `[7]`. Accounts: contribute's first 8. Records the wallet's share balance in its receipt
(created if needed) and arms it for Commit gained. -/
private def mark (n : UInt64) (len : UInt64) (programId : Ptr) : SolanaM Unit := do
  SolanaM.require (n == 8) Err.notEnoughAccountKeys
  SolanaM.require (len == 1) Err.invalidInstructionData
  let wallet ← acct 0
  let launch ← acct 1
  let receipt ← acct 2
  let source ← acct 3
  let shareMint ← acct 4
  openSale wallet launch shareMint (← acct 5) (← acct 6) programId
  -- The wallet's own account of the share: what it gains is what the swap delivered.
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr source) (AccountView.ownerPtr shareMint)) eVault
  SolanaM.require ((← AccountView.dataLen source) >= 165 &&
    (← pubkeyEq (AccountView.dataPtr source) (key shareMint)) &&
    (← pubkeyEq (AccountView.dataPtr source + 32) (key wallet))) eVault
  openReceipt (← acct 7) wallet launch receipt programId
  AccountView.writeDataU64 receipt 8 (← AccountView.readDataU64 source 64)
  AccountView.writeDataU64 receipt 16 1
  pubkeyCopy (AccountView.dataPtr receipt + 24) (key source)

/-! ## 8 Commit gained
Data `[8]`. Accounts: as Contribute (contribute's 8, then the share hook's accounts). Commits the
shares the wallet's account gained since Mark, up to what the hard cap still takes; the rest
stays in the wallet. The mark is spent. -/
private def commitGained (n : UInt64) (len : UInt64) (programId : Ptr) : SolanaM Unit := do
  SolanaM.require (n >= 8) Err.notEnoughAccountKeys
  SolanaM.require (len == 1) Err.invalidInstructionData
  let wallet ← acct 0
  let launch ← acct 1
  let receipt ← acct 2
  let source ← acct 3
  let shareMint ← acct 4
  let vault ← acct 5
  let shareProg ← acct 6
  openSale wallet launch shareMint vault shareProg programId
  checkReceipt wallet launch receipt programId
  SolanaM.require ((← AccountView.dataLen receipt) == receiptSize &&
    (← AccountView.readDataU64 receipt 16) == 1) eNothing
  requireKeyAt source (AccountView.dataPtr receipt + 24)
  AccountView.writeDataU64 receipt 16 0
  let gained ← checkedSub64 (← AccountView.readDataU64 source 64)
    (← AccountView.readDataU64 receipt 8) eNothing
  let room ← checkedSub64 (← AccountView.readDataU64 launch oHard)
    (← AccountView.readDataU64 launch oRaised)
  commit wallet launch receipt source shareMint vault shareProg (← acct 7)
    (if gained < room then gained else room) 8 (n - 8) programId

/-! ## 6 Zap
Data `[6, direction, amountIn u64, minShares u64, swapHooks u8, commitHooks u8]` (20 bytes).
Accounts: contribute's first 8, then LeanAMM V2, AMM pool (W), AMM authority, input mint, AMM input
vault (W), AMM share vault (W), the wallet's input token account (W), input token program, then
`swapHooks` share-hook accounts (AMM share vault → wallet share account) and `commitHooks` (wallet
share account → launch vault).

Swaps `amountIn` of a hookless input token (USDC, wSOL) for at least `minShares` on any LeanAMM V2
pool of the launch's share (`direction` is LeanAMM's: 0 A→B, 1 B→A) and commits every share
bought, up to what the hard cap still takes; the rest stays in the wallet. SOL is wrapped by the
client in the same transaction. -/
private def zap (n : UInt64) (ix : Ptr) (len : UInt64) (programId : Ptr) : SolanaM Unit := do
  SolanaM.require (len == 20) Err.invalidInstructionData
  let swapHooks := (← loadU8 ix 18).toUInt64
  let commitHooks := (← loadU8 ix 19).toUInt64
  SolanaM.require (swapHooks <= maxExtras && commitHooks <= maxExtras &&
    n == 16 + swapHooks + commitHooks) Err.notEnoughAccountKeys
  let wallet ← acct 0
  let launch ← acct 1
  let source ← acct 3
  let shareMint ← acct 4
  let vault ← acct 5
  let shareProg ← acct 6
  let amm ← acct 8
  let mintIn ← acct 11
  openSale wallet launch shareMint vault shareProg programId
  requireAmm amm
  SolanaM.require (!(← pubkeyEq (key mintIn) (key shareMint))) eParams
  let before ← AccountView.readDataU64 source 64
  let accs ← stackAlloc (8 * 19)
  let flags ← stackAlloc 24
  let data ← stackAlloc 24
  zeroWords data 0 3
  storeU8 data 0 3
  storeU8 data 1 (← loadU8 ix 1)
  storeU64 data 2 (← loadU64 ix 2)
  storeU64 data 10 (← loadU64 ix 10)
  storeU8 data 19 swapHooks.toUInt8
  push accs flags 0 wallet 3
  push accs flags 1 (← acct 9) 1
  push accs flags 2 (← acct 10) 0
  push accs flags 3 mintIn 0
  push accs flags 4 shareMint 0
  push accs flags 5 (← acct 12) 1
  push accs flags 6 (← acct 13) 1
  push accs flags 7 (← acct 14) 1
  push accs flags 8 source 1
  push accs flags 9 (← acct 15) 0
  push accs flags 10 shareProg 0
  pushAccts accs flags 11 16 0 swapHooks swapHooks
  invokeAuth amm launch accs flags (11 + swapHooks) data 20
  let bought ← checkedSub64 (← AccountView.readDataU64 source 64) before
  let room ← checkedSub64 (← AccountView.readDataU64 launch oHard)
    (← AccountView.readDataU64 launch oRaised)
  commit wallet launch (← acct 2) source shareMint vault shareProg (← acct 7)
    (if bought < room then bought else room) (16 + swapHooks) commitHooks programId

/-! ## 2 Finalize
Data `[2, ammAuthBump]`. Accounts: creator (S), launch (W), authority, share mint, token mint, share
vault (W), token vault (W), share token program, token program, SPL Token (position NFT), LeanAMM
V2, AMM pool (S,W), AMM authority, AMM share vault (W), AMM token vault (W), position (S,W), NFT
mint (W), the authority's NFT account (W), creator's NFT account (W), then the share mint's
transfer-hook accounts (share vault → AMM share vault). The AMM pool and position are created
beforehand as LeanAMM-owned accounts, as for any LeanAMM V2 CreatePool. -/
private def finalize (n : UInt64) (ix : Ptr) (len : UInt64) (programId : Ptr) : SolanaM Unit := do
  SolanaM.require (n >= 19) Err.notEnoughAccountKeys
  SolanaM.require (len == 2) Err.invalidInstructionData
  let launch ← acct 1
  let auth ← acct 2
  let shareMint ← acct 3
  let tokenMint ← acct 4
  let shareVault ← acct 5
  let tokenVault ← acct 6
  let shareProg ← acct 7
  let tokenProg ← acct 8
  let spl ← acct 9
  let amm ← acct 10
  let pool ← acct 11
  let ammAuth ← acct 12
  let vaultA ← acct 13
  let vaultB ← acct 14
  let position ← acct 15
  let nft ← acct 16
  let nftHeld ← acct 17
  let nftOut ← acct 18
  SolanaM.require (← AccountView.isSigner (← acct 0)) Err.missingRequiredSignature
  loadLaunch launch programId stOpen
  -- Only the creator: a third party could finalize, then stake a dust position on the new pool
  -- before the creator and take every index fee. Unfinalized launches refund after the grace.
  requireKeyAt (← acct 0) (field launch oCreator)
  SolanaM.require (← AccountView.isWritable launch) Err.invalidAccountData
  requireKeyAt shareMint (field launch oShareMint)
  requireKeyAt tokenMint (field launch oTokenMint)
  requireKeyAt shareVault (field launch oShareVault)
  requireKeyAt tokenVault (field launch oTokenVault)
  requireAmm amm
  let k := key amm
  checkTokenProg spl
  SolanaM.require (← pubkeyEq (key shareProg) (AccountView.ownerPtr shareMint)) Err.incorrectProgramId
  SolanaM.require (← pubkeyEq (key tokenProg) (AccountView.ownerPtr tokenMint)) Err.incorrectProgramId
  let raised ← AccountView.readDataU64 launch oRaised
  let t ← now
  let close ← AccountView.readDataU64 launch oEnd
  SolanaM.require ((t >= close || raised == (← AccountView.readDataU64 launch oHard)) &&
    t < close + grace) eTime
  SolanaM.require (raised >= (← AccountView.readDataU64 launch oSoft)) eCap
  -- The AMM share vault must be a registered index venue. Its holder record (hook account 2) is
  -- checked against the share mint's own TransferHook program: the canonical ["hold", vault]
  -- PDA of that program, owned by it, flagged as a venue.
  let hooks := n - 19
  SolanaM.require (hooks >= 4 && hooks <= maxExtras) Err.notEnoughAccountKeys
  let holder ← acct 21
  let hookProg := AccountView.dataPtr shareMint + 202
  let _ ← canonicalBump holder SZRLean.Program.tagHolder (key vaultA) hookProg
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr holder) hookProg) eVenue
  SolanaM.require ((← AccountView.dataLen holder) >= 72 &&
    (← pubkeyEq (AccountView.dataPtr holder + 40) (key vaultA)) &&
    (← AccountView.readDataU8 holder 3) == 1) eVenue
  -- The NFT ends with the creator.
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr nftOut) (key spl)) Err.illegalOwner
  SolanaM.require (← pubkeyEq (AccountView.dataPtr nftOut + 32) (field launch oCreator)) eVault
  AccountView.writeDataU8 launch oState stFinalized
  AccountView.writeDataU64 launch oUnclaimed (← AccountView.readDataU64 launch oRaised)
  pubkeyCopy (field launch oAmmPool) (key pool)
  let poolTokens ← AccountView.readDataU64 launch oPool
  let offered := raised - raised / keptDiv
  let shareLeft ← checkedSub64 (← AccountView.readDataU64 shareVault 64) offered
  let tokenLeft ← checkedSub64 (← AccountView.readDataU64 tokenVault 64) poolTokens
  createAmmPool amm launch auth shareMint tokenMint shareVault tokenVault shareProg tokenProg spl
    pool ammAuth vaultA vaultB position nft nftHeld (← loadU8 ix 1) offered poolTokens hooks
  let liq ← AccountView.readDataU64 pool 208
  lockAll amm launch auth pool position nftHeld liq
  tokenTransferCheckedSigned spl nftHeld nft nftOut auth 1 0 tagAuth (key launch)
    (← AccountView.readDataU8 launch oBump)
  -- The AMM took exactly the offer and holds it, all of it locked.
  let p := AccountView.dataPtr pool
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr pool) k) ePool
  SolanaM.require ((← AccountView.readDataU64 shareVault 64) == shareLeft &&
    (← AccountView.readDataU64 tokenVault 64) == tokenLeft) ePool
  SolanaM.require ((← pubkeyEq (p + 16) (key shareMint)) && (← pubkeyEq (p + 48) (key tokenMint)) &&
    (← pubkeyEq (p + 80) (key vaultA)) && (← pubkeyEq (p + 112) (key vaultB))) ePool
  SolanaM.require ((← loadU64 p 176) == offered && (← loadU64 p 184) == poolTokens &&
    liq > 0 && (← loadU64 p 216) == liq) ePool
  SolanaM.require ((← AccountView.readDataU64 nftOut 64) == 1) ePool

/-! ## 3 Claim
Data `[3]`. Accounts: contributor (S), launch (W), authority, receipt (W), token mint, token vault (W),
contributor's token account (W), token program, share mint, share vault (W), contributor's share
account (W), share token program, then the share mint's transfer-hook accounts (vault →
contributor account). Pays the sale tokens and the contributor's part of the kept shares, whose
escrowed index fees move with them. -/
private def claim (n : UInt64) (len : UInt64) (programId : Ptr) : SolanaM Unit := do
  SolanaM.require (n >= 12) Err.notEnoughAccountKeys
  SolanaM.require (len == 1) Err.invalidInstructionData
  let wallet ← acct 0
  let launch ← acct 1
  let auth ← acct 2
  let receipt ← acct 3
  let tokenMint ← acct 4
  let vault ← acct 5
  let dest ← acct 6
  let tokenProg ← acct 7
  SolanaM.require (← AccountView.isSigner wallet) Err.missingRequiredSignature
  loadLaunch launch programId stFinalized
  requireKeyAt tokenMint (field launch oTokenMint)
  requireKeyAt vault (field launch oTokenVault)
  checkReceipt wallet launch receipt programId
  let committed ← AccountView.readDataU64 receipt 0
  SolanaM.require (committed > 0) eNothing
  AccountView.writeDataU64 receipt 0 0
  let raised ← AccountView.readDataU64 launch oRaised
  let out ← SZRLean.U256.mulDiv64 (← AccountView.readDataU64 launch oSale) committed raised
  payTokens tokenProg vault tokenMint dest auth launch out
  let shareMint ← acct 8
  let shareVault ← acct 9
  requireKeyAt shareMint (field launch oShareMint)
  requireKeyAt shareVault (field launch oShareVault)
  let unclaimed ← AccountView.readDataU64 launch oUnclaimed
  AccountView.writeDataU64 launch oUnclaimed (← checkedSub64 unclaimed committed)
  let kept ← SZRLean.U256.mulDiv64 (← AccountView.readDataU64 shareVault 64) committed unclaimed
  if kept > 0 then
    payShares (← acct 11) shareVault shareMint (← acct 10) auth launch kept 12 (n - 12)

/-! ## 4 Refund
Data `[4]`. Accounts: contributor (S), launch (W), authority, receipt (W), share mint, share vault
(W), contributor's share account (W), share token program, then the share mint's transfer-hook
accounts (vault → contributor account). -/
private def refund (n : UInt64) (len : UInt64) (programId : Ptr) : SolanaM Unit := do
  SolanaM.require (n >= 8) Err.notEnoughAccountKeys
  SolanaM.require (len == 1) Err.invalidInstructionData
  let wallet ← acct 0
  let launch ← acct 1
  let auth ← acct 2
  let receipt ← acct 3
  let shareMint ← acct 4
  let vault ← acct 5
  let dest ← acct 6
  let shareProg ← acct 7
  SolanaM.require (← AccountView.isSigner wallet) Err.missingRequiredSignature
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr launch) programId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen launch) == launchSize) Err.invalidAccountData
  SolanaM.require (← failedNow launch) eState
  AccountView.writeDataU8 launch oState stFailed
  requireKeyAt shareMint (field launch oShareMint)
  requireKeyAt vault (field launch oShareVault)
  checkReceipt wallet launch receipt programId
  let committed ← AccountView.readDataU64 receipt 0
  SolanaM.require (committed > 0) eNothing
  AccountView.writeDataU64 receipt 0 0
  payShares shareProg vault shareMint dest auth launch committed 8 (n - 8)

/-! ## 5 Reclaim
Data `[5]`. Accounts: creator (S), launch (W), authority, token mint, token vault (W), creator's
token account (W), token program. A failed launch returns every deposited token. -/
private def reclaim (n : UInt64) (len : UInt64) (programId : Ptr) : SolanaM Unit := do
  SolanaM.require (n == 7) Err.notEnoughAccountKeys
  SolanaM.require (len == 1) Err.invalidInstructionData
  let creator ← acct 0
  let launch ← acct 1
  let auth ← acct 2
  let tokenMint ← acct 3
  let vault ← acct 4
  let dest ← acct 5
  let tokenProg ← acct 6
  SolanaM.require (← AccountView.isSigner creator) Err.missingRequiredSignature
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr launch) programId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen launch) == launchSize) Err.invalidAccountData
  requireKeyAt creator (field launch oCreator)
  SolanaM.require (← failedNow launch) eState
  AccountView.writeDataU8 launch oState stFailed
  requireKeyAt tokenMint (field launch oTokenMint)
  requireKeyAt vault (field launch oTokenVault)
  let all ← AccountView.readDataU64 vault 64
  SolanaM.require (all > 0) eNothing
  payTokens tokenProg vault tokenMint dest auth launch all

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (n, first, ix, programId) ← Input.parseIxOnly input
  SZRLean.Accounts.build first n
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then announce n ix.ptr ix.len programId
  else if op == 1 then contribute n ix.ptr ix.len programId
  else if op == 2 then finalize n ix.ptr ix.len programId
  else if op == 3 then claim n ix.len programId
  else if op == 4 then refund n ix.len programId
  else if op == 5 then reclaim n ix.len programId
  else if op == 6 then zap n ix.ptr ix.len programId
  else if op == 7 then mark n ix.len programId
  else if op == 8 then commitGained n ix.len programId
  else SolanaM.fail Err.invalidInstructionData

end SZRLean.Launcher
