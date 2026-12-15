import LeanSVM

/-!
Resolved account table.

Solana serializes an account that appears more than once in an instruction as an 8-byte
duplicate marker naming the earlier index, not as a full record. Reading a key, owner, flag or
data through such a marker reads the next record's bytes instead. Instructions here routinely
repeat accounts (the System Program as a placeholder, one token program for two tokens, the
Instructions sysvar in every hook bundle, the same mint/vault/asset in two route steps), so every
handler reads accounts by index through this table, built once at entry: slot `i` holds the
full record of account `i`, or of the account it duplicates.

Building it at entry also fixes record strides before any CPI can realloc an account and
change the `data_len` a later `nextCursor` walk would read.

The table lives at the start of the 32 KiB program heap, which nothing else in this program uses:
word 0 is the account count, word `1 + i` is account `i`'s record pointer.
-/

open LeanSVM

namespace SZRLean.Accounts

def tableBase : Ptr := 0x300000000
/-- The route net-settlement buffer (2,952 bytes, then the route's clock reading) takes the heap from 0x7000 up. -/
def routeNetBase : Ptr := tableBase + 0x7000
/-- 28 KiB of table / 8 bytes, less the count word. -/
def maxAccounts : UInt64 := 3583

private def fill (cursor : AccountView) (index n fuel : UInt64) : SolanaM Unit := do
  if h : fuel = 0 then return ()
  if index >= n then return ()
  let marker ← rawLoadU8 cursor
  if marker == ABI.nonDupMarker then
    rawStoreU64 (tableBase + 8 + index * 8) cursor
  else
    -- A duplicate always names an earlier index, which is already resolved.
    SolanaM.require (marker.toUInt64 < index) Err.invalidAccountData
    rawStoreU64 (tableBase + 8 + index * 8) (← rawLoadU64 (tableBase + 8 + marker.toUInt64 * 8))
  let next ← AccountView.nextCursor cursor
  fill next (index + 1) n (fuel - 1)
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

/-- Resolve every account of the instruction once. Call before any CPI. -/
def build (first : AccountView) (n : UInt64) : SolanaM Unit := do
  SolanaM.require (n <= maxAccounts) Err.notEnoughAccountKeys
  rawStoreU64 tableBase n
  fill first 0 n n

/-- Account `i`'s full record (the original's for a duplicate). -/
@[noinline] def acct (i : UInt64) : SolanaM AccountView := do
  SolanaM.require (i < (← rawLoadU64 tableBase)) Err.notEnoughAccountKeys
  rawLoadU64 (tableBase + 8 + i * 8)

@[inline] def count : SolanaM UInt64 := rawLoadU64 tableBase

end SZRLean.Accounts
