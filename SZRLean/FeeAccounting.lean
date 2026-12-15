import LeanSVM
import SZRLean.AccountLayout
import SZRLean.U256

open LeanSVM

namespace SZRLean.FeeAccounting

/-- Add the holder and protocol portions of a fee to pool accounting. -/
def accrue (pool : AccountView) (index fee holderFee protocolCut supply : UInt64) :
    SolanaM Unit := do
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
    let fps := AccountView.dataPtr pool +
      SZRLean.AccountLayout.Pool.feesPerShareOffset.toUInt64 + index * 32
    SZRLean.U256.addInto fps delta fps

@[noinline] private def clockWord (offset : UInt64) : SolanaM UInt64 := do
  let clock ← stackAlloc 40
  SolanaM.require ((← getClock clock) == 0) Err.invalidAccountData
  loadU64 clock offset

def timestamp : SolanaM UInt64 := clockWord 32

def slot : SolanaM UInt64 := clockWord 0

/-- Read the portion of a timed donation that has not vested at `now`. -/
def unreleased (pool : AccountView) (index now : UInt64) : SolanaM UInt64 := do
  let amount ← AccountView.readDataU64 pool
    (SZRLean.AccountLayout.Pool.donationAmountOffset index.toNat).toUInt64
  if amount == 0 then return 0
  let last ← AccountView.readDataU64 pool
    (SZRLean.AccountLayout.Pool.donationLastOffset index.toNat).toUInt64
  let releaseEnd ← AccountView.readDataU64 pool
    (SZRLean.AccountLayout.Pool.donationEndOffset index.toNat).toUInt64
  if now >= releaseEnd then return 0
  SolanaM.require (now >= last && releaseEnd > last) Err.invalidAccountData
  let due ← SZRLean.U256.mulDiv64 amount (now - last) (releaseEnd - last)
  return amount - due

def release (pool : AccountView) (index now supply : UInt64) : SolanaM Unit := do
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
  accrue pool index due due 0 supply

@[noinline] def releaseAll (pool : AccountView) (count now supply : UInt64) : SolanaM Unit := do
  let mut index : UInt64 := 0
  while index < count do
    release pool index now supply
    index := index + 1

end SZRLean.FeeAccounting
