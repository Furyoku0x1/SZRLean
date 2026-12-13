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
    let fpsOffset := SZRLean.AccountLayout.Pool.feesPerShareOffset.toUInt64 + index * 32
    let current0 ← AccountView.readDataU64 pool fpsOffset
    let current1 ← AccountView.readDataU64 pool (fpsOffset + 8)
    let current2 ← AccountView.readDataU64 pool (fpsOffset + 16)
    let current3 ← AccountView.readDataU64 pool (fpsOffset + 24)
    let delta0 ← rawLoadU64 delta
    let delta1 ← rawLoadU64 (delta + 8)
    let delta2 ← rawLoadU64 (delta + 16)
    let delta3 ← rawLoadU64 (delta + 24)
    let next0 := current0 + delta0
    let carry0 : UInt64 := if next0 < current0 then 1 else 0
    let next1a := current1 + delta1
    let carry1a : UInt64 := if next1a < current1 then 1 else 0
    let next1 := next1a + carry0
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
    SolanaM.require (carry3a == 0 && carry3b == 0) Err.arithmeticOverflow
    AccountView.writeDataU64 pool fpsOffset next0
    AccountView.writeDataU64 pool (fpsOffset + 8) next1
    AccountView.writeDataU64 pool (fpsOffset + 16) next2
    AccountView.writeDataU64 pool (fpsOffset + 24) next3

def timestamp : SolanaM UInt64 := do
  let clock ← stackAlloc 40
  SolanaM.require ((← getClock clock) == 0) Err.invalidAccountData
  loadU64 clock 32

def slot : SolanaM UInt64 := do
  let clock ← stackAlloc 40
  SolanaM.require ((← getClock clock) == 0) Err.invalidAccountData
  loadU64 clock 0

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
  let due ← LeanSVM.Math.mulDiv64 amount (now - last) (releaseEnd - last)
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
    LeanSVM.Math.mulDiv64 amount (now - last) (releaseEnd - last)
  if due == 0 then return
  AccountView.writeDataU64 pool amountOffset.toUInt64 (amount - due)
  AccountView.writeDataU64 pool
    (SZRLean.AccountLayout.Pool.donationLastOffset index.toNat).toUInt64 now
  accrue pool index due due 0 supply

def releaseAll (pool : AccountView) (count now supply : UInt64) : SolanaM Unit := do
  let mut index : UInt64 := 0
  while index < count do
    release pool index now supply
    index := index + 1

end SZRLean.FeeAccounting
