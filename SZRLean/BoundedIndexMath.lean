import LeanSVM
import SZRLean.U256
import SZRLean.SoladyMath

/-!
Bounded u64 weighted-swap arithmetic for the LeanSVM entrypoint.

The EVM accepts u128 reserves and uses Solady's `powWad`. Solana token accounts cap reserves at
u64. This module keeps that u64 reserve bound, performs exact 128-bit mul-div operations through
LeanSVM.Math, and uses the Solady-compatible 256-bit implementation for weighted swap powers.
-/

namespace SZRLean.BoundedIndexMath

open LeanSVM

def wad : UInt64 := 1_000_000_000_000_000_000
def minWeight : UInt64 := 10_000_000_000_000_000
def maxWeight : UInt64 := 990_000_000_000_000_000
def maxInRatio : UInt64 := 300_000_000_000_000_000
def maxOutRatio : UInt64 := 300_000_000_000_000_000
def powRelativeError : UInt64 := 10_000
private def incrementU256 (value : Ptr) : SolanaM Unit := do
  let limb0 ← rawLoadU64 value
  let next0 := limb0 + 1
  rawStoreU64 value next0
  if next0 < limb0 then
    let limb1 ← rawLoadU64 (value + 8)
    let next1 := limb1 + 1
    rawStoreU64 (value + 8) next1
    if next1 < limb1 then
      let limb2 ← rawLoadU64 (value + 16)
      let next2 := limb2 + 1
      rawStoreU64 (value + 16) next2
      if next2 < limb2 then
        let limb3 ← rawLoadU64 (value + 24)
        SolanaM.require (limb3 != 0xFFFFFFFFFFFFFFFF) Err.arithmeticOverflow
        rawStoreU64 (value + 24) (limb3 + 1)

private def powUp (base numeratorWeight denominatorWeight : UInt64)
    (roundExponentUp : Bool) : SolanaM UInt64 := do
  SolanaM.require (denominatorWeight > 0 && numeratorWeight > 0 &&
    numeratorWeight >= minWeight && denominatorWeight >= minWeight &&
    numeratorWeight <= maxWeight && denominatorWeight <= maxWeight) Err.invalidArgument
  let exponent ← stackAlloc 32
  CPI.zeroWords exponent 0 4
  let numerator ← stackAlloc 32
  CPI.zeroWords numerator 0 4
  rawStoreU64 numerator numeratorWeight
  SZRLean.U256.mulDivU256ByU64Into numerator wad denominatorWeight exponent
  let remainder := SZRLean.U256.mulMod64 (numeratorWeight % denominatorWeight) (wad % denominatorWeight) denominatorWeight
  if roundExponentUp && remainder != 0 then incrementU256 exponent
  let exponentLow ← rawLoadU64 exponent
  let exponentHigh ← rawLoadU64 (exponent + 8)
  let exponentFitsU64 := exponentHigh == 0 &&
    (← rawLoadU64 (exponent + 16)) == 0 && (← rawLoadU64 (exponent + 24)) == 0
  if exponentFitsU64 && exponentLow == wad then return base
  if exponentFitsU64 && exponentLow == wad * 2 then
    return ← SZRLean.U256.mulDiv64Ceil base base wad
  if exponentFitsU64 && exponentLow == wad * 4 then
    let square ← SZRLean.U256.mulDiv64Ceil base base wad
    return ← SZRLean.U256.mulDiv64Ceil square square wad
  if base == wad then return wad + powRelativeError + 1
  let rawPowerPtr ← stackAlloc 32
  SZRLean.SoladyMath.powWadU64Into base exponent rawPowerPtr
  SolanaM.require ((← rawLoadU64 (rawPowerPtr + 8)) == 0 &&
    (← rawLoadU64 (rawPowerPtr + 16)) == 0 &&
    (← rawLoadU64 (rawPowerPtr + 24)) == 0) Err.arithmeticOverflow
  let rawPower ← rawLoadU64 rawPowerPtr
  let margin ← SZRLean.U256.mulDiv64Ceil rawPower powRelativeError wad
  checkedAdd64 (← checkedAdd64 rawPower margin) 1

private def scaleLoop (fuel acc : UInt64) : UInt64 :=
  if h : fuel = 0 then acc else scaleLoop (fuel - 1) (acc * 10)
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

/-- `10^e mod 2^64` for `e < 256` in eight conditional multiplies (binary exponent) instead of
`e` loop turns. -/
def pow10 (e : UInt64) : UInt64 :=
  (if e &&& 1 != 0 then 10 else 1) * (if e &&& 2 != 0 then 100 else 1) *
  (if e &&& 4 != 0 then 10000 else 1) * (if e &&& 8 != 0 then 100000000 else 1) *
  (if e &&& 16 != 0 then 10000000000000000 else 1) * (if e &&& 32 != 0 then 9632337040368467968 else 1) *
  (if e &&& 64 != 0 then 0 else 1) * (if e &&& 128 != 0 then 0 else 1)

/-- `pow10` is the multiply-by-ten loop it replaces, for every exponent a `UInt8` can hold. -/
theorem pow10_eq_scaleLoop : ∀ (e : UInt8), pow10 e.toUInt64 = scaleLoop e.toUInt64 1 := by
  native_decide

def minimumRaw (scaleExp : UInt8) : UInt64 := Id.run do
  let scale := pow10 scaleExp.toUInt64
  if scale >= 1_000_000 then return 1
  return 1_000_000 / scale

/-- Every supported token-decimal scale admits at least the EVM's minimum WAD amount. -/
theorem minimumRaw_meets_min_balance :
    ∀ (scaleExp : UInt8), scaleExp.toNat <= 18 →
      (minimumRaw scaleExp).toNat * 10 ^ scaleExp.toNat >= 1_000_000 := by
  native_decide

/-- The EVM minimum is tight: one fewer raw token unit falls below the threshold. -/
theorem minimumRaw_is_least_for_min_balance :
    ∀ (scaleExp : UInt8), scaleExp.toNat <= 18 →
      let raw := (minimumRaw scaleExp).toNat
      raw > 0 ∧ raw * 10 ^ scaleExp.toNat >= 1_000_000 ∧
        (raw - 1) * 10 ^ scaleExp.toNat < 1_000_000 := by
  native_decide

private def scaledAmountAtLeastMin
    (balance factor : UInt64) (scaleExp : UInt8) : SolanaM Bool := do
  let scale := pow10 scaleExp.toUInt64
  let whole ← SZRLean.U256.mulDiv64 scale factor wad
  let remainder := SZRLean.U256.mulMod64 (scale % wad) (factor % wad) wad
  if whole > 0 then
    let neededBalance ← SZRLean.U256.mulDiv64Ceil 1_000_000 1 whole
    if balance >= neededBalance then return true
    let wholePart := balance * whole
    let fractionalPart ← SZRLean.U256.mulDiv64Ceil balance remainder wad
    return fractionalPart >= 1_000_000 - wholePart
  else
    let fractionalPart ← SZRLean.U256.mulDiv64Ceil balance remainder wad
    return fractionalPart >= 1_000_000

private def normalizedExactOutInputWithinRatio
    (balance factor : UInt64) (scaleExp : UInt8) : SolanaM Bool := do
  if factor > wad || scaleExp.toNat > 18 then return false
  -- EVM compares the normalized `ceil(balance * scale * factor / WAD)` to
  -- `floor(balance * scale * 0.3)`. Since `scale = 10^scaleExp`, those are
  -- `ceil(balance * factor / 10^(18-scaleExp))` and an integer 30% limit when
  -- scaleExp is nonzero. Keep the quotient in U256 because normalized u64
  -- reserves can exceed u64 for low-decimal tokens.
  let divisor := pow10 (18 - scaleExp.toNat).toUInt64
  let balanceValue ← stackAlloc 32
  let needed ← stackAlloc 32
  let maxIn ← stackAlloc 32
  CPI.zeroWords balanceValue 0 4
  CPI.zeroWords needed 0 4
  CPI.zeroWords maxIn 0 4
  rawStoreU64 balanceValue balance
  SZRLean.U256.mulDivU256ByU64Into balanceValue factor divisor needed
  if scaleExp == 0 then
    let rawMax ← SZRLean.U256.mulDiv64 balance 3 10
    rawStoreU64 maxIn rawMax
  else
    let maxFactor := pow10 (scaleExp.toUInt64 - 1) * 3
    SZRLean.U256.mulDivU256ByU64Into balanceValue maxFactor 1 maxIn
  if ← SZRLean.U256.isGreater needed maxIn then return false
  if ← SZRLean.U256.isGreater maxIn needed then return true
  let remainder := SZRLean.U256.mulMod64 (balance % divisor) (factor % divisor) divisor
  return remainder == 0

private def normalizedExactInOutputWithinRatio
    (balance outputFraction : UInt64) (scaleExp : UInt8) : SolanaM Bool := do
  SolanaM.require (scaleExp.toNat <= 18 && outputFraction <= wad) Err.invalidArgument
  -- EVM checks the WAD-scaled output before converting it back to raw units. Keep both
  -- `floor(balance * scale * outputFraction / WAD)` and
  -- `floor(balance * scale * 0.3)` in U256 so low-decimal u64 reserves do not overflow.
  let scaledBalance ← stackAlloc 32
  let balanceValue ← stackAlloc 32
  let normalizedOut ← stackAlloc 32
  let normalizedMax ← stackAlloc 32
  CPI.zeroWords scaledBalance 0 4
  CPI.zeroWords balanceValue 0 4
  CPI.zeroWords normalizedOut 0 4
  CPI.zeroWords normalizedMax 0 4
  rawStoreU64 balanceValue balance
  let scale := pow10 scaleExp.toUInt64
  SZRLean.U256.mulDivU256ByU64Into balanceValue scale 1 scaledBalance
  SZRLean.U256.mulDivU256ByU64Into scaledBalance outputFraction wad normalizedOut
  SZRLean.U256.mulDivU256ByU64Into scaledBalance maxOutRatio wad normalizedMax
  return !(← SZRLean.U256.isGreater normalizedOut normalizedMax)

private def normalizedRawWithinRatio
    (balance amount : UInt64) (scaleExp : UInt8) (ratio : UInt64) : SolanaM Bool := do
  SolanaM.require (scaleExp.toNat <= 18 && ratio <= wad) Err.invalidArgument
  let scaledBalance ← stackAlloc 32
  let scaledAmount ← stackAlloc 32
  let normalizedMax ← stackAlloc 32
  CPI.zeroWords scaledBalance 0 4
  CPI.zeroWords scaledAmount 0 4
  CPI.zeroWords normalizedMax 0 4
  rawStoreU64 scaledBalance balance
  rawStoreU64 scaledAmount amount
  let scale := pow10 scaleExp.toUInt64
  SZRLean.U256.mulDivU256ByU64Into scaledBalance scale 1 scaledBalance
  SZRLean.U256.mulDivU256ByU64Into scaledAmount scale 1 scaledAmount
  SZRLean.U256.mulDivU256ByU64Into scaledBalance ratio wad normalizedMax
  return !(← SZRLean.U256.isGreater scaledAmount normalizedMax)

def exactIn
    (balanceIn balanceOut amount fee weightIn weightOut : UInt64)
    (scaleIn scaleOut : UInt8) (quoteOut : Ptr) : SolanaM Unit := do
  SolanaM.require (fee < wad && weightIn > 0 && weightOut > 0) Err.invalidArgument
  SolanaM.require (balanceIn >= minimumRaw scaleIn) Err.invalidArgument
  SolanaM.require (amount >= minimumRaw scaleIn) Err.invalidArgument
  let paidFee ← SZRLean.U256.mulDiv64Ceil amount fee wad
  SolanaM.require (paidFee < amount) Err.invalidArgument
  let net := amount - paidFee
  SolanaM.require (← normalizedRawWithinRatio balanceIn net scaleIn maxInRatio)
    Err.invalidArgument
  let denominator ← checkedAdd64 balanceIn net
  let base ← SZRLean.U256.mulDiv64Ceil balanceIn wad denominator
  let power ← powUp base weightIn weightOut false
  let outputFraction := if power >= wad then 0 else wad - power
  let amountOut ← SZRLean.U256.mulDiv64 balanceOut outputFraction wad
  SolanaM.require (balanceOut - amountOut >= minimumRaw scaleOut) Err.invalidArgument
  let minOut := minimumRaw scaleOut
  let withinRatio ← normalizedExactInOutputWithinRatio balanceOut outputFraction scaleOut
  SolanaM.require (amountOut >= minOut && withinRatio && amountOut < balanceOut)
    Err.invalidArgument
  rawStoreU64 quoteOut amount
  rawStoreU64 (quoteOut + 8) amountOut
  rawStoreU64 (quoteOut + 16) paidFee

def exactOut
    (balanceIn balanceOut amountOut fee weightIn weightOut : UInt64)
    (scaleIn scaleOut : UInt8) (quoteOut : Ptr) : SolanaM Unit := do
  SolanaM.require (fee < wad && weightIn > 0 && weightOut > 0) Err.invalidArgument
  SolanaM.require (balanceIn >= minimumRaw scaleIn) Err.invalidArgument
  SolanaM.require (amountOut >= minimumRaw scaleOut && amountOut < balanceOut)
    Err.invalidArgument
  SolanaM.require (balanceOut - amountOut >= minimumRaw scaleOut) Err.invalidArgument
  SolanaM.require (← normalizedRawWithinRatio balanceOut amountOut scaleOut maxOutRatio)
    Err.invalidArgument
  let denominator := balanceOut - amountOut
  let base ← SZRLean.U256.mulDiv64Ceil balanceOut wad denominator
  let power ← powUp base weightOut weightIn true
  SolanaM.require (power >= wad) Err.arithmeticOverflow
  SolanaM.require (← scaledAmountAtLeastMin balanceIn (power - wad) scaleIn)
    Err.invalidArgument
  let net ← SZRLean.U256.mulDiv64Ceil balanceIn (power - wad) wad
  let withinRatio ← normalizedExactOutInputWithinRatio balanceIn (power - wad) scaleIn
  SolanaM.require withinRatio Err.invalidArgument
  let paidFee ← SZRLean.U256.mulDiv64Ceil net fee (wad - fee)
  let amountIn ← checkedAdd64 net paidFee
  rawStoreU64 quoteOut amountIn
  rawStoreU64 (quoteOut + 8) amountOut
  rawStoreU64 (quoteOut + 16) paidFee

end SZRLean.BoundedIndexMath
