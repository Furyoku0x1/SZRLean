import LeanSVM

/-!
Q128 fee-per-share arithmetic needed by the on-chain singleton. The input fee and share supply
are u64, so `fee * 2^128 / supply` has at most 192 significant bits. This routine writes its four
limbs into caller-owned stack memory and keeps compound values out of the sBPF ABI.
-/

namespace SZRLean.U256

open LeanSVM

private def mulHigh64 (left right : UInt64) : UInt64 := Id.run do
  let mask : UInt64 := 0xFFFFFFFF
  let leftLow := left &&& mask
  let leftHigh := left >>> 32
  let rightLow := right &&& mask
  let rightHigh := right >>> 32
  let p0 := leftLow * rightLow
  let p1 := leftLow * rightHigh
  let p2 := leftHigh * rightLow
  let p3 := leftHigh * rightHigh
  let mid := (p0 >>> 32) + (p1 &&& mask) + (p2 &&& mask)
  return p3 + (p1 >>> 32) + (p2 >>> 32) + (mid >>> 32)

private def mulLow64 (left right : UInt64) : UInt64 := left * right

/-- Bit length of a u64 (0 for 0). -/
private def bitLength64 (value : UInt64) : UInt64 := Id.run do
  let (v32, b32) : UInt64 × UInt64 := if value >= ((1 : UInt64) <<< 32) then
    (value >>> 32, 32) else (value, 0)
  let (v16, b16) := if v32 >= ((1 : UInt64) <<< 16) then
    (v32 >>> 16, b32 + 16) else (v32, b32)
  let (v8, b8) := if v16 >= ((1 : UInt64) <<< 8) then
    (v16 >>> 8, b16 + 8) else (v16, b16)
  let (v4, b4) := if v8 >= ((1 : UInt64) <<< 4) then
    (v8 >>> 4, b8 + 4) else (v8, b8)
  let (v2, b2) := if v4 >= ((1 : UInt64) <<< 2) then
    (v4 >>> 2, b4 + 2) else (v4, b4)
  let (v1, b1) := if v2 >= ((1 : UInt64) <<< 1) then (v2 >>> 1, b2 + 1) else (v2, b2)
  if v1 != 0 then return b1 + 1
  return b1

/-- `(high:low) / d` for `high < d`: Hacker's Delight `divlu` over 32-bit digits. -/
private def divlu (high low d : UInt64) : UInt64 := Id.run do
  if high == 0 then return low / d
  let mask : UInt64 := 0xFFFFFFFF
  let s := 64 - bitLength64 d
  let v := d <<< s
  let vn1 := v >>> 32
  let vn0 := v &&& mask
  let un32 := if s == 0 then high else (high <<< s) ||| (low >>> (64 - s))
  let un10 := low <<< s
  let un1 := un10 >>> 32
  let un0 := un10 &&& mask
  let q1a := un32 / vn1
  let r1a := un32 - q1a * vn1
  let over1a := q1a > mask || q1a * vn0 > ((r1a <<< 32) ||| un1)
  let q1b := if over1a then q1a - 1 else q1a
  let r1b := if over1a then r1a + vn1 else r1a
  let over1b := over1a && r1b <= mask && (q1b > mask || q1b * vn0 > ((r1b <<< 32) ||| un1))
  let q1 := if over1b then q1b - 1 else q1b
  let un21 := (un32 <<< 32) + un1 - q1 * v
  let q0a := un21 / vn1
  let r0a := un21 - q0a * vn1
  let over0a := q0a > mask || q0a * vn0 > ((r0a <<< 32) ||| un0)
  let q0b := if over0a then q0a - 1 else q0a
  let r0b := if over0a then r0a + vn1 else r0a
  let over0b := over0a && r0b <= mask && (q0b > mask || q0b * vn0 > ((r0b <<< 32) ||| un0))
  let q0 := if over0b then q0b - 1 else q0b
  return (q1 <<< 32) + q0

/-- Divide `(*remainderPtr : low)` by `denominator`; needs `*remainderPtr < denominator`. -/
private def div128 (remainderPtr low denominator : UInt64) : SolanaM UInt64 := do
  let quotient := divlu (← rawLoadU64 remainderPtr) low denominator
  rawStoreU64 remainderPtr (low - quotient * denominator)
  return quotient

/-- `floor(a * b / denom)`, failing when the quotient exceeds u64 (as `SZRLean.U256.mulDiv64`,
with the 64-step bit loop replaced by `divlu`). -/
@[noinline] def mulDiv64 (a b denom : UInt64) : SolanaM UInt64 := do
  SolanaM.require (denom != 0) Err.arithmeticOverflow
  let high := mulHigh64 a b
  SolanaM.require (high < denom) Err.arithmeticOverflow
  return divlu high (a * b) denom

/-- `ceil(a * b / denom)`. -/
def mulDiv64Ceil (a b denom : UInt64) : SolanaM UInt64 := do
  let q ← mulDiv64 a b denom
  if q * denom == a * b then return q
  checkedAdd64 q 1

/-- `a * b mod m` for `a, b < m`. -/
def mulMod64 (a b m : UInt64) : UInt64 :=
  a * b - divlu (mulHigh64 a b) (a * b) m * m

/-- Write `floor(amount * 2^128 / denominator)` as four little-endian limbs. -/
def mulQ128DivInto (amount denominator : UInt64) (outPtr : Ptr) : SolanaM Unit := do
  SolanaM.require (denominator != 0) Err.arithmeticOverflow
  let remainderPtr ← stackAlloc 8
  rawStoreU64 remainderPtr (amount % denominator)
  let highQuotient := amount / denominator
  let limb1 ← div128 remainderPtr 0 denominator
  let remainder ← rawLoadU64 remainderPtr
  rawStoreU64 remainderPtr remainder
  let limb0 ← div128 remainderPtr 0 denominator
  rawStoreU64 outPtr limb0
  rawStoreU64 (outPtr + 8) limb1
  rawStoreU64 (outPtr + 16) highQuotient
  rawStoreU64 (outPtr + 24) 0

/-- Write `floor(value * multiplier / denominator)` for a four-limb value and u64 ratio. -/
def mulDivU256ByU64Into
    (valuePtr : Ptr) (multiplier denominator : UInt64) (outPtr : Ptr) : SolanaM Unit := do
  SolanaM.require (denominator != 0) Err.arithmeticOverflow
  let products ← stackAlloc 40
  let limb0 ← rawLoadU64 valuePtr
  if (← rawLoadU64 (valuePtr + 8)) == 0 && (← rawLoadU64 (valuePtr + 16)) == 0 &&
      (← rawLoadU64 (valuePtr + 24)) == 0 then
    -- u64 value: a two-limb product, one native divide and one 128/64 divide.
    let high := mulHigh64 limb0 multiplier
    let q1 := high / denominator
    rawStoreU64 outPtr (divlu (high - q1 * denominator) (limb0 * multiplier) denominator)
    rawStoreU64 (outPtr + 8) q1
    rawStoreU64 (outPtr + 16) 0
    rawStoreU64 (outPtr + 24) 0
    return ()
  if (← rawLoadU64 (valuePtr + 16)) == 0 && (← rawLoadU64 (valuePtr + 24)) == 0 then
    -- Two-limb value: a three-limb product; the general path's top two digits are zero.
    let limb1 ← rawLoadU64 (valuePtr + 8)
    let low1 := limb1 * multiplier
    let p1 := low1 + mulHigh64 limb0 multiplier
    let p2 := mulHigh64 limb1 multiplier + (if p1 < low1 then 1 else 0)
    let q2 := p2 / denominator
    let q1 := divlu (p2 - q2 * denominator) p1 denominator
    rawStoreU64 outPtr (divlu (p1 - q1 * denominator) (limb0 * multiplier) denominator)
    rawStoreU64 (outPtr + 8) q1
    rawStoreU64 (outPtr + 16) q2
    rawStoreU64 (outPtr + 24) 0
    return ()
  let low0 := mulLow64 limb0 multiplier
  let high0 := mulHigh64 limb0 multiplier
  rawStoreU64 products low0

  let limb1 ← rawLoadU64 (valuePtr + 8)
  let low1 := mulLow64 limb1 multiplier
  let high1 := mulHigh64 limb1 multiplier
  let product1 := low1 + high0
  let carry1Overflow : UInt64 := if product1 < low1 then 1 else 0
  let carry1 ← checkedAdd64 high1 carry1Overflow
  rawStoreU64 (products + 8) product1

  let limb2 ← rawLoadU64 (valuePtr + 16)
  let low2 := mulLow64 limb2 multiplier
  let high2 := mulHigh64 limb2 multiplier
  let product2 := low2 + carry1
  let carry2Overflow : UInt64 := if product2 < low2 then 1 else 0
  let carry2 ← checkedAdd64 high2 carry2Overflow
  rawStoreU64 (products + 16) product2

  let limb3 ← rawLoadU64 (valuePtr + 24)
  let low3 := mulLow64 limb3 multiplier
  let high3 := mulHigh64 limb3 multiplier
  let product3 := low3 + carry2
  let carry3Overflow : UInt64 := if product3 < low3 then 1 else 0
  let carry3 ← checkedAdd64 high3 carry3Overflow
  rawStoreU64 (products + 24) product3
  rawStoreU64 (products + 32) carry3
  let remainderPtr ← stackAlloc 8
  rawStoreU64 remainderPtr 0
  let top ← rawLoadU64 (products + 32)
  SolanaM.require (top < denominator) Err.arithmeticOverflow
  rawStoreU64 remainderPtr top
  let q3 ← div128 remainderPtr (← rawLoadU64 (products + 24)) denominator
  let q2 ← div128 remainderPtr (← rawLoadU64 (products + 16)) denominator
  let q1 ← div128 remainderPtr (← rawLoadU64 (products + 8)) denominator
  let q0 ← div128 remainderPtr (← rawLoadU64 products) denominator
  rawStoreU64 outPtr q0
  rawStoreU64 (outPtr + 8) q1
  rawStoreU64 (outPtr + 16) q2
  rawStoreU64 (outPtr + 24) q3

/-- Return `floor(value * multiplier / 2^128)` when the quotient fits in a u64. -/
def mulShift128U64 (valuePtr : Ptr) (multiplier : UInt64) : SolanaM UInt64 := do
  let limb0 ← rawLoadU64 valuePtr
  let carry0 := mulHigh64 limb0 multiplier

  let limb1 ← rawLoadU64 (valuePtr + 8)
  let low1 := mulLow64 limb1 multiplier
  let high1 := mulHigh64 limb1 multiplier
  let product1 := low1 + carry0
  let overflow1 : UInt64 := if product1 < low1 then 1 else 0
  let carry1 ← checkedAdd64 high1 overflow1

  let limb2 ← rawLoadU64 (valuePtr + 16)
  let low2 := mulLow64 limb2 multiplier
  let high2 := mulHigh64 limb2 multiplier
  let product2 := low2 + carry1
  let overflow2 : UInt64 := if product2 < low2 then 1 else 0
  let carry2 ← checkedAdd64 high2 overflow2

  let limb3 ← rawLoadU64 (valuePtr + 24)
  let low3 := mulLow64 limb3 multiplier
  let high3 := mulHigh64 limb3 multiplier
  let product3 := low3 + carry2
  let overflow3 : UInt64 := if product3 < low3 then 1 else 0
  let carry3 ← checkedAdd64 high3 overflow3
  SolanaM.require (product3 == 0 && carry3 == 0) Err.arithmeticOverflow
  return product2

def isGreater (leftPtr rightPtr : Ptr) : SolanaM Bool := do
  let left3 ← rawLoadU64 (leftPtr + 24)
  let right3 ← rawLoadU64 (rightPtr + 24)
  if left3 != right3 then return left3 > right3
  let left2 ← rawLoadU64 (leftPtr + 16)
  let right2 ← rawLoadU64 (rightPtr + 16)
  if left2 != right2 then return left2 > right2
  let left1 ← rawLoadU64 (leftPtr + 8)
  let right1 ← rawLoadU64 (rightPtr + 8)
  if left1 != right1 then return left1 > right1
  let left0 ← rawLoadU64 leftPtr
  let right0 ← rawLoadU64 rightPtr
  return left0 > right0

def subtractInto (leftPtr rightPtr outPtr : Ptr) : SolanaM Unit := do
  let left0 ← rawLoadU64 leftPtr
  let right0 ← rawLoadU64 rightPtr
  let out0 := left0 - right0
  let borrow0 : UInt64 := if left0 < right0 then 1 else 0
  let left1 ← rawLoadU64 (leftPtr + 8)
  let right1 ← rawLoadU64 (rightPtr + 8)
  let partial1 := left1 - right1
  let borrow1a : UInt64 := if left1 < right1 then 1 else 0
  let out1 := partial1 - borrow0
  let borrow1b : UInt64 := if partial1 < borrow0 then 1 else 0
  let borrow1 := if borrow1a == 1 || borrow1b == 1 then 1 else 0
  let left2 ← rawLoadU64 (leftPtr + 16)
  let right2 ← rawLoadU64 (rightPtr + 16)
  let partial2 := left2 - right2
  let borrow2a : UInt64 := if left2 < right2 then 1 else 0
  let out2 := partial2 - borrow1
  let borrow2b : UInt64 := if partial2 < borrow1 then 1 else 0
  let borrow2 := if borrow2a == 1 || borrow2b == 1 then 1 else 0
  let left3 ← rawLoadU64 (leftPtr + 24)
  let right3 ← rawLoadU64 (rightPtr + 24)
  let partial3 := left3 - right3
  let borrow3a : UInt64 := if left3 < right3 then 1 else 0
  let out3 := partial3 - borrow2
  let borrow3b : UInt64 := if partial3 < borrow2 then 1 else 0
  SolanaM.require (!(borrow3a == 1 || borrow3b == 1)) Err.arithmeticOverflow
  rawStoreU64 outPtr out0
  rawStoreU64 (outPtr + 8) out1
  rawStoreU64 (outPtr + 16) out2
  rawStoreU64 (outPtr + 24) out3

def addInto (leftPtr rightPtr outPtr : Ptr) : SolanaM Unit := do
  let left0 ← rawLoadU64 leftPtr
  let right0 ← rawLoadU64 rightPtr
  let out0 := left0 + right0
  let carry0 : UInt64 := if out0 < left0 then 1 else 0
  let left1 ← rawLoadU64 (leftPtr + 8)
  let right1 ← rawLoadU64 (rightPtr + 8)
  let partial1 := left1 + right1
  let carry1a : UInt64 := if partial1 < left1 then 1 else 0
  let out1 := partial1 + carry0
  let carry1b : UInt64 := if out1 < partial1 then 1 else 0
  let carry1 := if carry1a == 1 || carry1b == 1 then 1 else 0
  let left2 ← rawLoadU64 (leftPtr + 16)
  let right2 ← rawLoadU64 (rightPtr + 16)
  let partial2 := left2 + right2
  let carry2a : UInt64 := if partial2 < left2 then 1 else 0
  let out2 := partial2 + carry1
  let carry2b : UInt64 := if out2 < partial2 then 1 else 0
  let carry2 := if carry2a == 1 || carry2b == 1 then 1 else 0
  let left3 ← rawLoadU64 (leftPtr + 24)
  let right3 ← rawLoadU64 (rightPtr + 24)
  let partial3 := left3 + right3
  let carry3a : UInt64 := if partial3 < left3 then 1 else 0
  let out3 := partial3 + carry2
  let carry3b : UInt64 := if out3 < partial3 then 1 else 0
  SolanaM.require (!(carry3a == 1 || carry3b == 1)) Err.arithmeticOverflow
  rawStoreU64 outPtr out0
  rawStoreU64 (outPtr + 8) out1
  rawStoreU64 (outPtr + 16) out2
  rawStoreU64 (outPtr + 24) out3

/-- Limb `index` (0..4) of a four-limb value shifted left by `s < 64` bits. -/
private def shiftedLimb (value : Ptr) (index s : UInt64) : SolanaM UInt64 := do
  let low ← if index < 4 then rawLoadU64 (value + index * 8) else pure 0
  if s == 0 || index == 0 then return low <<< s
  return (low <<< s) ||| ((← rawLoadU64 (value + (index - 1) * 8)) >>> (64 - s))

/-- Knuth D4: `un[0..n] -= qhat * vn[0..n-1]` for the low `n` limbs; returns the carry owed by
`un[n]`. -/
private def knuthMulSub (un vn : Ptr) (qhat index carry fuel : UInt64) : SolanaM UInt64 := do
  if h : fuel = 0 then return carry
  let v ← rawLoadU64 (vn + index * 8)
  let t := qhat * v + carry
  let c : UInt64 := if t < carry then 1 else 0
  let u ← rawLoadU64 (un + index * 8)
  rawStoreU64 (un + index * 8) (u - t)
  let b : UInt64 := if u < t then 1 else 0
  knuthMulSub un vn qhat (index + 1) (mulHigh64 qhat v + c + b) (fuel - 1)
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

/-- `un[0..n-1] += vn[0..n-1]`; returns the carry out. -/
private def knuthAdd (un vn : Ptr) (index carry fuel : UInt64) : SolanaM UInt64 := do
  if h : fuel = 0 then return carry
  let u ← rawLoadU64 (un + index * 8)
  let v ← rawLoadU64 (vn + index * 8)
  let sum := u + v
  let out := sum + carry
  rawStoreU64 (un + index * 8) out
  let c : UInt64 := if sum < u || out < sum then 1 else 0
  knuthAdd un vn (index + 1) c (fuel - 1)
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

/-- Knuth D6: the estimate was too large and `un[0..n]` went negative; add the divisor back
until it wraps to non-negative (at most twice for a normalized divisor). -/
private def knuthAddBack (un vn : Ptr) (n qhat fuel : UInt64) : SolanaM UInt64 := do
  if h : fuel = 0 then return qhat
  let carry ← knuthAdd un vn 0 0 n
  let top ← rawLoadU64 (un + n * 8)
  rawStoreU64 (un + n * 8) (top + carry)
  if top + carry < top then return qhat - 1
  knuthAddBack un vn n (qhat - 1) (fuel - 1)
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

/-- Knuth D2-D7 over quotient digits `fuel-1 .. 0`; `un` (five limbs) ends as the remainder. -/
private def knuthDigits (un vn quotient : Ptr) (n fuel : UInt64) : SolanaM Unit := do
  if h : fuel = 0 then return ()
  let digit := un + (fuel - 1) * 8
  let top ← rawLoadU64 (digit + n * 8)
  let vTop ← rawLoadU64 (vn + (n - 1) * 8)
  let next ← rawLoadU64 (digit + (n - 1) * 8)
  -- `top = 0` and `next < vTop` put the whole window below the divisor: the digit is 0 (the
  -- quotient is pre-zeroed) and nothing is subtracted.
  if !(top == 0 && next < vTop) then
    let estimate := if top >= vTop then 0xFFFFFFFFFFFFFFFF else divlu top next vTop
    let carry ← knuthMulSub digit vn estimate 0 0 n
    rawStoreU64 (digit + n * 8) (top - carry)
    let qhat ← if top < carry then knuthAddBack digit vn n estimate 2 else pure estimate
    rawStoreU64 (quotient + (fuel - 1) * 8) qhat
  knuthDigits un vn quotient n (fuel - 1)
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

/-- u256 ÷ u256 for a divisor of `n ≥ 2` limbs (Knuth algorithm D, 64-bit digits). `quotient`
must be zeroed; `remainder` is five limbs of scratch that ends holding the remainder. -/
private def divKnuth (numerator denominator quotient remainder : Ptr) (n : UInt64) :
    SolanaM Unit := do
  let vn ← stackAlloc 32
  let s := 64 - bitLength64 (← rawLoadU64 (denominator + (n - 1) * 8))
  rawStoreU64 vn (← shiftedLimb denominator 0 s)
  rawStoreU64 (vn + 8) (← shiftedLimb denominator 1 s)
  rawStoreU64 (vn + 16) (← shiftedLimb denominator 2 s)
  rawStoreU64 (vn + 24) (← shiftedLimb denominator 3 s)
  rawStoreU64 remainder (← shiftedLimb numerator 0 s)
  rawStoreU64 (remainder + 8) (← shiftedLimb numerator 1 s)
  rawStoreU64 (remainder + 16) (← shiftedLimb numerator 2 s)
  rawStoreU64 (remainder + 24) (← shiftedLimb numerator 3 s)
  rawStoreU64 (remainder + 32) (← shiftedLimb numerator 4 s)
  knuthDigits remainder vn quotient n (5 - n)
  if s != 0 then
    let r0 ← rawLoadU64 remainder
    let r1 ← rawLoadU64 (remainder + 8)
    let r2 ← rawLoadU64 (remainder + 16)
    let r3 ← rawLoadU64 (remainder + 24)
    rawStoreU64 remainder ((r0 >>> s) ||| (r1 <<< (64 - s)))
    rawStoreU64 (remainder + 8) ((r1 >>> s) ||| (r2 <<< (64 - s)))
    rawStoreU64 (remainder + 16) ((r2 >>> s) ||| (r3 <<< (64 - s)))
    rawStoreU64 (remainder + 24) (r3 >>> s)

/-- One limb of u256 ÷ u64: `(rem:limb) / d`. -/
private def divLimbU64 (numerator quotient remainder : Ptr) (d offset : UInt64) :
    SolanaM Unit := do
  rawStoreU64 (quotient + offset) (← div128 remainder (← rawLoadU64 (numerator + offset)) d)

/-- Divide two unsigned 256-bit integers, writing quotient and remainder to caller memory. -/
def divModU256Into (numerator denominator quotient remainder : Ptr) : SolanaM Unit := do
  let denominatorZero :=
    (← rawLoadU64 denominator) == 0 &&
    (← rawLoadU64 (denominator + 8)) == 0 &&
    (← rawLoadU64 (denominator + 16)) == 0 &&
    (← rawLoadU64 (denominator + 24)) == 0
  SolanaM.require (!denominatorZero) Err.arithmeticOverflow
  CPI.zeroWords quotient 0 4
  CPI.zeroWords remainder 0 5
  let d1 ← rawLoadU64 (denominator + 8)
  let d2 ← rawLoadU64 (denominator + 16)
  let d3 ← rawLoadU64 (denominator + 24)
  if d1 == 0 && d2 == 0 && d3 == 0 then
    -- u64 divisor: schoolbook over 64-bit limbs; remainder lives in limb 0.
    let d ← rawLoadU64 denominator
    divLimbU64 numerator quotient remainder d 24
    divLimbU64 numerator quotient remainder d 16
    divLimbU64 numerator quotient remainder d 8
    divLimbU64 numerator quotient remainder d 0
  else
    divKnuth numerator denominator quotient remainder
      (if d3 != 0 then 4 else if d2 != 0 then 3 else 2)

private def isNegative (value : Ptr) : SolanaM Bool := do
  return (← rawLoadU64 (value + 24)) >= 0x8000000000000000

private def copyFour (source destination : Ptr) : SolanaM Unit := do
  rawStoreU64 destination (← rawLoadU64 source)
  rawStoreU64 (destination + 8) (← rawLoadU64 (source + 8))
  rawStoreU64 (destination + 16) (← rawLoadU64 (source + 16))
  rawStoreU64 (destination + 24) (← rawLoadU64 (source + 24))

/-- Copy a four-limb value into distinct caller-owned memory. -/
def copyU256 (source destination : Ptr) : SolanaM Unit :=
  copyFour source destination

private def negateInto (value out : Ptr) : SolanaM Unit := do
  let low := (← rawLoadU64 value) ^^^ 0xFFFFFFFFFFFFFFFF
  let next0 := low + 1
  rawStoreU64 out next0
  if next0 == 0 then
    let limb1 := (← rawLoadU64 (value + 8)) ^^^ 0xFFFFFFFFFFFFFFFF
    let next1 := limb1 + 1
    rawStoreU64 (out + 8) next1
    if next1 == 0 then
      let limb2 := (← rawLoadU64 (value + 16)) ^^^ 0xFFFFFFFFFFFFFFFF
      let next2 := limb2 + 1
      rawStoreU64 (out + 16) next2
      if next2 == 0 then
        let limb3 := (← rawLoadU64 (value + 24)) ^^^ 0xFFFFFFFFFFFFFFFF
        rawStoreU64 (out + 24) (limb3 + 1)
      else
        rawStoreU64 (out + 24) ((← rawLoadU64 (value + 24)) ^^^ 0xFFFFFFFFFFFFFFFF)
    else
      rawStoreU64 (out + 16) ((← rawLoadU64 (value + 16)) ^^^ 0xFFFFFFFFFFFFFFFF)
      rawStoreU64 (out + 24) ((← rawLoadU64 (value + 24)) ^^^ 0xFFFFFFFFFFFFFFFF)
  else
    rawStoreU64 (out + 8) ((← rawLoadU64 (value + 8)) ^^^ 0xFFFFFFFFFFFFFFFF)
    rawStoreU64 (out + 16) ((← rawLoadU64 (value + 16)) ^^^ 0xFFFFFFFFFFFFFFFF)
    rawStoreU64 (out + 24) ((← rawLoadU64 (value + 24)) ^^^ 0xFFFFFFFFFFFFFFFF)

/-- Signed two's-complement division, truncating toward zero like EVM `sdiv`. -/
def signedDivTruncInto (numerator denominator out : Ptr) : SolanaM Unit := do
  let numeratorNegative ← isNegative numerator
  let denominatorNegative ← isNegative denominator
  let absNumerator ← stackAlloc 32
  let absDenominator ← stackAlloc 32
  let remainder ← stackAlloc 40
  if numeratorNegative then negateInto numerator absNumerator
  else copyFour numerator absNumerator
  if denominatorNegative then negateInto denominator absDenominator
  else copyFour denominator absDenominator
  divModU256Into absNumerator absDenominator out remainder
  if numeratorNegative != denominatorNegative then
    let magnitude ← stackAlloc 32
    copyFour out magnitude
    negateInto magnitude out

private def multiplyFullColumns
    (left right result row column carry fuel : UInt64) : SolanaM Unit := do
  if h : fuel = 0 then
    rawStoreU64 (result + ((row + 4) * 8)) carry
  else do
    let leftLimb ← rawLoadU64 (left + row * 8)
    let rightLimb ← rawLoadU64 (right + column * 8)
    -- A zero limb with no carry in leaves this column unchanged and carries nothing out.
    if rightLimb == 0 && carry == 0 then
      return ← multiplyFullColumns left right result row (column + 1) 0 (fuel - 1)
    let productLow := mulLow64 leftLimb rightLimb
    let productHigh := mulHigh64 leftLimb rightLimb
    let outputPtr := result + ((row + column) * 8)
    let oldOutput ← rawLoadU64 outputPtr
    let partialSum := oldOutput + productLow
    let overflow1 : UInt64 := if partialSum < oldOutput then 1 else 0
    let output := partialSum + carry
    let overflow2 : UInt64 := if output < partialSum then 1 else 0
    rawStoreU64 outputPtr output
    let nextCarry := productHigh + overflow1 + overflow2
    multiplyFullColumns left right result row (column + 1) nextCarry (fuel - 1)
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

private def multiplyFullRows (left right result row fuel : UInt64) : SolanaM Unit := do
  if h : fuel = 0 then return ()
  -- A zero limb of `left` adds nothing (the result is pre-zeroed).
  if (← rawLoadU64 (left + row * 8)) != 0 then
    multiplyFullColumns left right result row 0 0 4
  multiplyFullRows left right result (row + 1) (fuel - 1)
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

/-- `mulHigh64 a e` with a shortcut for `e = 0` and `e = 2^64 - 1`, the sign-extension limbs of
small signed values: `a * (2^64 - 1) = a * 2^64 - a`, whose high word is `a - 1` for `a > 0`. -/
private def mulHighExt (a e : UInt64) : UInt64 :=
  if e == 0 then 0
  else if e == 0xFFFFFFFFFFFFFFFF then (if a == 0 then 0 else a - 1)
  else mulHigh64 a e

/-- `left * right mod 2^256` by straight-line schoolbook rows, skipping zero limbs of `left`
(pass the narrower operand there); with `sar96` the product is then shifted right arithmetically
by 96 bits (EVM `sar(96, mul(a, b))`). `out` may alias an input. -/
private def mulWrapCore (left right out : Ptr) (sar96 : Bool) : SolanaM Unit := do
  let a0 ← rawLoadU64 left
  let a1 ← rawLoadU64 (left + 8)
  let a2 ← rawLoadU64 (left + 16)
  let a3 ← rawLoadU64 (left + 24)
  let b0 ← rawLoadU64 right
  let b1 ← rawLoadU64 (right + 8)
  let b2 ← rawLoadU64 (right + 16)
  let b3 ← rawLoadU64 (right + 24)
  -- Row 0.
  let mut t0 := a0 * b0
  let mut t1 := a0 * b1 + mulHigh64 a0 b0
  let k01 := mulHigh64 a0 b1 + (if t1 < a0 * b1 then 1 else 0)
  let mut t2 := a0 * b2 + k01
  let k02 := mulHighExt a0 b2 + (if t2 < k01 then 1 else 0)
  let mut t3 := a0 * b3 + k02
  if a0 == 0 then
    t0 := 0
    t1 := 0
    t2 := 0
    t3 := 0
  if a1 != 0 then
    let s1 := t1 + a1 * b0
    let k10 := mulHigh64 a1 b0 + (if s1 < t1 then 1 else 0)
    t1 := s1
    let s2 := t2 + a1 * b1
    let s2k := s2 + k10
    let k11 := mulHigh64 a1 b1 + (if s2 < t2 then 1 else 0) + (if s2k < s2 then 1 else 0)
    t2 := s2k
    t3 := t3 + a1 * b2 + k11
  if a2 != 0 then
    let s2 := t2 + a2 * b0
    let k20 := mulHighExt b0 a2 + (if s2 < t2 then 1 else 0)
    t2 := s2
    t3 := t3 + a2 * b1 + k20
  t3 := t3 + a3 * b0
  if sar96 then
    let fill : UInt64 := if t3 >= 0x8000000000000000 then 0xFFFFFFFFFFFFFFFF else 0
    rawStoreU64 out ((t1 >>> 32) ||| (t2 <<< 32))
    rawStoreU64 (out + 8) ((t2 >>> 32) ||| (t3 <<< 32))
    rawStoreU64 (out + 16) ((t3 >>> 32) ||| (fill <<< 32))
    rawStoreU64 (out + 24) fill
  else
    rawStoreU64 out t0
    rawStoreU64 (out + 8) t1
    rawStoreU64 (out + 16) t2
    rawStoreU64 (out + 24) t3

/-- Multiply four-limb unsigned values modulo `2^256`. `out` may alias an input. -/
def mulWrapInto (left right out : Ptr) : SolanaM Unit :=
  mulWrapCore left right out false

/-- `out := sar(96, left * right mod 2^256)`, the Solady polynomial step. `out` may alias. -/
def mulSar96Into (left right out : Ptr) : SolanaM Unit :=
  mulWrapCore left right out true

/-- `out := value + (c1:c0) mod 2^256`. `out` may alias `value`. -/
def addConst128Into (value out : Ptr) (c0 c1 : UInt64) : SolanaM Unit := do
  let v0 ← rawLoadU64 value
  let v1 ← rawLoadU64 (value + 8)
  let o0 := v0 + c0
  let carry0 : UInt64 := if o0 < v0 then 1 else 0
  let s1 := v1 + c1
  let o1 := s1 + carry0
  let carry1 : UInt64 := if s1 < v1 || o1 < s1 then 1 else 0
  let o2 := (← rawLoadU64 (value + 16)) + carry1
  let carry2 : UInt64 := if o2 < carry1 then 1 else 0
  let o3 := (← rawLoadU64 (value + 24)) + carry2
  rawStoreU64 out o0
  rawStoreU64 (out + 8) o1
  rawStoreU64 (out + 16) o2
  rawStoreU64 (out + 24) o3

/-- `out := value - (c1:c0) mod 2^256`. `out` may alias `value`. -/
def subConst128Into (value out : Ptr) (c0 c1 : UInt64) : SolanaM Unit := do
  let v0 ← rawLoadU64 value
  let v1 ← rawLoadU64 (value + 8)
  let v2 ← rawLoadU64 (value + 16)
  let o0 := v0 - c0
  let borrow0 : UInt64 := if v0 < c0 then 1 else 0
  let s1 := v1 - c1
  let o1 := s1 - borrow0
  let borrow1 : UInt64 := if v1 < c1 || s1 < borrow0 then 1 else 0
  let o2 := v2 - borrow1
  let borrow2 : UInt64 := if v2 < borrow1 then 1 else 0
  let o3 := (← rawLoadU64 (value + 24)) - borrow2
  rawStoreU64 out o0
  rawStoreU64 (out + 8) o1
  rawStoreU64 (out + 16) o2
  rawStoreU64 (out + 24) o3

/-- Multiply without wrapping, rejecting a product wider than 256 bits. -/
def mulCheckedInto (left right out : Ptr) : SolanaM Unit := do
  let full ← stackAlloc 64
  CPI.zeroWords full 0 8
  multiplyFullRows left right full 0 4
  SolanaM.require ((← rawLoadU64 (full + 32)) == 0 &&
    (← rawLoadU64 (full + 40)) == 0 && (← rawLoadU64 (full + 48)) == 0 &&
    (← rawLoadU64 (full + 56)) == 0) Err.arithmeticOverflow
  copyFour full out

private def limbOrSign (value : Ptr) (index : UInt64) (negative : Bool) : SolanaM UInt64 := do
  if index < 4 then return ← rawLoadU64 (value + index * 8)
  return if negative then 0xFFFFFFFFFFFFFFFF else 0

private def shiftLeftLimb
    (value : Ptr) (index wordShift bitShift : UInt64) : SolanaM UInt64 := do
  if index < wordShift then return 0
  let sourceIndex := index - wordShift
  let low ← rawLoadU64 (value + sourceIndex * 8)
  if bitShift == 0 then return low
  let high ← if sourceIndex == 0 then pure 0 else
    rawLoadU64 (value + ((sourceIndex - 1) * 8))
  return (low <<< bitShift) ||| (high >>> (64 - bitShift))

private def shiftRightLimb
    (value : Ptr) (index wordShift bitShift : UInt64) (negative : Bool) : SolanaM UInt64 := do
  let sourceIndex := index + wordShift
  let low ← limbOrSign value sourceIndex negative
  if bitShift == 0 then return low
  let high ← limbOrSign value (sourceIndex + 1) negative
  return (low >>> bitShift) ||| (high <<< (64 - bitShift))

/-- Shift a four-limb value left modulo `2^256`. Input and output must not alias. -/
def shiftLeftU256Into (value out : Ptr) (bits : UInt64) : SolanaM Unit := do
  if bits >= 256 then
    CPI.zeroWords out 0 4
  else do
    let wordShift := bits / 64
    let bitShift := bits % 64
    rawStoreU64 out (← shiftLeftLimb value 0 wordShift bitShift)
    rawStoreU64 (out + 8) (← shiftLeftLimb value 1 wordShift bitShift)
    rawStoreU64 (out + 16) (← shiftLeftLimb value 2 wordShift bitShift)
    rawStoreU64 (out + 24) (← shiftLeftLimb value 3 wordShift bitShift)

/-- Logical right shift a four-limb value. Input and output must not alias. -/
def shiftRightU256Into (value out : Ptr) (bits : UInt64) : SolanaM Unit := do
  if bits >= 256 then
    CPI.zeroWords out 0 4
  else do
    let wordShift := bits / 64
    let bitShift := bits % 64
    rawStoreU64 out (← shiftRightLimb value 0 wordShift bitShift false)
    rawStoreU64 (out + 8) (← shiftRightLimb value 1 wordShift bitShift false)
    rawStoreU64 (out + 16) (← shiftRightLimb value 2 wordShift bitShift false)
    rawStoreU64 (out + 24) (← shiftRightLimb value 3 wordShift bitShift false)

/-- Signed arithmetic right shift like the EVM `sar` opcode. -/
def shiftRightArithmeticU256Into (value out : Ptr) (bits : UInt64) : SolanaM Unit := do
  let negative ← isNegative value
  if bits == 96 then
    -- The Solady polynomials only shift by 96: one word and 32 bits.
    let fill : UInt64 := if negative then 0xFFFFFFFFFFFFFFFF else 0
    let limb1 ← rawLoadU64 (value + 8)
    let limb2 ← rawLoadU64 (value + 16)
    let limb3 ← rawLoadU64 (value + 24)
    rawStoreU64 out ((limb1 >>> 32) ||| (limb2 <<< 32))
    rawStoreU64 (out + 8) ((limb2 >>> 32) ||| (limb3 <<< 32))
    rawStoreU64 (out + 16) ((limb3 >>> 32) ||| (fill <<< 32))
    rawStoreU64 (out + 24) fill
  else if bits >= 256 then
    let fill := if negative then 0xFFFFFFFFFFFFFFFF else 0
    rawStoreU64 out fill
    rawStoreU64 (out + 8) fill
    rawStoreU64 (out + 16) fill
    rawStoreU64 (out + 24) fill
  else do
    let wordShift := bits / 64
    let bitShift := bits % 64
    rawStoreU64 out (← shiftRightLimb value 0 wordShift bitShift negative)
    rawStoreU64 (out + 8) (← shiftRightLimb value 1 wordShift bitShift negative)
    rawStoreU64 (out + 16) (← shiftRightLimb value 2 wordShift bitShift negative)
    rawStoreU64 (out + 24) (← shiftRightLimb value 3 wordShift bitShift negative)

/-- Four-limb addition modulo `2^256`. -/
def addWrapInto (left right out : Ptr) : SolanaM Unit := do
  let left0 ← rawLoadU64 left
  let right0 ← rawLoadU64 right
  let out0 := left0 + right0
  let carry0 : UInt64 := if out0 < left0 then 1 else 0
  rawStoreU64 out out0
  let left1 ← rawLoadU64 (left + 8)
  let right1 ← rawLoadU64 (right + 8)
  let partial1 := left1 + right1
  let carry1a : UInt64 := if partial1 < left1 then 1 else 0
  let out1 := partial1 + carry0
  let carry1b : UInt64 := if out1 < partial1 then 1 else 0
  let carry1 := if carry1a == 1 || carry1b == 1 then 1 else 0
  rawStoreU64 (out + 8) out1
  let left2 ← rawLoadU64 (left + 16)
  let right2 ← rawLoadU64 (right + 16)
  let partial2 := left2 + right2
  let carry2a : UInt64 := if partial2 < left2 then 1 else 0
  let out2 := partial2 + carry1
  let carry2b : UInt64 := if out2 < partial2 then 1 else 0
  let carry2 := if carry2a == 1 || carry2b == 1 then 1 else 0
  rawStoreU64 (out + 16) out2
  let left3 ← rawLoadU64 (left + 24)
  let right3 ← rawLoadU64 (right + 24)
  let partial3 := left3 + right3
  let out3 := partial3 + carry2
  rawStoreU64 (out + 24) out3

/-- Four-limb subtraction modulo `2^256`. -/
def subtractWrapInto (left right out : Ptr) : SolanaM Unit := do
  let left0 ← rawLoadU64 left
  let right0 ← rawLoadU64 right
  let out0 := left0 - right0
  let borrow0 : UInt64 := if left0 < right0 then 1 else 0
  rawStoreU64 out out0
  let left1 ← rawLoadU64 (left + 8)
  let right1 ← rawLoadU64 (right + 8)
  let partial1 := left1 - right1
  let borrow1a : UInt64 := if left1 < right1 then 1 else 0
  let out1 := partial1 - borrow0
  let borrow1b : UInt64 := if partial1 < borrow0 then 1 else 0
  let borrow1 := if borrow1a == 1 || borrow1b == 1 then 1 else 0
  rawStoreU64 (out + 8) out1
  let left2 ← rawLoadU64 (left + 16)
  let right2 ← rawLoadU64 (right + 16)
  let partial2 := left2 - right2
  let borrow2a : UInt64 := if left2 < right2 then 1 else 0
  let out2 := partial2 - borrow1
  let borrow2b : UInt64 := if partial2 < borrow1 then 1 else 0
  let borrow2 := if borrow2a == 1 || borrow2b == 1 then 1 else 0
  rawStoreU64 (out + 16) out2
  let left3 ← rawLoadU64 (left + 24)
  let right3 ← rawLoadU64 (right + 24)
  let partial3 := left3 - right3
  let out3 := partial3 - borrow2
  rawStoreU64 (out + 24) out3

end SZRLean.U256
