import LeanSVM

/-!
Q128 fee-per-share arithmetic needed by the on-chain singleton. The input fee and share supply
are u64, so `fee * 2^128 / supply` has at most 192 significant bits. This routine writes its four
limbs into caller-owned stack memory and keeps compound values out of the sBPF ABI.
-/

namespace SZRLean.U256

open LeanSVM

private def div128Loop
    (remainderPtr low quotient denominator steps : UInt64) : SolanaM UInt64 := do
  if h : steps = 0 then return quotient
  else do
    let remainder ← rawLoadU64 remainderPtr
    let topBit := low >>> 63
    let carry := remainder >>> 63
    let nextRemainder := (remainder <<< 1) ||| topBit
    let nextLow := low <<< 1
    let nextQuotient := quotient <<< 1
    if carry != 0 || nextRemainder >= denominator then
      rawStoreU64 remainderPtr (nextRemainder - denominator)
      div128Loop remainderPtr nextLow (nextQuotient ||| 1) denominator (steps - 1)
    else
      rawStoreU64 remainderPtr nextRemainder
      div128Loop remainderPtr nextLow nextQuotient denominator (steps - 1)
termination_by steps.toNat
decreasing_by
  all_goals
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hpos : 0 < steps.toNat := by
      have hne : steps.toNat ≠ 0 := fun hz => h (UInt64.toNat_inj.mp (by rw [hz]; rfl))
      omega
    change (steps - 1).toNat < steps.toNat
    rw [UInt64.toNat_sub_of_le, h1]
    · omega
    · exact UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)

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

private def mulLow64 (left right : UInt64) : UInt64 := Id.run do
  let mask : UInt64 := 0xFFFFFFFF
  let leftLow := left &&& mask
  let leftHigh := left >>> 32
  let rightLow := right &&& mask
  let rightHigh := right >>> 32
  let p0 := leftLow * rightLow
  let p1 := leftLow * rightHigh
  let p2 := leftHigh * rightLow
  let mid := (p0 >>> 32) + (p1 &&& mask) + (p2 &&& mask)
  return (p0 &&& mask) ||| (mid <<< 32)

/-- Write `floor(amount * 2^128 / denominator)` as four little-endian limbs. -/
def mulQ128DivInto (amount denominator : UInt64) (outPtr : Ptr) : SolanaM Unit := do
  SolanaM.require (denominator != 0) Err.arithmeticOverflow
  let remainderPtr ← stackAlloc 8
  rawStoreU64 remainderPtr (amount % denominator)
  let highQuotient := amount / denominator
  let limb1 ← div128Loop remainderPtr 0 0 denominator 64
  let remainder ← rawLoadU64 remainderPtr
  rawStoreU64 remainderPtr remainder
  let limb0 ← div128Loop remainderPtr 0 0 denominator 64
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
  let q3 ← div128Loop remainderPtr (← rawLoadU64 (products + 24)) 0 denominator 64
  let q2 ← div128Loop remainderPtr (← rawLoadU64 (products + 16)) 0 denominator 64
  let q1 ← div128Loop remainderPtr (← rawLoadU64 (products + 8)) 0 denominator 64
  let q0 ← div128Loop remainderPtr (← rawLoadU64 products) 0 denominator 64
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

/-- Compare a five-limb value against a four-limb value extended with a zero top limb. -/
private def fiveLimbAtLeast (left right : Ptr) : SolanaM Bool := do
  let left4 ← rawLoadU64 (left + 32)
  if left4 != 0 then return true
  let left3 ← rawLoadU64 (left + 24)
  let right3 ← rawLoadU64 (right + 24)
  if left3 != right3 then return left3 > right3
  let left2 ← rawLoadU64 (left + 16)
  let right2 ← rawLoadU64 (right + 16)
  if left2 != right2 then return left2 > right2
  let left1 ← rawLoadU64 (left + 8)
  let right1 ← rawLoadU64 (right + 8)
  if left1 != right1 then return left1 > right1
  let left0 ← rawLoadU64 left
  let right0 ← rawLoadU64 right
  return left0 >= right0

/-- Subtract a four-limb value from a five-limb value known to be at least as large. -/
private def subtractFourFromFive (left right out : Ptr) : SolanaM Unit := do
  let left0 ← rawLoadU64 left
  let right0 ← rawLoadU64 right
  let out0 := left0 - right0
  let borrow0 : UInt64 := if left0 < right0 then 1 else 0
  let left1 ← rawLoadU64 (left + 8)
  let right1 ← rawLoadU64 (right + 8)
  let partial1 := left1 - right1
  let borrow1a : UInt64 := if left1 < right1 then 1 else 0
  let out1 := partial1 - borrow0
  let borrow1b : UInt64 := if partial1 < borrow0 then 1 else 0
  let borrow1 := if borrow1a == 1 || borrow1b == 1 then 1 else 0
  let left2 ← rawLoadU64 (left + 16)
  let right2 ← rawLoadU64 (right + 16)
  let partial2 := left2 - right2
  let borrow2a : UInt64 := if left2 < right2 then 1 else 0
  let out2 := partial2 - borrow1
  let borrow2b : UInt64 := if partial2 < borrow1 then 1 else 0
  let borrow2 := if borrow2a == 1 || borrow2b == 1 then 1 else 0
  let left3 ← rawLoadU64 (left + 24)
  let right3 ← rawLoadU64 (right + 24)
  let partial3 := left3 - right3
  let borrow3a : UInt64 := if left3 < right3 then 1 else 0
  let out3 := partial3 - borrow2
  let borrow3b : UInt64 := if partial3 < borrow2 then 1 else 0
  let borrow3 := if borrow3a == 1 || borrow3b == 1 then 1 else 0
  let left4 ← rawLoadU64 (left + 32)
  let out4 := left4 - borrow3
  rawStoreU64 out out0
  rawStoreU64 (out + 8) out1
  rawStoreU64 (out + 16) out2
  rawStoreU64 (out + 24) out3
  rawStoreU64 (out + 32) out4

private def shiftFiveLeftOne (value : Ptr) : SolanaM Unit := do
  let limb0 ← rawLoadU64 value
  let carry0 := limb0 >>> 63
  rawStoreU64 value (limb0 <<< 1)
  let limb1 ← rawLoadU64 (value + 8)
  let carry1 := limb1 >>> 63
  rawStoreU64 (value + 8) ((limb1 <<< 1) ||| carry0)
  let limb2 ← rawLoadU64 (value + 16)
  let carry2 := limb2 >>> 63
  rawStoreU64 (value + 16) ((limb2 <<< 1) ||| carry1)
  let limb3 ← rawLoadU64 (value + 24)
  let carry3 := limb3 >>> 63
  rawStoreU64 (value + 24) ((limb3 <<< 1) ||| carry2)
  let limb4 ← rawLoadU64 (value + 32)
  rawStoreU64 (value + 32) ((limb4 <<< 1) ||| carry3)

private def divideBits
    (numerator denominator quotient remainder : Ptr) (steps : UInt64) : SolanaM Unit := do
  if h : steps = 0 then return ()
  let bit := steps - 1
  shiftFiveLeftOne remainder
  let sourceLimb ← rawLoadU64 (numerator + ((bit / 64) * 8))
  let sourceBit := (sourceLimb >>> (bit % 64)) &&& 1
  let low ← rawLoadU64 remainder
  rawStoreU64 remainder (low ||| sourceBit)
  if ← fiveLimbAtLeast remainder denominator then
    subtractFourFromFive remainder denominator remainder
    let qLimbPtr := quotient + ((bit / 64) * 8)
    let qLimb ← rawLoadU64 qLimbPtr
    rawStoreU64 qLimbPtr (qLimb ||| ((1 : UInt64) <<< (bit % 64)))
  divideBits numerator denominator quotient remainder (steps - 1)
termination_by steps.toNat
decreasing_by
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hpos : 0 < steps.toNat := by
    have hne : steps.toNat ≠ 0 := fun hz => h (UInt64.toNat_inj.mp (by rw [hz]; rfl))
    omega
  change (steps - 1).toNat < steps.toNat
  rw [UInt64.toNat_sub_of_le, h1]
  · omega
  · exact UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)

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

/-- Bit length of a u256. -/
private def bitLength256 (value : Ptr) : SolanaM UInt64 := do
  let l3 ← rawLoadU64 (value + 24)
  if l3 != 0 then return 192 + bitLength64 l3
  let l2 ← rawLoadU64 (value + 16)
  if l2 != 0 then return 128 + bitLength64 l2
  let l1 ← rawLoadU64 (value + 8)
  if l1 != 0 then return 64 + bitLength64 l1
  return bitLength64 (← rawLoadU64 value)

/-- One limb of u256 ÷ u64: `(rem:limb) / d`, native `div` when the running remainder is 0. -/
private def divLimbU64 (numerator quotient remainder : Ptr) (d offset : UInt64) :
    SolanaM Unit := do
  let limb ← rawLoadU64 (numerator + offset)
  if (← rawLoadU64 remainder) == 0 then
    rawStoreU64 (quotient + offset) (limb / d)
    rawStoreU64 remainder (limb % d)
  else
    rawStoreU64 (quotient + offset) (← div128Loop remainder limb 0 d 64)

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
    -- Bits above the numerator's top bit shift zeros into a zero remainder: skip them.
    divideBits numerator denominator quotient remainder (← bitLength256 numerator)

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

private def multiplyColumns
    (left right result row column carry fuel : UInt64) : SolanaM Unit := do
  if h : fuel = 0 then return ()
  let leftLimb ← rawLoadU64 (left + row * 8)
  let rightLimb ← rawLoadU64 (right + column * 8)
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
  multiplyColumns left right result row (column + 1) nextCarry (fuel - 1)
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

private def multiplyRows (left right result row fuel : UInt64) : SolanaM Unit := do
  if h : fuel = 0 then return ()
  multiplyColumns left right result row 0 0 (4 - row)
  multiplyRows left right result (row + 1) (fuel - 1)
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

private def multiplyFullColumns
    (left right result row column carry fuel : UInt64) : SolanaM Unit := do
  if h : fuel = 0 then
    rawStoreU64 (result + ((row + 4) * 8)) carry
  else do
    let leftLimb ← rawLoadU64 (left + row * 8)
    let rightLimb ← rawLoadU64 (right + column * 8)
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

/-- Multiply four-limb unsigned values modulo `2^256`. Input and output must not alias. -/
def mulWrapInto (left right out : Ptr) : SolanaM Unit := do
  CPI.zeroWords out 0 4
  multiplyRows left right out 0 4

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
  if bits >= 256 then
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
