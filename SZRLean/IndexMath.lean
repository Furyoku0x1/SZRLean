/-!
Solady-compatible fixed-point power math used by the EVM IndexPools weighted swap formulas.

This is the unbounded Lean specification layer. It mirrors Solady's `lnWad` and `expWad`
integer operations and rounding; the bounded sBPF implementation will be refined from it.
-/

namespace SZRLean.IndexMath

def wad : Int := 10 ^ 18
def wadNat : Nat := 10 ^ 18
def powMaxRelativeError : Nat := 10 ^ 4

private def sar (value : Int) (bits : Nat) : Int :=
  value.fdiv (Int.ofNat (2 ^ bits))

/-- Solady `lnWad`, for positive signed inputs. -/
def lnWad (input : Int) : Option Int := do
  if input <= 0 then none else do
  let log := input.natAbs.log2
  if log > 255 then none else do
  let r := 255 - log
  let x := sar (input * Int.ofNat (2 ^ r)) 159
  let p0 := 3273285459638523848632254066296 + x
  let p1 := 24828157081833163892658089445524 + sar (p0 * x) 96
  let p2 := 43456485725739037958740375743393 + sar (p1 * x) 96
  let p3 := sar (p2 * x) 96 - 11111509109440967052023855526967
  let p4 := sar (p3 * x) 96 - 45023709667254063763336534515857
  let p5 := sar (p4 * x) 96 - 14706773417378608786704636184526
  let p := p5 * x - Int.ofNat (2 ^ 96 * 795164235651350426258249787498)
  let q0 := 5573035233440673466300451813936 + x
  let q1 := 71694874799317883764090561454958 + sar (x * q0) 96
  let q2 := 283447036172924575727196451306956 + sar (x * q1) 96
  let q3 := 401686690394027663651624208769553 + sar (x * q2) 96
  let q4 := 204048457590392012362485061816622 + sar (x * q3) 96
  let q5 := 31853899698501571402653359427138 + sar (x * q4) 96
  let q := 909429971244387300277376558375 + sar (x * q5) 96
  if q == 0 then none else do
  let k : Int := 159 - Int.ofNat r
  let rational := p.tdiv q
  let scaled := 1677202110996718588342820967067443963516166 * rational
  let binary := 16597577552685614221487285958193947469193820559219878177908093499208371 * k
  let offset := 600920179829731861736702779321621459595472258049074101567377883020018308
  some (sar (scaled + binary + offset) 174)

/-- Solady `expWad` on its representable domain. -/
def expWad (input : Int) : Option Int := do
  if input <= -41446531673892822313 then some 0 else
  if input >= 135305999368893231589 then none else do
  let x0 := (input * Int.ofNat (2 ^ 78)).tdiv (Int.ofNat (5 ^ 18))
  let k := sar ((x0 * Int.ofNat (2 ^ 96)).tdiv 54916777467707473351141471128 +
    Int.ofNat (2 ^ 95)) 96
  let x := x0 - k * 54916777467707473351141471128
  let y0 := x + 1346386616545796478920950773328
  let y := sar (y0 * x) 96 + 57155421227552351082224309758442
  let p0 := y + x - 94201549194550492254356042504812
  let p1 := sar (p0 * y) 96 + 28719021644029726153956944680412240
  let p := p1 * x + Int.ofNat (4385272521454847904659076985693276 * 2 ^ 96)
  let q0 := x - 2855989394907223263936484059900
  let q1 := sar (q0 * x) 96 + 50020603652535783019961831881945
  let q2 := sar (q1 * x) 96 - 533845033583426703283633433725380
  let q3 := sar (q2 * x) 96 + 3604857256930695427073651918091429
  let q4 := sar (q3 * x) 96 - 14423608567350463180887372962807573
  let q := sar (q4 * x) 96 + 26449188498355588339934803723976023
  if q == 0 then none else do
  let r := p.tdiv q
  let shift := 195 - k
  if shift < 0 then none else
    some ((r * 3822833074963236453042738258902158003155416615667).fdiv
      (Int.ofNat (2 ^ shift.toNat)))

/-- Solady `powWad`, with the same truncation toward zero between logarithm and exponent. -/
def powWad (base exponent : Nat) : Option Nat := do
  let log ← lnWad (Int.ofNat base)
  let powered ← expWad ((log * Int.ofNat exponent).tdiv wad)
  if powered < 0 then none else some powered.toNat

/-- Solady's `lnWad` returns exactly zero at one WAD. -/
theorem lnWad_atWad : lnWad (Int.ofNat wadNat) = some 0 := by
  decide

/-- Solady's `expWad` returns exactly one WAD at zero. -/
theorem expWad_atZero : expWad 0 = some wad := by
  decide

/-- Solady's fixed-point power is exactly one WAD when its base is one WAD. -/
theorem powWad_atWad (exponent : Nat) : powWad wadNat exponent = some wadNat := by
  unfold powWad
  rw [lnWad_atWad]
  simp [expWad_atZero]
  decide

def mulWadDown (left right : Nat) : Nat := left * right / wadNat

def mulWadUp (left right : Nat) : Nat :=
  let product := left * right
  product / wadNat + if product % wadNat == 0 then 0 else 1

def divWadDown (numerator denominator : Nat) : Option Nat :=
  if denominator == 0 then none else some (numerator * wadNat / denominator)

def divWadUp (numerator denominator : Nat) : Option Nat := do
  if denominator == 0 then none else
  let product := numerator * wadNat
  some (product / denominator + if product % denominator == 0 then 0 else 1)

/-- Solady pool wrapper: exact exponents 1, 2 and 4 WAD do not receive an error margin. -/
def powUp (base exponent : Nat) : Option Nat := do
  if exponent == wadNat then some base else
  if exponent == 2 * wadNat then some (mulWadUp base base) else
  if exponent == 4 * wadNat then
    let square := mulWadUp base base
    some (mulWadUp square square)
  else do
    let raw ← powWad base exponent
    some (raw + mulWadUp raw powMaxRelativeError + 1)

/-- At a one-WAD base, the EVM wrapper either takes an exact shortcut or adds only its margin. -/
theorem powUp_atWad (exponent : Nat) :
    powUp wadNat exponent = if exponent == wadNat then some wadNat else
      if exponent == 2 * wadNat then some wadNat else
      if exponent == 4 * wadNat then some wadNat else
        some (wadNat + powMaxRelativeError + 1) := by
  unfold powUp
  split
  · rfl
  · split
    · simp [mulWadUp, wadNat]
    · split
      · simp [mulWadUp, wadNat]
      · rw [powWad_atWad]
        simp [mulWadUp, wadNat, powMaxRelativeError]

def powDown (base exponent : Nat) : Option Nat := do
  let raw ← powWad base exponent
  let error := mulWadUp raw powMaxRelativeError + 1
  some (if raw < error then 0 else raw - error)

def maxInRatio : Nat := 3 * wadNat / 10
def maxOutRatio : Nat := 3 * wadNat / 10

/-- Weighted-pool exact-in curve, before swap-fee gross-up and token decimal scaling. -/
def outGivenExactIn (balanceIn weightIn balanceOut weightOut amountIn : Nat) : Option Nat := do
  if balanceIn == 0 || weightOut == 0 then none else do
  if amountIn > mulWadDown balanceIn maxInRatio then none else do
  let denominator := balanceIn + amountIn
  let base ← divWadUp balanceIn denominator
  let exponent ← divWadDown weightIn weightOut
  let power ← powUp base exponent
  if power >= wadNat then some 0
  else some (mulWadDown balanceOut (wadNat - power))

/-- Weighted-pool exact-out curve, before swap-fee gross-up and token decimal scaling. -/
def inGivenExactOut (balanceIn weightIn balanceOut weightOut amountOut : Nat) : Option Nat := do
  if balanceOut == 0 || weightIn == 0 || amountOut >= balanceOut then none else do
  if amountOut > mulWadDown balanceOut maxOutRatio then none else do
  let denominator := balanceOut - amountOut
  let base ← divWadUp balanceOut denominator
  let exponent ← divWadUp weightOut weightIn
  let power ← powUp base exponent
  if power < wadNat then none
  else mulWadUp balanceIn (power - wadNat)

end SZRLean.IndexMath
