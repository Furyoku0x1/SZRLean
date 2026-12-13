import LeanSVM
import SZRLean.U256

/-!
The sBPF-side Solady logarithm, swap-domain exponential, and power for weighted swaps. Arithmetic
follows Solady's 256-bit wrapping and signed-shift/division semantics.
-/

namespace SZRLean.SoladyMath

open LeanSVM

private def storeLimbs (ptr : Ptr) (limb0 limb1 limb2 limb3 : UInt64) : SolanaM Unit := do
  rawStoreU64 ptr limb0
  rawStoreU64 (ptr + 8) limb1
  rawStoreU64 (ptr + 16) limb2
  rawStoreU64 (ptr + 24) limb3

private def log2UInt64 (value : UInt64) : UInt64 := Id.run do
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
  if v2 >= ((1 : UInt64) <<< 1) then return b2 + 1
  return b2

/-- Compute Solady `lnWad` exactly for a positive u64 input, writing a signed 256-bit result. -/
def lnWadU64Into (input : UInt64) (out : Ptr) : SolanaM Unit := do
  SolanaM.require (input > 0) Err.invalidArgument
  let base ← stackAlloc 32
  let x ← stackAlloc 32
  let p ← stackAlloc 32
  let q ← stackAlloc 32
  let temp ← stackAlloc 32
  let constant ← stackAlloc 32
  CPI.zeroWords base 0 4
  rawStoreU64 base input
  let log2 := log2UInt64 input
  SZRLean.U256.shiftLeftU256Into base x (96 - log2)

  -- Solady's numerator polynomial.
  storeLimbs constant 4_888_844_647_271_231_096 177_445_160_325 0 0
  SZRLean.U256.addWrapInto x constant p
  SZRLean.U256.mulWrapInto p x temp
  SZRLean.U256.shiftRightArithmeticU256Into temp p 96
  storeLimbs constant 13_722_888_491_643_914_388 1_345_937_092_346 0 0
  SZRLean.U256.addWrapInto p constant temp
  SZRLean.U256.copyU256 temp p
  SZRLean.U256.mulWrapInto p x temp
  SZRLean.U256.shiftRightArithmeticU256Into temp p 96
  storeLimbs constant 10_678_604_579_903_613_857 2_355_780_811_621 0 0
  SZRLean.U256.addWrapInto p constant temp
  SZRLean.U256.copyU256 temp p
  SZRLean.U256.mulWrapInto p x temp
  SZRLean.U256.shiftRightArithmeticU256Into temp p 96
  storeLimbs constant 7_719_155_103_063_290_935 602_356_115_802 0 0
  SZRLean.U256.subtractWrapInto p constant temp
  SZRLean.U256.copyU256 temp p
  SZRLean.U256.mulWrapInto p x temp
  SZRLean.U256.shiftRightArithmeticU256Into temp p 96
  storeLimbs constant 12_418_243_842_072_731_793 2_440_740_191_729 0 0
  SZRLean.U256.subtractWrapInto p constant temp
  SZRLean.U256.copyU256 temp p
  SZRLean.U256.mulWrapInto p x temp
  SZRLean.U256.shiftRightArithmeticU256Into temp p 96
  storeLimbs constant 12_870_198_306_019_084_238 797_255_784_468 0 0
  SZRLean.U256.subtractWrapInto p constant temp
  SZRLean.U256.copyU256 temp p
  SZRLean.U256.mulWrapInto p x temp
  storeLimbs constant 0 16_653_933_645_282_672_640 671_160_060_145_671_088 10
  SZRLean.U256.subtractWrapInto temp constant p

  -- Solady's denominator polynomial.
  storeLimbs constant 13_501_653_466_868_644_400 302_114_845_371 0 0
  SZRLean.U256.addWrapInto x constant q
  SZRLean.U256.mulWrapInto x q temp
  SZRLean.U256.shiftRightArithmeticU256Into temp q 96
  storeLimbs constant 15_396_857_313_312_465_774 3_886_586_950_674 0 0
  SZRLean.U256.addWrapInto q constant temp
  SZRLean.U256.copyU256 temp q
  SZRLean.U256.mulWrapInto x q temp
  SZRLean.U256.shiftRightArithmeticU256Into temp q 96
  storeLimbs constant 2_015_734_598_288_473_548 15_365_694_620_163 0 0
  SZRLean.U256.addWrapInto q constant temp
  SZRLean.U256.copyU256 temp q
  SZRLean.U256.mulWrapInto x q temp
  SZRLean.U256.shiftRightArithmeticU256Into temp q 96
  storeLimbs constant 15_677_912_927_235_416_593 21_775_479_119_185 0 0
  SZRLean.U256.addWrapInto q constant temp
  SZRLean.U256.copyU256 temp q
  SZRLean.U256.mulWrapInto x q temp
  SZRLean.U256.shiftRightArithmeticU256Into temp q 96
  storeLimbs constant 17_835_278_202_621_563_182 11_061_489_050_590 0 0
  SZRLean.U256.addWrapInto q constant temp
  SZRLean.U256.copyU256 temp q
  SZRLean.U256.mulWrapInto x q temp
  SZRLean.U256.shiftRightArithmeticU256Into temp q 96
  storeLimbs constant 9_922_876_465_348_103_746 1_726_803_362_762 0 0
  SZRLean.U256.addWrapInto q constant temp
  SZRLean.U256.copyU256 temp q
  SZRLean.U256.mulWrapInto x q temp
  SZRLean.U256.shiftRightArithmeticU256Into temp q 96
  storeLimbs constant 6_082_387_026_812_904_743 49_300_297_527 0 0
  SZRLean.U256.addWrapInto q constant temp
  SZRLean.U256.copyU256 temp q

  -- Divide the polynomials and apply Solady's exact WAD conversion.
  SZRLean.U256.signedDivTruncInto p q temp
  SZRLean.U256.copyU256 temp p
  storeLimbs constant 6_696_670_060_420_420_870 15_753_826_755_151_634_833 4_928 0
  SZRLean.U256.mulWrapInto p constant temp
  if log2 >= 96 then
    storeLimbs q (log2 - 96) 0 0 0
  else
    storeLimbs q (0 - (96 - log2)) 0xFFFFFFFFFFFFFFFF 0xFFFFFFFFFFFFFFFF
      0xFFFFFFFFFFFFFFFF
  storeLimbs constant 15_565_476_582_146_962_099 8_508_605_878_662_066_247
    12_940_911_783_117_004_858 2_644_146_654_357
  SZRLean.U256.mulWrapInto q constant p
  SZRLean.U256.addWrapInto temp p q
  storeLimbs constant 16_718_079_191_102_669_444 3_848_919_035_412_515_418
    8_176_266_154_714_820_771 95_732_107_772_300
  SZRLean.U256.addWrapInto q constant temp
  SZRLean.U256.shiftRightArithmeticU256Into temp out 174

private def log2U256 (value : Ptr) : SolanaM UInt64 := do
  let limb3 ← rawLoadU64 (value + 24)
  if limb3 != 0 then return 192 + log2UInt64 limb3
  let limb2 ← rawLoadU64 (value + 16)
  if limb2 != 0 then return 128 + log2UInt64 limb2
  let limb1 ← rawLoadU64 (value + 8)
  if limb1 != 0 then return 64 + log2UInt64 limb1
  return log2UInt64 (← rawLoadU64 value)

/-- Compute Solady `lnWad` for a positive unsigned 256-bit input. -/
def lnWadU256Into (input out : Ptr) : SolanaM Unit := do
  let input3 ← rawLoadU64 (input + 24)
  let input2 ← rawLoadU64 (input + 16)
  let input1 ← rawLoadU64 (input + 8)
  let input0 ← rawLoadU64 input
  SolanaM.require (input3 < 0x8000000000000000) Err.invalidArgument
  SolanaM.require (input3 != 0 || input2 != 0 || input1 != 0 || input0 != 0)
    Err.invalidArgument
  let log2 ← log2U256 input
  let x ← stackAlloc 32
  let p ← stackAlloc 32
  let q ← stackAlloc 32
  let temp ← stackAlloc 32
  let constant ← stackAlloc 32
  if log2 >= 96 then
    SZRLean.U256.shiftRightU256Into input x (log2 - 96)
  else
    SZRLean.U256.shiftLeftU256Into input x (96 - log2)

  -- Solady's numerator polynomial.
  storeLimbs constant 4_888_844_647_271_231_096 177_445_160_325 0 0
  SZRLean.U256.addWrapInto x constant p
  SZRLean.U256.mulWrapInto p x temp
  SZRLean.U256.shiftRightArithmeticU256Into temp p 96
  storeLimbs constant 13_722_888_491_643_914_388 1_345_937_092_346 0 0
  SZRLean.U256.addWrapInto p constant temp
  SZRLean.U256.copyU256 temp p
  SZRLean.U256.mulWrapInto p x temp
  SZRLean.U256.shiftRightArithmeticU256Into temp p 96
  storeLimbs constant 10_678_604_579_903_613_857 2_355_780_811_621 0 0
  SZRLean.U256.addWrapInto p constant temp
  SZRLean.U256.copyU256 temp p
  SZRLean.U256.mulWrapInto p x temp
  SZRLean.U256.shiftRightArithmeticU256Into temp p 96
  storeLimbs constant 7_719_155_103_063_290_935 602_356_115_802 0 0
  SZRLean.U256.subtractWrapInto p constant temp
  SZRLean.U256.copyU256 temp p
  SZRLean.U256.mulWrapInto p x temp
  SZRLean.U256.shiftRightArithmeticU256Into temp p 96
  storeLimbs constant 12_418_243_842_072_731_793 2_440_740_191_729 0 0
  SZRLean.U256.subtractWrapInto p constant temp
  SZRLean.U256.copyU256 temp p
  SZRLean.U256.mulWrapInto p x temp
  SZRLean.U256.shiftRightArithmeticU256Into temp p 96
  storeLimbs constant 12_870_198_306_019_084_238 797_255_784_468 0 0
  SZRLean.U256.subtractWrapInto p constant temp
  SZRLean.U256.copyU256 temp p
  SZRLean.U256.mulWrapInto p x temp
  storeLimbs constant 0 16_653_933_645_282_672_640 671_160_060_145_671_088 10
  SZRLean.U256.subtractWrapInto temp constant p

  -- Solady's denominator polynomial.
  storeLimbs constant 13_501_653_466_868_644_400 302_114_845_371 0 0
  SZRLean.U256.addWrapInto x constant q
  SZRLean.U256.mulWrapInto x q temp
  SZRLean.U256.shiftRightArithmeticU256Into temp q 96
  storeLimbs constant 15_396_857_313_312_465_774 3_886_586_950_674 0 0
  SZRLean.U256.addWrapInto q constant temp
  SZRLean.U256.copyU256 temp q
  SZRLean.U256.mulWrapInto x q temp
  SZRLean.U256.shiftRightArithmeticU256Into temp q 96
  storeLimbs constant 2_015_734_598_288_473_548 15_365_694_620_163 0 0
  SZRLean.U256.addWrapInto q constant temp
  SZRLean.U256.copyU256 temp q
  SZRLean.U256.mulWrapInto x q temp
  SZRLean.U256.shiftRightArithmeticU256Into temp q 96
  storeLimbs constant 15_677_912_927_235_416_593 21_775_479_119_185 0 0
  SZRLean.U256.addWrapInto q constant temp
  SZRLean.U256.copyU256 temp q
  SZRLean.U256.mulWrapInto x q temp
  SZRLean.U256.shiftRightArithmeticU256Into temp q 96
  storeLimbs constant 17_835_278_202_621_563_182 11_061_489_050_590 0 0
  SZRLean.U256.addWrapInto q constant temp
  SZRLean.U256.copyU256 temp q
  SZRLean.U256.mulWrapInto x q temp
  SZRLean.U256.shiftRightArithmeticU256Into temp q 96
  storeLimbs constant 9_922_876_465_348_103_746 1_726_803_362_762 0 0
  SZRLean.U256.addWrapInto q constant temp
  SZRLean.U256.copyU256 temp q
  SZRLean.U256.mulWrapInto x q temp
  SZRLean.U256.shiftRightArithmeticU256Into temp q 96
  storeLimbs constant 6_082_387_026_812_904_743 49_300_297_527 0 0
  SZRLean.U256.addWrapInto q constant temp
  SZRLean.U256.copyU256 temp q

  -- Divide the polynomials and apply Solady's exact WAD conversion.
  SZRLean.U256.signedDivTruncInto p q temp
  SZRLean.U256.copyU256 temp p
  storeLimbs constant 6_696_670_060_420_420_870 15_753_826_755_151_634_833 4_928 0
  SZRLean.U256.mulWrapInto p constant temp
  if log2 >= 96 then
    storeLimbs q (log2 - 96) 0 0 0
  else
    storeLimbs q (0 - (96 - log2)) 0xFFFFFFFFFFFFFFFF 0xFFFFFFFFFFFFFFFF
      0xFFFFFFFFFFFFFFFF
  storeLimbs constant 15_565_476_582_146_962_099 8_508_605_878_662_066_247
    12_940_911_783_117_004_858 2_644_146_654_357
  SZRLean.U256.mulWrapInto q constant p
  SZRLean.U256.addWrapInto temp p q
  storeLimbs constant 16_718_079_191_102_669_444 3_848_919_035_412_515_418
    8_176_266_154_714_820_771 95_732_107_772_300
  SZRLean.U256.addWrapInto q constant temp
  SZRLean.U256.shiftRightArithmeticU256Into temp out 174

/-- Compute Solady `expWad` for a signed 256-bit input. -/
def expWadInto (input out : Ptr) : SolanaM Unit := do
  let input3 ← rawLoadU64 (input + 24)
  let input2 ← rawLoadU64 (input + 16)
  let input1 ← rawLoadU64 (input + 8)
  let input0 ← rawLoadU64 input
  let negative := input3 >= 0x8000000000000000
  if negative then
    if input3 != 0xFFFFFFFFFFFFFFFF || input2 != 0xFFFFFFFFFFFFFFFF ||
        (input1 == 0 && input0 == 0) then
      CPI.zeroWords out 0 4
      return ()
    let absLow := 0 - input0
    let carry : UInt64 := if input0 == 0 then 1 else 0
    let absHigh := (input1 ^^^ 0xFFFFFFFFFFFFFFFF) + carry
    if absHigh > 2 || (absHigh == 2 && absLow >= 4_553_043_526_473_719_081) then
      CPI.zeroWords out 0 4
      return ()
  else
    SolanaM.require (input3 == 0 && input2 == 0 &&
      (input1 < 7 || (input1 == 7 && input0 < 6_178_790_852_926_370_277)))
      Err.arithmeticOverflow

  let x0 ← stackAlloc 32
  let x ← stackAlloc 32
  let y ← stackAlloc 32
  let p ← stackAlloc 32
  let q ← stackAlloc 32
  let temp ← stackAlloc 32
  let constant ← stackAlloc 32
  let k ← stackAlloc 32

  -- Convert WAD input to the 2^96 basis used by Solady.
  SZRLean.U256.shiftLeftU256Into input temp 78
  storeLimbs constant 3_814_697_265_625 0 0 0
  SZRLean.U256.signedDivTruncInto temp constant x0
  SZRLean.U256.shiftLeftU256Into x0 temp 96
  storeLimbs constant 15_118_436_252_839_555_992 2_977_044_471 0 0
  SZRLean.U256.signedDivTruncInto temp constant q
  storeLimbs constant 0 2_147_483_648 0 0
  SZRLean.U256.addWrapInto q constant temp
  SZRLean.U256.shiftRightArithmeticU256Into temp k 96
  storeLimbs constant 15_118_436_252_839_555_992 2_977_044_471 0 0
  SZRLean.U256.mulWrapInto k constant p
  SZRLean.U256.subtractWrapInto x0 p x

  -- Solady's numerator polynomial.
  storeLimbs constant 4_021_714_997_422_814_800 72_987_764_733 0 0
  SZRLean.U256.addWrapInto x constant y
  SZRLean.U256.mulWrapInto y x temp
  SZRLean.U256.shiftRightArithmeticU256Into temp y 96
  storeLimbs constant 15_103_936_341_470_079_466 3_098_401_593_211 0 0
  SZRLean.U256.addWrapInto y constant temp
  SZRLean.U256.copyU256 temp y
  SZRLean.U256.addWrapInto y x temp
  storeLimbs constant 10_850_458_028_954_966_636 5_106_676_214_411 0 0
  SZRLean.U256.subtractWrapInto temp constant p
  SZRLean.U256.mulWrapInto p y temp
  SZRLean.U256.shiftRightArithmeticU256Into temp p 96
  storeLimbs constant 11_323_734_702_077_600_848 1_556_861_282_905_762 0 0
  SZRLean.U256.addWrapInto p constant temp
  SZRLean.U256.copyU256 temp p
  SZRLean.U256.mulWrapInto p x temp
  storeLimbs constant 0 4_263_963_662_256_963_584 16_986_032_210_076_971_448 55_349
  SZRLean.U256.addWrapInto temp constant p

  -- Solady's denominator polynomial.
  storeLimbs constant 12_887_555_761_442_761_468 154_823_495_327 0 0
  SZRLean.U256.subtractWrapInto x constant q
  SZRLean.U256.mulWrapInto q x temp
  SZRLean.U256.shiftRightArithmeticU256Into temp q 96
  storeLimbs constant 14_438_380_032_906_984_665 2_711_622_357_455 0 0
  SZRLean.U256.addWrapInto q constant temp
  SZRLean.U256.copyU256 temp q
  SZRLean.U256.mulWrapInto q x temp
  SZRLean.U256.shiftRightArithmeticU256Into temp q 96
  storeLimbs constant 7_660_730_384_882_190_788 28_939_797_259_087 0 0
  SZRLean.U256.subtractWrapInto q constant temp
  SZRLean.U256.copyU256 temp q
  SZRLean.U256.mulWrapInto q x temp
  SZRLean.U256.shiftRightArithmeticU256Into temp q 96
  storeLimbs constant 14_958_195_001_563_919_525 195_419_703_473_219 0 0
  SZRLean.U256.addWrapInto q constant temp
  SZRLean.U256.copyU256 temp q
  SZRLean.U256.mulWrapInto q x temp
  SZRLean.U256.shiftRightArithmeticU256Into temp q 96
  storeLimbs constant 5_884_290_600_356_364_053 781_905_387_190_095 0 0
  SZRLean.U256.subtractWrapInto q constant temp
  SZRLean.U256.copyU256 temp q
  SZRLean.U256.mulWrapInto q x temp
  SZRLean.U256.shiftRightArithmeticU256Into temp q 96
  storeLimbs constant 5_163_562_563_322_150_231 1_433_813_381_519_787 0 0
  SZRLean.U256.addWrapInto q constant temp
  SZRLean.U256.copyU256 temp q

  -- Divide the polynomials, apply the scale, and undo range reduction.
  SZRLean.U256.signedDivTruncInto p q temp
  storeLimbs constant 17_181_495_799_676_635_891 7_188_640_403_681_034_642 11_234_296_709 0
  SZRLean.U256.mulWrapInto temp constant p
  let kLow ← rawLoadU64 k
  let kNegative := kLow >= 0x8000000000000000
  let shift := if kNegative then 195 + (0 - kLow) else 195 - kLow
  SolanaM.require (shift < 256) Err.arithmeticOverflow
  SZRLean.U256.shiftRightU256Into p out shift

/-- Compute Solady `powWad` for a u64 base and an already-rounded signed WAD exponent. -/
def powWadU64Into (base : UInt64) (exponent out : Ptr) : SolanaM Unit := do
  let logarithm ← stackAlloc 32
  let product ← stackAlloc 32
  let poweredExponent ← stackAlloc 32
  lnWadU64Into base logarithm
  SZRLean.U256.mulWrapInto logarithm exponent product
  CPI.zeroWords out 0 4
  rawStoreU64 out 1_000_000_000_000_000_000
  SZRLean.U256.signedDivTruncInto product out poweredExponent
  expWadInto poweredExponent out

/-- Compute Solady `powWad` for a positive 256-bit WAD base and a u64 WAD exponent. -/
def powWadU256WeightInto (base : Ptr) (weight : UInt64) (out : Ptr) : SolanaM Unit := do
  let logarithm ← stackAlloc 32
  let weightValue ← stackAlloc 32
  let product ← stackAlloc 32
  let denominator ← stackAlloc 32
  let poweredExponent ← stackAlloc 32
  lnWadU256Into base logarithm
  CPI.zeroWords weightValue 0 4
  rawStoreU64 weightValue weight
  SZRLean.U256.mulWrapInto logarithm weightValue product
  CPI.zeroWords denominator 0 4
  rawStoreU64 denominator 1_000_000_000_000_000_000
  SZRLean.U256.signedDivTruncInto product denominator poweredExponent
  expWadInto poweredExponent out

/-- Solady's rounded-down power with its relative error and additive one-wei margin. -/
def powDownU256WeightInto (base : Ptr) (weight : UInt64) (out : Ptr) : SolanaM Unit := do
  let rawPower ← stackAlloc 32
  let product ← stackAlloc 32
  let denominator ← stackAlloc 32
  let error ← stackAlloc 32
  let remainder ← stackAlloc 40
  let increment ← stackAlloc 32
  let roundedError ← stackAlloc 32
  powWadU256WeightInto base weight rawPower
  SZRLean.U256.mulDivU256ByU64Into rawPower 10_000 1 product
  CPI.zeroWords denominator 0 4
  rawStoreU64 denominator 1_000_000_000_000_000_000
  SZRLean.U256.divModU256Into product denominator error remainder
  let hasRemainder := (← rawLoadU64 remainder) != 0
  CPI.zeroWords increment 0 4
  rawStoreU64 increment (if hasRemainder then 2 else 1)
  SZRLean.U256.addWrapInto error increment roundedError
  if ← SZRLean.U256.isGreater rawPower roundedError then
    SZRLean.U256.subtractWrapInto rawPower roundedError out
  else
    CPI.zeroWords out 0 4

end SZRLean.SoladyMath
