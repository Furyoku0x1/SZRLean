import LeanSVM
import SZRLean.U256
import SZRLean.SoladyMath

/-! Test-only program: exposes the U256 limb routines to `client/tests/mathprobe.rs`, which checks
them against num-bigint. Not part of the singleton. Build:
`lake exe lean-svm build SZRLean.MathProbe SZRLean.MathProbe.entrypoint -o build/math_probe.so` -/

open LeanSVM
open SZRLean.U256

namespace SZRLean.MathProbe

private def log4 (p : Ptr) : SolanaM Unit := do
  LeanSVM.log64 (← rawLoadU64 p) (← rawLoadU64 (p + 8)) (← rawLoadU64 (p + 16)) (← rawLoadU64 (p + 24)) 0

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (_, _, instruction, _) ← Input.parseIxOnly input
  let d := instruction.ptr
  let op ← loadU8 d 0
  let a := d + 1
  let b := d + 33
  let out ← stackAlloc 32
  let rem ← stackAlloc 40
  if op == 1 then
    divModU256Into a b out rem
    log4 out
    log4 rem
  else if op == 2 then
    LeanSVM.log64 (← mulDiv64 (← rawLoadU64 a) (← rawLoadU64 (a + 8)) (← rawLoadU64 (a + 16))) 0 0 0 0
  else if op == 3 then
    LeanSVM.log64 (← mulDiv64Ceil (← rawLoadU64 a) (← rawLoadU64 (a + 8)) (← rawLoadU64 (a + 16))) 0 0 0 0
  else if op == 4 then
    LeanSVM.log64 (mulMod64 (← rawLoadU64 a) (← rawLoadU64 (a + 8)) (← rawLoadU64 (a + 16))) 0 0 0 0
  else if op == 5 then
    mulWrapInto a b out
    log4 out
  else if op == 6 then
    mulDivU256ByU64Into a (← rawLoadU64 b) (← rawLoadU64 (b + 8)) out
    log4 out
  else if op == 7 then
    mulQ128DivInto (← rawLoadU64 a) (← rawLoadU64 (a + 8)) out
    log4 out
  else if op == 8 then
    LeanSVM.log64 (← mulShift128U64 a (← rawLoadU64 b)) 0 0 0 0
  else if op == 9 then
    signedDivTruncInto a b out
    log4 out
  else if op == 10 then
    shiftRightArithmeticU256Into a out (← rawLoadU64 b)
    log4 out
  else if op == 11 then
    mulCheckedInto a b out
    log4 out
  else if op == 12 then
    mulWrapInto a a a
    log4 a
  else if op == 20 then
    SZRLean.SoladyMath.lnWadU256Into a out
    log4 out
  else if op == 21 then
    SZRLean.SoladyMath.expWadInto a out
    log4 out
  else if op == 22 then
    SZRLean.SoladyMath.powWadU64Into (← rawLoadU64 a) b out
    log4 out
  else if op == 23 then
    SZRLean.SoladyMath.powDownU256WeightInto a (← rawLoadU64 b) out
    log4 out
  else
    SolanaM.require false Err.invalidInstructionData

end SZRLean.MathProbe
