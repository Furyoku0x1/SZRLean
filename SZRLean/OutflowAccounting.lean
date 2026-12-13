import LeanSVM
import SZRLean.AccountLayout

open LeanSVM

namespace SZRLean.OutflowAccounting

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

private def product3Into (left right factor : UInt64) (out : Ptr) : SolanaM Unit := do
  let productLow := mulLow64 left right
  let productHigh := mulHigh64 left right
  let limb0 := mulLow64 productLow factor
  let lowHigh := mulHigh64 productLow factor
  let highLow := mulLow64 productHigh factor
  let highHigh := mulHigh64 productHigh factor
  let limb1 := lowHigh + highLow
  let carry : UInt64 := if limb1 < lowHigh then 1 else 0
  let limb2 ← checkedAdd64 highHigh carry
  rawStoreU64 out limb0
  rawStoreU64 (out + 8) limb1
  rawStoreU64 (out + 16) limb2

/-- The outflow comparison's exact `u64 × u64 × factor` product fits in three limbs. -/
theorem product3_fits_u192 (left right factor : UInt64)
    (hFactor : factor.toNat <= 100) :
    left.toNat * right.toNat * factor.toNat < 2 ^ 192 := by
  by_cases hRightZero : right.toNat = 0
  · simp [hRightZero]
  have hLeft := UInt64.toNat_lt left
  have hRight := UInt64.toNat_lt right
  have hRightPositive : 0 < right.toNat := Nat.pos_of_ne_zero hRightZero
  have hLeftProduct := Nat.mul_lt_mul_of_pos_right hLeft hRightPositive
  have hRightProduct := Nat.mul_lt_mul_of_pos_left hRight (by decide : 0 < 2 ^ 64)
  have hProduct : left.toNat * right.toNat < 2 ^ 128 := by
    calc
      left.toNat * right.toNat < 2 ^ 64 * right.toNat := hLeftProduct
      _ < 2 ^ 64 * 2 ^ 64 := hRightProduct
      _ = 2 ^ 128 := by decide
  have hScaled : left.toNat * right.toNat * factor.toNat <=
      left.toNat * right.toNat * 100 :=
    Nat.mul_le_mul_left (left.toNat * right.toNat) hFactor
  have hMax : left.toNat * right.toNat * 100 < 2 ^ 192 := by
    have hTimes100 := Nat.mul_lt_mul_of_pos_right hProduct (by decide : 0 < 100)
    have hPowerBound : 2 ^ 128 * 100 < 2 ^ 192 := by decide
    calc
      left.toNat * right.toNat * 100 < 2 ^ 128 * 100 := by
        simpa [Nat.mul_assoc] using hTimes100
      _ < 2 ^ 192 := hPowerBound
  exact Nat.lt_of_le_of_lt hScaled hMax

/-- Compare the exact products `leftA * leftB * leftFactor` and
    `rightA * rightB * rightFactor` without overflowing u64 intermediates. -/
def productAtLeast
    (leftA leftB leftFactor rightA rightB rightFactor : UInt64) : SolanaM Bool := do
  let left ← stackAlloc 24
  let right ← stackAlloc 24
  product3Into leftA leftB leftFactor left
  product3Into rightA rightB rightFactor right
  let left2 ← rawLoadU64 (left + 16)
  let right2 ← rawLoadU64 (right + 16)
  if left2 != right2 then return left2 > right2
  let left1 ← rawLoadU64 (left + 8)
  let right1 ← rawLoadU64 (right + 8)
  if left1 != right1 then return left1 > right1
  let left0 ← rawLoadU64 left
  let right0 ← rawLoadU64 right
  return left0 >= right0

def touch (pool : AccountView) (index balance now supply : UInt64) : SolanaM Unit := do
  let window := now / 86_400 + 1
  let windowOffset := SZRLean.AccountLayout.Pool.outflowWindowOffset index.toNat
  let storedWindow ← AccountView.readDataU64 pool windowOffset.toUInt64
  if storedWindow == window then return
  let currentBalance ← AccountView.readDataU64 pool
    (SZRLean.AccountLayout.Pool.outflowBalanceOffset index.toNat).toUInt64
  let currentSupply ← AccountView.readDataU64 pool
    (SZRLean.AccountLayout.Pool.outflowSupplyOffset index.toNat).toUInt64
  let previousBalance ← if storedWindow + 1 == window then pure currentBalance else pure 0
  let previousSupply ← if storedWindow + 1 == window then pure currentSupply else pure 0
  AccountView.writeDataU64 pool windowOffset.toUInt64 window
  AccountView.writeDataU64 pool
    (SZRLean.AccountLayout.Pool.outflowBalanceOffset index.toNat).toUInt64 balance
  AccountView.writeDataU64 pool
    (SZRLean.AccountLayout.Pool.outflowSupplyOffset index.toNat).toUInt64 supply
  AccountView.writeDataU64 pool
    (SZRLean.AccountLayout.Pool.outflowPreviousBalanceOffset index.toNat).toUInt64 previousBalance
  AccountView.writeDataU64 pool
    (SZRLean.AccountLayout.Pool.outflowPreviousSupplyOffset index.toNat).toUInt64 previousSupply

private def checkLevels
    (newBalance supply levelBalance levelSupply previousBalance previousSupply : UInt64) :
    SolanaM Unit := do
  let currentPass ← productAtLeast newBalance levelSupply 100 levelBalance supply 70
  if currentPass then return
  SolanaM.require (previousSupply > 0) Err.invalidArgument
  let previousPass ← productAtLeast newBalance previousSupply 100 previousBalance supply 70
  SolanaM.require previousPass Err.invalidArgument

def check (pool : AccountView) (index newBalance supply : UInt64) : SolanaM Unit := do
  let levelBalance ← AccountView.readDataU64 pool
    (SZRLean.AccountLayout.Pool.outflowBalanceOffset index.toNat).toUInt64
  let levelSupply ← AccountView.readDataU64 pool
    (SZRLean.AccountLayout.Pool.outflowSupplyOffset index.toNat).toUInt64
  let previousBalance ← AccountView.readDataU64 pool
    (SZRLean.AccountLayout.Pool.outflowPreviousBalanceOffset index.toNat).toUInt64
  let previousSupply ← AccountView.readDataU64 pool
    (SZRLean.AccountLayout.Pool.outflowPreviousSupplyOffset index.toNat).toUInt64
  checkLevels newBalance supply levelBalance levelSupply previousBalance previousSupply

/-- Check a quote against the level `_touch` would project, without writing outflow state. -/
def checkProjected
    (pool : AccountView) (index balance newBalance supply now : UInt64) : SolanaM Unit := do
  let window := now / 86_400 + 1
  let storedWindow ← AccountView.readDataU64 pool
    (SZRLean.AccountLayout.Pool.outflowWindowOffset index.toNat).toUInt64
  let storedBalance ← AccountView.readDataU64 pool
    (SZRLean.AccountLayout.Pool.outflowBalanceOffset index.toNat).toUInt64
  let storedSupply ← AccountView.readDataU64 pool
    (SZRLean.AccountLayout.Pool.outflowSupplyOffset index.toNat).toUInt64
  let storedPreviousBalance ← AccountView.readDataU64 pool
    (SZRLean.AccountLayout.Pool.outflowPreviousBalanceOffset index.toNat).toUInt64
  let storedPreviousSupply ← AccountView.readDataU64 pool
    (SZRLean.AccountLayout.Pool.outflowPreviousSupplyOffset index.toNat).toUInt64
  let sameWindow := storedWindow == window
  let adjacentWindow := storedWindow + 1 == window
  let levelBalance := if sameWindow then storedBalance else balance
  let levelSupply := if sameWindow then storedSupply else supply
  let previousBalance := if sameWindow then storedPreviousBalance
    else if adjacentWindow then storedBalance else 0
  let previousSupply := if sameWindow then storedPreviousSupply
    else if adjacentWindow then storedSupply else 0
  checkLevels newBalance supply levelBalance levelSupply previousBalance previousSupply

end SZRLean.OutflowAccounting
