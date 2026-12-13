import SZRLean.IndexMath

/-!
Pure accounting transitions for the IndexPools singleton port.

This module deliberately models the checked economic rules independently of account parsing
and token CPIs. It is the reference state machine for the LeanSVM instruction handlers.
-/

namespace SZRLean.SingletonAccounting

def q128 : Nat := 2 ^ 128
def protocolCutBps : Nat := 1500
def donationCutBps : Nat := 3000
def bps : Nat := 10_000
def wad : Nat := 10 ^ 18
def minTokens : Nat := 2
def maxTokens : Nat := 8
def maxFeeTokens : Nat := 16
def minWeight : Nat := 10 ^ 16
def minSwapFee : Nat := 10 ^ 13
def maxSwapFee : Nat := 10 ^ 17
def minTrade : Nat := 10 ^ 6
def maxInRatio : Nat := 3 * wad / 10
def maxOutRatio : Nat := 3 * wad / 10
def minStartShares : Nat := 10 ^ 12
def maxU128 : Nat := 2 ^ 128 - 1

structure FeeAccount where
  settledAt : Nat
  earned : Nat
  deriving DecidableEq, Repr, Inhabited

structure TokenBook where
  stored : Nat
  feesPerShare : Nat
  releaseAmount : Nat := 0
  releaseLast : Nat := 0
  releaseEnd : Nat := 0
  deriving DecidableEq, Repr, Inhabited

structure TokenConfig where
  mint : Nat
  weight : Nat
  scaleExp : Nat
  deriving DecidableEq, Repr, Inhabited

structure PoolConfig where
  tokens : Array TokenConfig
  swapFee : Nat
  deriving DecidableEq, Repr

structure DonationResult where
  book : TokenBook
  protocolOwed : Nat
  deriving DecidableEq, Repr

structure PoolBook where
  supply : Nat
  tokens : Array TokenBook
  started : Bool := false
  deriving DecidableEq, Repr

structure OutflowLevel where
  balance : Nat
  supply : Nat
  previousBalance : Nat
  previousSupply : Nat
  deriving DecidableEq, Repr

structure VenueGuardState where
  sessionNonce : Nat
  leaveEpoch : Nat
  outstandingShares : Nat
  deriving DecidableEq, Repr, Inhabited

/-- A new transaction session discards any prior session's venue-share balance. -/
def prepareVenueGuard (guard : VenueGuardState) (nonce : Nat) : VenueGuardState :=
  if guard.sessionNonce == nonce then guard
  else { sessionNonce := nonce, leaveEpoch := 0, outstandingShares := 0 }

/-- Record shares leaving a venue. The first departure snapshots `feeEpoch + 1`. -/
def leaveVenue (guard : VenueGuardState) (feeEpoch amount : Nat) : VenueGuardState :=
  { guard with
    leaveEpoch := if guard.leaveEpoch == 0 then feeEpoch + 1 else guard.leaveEpoch
    outstandingShares := guard.outstandingShares + amount }

/-- Return shares to a venue only while its departure fee epoch is unchanged. -/
def enterVenue (guard : VenueGuardState) (feeEpoch amount : Nat) :
    Option VenueGuardState := do
  if guard.leaveEpoch == 0 then return guard
  if feeEpoch >= guard.leaveEpoch then none else do
  let remaining := if amount < guard.outstandingShares
    then guard.outstandingShares - amount else 0
  some { guard with
    leaveEpoch := if remaining == 0 then 0 else guard.leaveEpoch
    outstandingShares := remaining }

theorem enterVenue_afterFeeRise_rejected
    (guard : VenueGuardState) (feeEpoch amount : Nat) :
    enterVenue (leaveVenue { guard with leaveEpoch := 0, outstandingShares := 0 }
      feeEpoch amount) (feeEpoch + 1) amount = none := by
  simp [enterVenue, leaveVenue]

theorem enterVenue_sameEpoch_clearsDeparture
    (guard : VenueGuardState) (feeEpoch amount : Nat) :
    enterVenue (leaveVenue { guard with leaveEpoch := 0, outstandingShares := 0 }
      feeEpoch amount) feeEpoch amount =
      some { guard with leaveEpoch := 0, outstandingShares := 0 } := by
  simp [enterVenue, leaveVenue]

structure NetDelta where
  token : Nat
  amount : Int
  deriving DecidableEq, Repr

structure SwapResult where
  tokenIn : Nat
  tokenOut : Nat
  amountIn : Nat
  amountOut : Nat
  deriving DecidableEq, Repr

structure SwapQuote where
  amountIn : Nat
  amountOut : Nat
  paidFee : Nat
  protocolCut : Nat
  deriving DecidableEq, Repr

/-- Register the inner pool's fee tokens in the outer pool's stable fee-token order. -/
def registerInnerFeeTokens (outerMints innerMints : Array Nat) :
    Option (Array Nat × Array Nat) := Id.run do
  if outerMints.size > maxTokens || innerMints.size > maxTokens then return none
  let mut feeMints := outerMints
  let mut feeMap := #[]
  for innerMint in innerMints do
    let mut found := none
    for index in [:feeMints.size] do
      if feeMints[index]! == innerMint then
        found := some index
    match found with
    | some index => feeMap := feeMap.push index
    | none =>
      if feeMints.size >= maxFeeTokens then return none
      feeMap := feeMap.push feeMints.size
      feeMints := feeMints.push innerMint
  return some (feeMints, feeMap)

/-- Validate the stable pool-creation rules that do not require on-chain mint metadata. -/
def validConfig (config : PoolConfig) : Bool := Id.run do
  let count := config.tokens.size
  if count < minTokens || count > maxTokens then return false
  if config.swapFee < minSwapFee || config.swapFee > maxSwapFee then return false
  let mut totalWeight := 0
  let mut previousMint := 0
  for index in [:count] do
    let token := config.tokens[index]!
    if token.mint == 0 || token.mint <= previousMint then return false
    if token.weight < minWeight || token.scaleExp > 18 then return false
    totalWeight := totalWeight + token.weight
    previousMint := token.mint
  return totalWeight == wad

def scale (scaleExp : Nat) : Nat := 10 ^ scaleExp

def minimumRaw (scaleExp : Nat) : Nat :=
  if scale scaleExp >= 10 ^ 6 then 1 else 10 ^ 6 / scale scaleExp

/-- Initial liquidity takes the ceiling pro rata amount, matching `fullMulDivUp`. -/
def joinAmount (balance shares supply : Nat) : Nat :=
  let product := balance * shares
  product / supply + if product % supply == 0 then 0 else 1

/-- Exiting liquidity pays the floor pro rata amount, matching `fullMulDiv`. -/
def exitAmount (balance shares supply : Nat) : Nat :=
  balance * shares / supply

/-- A valid proportional exit never asks the pool to pay more than its reserve. -/
theorem exitAmount_le_balance (balance shares supply : Nat)
    (sharesWithinSupply : shares ≤ supply) :
    exitAmount balance shares supply ≤ balance := by
  unfold exitAmount
  apply Nat.div_le_of_le_mul
  calc
    balance * shares ≤ balance * supply := Nat.mul_le_mul_left balance sharesWithinSupply
    _ = supply * balance := Nat.mul_comm _ _

/-- A join never charges less than the floor pro rata amount; valid pools have positive supply. -/
theorem joinAmount_atLeast_floor (balance shares supply : Nat) :
    exitAmount balance shares supply ≤ joinAmount balance shares supply := by
  unfold exitAmount joinAmount
  by_cases h : balance * shares % supply = 0 <;> simp [h]

/-- Join and exit amounts differ by at most one raw token unit from the shared quotient. -/
theorem joinAmount_atMost_floor_plus_one (balance shares supply : Nat) :
    joinAmount balance shares supply ≤ exitAmount balance shares supply + 1 := by
  unfold exitAmount joinAmount
  by_cases h : balance * shares % supply = 0 <;> simp [h]

/-- A rounded-up join contributes at least its proportional share of every reserve. -/
theorem joinAmount_backingPart (balance shares supply : Nat)
    (supplyPositive : 0 < supply) :
    balance * shares ≤ joinAmount balance shares supply * supply := by
  unfold joinAmount
  by_cases remainderZero : balance * shares % supply = 0
  · simp [remainderZero]
    have h := Nat.mod_add_div (balance * shares) supply
    rw [remainderZero] at h
    have hq : balance * shares = (balance * shares / supply) * supply := by
      calc
        balance * shares = supply * (balance * shares / supply) := by omega
        _ = (balance * shares / supply) * supply := Nat.mul_comm _ _
    omega
  · simp [remainderZero]
    have h := Nat.mod_add_div (balance * shares) supply
    have hmod := Nat.mod_lt (balance * shares) supplyPositive
    calc
      balance * shares = balance * shares % supply + supply * (balance * shares / supply) := h.symm
      _ ≤ supply + supply * (balance * shares / supply) := by omega
      _ = (balance * shares / supply + 1) * supply := by
        rw [Nat.add_mul]
        simp [Nat.mul_comm, Nat.add_comm]

/-- Adding rounded-up deposits cannot lower reserves backing each outstanding share. -/
theorem joinAmount_preserves_backing (balance shares supply : Nat)
    (supplyPositive : 0 < supply) :
    balance * (supply + shares) ≤
      (balance + joinAmount balance shares supply) * supply := by
  have backing := joinAmount_backingPart balance shares supply supplyPositive
  calc
    balance * (supply + shares) = balance * supply + balance * shares := by
      rw [Nat.mul_add]
    _ ≤ balance * supply + joinAmount balance shares supply * supply :=
      Nat.add_le_add_left backing _
    _ = (balance + joinAmount balance shares supply) * supply := by
      rw [Nat.add_mul]

/-- A rounded-down exit pays no more than the exiting shares' proportional reserve. -/
theorem exitAmount_backingPart (balance shares supply : Nat) :
    exitAmount balance shares supply * supply ≤ balance * shares := by
  unfold exitAmount
  simpa [Nat.mul_comm] using Nat.div_mul_le_self (balance * shares) supply

/-- A rounded-down exit preserves or increases the reserve-per-share backing of survivors. -/
theorem exitAmount_preserves_backing (balance shares supply : Nat)
    (_sharesWithinSupply : shares ≤ supply) :
    balance * (supply - shares) ≤
      (balance - exitAmount balance shares supply) * supply := by
  have payoutBacking := exitAmount_backingPart balance shares supply
  calc
    balance * (supply - shares) = balance * supply - balance * shares := by
      rw [Nat.mul_sub_left_distrib]
    _ ≤ balance * supply - exitAmount balance shares supply * supply :=
      Nat.sub_le_sub_left payoutBacking _
    _ = (balance - exitAmount balance shares supply) * supply := by
      rw [Nat.mul_sub_right_distrib]

/-- Initial pool growth index: weighted geometric mean of scaled reserves divided by shares. -/
def growthIndex (config : PoolConfig) (amounts : Array Nat) (shares : Nat) : Option Nat := do
  if shares == 0 || amounts.size != config.tokens.size then none else do
  let mut value := wad
  for index in [:amounts.size] do
    let token := config.tokens[index]!
    let scaled := amounts[index]! * scale token.scaleExp
    let powered ← SZRLean.IndexMath.powDown scaled token.weight
    value := value * powered / wad
  some (value * wad / shares)

/-- Price exact-in using the EVM IndexPools token scaling, fee rounding, and weighted curve. -/
def quoteExactIn (inConfig outConfig : TokenConfig) (balanceIn balanceOut amount fee : Nat) :
    Option SwapQuote := do
  let scaleIn := scale inConfig.scaleExp
  let scaleOut := scale outConfig.scaleExp
  if amount * scaleIn < minTrade then none else do
  let paidFee := SZRLean.IndexMath.mulWadUp amount fee
  if paidFee > amount then none else do
  let outWad ← SZRLean.IndexMath.outGivenExactIn
    (balanceIn * scaleIn) inConfig.weight (balanceOut * scaleOut) outConfig.weight
    ((amount - paidFee) * scaleIn)
  if outWad < minTrade || outWad > SZRLean.IndexMath.mulWadDown
      (balanceOut * scaleOut) maxOutRatio then none else do
  let amountOut := outWad / scaleOut
  if amountOut == 0 then none else
  some ⟨amount, amountOut, paidFee, paidFee * protocolCutBps / bps⟩

/-- Price exact-out using the EVM IndexPools token scaling and fee gross-up rounding. -/
def quoteExactOut (inConfig outConfig : TokenConfig) (balanceIn balanceOut amount fee : Nat) :
    Option SwapQuote := do
  let scaleIn := scale inConfig.scaleExp
  let scaleOut := scale outConfig.scaleExp
  if amount * scaleOut < minTrade || fee >= wad then none else do
  let needed ← SZRLean.IndexMath.inGivenExactOut
    (balanceIn * scaleIn) inConfig.weight (balanceOut * scaleOut) outConfig.weight
    (amount * scaleOut)
  if needed < minTrade || needed > SZRLean.IndexMath.mulWadDown
      (balanceIn * scaleIn) maxInRatio then none else do
  let net := needed / scaleIn + if needed % scaleIn == 0 then 0 else 1
  let feeNumerator := net * fee
  let feeDenominator := wad - fee
  let paidFee := feeNumerator / feeDenominator +
    if feeNumerator % feeDenominator == 0 then 0 else 1
  some ⟨net + paidFee, amount, paidFee, paidFee * protocolCutBps / bps⟩

/-- The 70% reserve floor, compared without division or rounding. -/
def aboveOutflowFloor (newBalance levelBalance levelSupply newSupply : Nat) : Bool :=
  newBalance * 100 * levelSupply >= levelBalance * 70 * newSupply

/-- Permit the current-window floor, or the previous-window floor when the current one fails. -/
def permitsOutflow (newBalance : Nat) (level : OutflowLevel) (supply : Nat) : Bool :=
  aboveOutflowFloor newBalance level.balance level.supply supply ||
    (level.previousSupply != 0 &&
      aboveOutflowFloor newBalance level.previousBalance level.previousSupply supply)

/-- Pass-through of one inner fee index into the outer pool's Q128 fee-per-share value. -/
def syncInnerFees
    (outerFeesPerShare held outerSupply innerFeesPerShare checkpoint : Nat) :
    Nat × Nat :=
  if innerFeesPerShare <= checkpoint then
    (outerFeesPerShare, checkpoint)
  else
    (outerFeesPerShare + if outerSupply == 0 then 0 else
      held * (innerFeesPerShare - checkpoint) / outerSupply,
      innerFeesPerShare)

/-- Any inner fee increase advances the outer pool's checkpoint to the inner value. -/
theorem syncInnerFees_advances_checkpoint
    (outerFeesPerShare held outerSupply innerFeesPerShare checkpoint : Nat)
    (increased : checkpoint < innerFeesPerShare) :
    (syncInnerFees outerFeesPerShare held outerSupply innerFeesPerShare checkpoint).2 =
      innerFeesPerShare := by
  simp [syncInnerFees, Nat.not_le_of_gt increased]

/-- Inner gains observed before an outer pool has supply are checkpointed, not given to its
    later shares. This is the start-pool behavior in both the EVM and SVM handlers. -/
theorem syncInnerFees_zero_supply_advances
    (outerFeesPerShare held innerFeesPerShare checkpoint : Nat)
    (increased : checkpoint < innerFeesPerShare) :
    syncInnerFees outerFeesPerShare held 0 innerFeesPerShare checkpoint =
      (outerFeesPerShare, innerFeesPerShare) := by
  simp [syncInnerFees, Nat.not_le_of_gt increased]

/-- Synchronizing inner fees never reduces the outer fee-per-share value. -/
theorem syncInnerFees_never_decreases
    (outerFeesPerShare held outerSupply innerFeesPerShare checkpoint : Nat) :
    outerFeesPerShare ≤
      (syncInnerFees outerFeesPerShare held outerSupply innerFeesPerShare checkpoint).1 := by
  by_cases noAccrual : innerFeesPerShare ≤ checkpoint
  · simp [syncInnerFees, noAccrual]
  · simp [syncInnerFees, noAccrual]

/-- Reclassify an inner pool's earned holder-fee liability to its containing outer pool. -/
def reclassifyInnerFeeOwed (innerOwed outerOwed amount : Nat) : Option (Nat × Nat) :=
  if amount > innerOwed then none else some (innerOwed - amount, outerOwed + amount)

/-- A valid nested-fee pass-through preserves the aggregate amount owed to holders. -/
theorem reclassifyInnerFeeOwed_conserves
    (innerOwed outerOwed amount : Nat) (covered : amount ≤ innerOwed) :
    ∃ innerNext outerNext,
      reclassifyInnerFeeOwed innerOwed outerOwed amount = some (innerNext, outerNext) ∧
      innerNext + outerNext = innerOwed + outerOwed := by
  refine ⟨innerOwed - amount, outerOwed + amount, ?_, ?_⟩
  · simp [reclassifyInnerFeeOwed, Nat.not_lt.mpr covered]
  · omega

/-- The two fixed-point floorings in nested-fee pass-through cannot reclassify more than the
    holder's direct Q128 entitlement from the inner pool. -/
theorem nestedFeePassThrough_withinInnerEntitlement
    (innerOwed held innerFeePerShareDelta outerSupply : Nat)
    (innerEntitlementCovered : held * innerFeePerShareDelta / q128 ≤ innerOwed) :
    ((held * innerFeePerShareDelta / outerSupply) * outerSupply) / q128 ≤ innerOwed := by
  have roundedPerShareTimesSupply :=
    Nat.div_mul_le_self (held * innerFeePerShareDelta) outerSupply
  have passThroughBound :
      ((held * innerFeePerShareDelta / outerSupply) * outerSupply) / q128 ≤
        (held * innerFeePerShareDelta) / q128 :=
    Nat.div_le_div_right (c := q128) roundedPerShareTimesSupply
  exact Nat.le_trans passThroughBound innerEntitlementCovered

/-- Add a token delta, keeping one entry per distinct token and first-seen order. -/
def addNet : List NetDelta → Nat → Int → List NetDelta
  | [], token, amount => [{ token := token, amount := amount }]
  | head :: tail, token, amount =>
      if head.token == token then
        { head with amount := head.amount + amount } :: tail
      else
        head :: addNet tail token amount

/-- Produce the singleton's net settlement list for already-priced swap steps. Positive means
    the caller pays the singleton; negative means the singleton pays the recipient. -/
def netTotal : List NetDelta → Int
  | [] => 0
  | entry :: rest => entry.amount + netTotal rest

def swapTotal : List SwapResult → Int
  | [] => 0
  | step :: rest => Int.ofNat step.amountIn - Int.ofNat step.amountOut + swapTotal rest

def addSwapToNet (net : List NetDelta) (step : SwapResult) : List NetDelta :=
  addNet (addNet net step.tokenIn (Int.ofNat step.amountIn)) step.tokenOut
    (-Int.ofNat step.amountOut)

def applySwapSteps (net : List NetDelta) : List SwapResult → List NetDelta
  | [] => net
  | step :: rest => applySwapSteps (addSwapToNet net step) rest

def netSettlement (steps : List SwapResult) : List NetDelta := applySwapSteps [] steps

theorem netTotal_addNet (net : List NetDelta) (token : Nat) (amount : Int) :
    netTotal (addNet net token amount) = netTotal net + amount := by
  induction net with
  | nil => simp [addNet, netTotal]
  | cons head tail ih =>
    simp only [addNet]
    split
    · simp [netTotal]
      omega
    · simp [netTotal, ih]
      omega

theorem netTotal_addSwap (net : List NetDelta) (step : SwapResult) :
    netTotal (addNet (addNet net step.tokenIn (Int.ofNat step.amountIn)) step.tokenOut
      (-Int.ofNat step.amountOut)) =
      netTotal net + Int.ofNat step.amountIn - Int.ofNat step.amountOut := by
  rw [netTotal_addNet, netTotal_addNet]
  omega

theorem applySwapSteps_conserves (net : List NetDelta) (steps : List SwapResult) :
    netTotal (applySwapSteps net steps) = netTotal net + swapTotal steps := by
  induction steps generalizing net with
  | nil => simp [applySwapSteps, swapTotal]
  | cons step rest ih =>
    simp only [applySwapSteps, swapTotal]
    rw [ih (addSwapToNet net step)]
    change netTotal (addNet (addNet net step.tokenIn (Int.ofNat step.amountIn))
      step.tokenOut (-Int.ofNat step.amountOut)) + swapTotal rest = _
    rw [netTotal_addSwap]
    omega

theorem netSettlement_conserves (steps : List SwapResult) :
    netTotal (netSettlement steps) = swapTotal steps := by
  simpa [netSettlement, netTotal] using applySwapSteps_conserves [] steps

/-- Start once with the creator-chosen share supply and minimum-sized initial reserves. -/
def startPool (config : PoolConfig) (amounts : Array Nat) (shares : Nat) :
    Option PoolBook := do
  if !validConfig config || amounts.size != config.tokens.size then none else do
    if shares < minStartShares || shares > maxU128 then none else do
      for index in [:amounts.size] do
        if amounts[index]! < 1000 * minimumRaw config.tokens[index]!.scaleExp then none
      if (← growthIndex config amounts shares) < 10 ^ 12 then none
      let tokenBooks : Array TokenBook := amounts.map fun amount =>
        { stored := amount, feesPerShare := 0 }
      some { supply := shares, tokens := tokenBooks, started := true }

/-- Fees earned per share since a holder's last checkpoint, rounded down. -/
def settle (feesPerShare shares : Nat) (holder : FeeAccount) : FeeAccount :=
  if feesPerShare <= holder.settledAt then holder
  else
    { settledAt := feesPerShare
      earned := holder.earned + shares * (feesPerShare - holder.settledAt) / q128 }

/-- Due portion of a linear release, matching IndexPools._due. -/
def due (now : Nat) (book : TokenBook) : Nat :=
  if book.releaseAmount == 0 then 0
  else if now >= book.releaseEnd then book.releaseAmount
  else if book.releaseEnd <= book.releaseLast then book.releaseAmount
  else book.releaseAmount * (now - book.releaseLast) / (book.releaseEnd - book.releaseLast)

/-- Release accrued donation value into Q128 fees-per-share. -/
def release (now supply : Nat) (book : TokenBook) : TokenBook :=
  let amount := due now book
  if amount == 0 || supply == 0 then book
  else
    { book with
      feesPerShare := book.feesPerShare + amount * q128 / supply
      releaseAmount := book.releaseAmount - amount
      releaseLast := now }

/-- A valid release moves exactly its due amount out of the pending donation bucket. -/
theorem due_le_releaseAmount (now : Nat) (book : TokenBook)
    (timeValid : book.releaseLast ≤ now) :
    due now book ≤ book.releaseAmount := by
  unfold due
  split
  · omega
  · split
    · omega
    · split
      · omega
      · apply Nat.div_le_of_le_mul
        calc
          book.releaseAmount * (now - book.releaseLast) ≤
              book.releaseAmount * (book.releaseEnd - book.releaseLast) :=
            Nat.mul_le_mul_left book.releaseAmount (by omega)
          _ = (book.releaseEnd - book.releaseLast) * book.releaseAmount := Nat.mul_comm _ _

/-- Releasing a donation preserves the sum of pending value and the amount released now. -/
theorem release_bucket_conserves (now supply : Nat) (book : TokenBook)
    (timeValid : book.releaseLast ≤ now) (supplyPositive : 0 < supply) :
    (release now supply book).releaseAmount + due now book = book.releaseAmount := by
  have dueLe := due_le_releaseAmount now book timeValid
  by_cases hDue : due now book = 0
  · simp [release, hDue]
  · simp [release, hDue, Nat.ne_of_gt supplyPositive,
      Nat.sub_add_cancel dueLe]

/-- A swap's fee stays out of reserves: 15% is owed to protocol, the rest is shared. -/
def accrueSwapFee (supply fee : Nat) (book : TokenBook) : DonationResult :=
  let cut := fee * protocolCutBps / bps
  let holders := fee - cut
  { book := { book with
      feesPerShare := if supply == 0 then book.feesPerShare
        else book.feesPerShare + holders * q128 / supply }
    protocolOwed := cut }

/-- One Q128 fee-per-share accrual cannot award a holder more than the fee credited to holders,
    provided its share balance is within the pool supply. -/
theorem feeAccrual_entitlement_le_fee (fee supply held : Nat)
    (heldWithinSupply : held ≤ supply) :
    held * (fee * q128 / supply) / q128 ≤ fee := by
  have feePerShareSupplyBound :
      (fee * q128 / supply) * supply ≤ fee * q128 :=
    Nat.div_mul_le_self (fee * q128) supply
  have heldShareBound : held * (fee * q128 / supply) ≤
      supply * (fee * q128 / supply) :=
    Nat.mul_le_mul_right (fee * q128 / supply) heldWithinSupply
  have q128Positive : 0 < q128 := by decide
  calc
    held * (fee * q128 / supply) / q128 ≤
        supply * (fee * q128 / supply) / q128 :=
      Nat.div_le_div_right heldShareBound
    _ = (fee * q128 / supply) * supply / q128 := by rw [Nat.mul_comm]
    _ ≤ (fee * q128) / q128 := Nat.div_le_div_right feePerShareSupplyBound
    _ = fee := Nat.mul_div_cancel fee q128Positive

/-- One inner fee accrual can be passed through and reclassified without exceeding its fee. -/
theorem nestedFeePassThrough_singleAccrual_withinOwed
    (fee innerSupply held outerSupply : Nat)
    (heldWithinInnerSupply : held ≤ innerSupply) :
    ((held * (fee * q128 / innerSupply) / outerSupply) * outerSupply) / q128 ≤ fee := by
  apply nestedFeePassThrough_withinInnerEntitlement
  exact feeAccrual_entitlement_le_fee fee innerSupply held heldWithinInnerSupply

/-- Sum the Q128 fee-per-share increments from accruals encoded as `(supply, holderFee)`. -/
def accruedFeePerShare : List (Nat × Nat) → Nat
  | [] => 0
  | (supply, fee) :: rest => fee * q128 / supply + accruedFeePerShare rest

/-- Sum the holder-fee amounts credited across the same accruals. -/
def accruedFeeTotal : List (Nat × Nat) → Nat
  | [] => 0
  | (_, fee) :: rest => fee + accruedFeeTotal rest

/-- State that a share balance was no larger than supply at every listed accrual. -/
def holderFitsAccruals (held : Nat) : List (Nat × Nat) → Prop
  | [] => True
  | (supply, _) :: rest => held ≤ supply ∧ holderFitsAccruals held rest

/-- Across multiple fee accruals, the holder's aggregate Q128 entitlement is covered by the
    sum of the credited holder fees, even when the pool supply changes between accruals. -/
theorem accruedFees_rawEntitlement_le_total (events : List (Nat × Nat)) :
    ∀ held, holderFitsAccruals held events →
      held * accruedFeePerShare events ≤ q128 * accruedFeeTotal events := by
  induction events with
  | nil =>
      intro held _
      simp [accruedFeePerShare, accruedFeeTotal]
  | cons event rest ih =>
      rcases event with ⟨supply, fee⟩
      intro held h
      simp only [holderFitsAccruals] at h
      rcases h with ⟨heldWithinSupply, restCoverage⟩
      have currentBound : held * (fee * q128 / supply) ≤ fee * q128 := by
        calc
          held * (fee * q128 / supply) ≤ supply * (fee * q128 / supply) :=
            Nat.mul_le_mul_right _ heldWithinSupply
          _ = (fee * q128 / supply) * supply := Nat.mul_comm _ _
          _ ≤ fee * q128 := Nat.div_mul_le_self (fee * q128) supply
      have restBound := ih held restCoverage
      calc
        held * (fee * q128 / supply + accruedFeePerShare rest) =
            held * (fee * q128 / supply) + held * accruedFeePerShare rest := by
          rw [Nat.mul_add]
        _ ≤ fee * q128 + q128 * accruedFeeTotal rest :=
          Nat.add_le_add currentBound restBound
        _ = q128 * (fee + accruedFeeTotal rest) := by
          rw [Nat.mul_add, Nat.mul_comm fee q128]

/-- Flooring the aggregate entitlement to whole tokens also stays within credited fees. -/
theorem accruedFees_entitlement_le_total (events : List (Nat × Nat)) (held : Nat)
    (coverage : holderFitsAccruals held events) :
    held * accruedFeePerShare events / q128 ≤ accruedFeeTotal events := by
  have h := accruedFees_rawEntitlement_le_total events held coverage
  apply Nat.div_le_of_le_mul
  simpa [Nat.mul_comm] using h

/-- A donation adds 70% to the release bucket and 30% to protocol debt. -/
def donate (now amount supply : Nat) (book : TokenBook) : DonationResult :=
  let cut := amount * donationCutBps / bps
  let added := amount - cut
  -- EVM `donate` first releases the amount already due, then blends the new donation
  -- with only the still-held balance when choosing the new release end.
  let book := release now supply book
  let held := book.releaseAmount
  let duration := 24 * 60 * 60
  let oldLeft := book.releaseEnd - now
  let timeLeft :=
    if held == 0 then duration
    else (held * oldLeft + added * duration) / (held + added)
  { book := { book with
      releaseAmount := held + added
      releaseLast := now
      releaseEnd := now + timeLeft }
    protocolOwed := cut }

/-- The on-chain duration update, `left + floor(added * (day-left) / total)`, is the
    same integer-rounded weighted average used by the EVM. -/
theorem donation_duration_equiv (held added left day : Nat)
    (heldPositive : 0 < held) (leftWithinDay : left ≤ day) :
    left + added * (day - left) / (held + added) =
      (held * left + added * day) / (held + added) := by
  have totalPositive : 0 < held + added := by omega
  have daySplit : day = left + (day - left) := by omega
  have numerator : held * left + added * day =
      added * (day - left) + left * (held + added) := by
    rw [daySplit]
    simp [Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.mul_comm]
  rw [numerator, Nat.add_mul_div_right _ _ totalPositive]
  simp [Nat.add_comm]

/-- A valid donation first removes the amount already released from the old bucket, then adds
    the holder portion of the new donation to the remaining bucket. -/
theorem donate_bucket_after_release
    (now amount supply : Nat) (book : TokenBook) (supplyPositive : 0 < supply) :
    (donate now amount supply book).book.releaseAmount =
      book.releaseAmount - due now book +
        (amount - amount * donationCutBps / bps) := by
  have supplyNonzero : supply ≠ 0 := Nat.ne_of_gt supplyPositive
  cases hDue : due now book <;>
    simp [donate, release, hDue, supplyNonzero]

/-- Pro-rata join/exit amounts; `roundUp` selects join rounding. -/
def proRata (balance shares supply : Nat) (roundUp : Bool) : Nat :=
  if supply == 0 then 0
  else if roundUp then joinAmount balance shares supply
  else exitAmount balance shares supply

/-- Amounts required to join for a fixed number of shares, rounded up per token. -/
def joinAmounts (pool : PoolBook) (shares : Nat) : Array Nat :=
  pool.tokens.map fun token => proRata token.stored shares pool.supply true

/-- Amounts returned on exit, rounded down per token. -/
def exitAmounts (pool : PoolBook) (shares : Nat) : Array Nat :=
  pool.tokens.map fun token => proRata token.stored shares pool.supply false

/-- Join mints shares after requiring each caller-supplied maximum to cover its rounded-up
    proportional deposit. -/
def joinPool (pool : PoolBook) (shares : Nat) (maxIn : Array Nat) :
    Option (PoolBook × Array Nat) := do
  if !pool.started || shares == 0 || maxIn.size != pool.tokens.size then none else do
    if shares > maxU128 - pool.supply then none else do
      let amounts := joinAmounts pool shares
      for index in [:amounts.size] do
        if amounts[index]! > maxIn[index]! then none
      let tokens' := pool.tokens.mapIdx fun index token =>
        { token with stored := token.stored + amounts[index]! }
      some ({ pool with supply := pool.supply + shares, tokens := tokens' }, amounts)

/-- Exit burns shares for each reserve rounded down. -/
def exitPool (pool : PoolBook) (shares : Nat) (minOut : Array Nat) :
    Option (PoolBook × Array Nat) := do
  if !pool.started || shares == 0 || shares > pool.supply || minOut.size != pool.tokens.size then
    none
  else do
    let amounts := exitAmounts pool shares
    for index in [:amounts.size] do
      if amounts[index]! < minOut[index]! then none
    let tokens' := pool.tokens.mapIdx fun index token =>
      { token with stored := token.stored - amounts[index]! }
    some ({ pool with supply := pool.supply - shares, tokens := tokens' }, amounts)

/-- Book a priced swap step. `amountIn` includes the fee; the fee is excluded from reserves. -/
def bookSwap
    (pool : PoolBook) (indexIn indexOut amountIn amountOut paidFee : Nat) :
    Option (PoolBook × Nat) := do
  if indexIn == indexOut || indexIn >= pool.tokens.size || indexOut >= pool.tokens.size then
    none
  else if paidFee > amountIn then
    none
  else
    let input := pool.tokens[indexIn]!
    let output := pool.tokens[indexOut]!
    if amountOut > output.stored then none else do
      let feeResult := accrueSwapFee pool.supply paidFee input
      let input' := { feeResult.book with stored := input.stored + amountIn - paidFee }
      let output' := { output with stored := output.stored - amountOut }
      let tokens' := (pool.tokens.set! indexIn input').set! indexOut output'
      some ({ pool with tokens := tokens' }, feeResult.protocolOwed)

/-- Price, enforce the caller's limit and reserve floors, then book one exact-in or exact-out
    weighted swap. The returned amount includes the 15% protocol cut separately from reserves. -/
def swap
    (config : PoolConfig) (pool : PoolBook) (indexIn indexOut amount limit : Nat)
    (exactIn : Bool) : Option (PoolBook × SwapQuote) := do
  if !pool.started || config.tokens.size != pool.tokens.size || indexIn == indexOut ||
      indexIn >= pool.tokens.size || indexOut >= pool.tokens.size then none else do
  let inputConfig := config.tokens[indexIn]!
  let outputConfig := config.tokens[indexOut]!
  let inputBook := pool.tokens[indexIn]!
  let outputBook := pool.tokens[indexOut]!
  if inputBook.stored < minimumRaw inputConfig.scaleExp then none else do
  let quote ← if exactIn then
      quoteExactIn inputConfig outputConfig inputBook.stored outputBook.stored amount
        config.swapFee
    else
      quoteExactOut inputConfig outputConfig inputBook.stored outputBook.stored amount
        config.swapFee
  if (exactIn && quote.amountOut < limit) || (!exactIn && quote.amountIn > limit) then none else do
  if outputBook.stored < quote.amountOut then none else do
  if outputBook.stored - quote.amountOut < minimumRaw outputConfig.scaleExp then none else do
  let (nextPool, _) ← bookSwap pool indexIn indexOut quote.amountIn quote.amountOut quote.paidFee
  some (nextPool, quote)

/-- Settle every fee-token checkpoint against pre-change share balances. -/
def settleAll
    (fps balances : Array Nat) (holders : Array FeeAccount) : Array FeeAccount :=
  holders.mapIdx fun index holder =>
    settle (fps.getD index 0) (balances.getD index 0) holder

/-- Shares carry the same fraction of settled, uncollected fees to a new owner. -/
def movedFees (earned amount balance : Nat) : Nat :=
  earned * amount / balance

/-- Settle both sides against pre-transfer balances, then move fees with ordinary shares.
    Venue entry/exit settles both sides but does not carry fees into or out of the venue. -/
def transferFees
    (feesPerShare amount fromBalance toBalance : Nat)
    (fromFee toFee : FeeAccount)
    (custodial : Bool) : Option (FeeAccount × FeeAccount) := do
  if fromBalance == 0 || amount > fromBalance then none else do
    let fromSettled := settle feesPerShare fromBalance fromFee
    let toSettled := settle feesPerShare toBalance toFee
    let moved := if custodial then 0 else movedFees fromSettled.earned amount fromBalance
    some
      ( { fromSettled with earned := fromSettled.earned - moved }
      , { toSettled with earned := toSettled.earned + moved } )

/-- Custodial transfers settle the parties but do not move earned fees with the shares. -/
theorem transferFees_custodial
    (feesPerShare amount fromBalance toBalance : Nat) (fromFee toFee : FeeAccount)
    (balancePositive : 0 < fromBalance) (amountWithinBalance : amount ≤ fromBalance) :
    transferFees feesPerShare amount fromBalance toBalance fromFee toFee true =
      some (settle feesPerShare fromBalance fromFee, settle feesPerShare toBalance toFee) := by
  simp [transferFees, Nat.ne_of_gt balancePositive, amountWithinBalance]

/-- Move each token's proportional unsettled fees along with shares. The two holder arrays must
    describe the same fee-token order. -/
def transferAll
    (fps : Array Nat) (amount fromBalance toBalance : Nat)
    (fromFees toFees : Array FeeAccount) (custodial : Bool) :
    Option (Array FeeAccount × Array FeeAccount) := do
  if fromBalance == 0 || amount > fromBalance || fromFees.size != toFees.size then none else do
    let mut fromResult := fromFees
    let mut toResult := toFees
    for index in [:fromFees.size] do
      let (fromFee, toFee) ← transferFees (fps.getD index 0) amount fromBalance toBalance
        fromFees[index]! toFees[index]! custodial
      fromResult := fromResult.set! index fromFee
      toResult := toResult.set! index toFee
    some (fromResult, toResult)

/-- Token-2022 invokes Execute after token balances change. Recover the EVM callback's
    pre-transfer balances from the post-transfer values; transfer-fee extensions are unsupported
    for IndexPool shares, so the full transfer amount was credited to the receiver. -/
def hookTransfer
    (feesPerShare amount sourceAfter destinationAfter : Nat)
    (fromFee toFee : FeeAccount) (sameAccount custodial : Bool) :
    Option (FeeAccount × FeeAccount) :=
  if sameAccount || amount == 0 then some (fromFee, toFee)
  else if destinationAfter < amount then none
  else
    transferFees feesPerShare amount (sourceAfter + amount)
      (destinationAfter - amount) fromFee toFee custodial

theorem hookTransfer_sameAccount
    (feesPerShare amount sourceAfter destinationAfter : Nat)
    (fromFee toFee : FeeAccount) (custodial : Bool) :
    hookTransfer feesPerShare amount sourceAfter destinationAfter fromFee toFee true custodial =
      some (fromFee, toFee) := rfl

theorem hookTransfer_zeroAmount
    (feesPerShare sourceAfter destinationAfter : Nat)
    (fromFee toFee : FeeAccount) (custodial : Bool) :
    hookTransfer feesPerShare 0 sourceAfter destinationAfter fromFee toFee false custodial =
      some (fromFee, toFee) := rfl

theorem hookTransfer_distinctAccounts
    (feesPerShare amount sourceAfter destinationAfter : Nat)
    (fromFee toFee : FeeAccount) (custodial : Bool) :
    hookTransfer feesPerShare amount sourceAfter destinationAfter fromFee toFee false custodial =
      if amount == 0 then some (fromFee, toFee)
      else if destinationAfter < amount then none
      else transferFees feesPerShare amount (sourceAfter + amount)
        (destinationAfter - amount) fromFee toFee custodial := rfl

theorem movedFees_le_earned
    (earned amount balance : Nat) (balancePositive : 0 < balance)
    (amountLeBalance : amount ≤ balance) :
    movedFees earned amount balance ≤ earned := by
  unfold movedFees
  have productLe := Nat.mul_le_mul_left earned amountLeBalance
  have dividedLe := Nat.div_le_div_right (c := balance) productLe
  rw [Nat.mul_comm earned balance] at dividedLe
  rw [Nat.mul_div_cancel_left earned balancePositive] at dividedLe
  exact dividedLe

theorem transfer_preserves_settled_earned
    (earned amount balance : Nat) (balancePositive : 0 < balance)
    (amountLeBalance : amount ≤ balance) :
    earned - movedFees earned amount balance + movedFees earned amount balance = earned := by
  exact Nat.sub_add_cancel (movedFees_le_earned earned amount balance balancePositive amountLeBalance)

/-- An ordinary share transfer conserves the two parties' settled, uncollected fees. -/
theorem transferFees_preserves_earned
    (feesPerShare amount fromBalance toBalance : Nat) (fromFee toFee : FeeAccount)
    (balancePositive : 0 < fromBalance) (amountWithinBalance : amount ≤ fromBalance) :
    ∃ nextFrom nextTo,
      transferFees feesPerShare amount fromBalance toBalance fromFee toFee false =
        some (nextFrom, nextTo) ∧
      nextFrom.earned + nextTo.earned =
        (settle feesPerShare fromBalance fromFee).earned +
          (settle feesPerShare toBalance toFee).earned := by
  let fromSettled := settle feesPerShare fromBalance fromFee
  let toSettled := settle feesPerShare toBalance toFee
  let moved := movedFees fromSettled.earned amount fromBalance
  have balanceNonzero : fromBalance ≠ 0 := Nat.ne_of_gt balancePositive
  have movedWithinEarned : moved ≤ fromSettled.earned :=
    movedFees_le_earned fromSettled.earned amount fromBalance balancePositive amountWithinBalance
  refine ⟨{ fromSettled with earned := fromSettled.earned - moved },
    { toSettled with earned := toSettled.earned + moved }, ?_, ?_⟩
  · simp [transferFees, balanceNonzero, amountWithinBalance, fromSettled, toSettled,
      moved]
  · change fromSettled.earned - moved + (toSettled.earned + moved) =
      fromSettled.earned + toSettled.earned
    omega

theorem swap_fee_split (fee : Nat) :
    fee * protocolCutBps / bps + (fee - fee * protocolCutBps / bps) = fee := by
  let cut := fee * protocolCutBps / bps
  have cutLe : cut ≤ fee := by
    apply Nat.div_le_of_le_mul
    calc
      fee * protocolCutBps ≤ fee * bps := Nat.mul_le_mul_left fee (by decide)
      _ = bps * fee := Nat.mul_comm _ _
  change cut + (fee - cut) = fee
  calc
    cut + (fee - cut) = (fee - cut) + cut := Nat.add_comm _ _
    _ = fee := Nat.sub_add_cancel cutLe

end SZRLean.SingletonAccounting
