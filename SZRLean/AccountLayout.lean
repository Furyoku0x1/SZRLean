/-! Version 1 fixed account fields for the IndexPools Solana port. -/

namespace SZRLean.AccountLayout

def version : UInt8 := 1
def maxPoolTokens : Nat := 8
def maxFeeTokens : Nat := 16
def feeTokenRecordSize : Nat := 32
def holderFeeRecordSize : Nat := 40

namespace Global
def versionOffset : Nat := 0
def bumpOffset : Nat := 1
def poolCountOffset : Nat := 8
def managerOffset : Nat := 16
def protocolOffset : Nat := 48
def guardNonceOffset : Nat := 80
def pendingManagerOffset : Nat := 88
def size : Nat := 128
end Global

namespace Pool
def versionOffset : Nat := 0
def startedOffset : Nat := 1
def tokenCountOffset : Nat := 2
def feeCountOffset : Nat := 3
def supplyOffset : Nat := 8
def shareMintOffset : Nat := 16
def authorityOffset : Nat := 48
def feesPerShareOffset : Nat := 80
-- Metadata follows the Q128 fee-per-share region so the transfer-hook offsets remain stable.
def poolIdOffset : Nat := 592
def creatorOffset : Nat := 600
def swapFeeOffset : Nat := 632
def poolBumpOffset : Nat := 640
def authorityBumpOffset : Nat := 641
def shareDecimalsOffset : Nat := 642
def innerPoolCountOffset : Nat := 643
-- Expected Token-2022 share-mint length after its immutable name/symbol metadata is initialized.
def shareMintLenOffset : Nat := 644
def tokenConfigOffset : Nat := 648
def tokenConfigSize : Nat := 248
def tokenMintOffset (index : Nat) : Nat := tokenConfigOffset + index * tokenConfigSize
def tokenProgramOffset (index : Nat) : Nat := tokenMintOffset index + 32
def tokenVaultOffset (index : Nat) : Nat := tokenMintOffset index + 64
def tokenWeightOffset (index : Nat) : Nat := tokenMintOffset index + 96
def tokenDecimalsOffset (index : Nat) : Nat := tokenMintOffset index + 104
def tokenScaleExpOffset (index : Nat) : Nat := tokenMintOffset index + 105
def tokenReserveOffset (index : Nat) : Nat := tokenMintOffset index + 112
def holderFeesOwedOffset (index : Nat) : Nat := tokenMintOffset index + 120
def protocolOwedOffset (index : Nat) : Nat := tokenMintOffset index + 128
-- Timed donation: unreleased holder share, last release timestamp, and release end timestamp.
def donationAmountOffset (index : Nat) : Nat := tokenMintOffset index + 136
def donationLastOffset (index : Nat) : Nat := tokenMintOffset index + 144
def donationEndOffset (index : Nat) : Nat := tokenMintOffset index + 152
def reservedOffset (index : Nat) : Nat := tokenMintOffset index + 160
def outflowWindowOffset (index : Nat) : Nat := tokenMintOffset index + 168
def outflowBalanceOffset (index : Nat) : Nat := tokenMintOffset index + 176
def outflowSupplyOffset (index : Nat) : Nat := tokenMintOffset index + 184
def outflowPreviousBalanceOffset (index : Nat) : Nat := tokenMintOffset index + 192
def outflowPreviousSupplyOffset (index : Nat) : Nat := tokenMintOffset index + 200
-- A tradable share token can identify one depth-one inner pool and map its eight fee slots
-- into this pool's fee-token table. Zero innerPoolKey means an ordinary underlying mint.
def innerPoolKeyOffset (index : Nat) : Nat := tokenMintOffset index + 208
def innerFeeMapOffset (index : Nat) : Nat := tokenMintOffset index + 240
def innerCheckpointsOffset : Nat := tokenConfigOffset + maxFeeTokens * tokenConfigSize
def innerCheckpointOffset (outerIndex innerIndex : Nat) : Nat :=
  innerCheckpointsOffset + (outerIndex * maxPoolTokens + innerIndex) * 32
def hookProgramOffset : Nat := innerCheckpointsOffset + maxPoolTokens * maxPoolTokens * 32
def hookFlagsOffset : Nat := hookProgramOffset + 32
-- Monotonic fee epoch plus the most recent guard session's epoch snapshot.
def feeEpochOffset : Nat := hookFlagsOffset + 8
def guardNonceOffset : Nat := feeEpochOffset + 8
def guardStartEpochOffset : Nat := guardNonceOffset + 8
-- Reserve one token-accounting record per possible fee token. Depth-one nested pools can add
-- underlying fee mints beyond the outer pool's own tradable token list.
def size : Nat := guardStartEpochOffset + 8
def feeOffset (index : Nat) : Nat := feesPerShareOffset + index * feeTokenRecordSize
end Pool

namespace Hook
def keyOffset : Nat := 0
def approvedOffset : Nat := 32
def modeOffset : Nat := 33
def bumpOffset : Nat := 34
def size : Nat := 40
end Hook

namespace Holder
def versionOffset : Nat := 0
def feeCountOffset : Nat := 1
def bumpOffset : Nat := 2
def venueOffset : Nat := 3 -- 1: a venue (its moves carry no fees); 2: an escrow (moves in carry none)
def poolKeyOffset : Nat := 8
def tokenAccountKeyOffset : Nat := 40
def feesOffset : Nat := 72
def size : Nat := feesOffset + maxFeeTokens * holderFeeRecordSize
def feeOffset (index : Nat) : Nat := feesOffset + index * holderFeeRecordSize
def settledAtOffset (index : Nat) : Nat := feeOffset index
def earnedOffset (index : Nat) : Nat := feeOffset index + 32
end Holder

namespace Deferred
def versionOffset : Nat := 0
def bumpOffset : Nat := 1
def ownerOffset : Nat := 8
def mintOffset : Nat := 40
def amountOffset : Nat := 72
def size : Nat := 80
end Deferred

namespace Venue
def ownerKeyOffset : Nat := 0
def isVenueOffset : Nat := 32
def bumpOffset : Nat := 33
def adapterOffset : Nat := 40
def activationSlotOffset : Nat := 72
def stakedOffset : Nat := 34 -- 1: fees go to LeanAMM position stakers (opcodes 25-28)
def size : Nat := 80
end Venue

namespace VenueGuard
def versionOffset : Nat := 0
def bumpOffset : Nat := 1
def poolKeyOffset : Nat := 8
def venueKeyOffset : Nat := 40
def sessionNonceOffset : Nat := 72
def leaveEpochOffset : Nat := 80
def outstandingSharesOffset : Nat := 88
def size : Nat := 96
end VenueGuard

-- One per staked venue, ['stkp', venue share account]. The accumulators sit where a Pool keeps
-- its fees per share, so `settleHolder` settles a Staker record against them unchanged.
namespace StakePool
def versionOffset : Nat := 0
def bumpOffset : Nat := 1
def liquidityOffset : Nat := 8 -- total staked LeanAMM liquidity
def poolKeyOffset : Nat := 16
def venueKeyOffset : Nat := 48
def accOffset : Nat := 80 -- per fee slot: fees per unit of liquidity, Q128, 4 limbs
def ammPoolOffset : Nat := 592
def reservedOffset : Nat := 624 -- per fee slot: venue fees already given to stakers, unclaimed
def size : Nat := 752
end StakePool

-- ['stkr', position]; the Holder layout (fees at 72) plus the position and its liquidity.
namespace Staker
def ownerOffset : Nat := 40
def positionOffset : Nat := 712
def liquidityOffset : Nat := 744
def nftMintOffset : Nat := 752
def size : Nat := 784
end Staker

namespace Adapter
def keyOffset : Nat := 0
def approvedOffset : Nat := 32
def bumpOffset : Nat := 33
def size : Nat := 40
end Adapter

namespace Asset
def versionOffset : Nat := 0
def bumpOffset : Nat := 1
def mintOffset : Nat := 8
def vaultOffset : Nat := 40
def tokenProgramOffset : Nat := 72
def liabilityOffset : Nat := 104
def size : Nat := 112
end Asset

end SZRLean.AccountLayout
