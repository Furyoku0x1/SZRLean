# SZRLean

Lean 4 / LeanSVM port of the SZR `IndexPools` singleton for Solana.

The goal is a Solana port of the current `IndexPools` singleton, with per-pool custody,
claimable fee ownership, nested pools, venue accounting, and Token-2022 transfer-hook shares.
The repository contains a Lean reference model, a Token-2022 transfer-hook handler, and
on-chain singleton/pool initialization with start, per-token-account fee registration, pro-rata
add/remove liquidity, holder/protocol fee payouts, donations, deferred exits, single-step swaps, and
a bounded multi-step swap path. Add liquidity, remove liquidity, single swaps, and routed swaps are all
part of the implemented pool lifecycle. Pool creation records depth-one inner-pool fee mappings and their
count. The hook, pool start, liquidity, and fee-claim handlers synchronize inner pools, advance
per-edge fee checkpoints, and reclassify accrued obligations before payout. The Lean project and
LeanSVM sBPF build both succeed. Start, add-liquidity, and immediate remove-liquidity now forward
nested share holder, venue, guard, Instructions sysvar, validation, and hook-program accounts
through Token-2022 CPIs. These
holder records must exist for both endpoints, including the Global custody account. Single-step
swaps, nested-share fee claims, donations, and protocol payouts also forward hook accounts.
Deferred exits are limited to ordinary mints and accumulate in a wallet-and-mint PDA across pools.
Multi-step routes pass one hook bundle per distinct nested share mint and settle those transfers
after netting. Adapter approval, venue registration, venue fee collection, and routing inactive
venue fees to protocol are implemented. Start-pool validation now evaluates the EVM's rounded
Solady `powDown` factors and `mulWad` accumulation, then compares the equivalent supply threshold
with 256-bit cross-products. Venue transfers use a
transaction guard session and per-pool,
per-venue outstanding-share records. Swap pricing now uses a Solady 256-bit `lnWad`/`expWad`/
`powWad` port; quotes are bit-exact against the EVM in the differential test. Approved
pool-level callbacks now run around both single swaps and routes using adjacent top-level hook
instructions, allowing hooks to make nested pool calls.
Pool start, add/remove liquidity, each executed swap or route step, holder and venue fee claims,
donations, protocol payouts, and venue-fee reclassification to protocol emit versioned
`sol_log_data` records. Pool creation, adapter approvals, hook approvals, venue registration, and
venue adapter changes also emit records.
A Rust PDA helper covers the Global, Pool, authority, dead-share, holder, deferred, asset, venue,
adapter, and transfer-hook validation addresses. The Rust client builds share mints with TransferHook, MetadataPointer, and TokenMetadata extensions.
It decodes canonical share-mint name and symbol metadata, encodes opcode payloads, and assembles
account metas for opcodes 0–24, including manager handoff, swap quotes, and venue guard instructions. The Rust client also resolves the
expanded transfer-hook and route account bundles used by swaps, liquidity changes, claims, and
donations.

## Toolchain

- Lean 4: `leanprover/lean4:v4.36.0`
- LeanSVM: pinned in `lakefile.toml`
- `scripts/prepare-lean-svm.sh` adds LeanSVM's `sol_try_find_program_address` and `sol_log_data`
  intrinsics with executable models, used for canonical PDA checks and structured state events.
  Run it after `lake update` and before building.
- Rust (for the client and the LiteSVM test harness) and Foundry (for the EVM differential).

## Build

```sh
lake update
./scripts/prepare-lean-svm.sh
lake build
./scripts/build-so.sh                 # build/szr_index_pools.so
cd client && cargo test --tests       # LiteSVM runtime tests against the .so
cd .. && ./scripts/diff-math.sh 1 2 3 # swap quotes vs the EVM IndexMath.sol (needs ~/SZR, forge)
```

The runtime suite, measured limits, operational requirements and fixed bugs are listed in
[the port status](docs/solana-port.md#verification-status).

## PDA client helper

The Rust helper in `client/` derives the Global, Pool, authority, holder, deferred, asset, venue, adapter,
and TransferHook validation PDAs using the seed layouts checked by the Lean program. For example:

```sh
cargo run --manifest-path client/Cargo.toml -- <PROGRAM_ID> pool <POOL_ID>
cargo run --manifest-path client/Cargo.toml -- <PROGRAM_ID> authority <POOL_PDA>
cargo run --manifest-path client/Cargo.toml -- <PROGRAM_ID> deferred <OWNER_PUBKEY> <MINT_PUBKEY>
```

It prints the address and bump. The library also derives associated token addresses when given the
Associated Token Program ID and the selected Token Program ID.

`client::ix` provides payload encoders, and `client::instruction` assembles account metas for the
singleton lifecycle, add/remove liquidity, swaps and routes, fee claims, donations, hook metadata,
and venue administration. It also decodes swap and liquidity event logs with
`parse_pool_event_log` or raw event bytes with `parse_pool_event_payload`. `create_share_mint`
returns four ordered System Program and Token-2022
instructions to allocate the mint and initialize its TransferHook, MetadataPointer, and 18-decimal
mint extensions. Opcode 1 then initializes the share name and symbol through Token-2022. The caller
still composes and signs the transaction; required accounts and ordering are documented in the
instruction ABI.

See [the Solana port status](docs/solana-port.md), [account layout](docs/account-layout.md), and
[instruction ABI](docs/instruction-abi.md) for the parity checklist and current interface.
