# SZRLean

A Lean 4 port of the SZR `IndexPools` singleton (`IndexPools`, `IndexPoolsAux`, `IndexPoolsState`,
`IndexShare`) for Solana. The program is written in Lean and compiled straight to an sBPF Solana
program by [LeanSVM](https://github.com/aeyakovenko/lean-svm), Anatoly Yakovenko's native Lean →
sBPF compiler (no LLVM, no heap).

## Status

All singleton functionality is ported and tested end to end on a local Solana runtime. It has not
been audited, formally verified against the EVM proofs, or deployed to a cluster.

What the program covers:

- Pool creation and start, join and exit (with deferred payouts), exact-in and exact-out swaps,
  and routes of up to 8 steps that net transfers per mint through shared custody.
- Holder fees, the protocol cut, timed donations, the 70% outflow floor and the u64 share cap.
- Depth-one nested pools: a pool can hold another pool's share, and inner fees pass through.
- Pool hooks (before/after callbacks, including hooks that trade again), venues and adapters.
  Share tokens trade on LeanAMM V2: the hook needs only this program's own accounts (pool, two
  holder records, inner pools), and a LeanAMM vault registers as a venue. The EVM flash guard is
  dropped; the resulting rebate is bounded (see `docs/solana-port.md`).
- Shares are Token-2022 mints whose transfer hook is this same program.
- All 14 EVM events, emitted with `sol_log_data`.

Swap and start pricing match the EVM bit for bit in a differential test against `IndexMath.sol`.

Largest measured costs (limits are 1.4M CU and 64 locked accounts):

| Operation | CU | Accounts |
| --- | ---: | ---: |
| start, max nested pool | 170k | 52 |
| start, 8 tokens | 157–167k | 43 |
| route, 8 steps (70/30 weights) | 174k | 57 |
| swap | 14–27k | 15 |

Transactions wider than ~5 tokens or ~3 route steps must be sent as v0 transactions with an
address lookup table.

A test runs the mainnet LeanAMM V2 program against these shares: pool creation, buys, sells and
withdrawal all pass through the hook, and LPs stake their position NFT to collect the vault's
index fees by liquidity (`client/tests/leanamm.rs`).

Still open: a proof that the Lean program refines the EVM model, a devnet deployment, and an audit.

## Layout

- `SZRLean/Program.lean`: the entrypoint and every instruction handler.
- `SZRLean/TransferHook.lean`: the share mint's Token-2022 transfer hook.
- `SZRLean/BoundedIndexMath.lean`, `SoladyMath.lean`, `U256.lean`: pricing on 256-bit limbs.
- `SZRLean/SingletonAccounting.lean`, `FeeAccounting.lean`, `OutflowAccounting.lean`: the
  accounting model and its Lean proofs.
- `SZRLean/AccountLayout.lean`, `Accounts.lean`, `InstructionSysvar.lean`: account layouts and
  resolution.
- `scripts/`: the build, LeanSVM preparation and EVM differential scripts.
- `patches/`: the LeanSVM patches applied by `prepare-lean-svm.sh`.

The Rust client and test harness (`client/`), the port notes (`docs/`) and the EVM differential
harness (`evm-diff/`) are kept locally and are not in this repository.

## Toolchain

- Lean 4 `leanprover/lean4:v4.36.0`, with LeanSVM pinned in `lakefile.toml`.
- `scripts/prepare-lean-svm.sh` adds the `sol_try_find_program_address` and `sol_log_data`
  intrinsics to LeanSVM. Run it after `lake update` and before building.
- Rust, for the client and tests, and Foundry, for the EVM differential.

## Build

```sh
lake update
./scripts/prepare-lean-svm.sh
./scripts/build-so.sh        # lake build, then LeanSVM → build/szr_index_pools.so
```

## Test

The tests load the compiled `.so` into LiteSVM, the in-process Solana runtime that LeanSVM's own
benchmarks use. They run against the real SPL Token, Token-2022 and Associated Token programs.

```sh
cd client && cargo test --release --tests   # full suite
SEED=7 STEPS=2000 cargo test --release --test fuzz random   # one long randomized run
cd .. && ./scripts/diff-math.sh 1 2 3        # pricing vs the EVM (needs ~/SZR and forge)
```

The suite covers the lifecycle, nested pools, routes, hooks, venues, LeanAMM V2, limits and the
EVM differential. It also includes two edge-case tests:

- **Randomized sequences** (`fuzz::random_sequences_keep_invariants`).
  - Runs long random mixes of every user operation over pools that share custody. The pools include
    0- and 18-decimal tokens, 1%/99% weights and the minimum and maximum fees, and amounts lean
    toward edge values.
  - After every step it checks that:
    - tokens are conserved;
    - each vault exactly equals its booked liability;
    - each swap pays exactly its quote;
    - operations that must work, such as claims, succeed;
    - the program never crashes.
  - Seeds 1–300 at 500 steps pass.
- **Account substitution** (`fuzz::account_substitution_is_refused`). Every account of 15 user
  instructions is swapped for each of ~160 decoys, about 51k variants. All are refused except
  positions that are free by design.
