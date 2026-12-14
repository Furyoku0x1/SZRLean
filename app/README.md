# IndexPools web app

A browser frontend for the IndexPools Solana program (`build/szr_index_pools.so`). It covers launching, discovering and trading pools, liquidity, fees, the portfolio, and LeanAMM V2 venues and staking.

## Stack and why

- **`wasm/`** is a small Rust crate that compiles `client/` (the instruction builders, PDAs, decoders, `quote.rs` and `fees.rs`) to WebAssembly. It exports one function: JSON goes in, and instructions or decoded accounts come out. The bytes come from the same Rust builders the LiteSVM tests use, so there is no TypeScript port to drift. Its account resolution mirrors `client/tests/common/mod.rs`. It uses no wasm-bindgen: `spl-transfer-hook-interface` pulls in zk-sdk's wasm-bindgen imports, which are never called, so `src/szr.ts` stubs them.
- **`src/`** uses TypeScript and `@solana/web3.js` 1.x, with no UI framework:
  - `flows.ts` holds every action: it fetches accounts, creates any missing token accounts and holder records, and sends.
  - `chain.ts` signs and sends. A flow's prerequisite transactions (token accounts, holder records, a fresh share mint) and its main transaction are signed in one wallet prompt, then sent in order. A transaction that does not fit in 1232 bytes goes out as v0 with a fresh address lookup table: 8-token pools, wide joins, and routes with more than about 3 steps. Those take two prompts: the prerequisites with the table setup, then the main transaction.
  - `wallets.ts` connects Wallet Standard wallets (Phantom, Solflare, Backpack and any other extension that registers `solana:signTransaction`) through `@wallet-standard/app`. Local keypairs, such as a fresh share mint or the co-signing adapter of opcode 15, sign first. The wallet then signs, and a wallet that changes an already co-signed transaction is refused.
  - `main.ts` is the UI, which calls `flows.ts`.
- **Vite** serves and builds the app.

`client/` is gitignored but is a path dependency of `wasm/`. Rebuild the wasm (`npm run wasm`) after the client or the ABI changes.

## Run it locally

Requires Rust with the `wasm32-unknown-unknown` target, Node 22.18+ (it runs `.ts` scripts directly), and the Solana CLI (`solana-test-validator`).

```bash
cd app && npm install
```

```bash
npm run wasm
```

```bash
npm run localnet
```

```bash
npm run dev
```

`npm run localnet` does the following:

- Starts a fresh `solana-test-validator` in the background, with its ledger and keys in `app/.localnet/`.
- Deploys IndexPools under a ground program id. The id must make the Global PDA off-curve at bump 255.
- Loads LeanAMM V2 at its mainnet id, from `client/tests/programs/lean_amm_v2.so`, and a no-op pool hook from `client/tests/fixtures/noop.so`.
- Runs opcode 0 and approves the hook.
- Creates 8 test mints (classic and Token-2022) and writes `public/localnet.json`, which the app reads.

To stop the validator:

```bash
npm run localnet -- stop
```

Open http://localhost:5173 and use **New key** (top right) for a burner wallet stored in localStorage. Use **Airdrop** for SOL. To get test tokens, run:

```bash
npm run localnet -- fund <address>
```

**Admin actions:** approving adapters and hooks, and changing a venue adapter, need the manager key. Use **Import** and paste `app/.localnet/manager.json`. Keys live in localStorage, so use this on localnet only. When an instruction needs a second signer (opcode 15: manager plus the new adapter), every key imported into the browser can co-sign, whichever wallet pays.

## Connect a wallet

Installed wallet extensions that support the Wallet Standard (Phantom, Solflare, Backpack, ...) appear by name in the wallet menu at the top right. Pick one to connect; the app reconnects it silently on the next visit. Every action then signs through the wallet's `solana:signTransaction`, including v0 transactions with lookup tables. Dev keys (**New key**, **Import**) stay in the same menu and are what `npm run e2e` uses.

Point the wallet at the same cluster as the app. A wallet that cannot sign v0 transactions is refused for wide transactions with a clear error.

## Use devnet (or another RPC)

Nothing is deployed yet. To try devnet:

1. Deploy `build/szr_index_pools.so` with a program id whose Global PDA is off-curve at bump 255; `npm run localnet` shows how to grind one. Then run opcode 0 as the upgrade authority (`initialize` in `src/flows.ts`).
2. Choose **devnet** in the cluster menu at the top right (or **custom**, then set the RPC URL on the Admin page).
3. On the Admin page, enter the program id and save.
4. Connect a wallet set to devnet. **Airdrop** requests devnet SOL, which is rate-limited.

Devnet has no test mints, so launch pools with your own token mints. LeanAMM V2 flows need LeanAMM V2 deployed on that cluster at `E7t84KhzNoYonT5UmzYKPVvW3WJKazj2Q34A1fhiCDJs`.

## Demonstration: `npm run e2e`

`WALLET=standard npm run e2e` runs the same flows signing through the Wallet Standard path instead of dev keys. `src/mockWallet.ts` is a keypair-backed wallet with the standard features; it connects through `connectStandard` and signs serialized bytes through `solana:signTransaction`, the code path a real extension uses. All 59 steps passed this way too, in 63 wallet prompts.

With the localnet running, `npm run e2e` drives every flow through the same `flows.ts` functions the buttons call, against the real validator. It checks balances and state after each step and exits non-zero on the first failure. The last run passed all 59 steps:

- **Launch:** five pools — plain, a second one for routing, one with the no-op pool hook, one nested (an AB share plus BONK), and an 8-token pool. Each goes through share mint + opcode 1, opcode 12, opcode 3 and opcode 2.
- **Discovery:** `getProgramAccounts` with share metadata.
- **Trading:**
  - The opcode 21 quote (simulated) equals the wasm `quote.rs`.
  - Exact-in and exact-out swaps, and a swap on the hooked pool with its before and after callbacks.
  - A 4-step chained route through the hooked pool (v0 + lookup table), a swap into a nested share, a 2-step route ending in a nested share, and a swap on the 8-token pool.
- **Liquidity:** join, exit, an exit with USDC deferred, claiming the deferred USDC, a wide join on the 8-token pool, and a join and an exit on the nested pool.
- **Fees:**
  - The portfolio's claimable fees, a claim of both tokens in one transaction, and a nested pool's inner-pool fee slots.
  - Donate, pay protocol (ordinary and nested share), and a share transfer with the hook accounts.
- **LeanAMM V2:**
  - The manager approves adapters (13), and a LeanAMM share vault is registered as a venue (14) before a real LeanAMM `CreatePool` funds it.
  - The adapter collects venue fees (16), and the venue is moved to adapter 2 with a co-signer (15).
  - Staking is opened (25), a position NFT is staked (26), the portfolio shows it, and the staked fees are claimed (28) before unstaking (27).
  - A second venue's adapter is revoked, and its fees are routed to protocol (17).

The browser UI was also clicked through on a localnet: launch (all three steps), swap, join, an exit with a deferred token and its portfolio claim, a 4-step route through the hooked pool (v0 + lookup table), a portfolio fee claim, and the venues and admin pages. The staking buttons were not clicked in the UI; their flows are covered by the e2e.

## Notes

- **Wallet testing:** in the browser, open http://localhost:5173/?mockwallet (dev server only) to register the mock wallet. `getWallets()` detects it like an extension, and it signs for real on localnet. A pool launch (with the partially signed share mint), its start, a swap and a 4-step v0 route with a lookup table were all clicked through with it. **Not tested:** a real extension (Phantom, Solflare or Backpack) signing, because no extension can be installed in this environment. Specifically untested: their connect prompt, whether they accept a transaction another key already signed without altering it (the app refuses if they alter it), batch signing several transactions in one prompt, and their `solana:localnet` chain handling.

- Staked claimable amounts in the portfolio are as of the venue's last harvest (any stake, unstake or claim), so every claimable fee token has a Claim button; the claim harvests first and pays the up-to-date amount.
- Callbacks on hooked pools are sent with zero extra accounts. Hooks that need extra accounts need a field for them.
- Each wide transaction creates its own lookup table. Caching one per pool would save the extra transactions.
- Nested-share fee slots cannot be claimed by stakers yet (a program limit), so the UI hides them.
