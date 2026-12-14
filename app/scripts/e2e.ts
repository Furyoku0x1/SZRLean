// npm run e2e: every app flow against the running localnet (npm run localnet first), through the
// same src/flows.ts functions the UI buttons call. Fails loudly on the first broken flow.
import { Keypair, PublicKey, SystemProgram, TransactionInstruction } from '@solana/web3.js';
import { Buffer } from 'buffer';
import { send, tokenAmount } from '../src/chain.ts';
import * as F from '../src/flows.ts';
import { szr } from '../src/szr.ts';
import { airdrop, config, ctxFor, fund, keypair, loadWasm } from './lib.ts';
import { mockWallet } from '../src/mockWallet.ts';
import { connectStandard } from '../src/wallets.ts';

await loadWasm();
const cfg = config();
const ONE = F.WAD; // 1 share (18 decimals)
const mint = (s: string) => cfg.mints.find(m => m.symbol === s)!;
const units = (s: string, n: bigint) => n * 10n ** BigInt(mint(s).decimals);
const results: [string, string][] = [];
async function step<T>(name: string, f: () => Promise<T>): Promise<T> {
  try {
    const out = await f();
    const sig = (out as any)?.signature ?? (Array.isArray(out) ? (out as any).at(-1)?.signature : '') ?? '';
    const alt = (out as any)?.lookupTable ? ' (v0 + lookup table)' : '';
    results.push([name, `${sig ? String(sig).slice(0, 16) + '…' : 'ok'}${alt}`]);
    console.log(`✓ ${name}${alt}`);
    return out;
  } catch (e) {
    console.error(`✗ ${name}\n${(e as Error).message}`);
    process.exit(1);
  }
}
function check(ok: boolean, what: string) {
  if (!ok) { console.error(`✗ check failed: ${what}`); process.exit(1); }
}
const balance = async (ctx: F.Ctx, owner: PublicKey, m: string, tp: string) => tokenAmount((await ctx.conn.getAccountInfo(F.ata(owner, m, tp)))?.data);

const manager = keypair('manager', false);
const [alice, bob, carol, ad, ad2] = Array.from({ length: 5 }, () => Keypair.generate());
for (const k of [alice, bob, carol, ad, ad2]) await fund(k.publicKey);
// WALLET=standard signs every flow through the Wallet Standard path real wallets use
// (src/wallets.ts over src/mockWallet.ts: connect, then solana:signTransaction on bytes).
const STANDARD = process.env.WALLET === 'standard';
const mocks: { prompts: number }[] = [];
async function walletCtx(kp: Keypair): Promise<F.Ctx> {
  if (!STANDARD) return ctxFor(kp);
  const w = mockWallet(kp);
  mocks.push(w);
  return { ...ctxFor(kp), wallet: await connectStandard(w, 'solana:localnet') };
}
const [M, A, B, C, AD, AD2] = await Promise.all([manager, alice, bob, carol, ad, ad2].map(walletCtx));
console.log(STANDARD ? 'signing through the Wallet Standard mock wallet' : 'signing with dev keypairs (WALLET=standard for the wallet path)');

// ---------------------------------------------------------------- launch
async function launch(ctx: F.Ctx, name: string, tokens: F.LaunchToken[], amounts: Record<string, bigint>, shares = ONE, hookProgram?: string) {
  const { pool } = await step(`launch ${name}: create share mint + pool (opcode 1)`, () =>
    F.createPool(ctx, { tokens, swapFee: 3_000_000_000_000_000n, hookProgram, name: `${name} Index`, symbol: name }).then(r => ({ ...r, ...r.sent.at(-1)! })));
  let p = await F.getPool(ctx, pool);
  await step(`launch ${name}: transfer-hook metadata (opcode 12)`, () => F.initHookMeta(ctx, p));
  await step(`launch ${name}: register holder records (opcode 3)`, () => F.registerLaunchHolders(ctx, p));
  await step(`launch ${name}: start with the initial deposit (opcode 2)`, () => F.startPool(ctx, p, shares, p.view.tokens.map(t => amounts[t.mint])));
  p = await F.getPool(ctx, pool);
  check(p.view.started && BigInt(p.view.supply) === shares, `${name} started with ${shares} shares`);
  return p;
}
const W2 = F.WAD / 2n;
let p1 = await launch(A, 'AB', [{ mint: mint('USDC').mint, weight: W2 }, { mint: mint('JUP').mint, weight: W2 }],
  { [mint('USDC').mint]: units('USDC', 10_000n), [mint('JUP').mint]: units('JUP', 10_000n) });
let p2 = await launch(A, 'BC', [{ mint: mint('JUP').mint, weight: W2 }, { mint: mint('WSOL').mint, weight: W2 }],
  { [mint('JUP').mint]: units('JUP', 10_000n), [mint('WSOL').mint]: units('WSOL', 10_000n) });
let hp = await launch(A, 'HOOK', [{ mint: mint('WSOL').mint, weight: W2 }, { mint: mint('USDC').mint, weight: W2 }],
  { [mint('WSOL').mint]: units('WSOL', 10_000n), [mint('USDC').mint]: units('USDC', 10_000n) }, ONE, cfg.noopHook);
check(hp.view.hookProgram === cfg.noopHook && hp.view.hookFlags === 3, 'hooked pool records the hook and both callbacks');
let np = await launch(A, 'NEST', [{ mint: p1.view.shareMint, weight: W2, innerPool: p1.view.address }, { mint: mint('BONK').mint, weight: W2 }],
  { [p1.view.shareMint]: ONE / 10n, [mint('BONK').mint]: units('BONK', 10_000n) });
check(np.view.innerPools[0] === p1.view.address && (np.view.feeTokens?.length ?? 0) === 4, 'nested pool maps AB as inner pool: 4 fee slots (AB share, BONK, USDC, JUP)');
const eight = cfg.mints.map(m => ({ mint: m.mint, weight: F.WAD / 8n }));
let wp = await launch(A, 'ALL8', eight, Object.fromEntries(cfg.mints.map(m => [m.mint, units(m.symbol, 1_000n)])));

// ---------------------------------------------------------------- discovery
const pools = await step('discovery: list pools (getProgramAccounts)', async () => {
  const all = await F.listPools(B);
  check([p1, p2, hp, np, wp].every(x => all.some(p => p.view.address === x.view.address && p.symbol)), 'the five new pools are listed with share metadata');
  return all;
});

// ---------------------------------------------------------------- trading
const iU = p1.view.tokens.findIndex(t => t.mint === mint('USDC').mint), iJ = 1 - iU;
await step('quote: opcode 21 simulated == client/src/quote.rs', async () => {
  const onchain = await F.quote(B, p1, iU, iJ, true, units('USDC', 100n));
  const t = BigInt((await B.conn.getBlockTime(await B.conn.getSlot()))!);
  const off = F.quoteOffline(B, p1, iU, iJ, true, units('USDC', 100n), t)!;
  check(onchain.amountOut === off.amountOut && onchain.amountOut > 0n, `quotes agree (${onchain.amountOut} vs ${off.amountOut})`);
});
await step('swap exact in (opcode 8)', async () => {
  const before = await balance(B, bob.publicKey, mint('JUP').mint, mint('JUP').tokenProgram);
  const r = await F.swap(B, p1, iU, iJ, true, units('USDC', 100n));
  check((await balance(B, bob.publicKey, mint('JUP').mint, mint('JUP').tokenProgram)) - before === r.quote.amountOut, 'received the quoted output');
  return r;
});
p1 = await F.getPool(B, p1.view.address);
await step('swap exact out (opcode 8)', async () => {
  const before = await balance(B, bob.publicKey, mint('USDC').mint, mint('USDC').tokenProgram);
  const r = await F.swap(B, p1, iJ, iU, false, units('USDC', 50n));
  check((await balance(B, bob.publicKey, mint('USDC').mint, mint('USDC').tokenProgram)) - before === units('USDC', 50n), 'received the exact output');
  return r;
});
await step('swap on a hooked pool (before/after callbacks around opcode 8)', () =>
  F.swap(B, hp, hp.view.tokens.findIndex(t => t.mint === mint('USDC').mint), hp.view.tokens.findIndex(t => t.mint === mint('WSOL').mint), true, units('USDC', 10n)));
hp = await F.getPool(B, hp.view.address);
p1 = await F.getPool(B, p1.view.address);
p2 = await F.getPool(B, p2.view.address);
const bobShare = (p: F.Pool) => balance(B, bob.publicKey, p.view.shareMint, F.TOKEN_2022.toBase58());
const idx = (p: F.Pool, s: string) => p.view.tokens.findIndex(t => t.mint === mint(s).mint);
await step('route, 4 steps incl. a hooked pool, chained (opcode 11, wide)', async () => {
  const before = await balance(B, bob.publicKey, mint('BONK').mint, mint('BONK').tokenProgram);
  const r = await F.route(B, [
    { pool: p1, i: idx(p1, 'USDC'), o: idx(p1, 'JUP'), exactIn: true, amount: units('USDC', 20n) },
    { pool: p2, i: idx(p2, 'JUP'), o: idx(p2, 'WSOL'), exactIn: true, amount: 'max' },
    { pool: hp, i: idx(hp, 'WSOL'), o: idx(hp, 'USDC'), exactIn: true, amount: 'max' },
    { pool: wp, i: idx(wp, 'USDC'), o: idx(wp, 'BONK'), exactIn: true, amount: 'max' },
  ]);
  check((await balance(B, bob.publicKey, mint('BONK').mint, mint('BONK').tokenProgram)) - before === r.quotes[3].amountOut, 'route paid the quoted BONK');
  check(!!r.lookupTable, 'wide route used a lookup table');
  return r;
});
await step('swap into a nested share (BONK -> AB share on NEST, hook accounts)', async () => {
  const r = await F.swap(B, np, idx(np, 'BONK'), np.view.tokens.findIndex(t => t.innerPool), true, units('BONK', 50n));
  check((await balance(B, bob.publicKey, p1.view.shareMint, F.TOKEN_2022.toBase58())) === r.quote.amountOut, 'bob holds AB shares');
  return r;
});
wp = await F.getPool(B, wp.view.address);
np = await F.getPool(B, np.view.address);
await step('route ending in a nested share: USDC->BONK on ALL8, BONK->AB share on NEST (opcode 11)', async () => {
  const s0 = await bobShare(p1);
  const r = await F.route(B, [
    { pool: wp, i: idx(wp, 'USDC'), o: idx(wp, 'BONK'), exactIn: true, amount: units('USDC', 5n) },
    { pool: np, i: idx(np, 'BONK'), o: np.view.tokens.findIndex(t => t.innerPool), exactIn: true, amount: 'max' },
  ]);
  check((await bobShare(p1)) - s0 === r.quotes[1].amountOut, 'route paid the quoted AB shares');
  return r;
});
np = await F.getPool(B, np.view.address);
await step('join a nested pool (AB shares in, hook accounts)', () => F.join(B, np, ONE / 1000n));
np = await F.getPool(B, np.view.address);
await step('exit a nested pool (AB shares out, hook accounts)', async () => {
  const s0 = await bobShare(p1);
  const r = await F.exit(B, np, ONE / 2000n);
  check((await bobShare(p1)) > s0, 'AB shares paid out');
  return r;
});
await step('swap on the 8-token pool (wide pool accounts)', () => F.swap(B, wp, idx(wp, 'JTO'), idx(wp, 'RAY'), true, units('JTO', 5n)));

// ---------------------------------------------------------------- liquidity
p1 = await F.getPool(B, p1.view.address);
const before = await bobShare(p1);
await step('join (opcode 4)', () => F.join(B, p1, ONE / 100n));
check((await bobShare(p1)) === before + ONE / 100n, 'joined 0.01 share');
p1 = await F.getPool(B, p1.view.address);
await step('exit (opcode 5)', () => F.exit(B, p1, ONE / 400n));
p1 = await F.getPool(B, p1.view.address);
await step('exit with USDC deferred (opcode 5, defer mask)', () => F.exit(B, p1, ONE / 400n, 1 << idx(p1, 'USDC')));
const pf = await F.portfolio(B);
check(pf.deferred.some(d => d.mint === mint('USDC').mint && d.amount > 0n), 'portfolio shows deferred USDC');
await step('claim deferred (opcode 10)', async () => {
  const b0 = await balance(B, bob.publicKey, mint('USDC').mint, mint('USDC').tokenProgram);
  const r = await F.claimDeferred(B, mint('USDC').mint, mint('USDC').tokenProgram);
  check((await balance(B, bob.publicKey, mint('USDC').mint, mint('USDC').tokenProgram)) > b0, 'deferred USDC paid');
  return r;
});
await step('join the 8-token pool (opcode 4, wide)', async () => {
  wp = await F.getPool(B, wp.view.address);
  const r = await F.join(B, wp, ONE / 1000n);
  check(!!r.lookupTable, 'used a lookup table');
  return r;
});

// ---------------------------------------------------------------- fees, donations, transfers
p1 = await F.getPool(A, p1.view.address);
await step('portfolio: claimable holder fees', async () => {
  const h = (await F.portfolio(A)).holdings.find(x => x.pool.view.address === p1.view.address)!;
  check(!!h.earned && BigInt(h.earned[iU]) > 0n, 'alice earned USDC fees on AB');
});
await step('claim holder fees, both tokens in one tx (opcode 6)', async () => {
  const b0 = await balance(A, alice.publicKey, mint('USDC').mint, mint('USDC').tokenProgram);
  const r = await F.claimFees(A, p1, [0, 1]);
  check((await balance(A, alice.publicKey, mint('USDC').mint, mint('USDC').tokenProgram)) > b0, 'USDC fees paid');
  return r;
});
np = await F.getPool(A, np.view.address);
await step('claim nested fees: AB share and AB inner-pool fee slots (opcode 6)', async () => {
  const slots = np.view.feeTokens!.map((_, i) => i);
  return F.claimFees(A, np, slots);
});
await step('donate (opcode 9)', () => F.donate(B, p1, iU, units('USDC', 10n)));
p1 = await F.getPool(B, p1.view.address);
await step('pay protocol (opcode 7)', async () => {
  const b0 = await balance(B, new PublicKey(cfg.protocol), mint('USDC').mint, mint('USDC').tokenProgram);
  const r = await F.payProtocol(B, p1, iU);
  check((await balance(B, new PublicKey(cfg.protocol), mint('USDC').mint, mint('USDC').tokenProgram)) > b0, 'protocol paid');
  return r;
});
np = await F.getPool(B, np.view.address);
await step('pay protocol in a nested share (hook accounts)', () => F.payProtocol(B, np, np.view.tokens.findIndex(t => t.innerPool)));
await step('transfer shares with the hook accounts (Token-2022 TransferChecked)', async () => {
  const r = await F.transferShares(A, p1, carol.publicKey.toBase58(), ONE / 50n);
  check((await balance(A, carol.publicKey, p1.view.shareMint, F.TOKEN_2022.toBase58())) === ONE / 50n, 'carol received shares');
  return r;
});

// ---------------------------------------------------------------- LeanAMM V2 venue + staking
await step('manager approves adapters (opcode 13)', async () => {
  await F.setAdapter(M, ad.publicKey.toBase58(), true);
  return F.setAdapter(M, ad2.publicKey.toBase58(), true);
});
p1 = await F.getPool(A, p1.view.address);
const ammPool = Keypair.generate();
const vault = F.leanAmmVault(p1, ammPool.publicKey.toBase58());
const venue = await step('register the LeanAMM share vault as a venue (opcode 14)', () => F.registerVenue(AD, p1, vault.authority.toBase58()));
check(venue.venueShareAccount === vault.vault.toBase58(), 'venue is the LeanAMM vault');
const position = Keypair.generate(), nft = Keypair.generate();
await step('LeanAMM V2 CreatePool: AB share / WSOL, funded by alice (setup, not an app flow)', () => leanAmmCreate(A, alice, p1, ammPool, position, nft));
check((await F.listVenues(B)).some(v => v.owner === vault.vault.toBase58() && v.pool === p1.view.address), 'venue listed with its pool');
await step('swap on AB so the venue earns', () => F.swap(B, p1, iU, iJ, true, units('USDC', 200n)));
p1 = await F.getPool(AD, p1.view.address);
await step('adapter collects venue fees (opcode 16)', async () => {
  const b0 = await balance(AD, ad.publicKey, mint('USDC').mint, mint('USDC').tokenProgram);
  const r = await F.claimVenueFees(AD, p1, vault.vault.toBase58(), iU);
  check((await balance(AD, ad.publicKey, mint('USDC').mint, mint('USDC').tokenProgram)) > b0, 'adapter paid');
  return r;
});
await step('manager moves the venue to adapter 2, co-signed (opcode 15)', () =>
  F.setVenueAdapter({ ...M, cosigners: [ad2] }, vault.vault.toBase58(), ad2.publicKey.toBase58()));
await step('adapter 2 opens staking (opcode 25)', () => F.initStaking(AD2, p1, vault.vault.toBase58(), ammPool.publicKey.toBase58()));
await step('alice stakes her LeanAMM position NFT (opcode 26)', () => F.stake(A, p1, vault.vault.toBase58(), ammPool.publicKey.toBase58(), position.publicKey.toBase58()));
await step('swap on AB so stakers earn', () => F.swap(B, p1, iU, iJ, true, units('USDC', 200n)));
p1 = await F.getPool(A, p1.view.address);
await step('portfolio shows the staked position', async () => {
  const s = (await F.portfolio(A)).staked;
  check(s.length === 1 && s[0].staked && s[0].venueShareAccount === vault.vault.toBase58(), 'one staked position');
});
await step('alice claims staked fees (opcode 28)', async () => {
  const b0 = await balance(A, alice.publicKey, mint('USDC').mint, mint('USDC').tokenProgram);
  const r = await F.claimStaked(A, p1, vault.vault.toBase58(), ammPool.publicKey.toBase58(), position.publicKey.toBase58(), iU);
  check((await balance(A, alice.publicKey, mint('USDC').mint, mint('USDC').tokenProgram)) > b0, 'staker paid');
  return r;
});
await step('alice unstakes, NFT returned (opcode 27)', async () => {
  const r = await F.unstake(A, p1, vault.vault.toBase58(), ammPool.publicKey.toBase58(), position.publicKey.toBase58(), nft.publicKey.toBase58());
  check((await balance(A, alice.publicKey, nft.publicKey.toBase58(), F.TOKEN.toBase58())) === 1n, 'NFT back');
  return r;
});
// Opcode 17: a second venue whose adapter is revoked; its fees become protocol debt.
const v2 = await step('register a fresh empty share account as venue 2 (opcode 14)', () => F.registerVenue(AD2, p1, Keypair.generate().publicKey.toBase58()));
await step('shares into venue 2, then a swap so it earns', async () => {
  await send(A.conn, A.wallet, F_shareTo(p1, v2.venueShareAccount, ONE / 100n));
  return F.swap(B, p1, iU, iJ, true, units('USDC', 200n));
});
await step('manager revokes adapter 2 (opcode 13)', () => F.setAdapter(M, ad2.publicKey.toBase58(), false));
p1 = await F.getPool(B, p1.view.address);
await step('route revoked venue fees to protocol (opcode 17)', async () => {
  const owed0 = BigInt(p1.view.tokens[iU].protocolOwed);
  const r = await F.venueFeesToProtocol(B, p1, v2.venueShareAccount, iU);
  check(BigInt((await F.getPool(B, p1.view.address)).view.tokens[iU].protocolOwed) > owed0, 'protocol debt grew');
  return r;
});

console.log(`\n${results.length} flows passed against ${cfg.rpc} (program ${cfg.program})`);
if (STANDARD) console.log(`${mocks.reduce((n, m) => n + m.prompts, 0)} wallet prompts (solana:signTransaction calls)`);
console.table(results.map(([flow, tx]) => ({ flow, tx })));
process.exit(0);

// ---------------------------------------------------------------- helpers

/** A share transfer to an arbitrary token account (the venue), built by the wasm share-transfer op. */
function F_shareTo(p: F.Pool, toAccount: string, amount: bigint) {
  return szr<any[]>('shareTransfer', { program: cfg.program, pool: p.view.address, poolData: p.data, from: alice.publicKey, toAccount, amount })
    .map(j => new TransactionInstruction({ programId: new PublicKey(j.programId), keys: j.keys.map((k: any) => ({ ...k, pubkey: new PublicKey(k.pubkey) })), data: Buffer.from(j.data, 'base64') }));
}

/** LeanAMM V2 CreatePool, ported from client/tests/leanamm.rs `open_amm`. */
async function leanAmmCreate(ctx: F.Ctx, creator: Keypair, p: F.Pool, pool: Keypair, position: Keypair, nftMint: Keypair) {
  const amm = F.LEAN_AMM_V2, me = creator.publicKey;
  const [auth, bump] = PublicKey.findProgramAddressSync([Buffer.from('auth'), pool.publicKey.toBuffer()], amm);
  const create = async (k: Keypair, space: number, owner: PublicKey) => SystemProgram.createAccount({
    fromPubkey: me, newAccountPubkey: k.publicKey, space, programId: owner, lamports: await ctx.conn.getMinimumBalanceForRentExemption(space) });
  const wsol = mint('WSOL');
  const initNft = new TransactionInstruction({ programId: F.TOKEN, keys: [{ pubkey: nftMint.publicKey, isSigner: false, isWritable: true }],
    data: Buffer.concat([Buffer.from([20, 0]), auth.toBuffer(), Buffer.from([0])]) });
  await send(ctx.conn, ctx.wallet, [await create(pool, 1024, amm), await create(position, 320, amm), await create(nftMint, 82, F.TOKEN), initNft], [pool, position, nftMint]);
  await F.ensure(ctx, [{ owner: me, mint: nftMint.publicKey.toBase58(), tokenProgram: F.TOKEN.toBase58() }, { owner: auth, mint: wsol.mint, tokenProgram: wsol.tokenProgram }]);
  const d = Buffer.alloc(96);
  d[1] = bump; d[6] = 5;
  d.writeBigUInt64LE(3_000_000n, 8);
  d.writeBigUInt64LE(ONE / 10n, 64);
  d.writeBigUInt64LE(units('WSOL', 1_000n), 72);
  const cshare = F.ata(me, p.view.shareMint, F.TOKEN_2022), vaultA = F.ata(auth, p.view.shareMint, F.TOKEN_2022);
  const k = (pubkey: PublicKey | string, isSigner = false, isWritable = false) => ({ pubkey: new PublicKey(pubkey), isSigner, isWritable });
  const prog = new PublicKey(cfg.program);
  const holder = (a: PublicKey) => F.pda(ctx, 'holder', { account: a });
  const keys = [
    k(me, true, true), k(pool.publicKey, true, true), k(auth), k(p.view.shareMint), k(wsol.mint), k(vaultA, false, true), k(F.ata(auth, wsol.mint, wsol.tokenProgram), false, true),
    k(position.publicKey, true, true), k(nftMint.publicKey, false, true), k(F.ata(me, nftMint.publicKey, F.TOKEN), false, true),
    k(cshare, false, true), k(F.ata(me, wsol.mint, wsol.tokenProgram), false, true), k(F.TOKEN), k(F.TOKEN_2022), k(wsol.tokenProgram),
    // Our share hook's five accounts for cshare -> vaultA.
    k(p.view.address, false, true), k(holder(cshare), false, true), k(holder(vaultA), false, true), k(prog), k(F.pda(ctx, 'validation', { mint: p.view.shareMint })),
  ];
  return send(ctx.conn, ctx.wallet, [new TransactionInstruction({ programId: amm, keys, data: d })], [pool, position]);
}
