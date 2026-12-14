// Every IndexPools action the app offers. Instructions come from the Rust client via wasm
// (`build`); this file fetches accounts, creates prerequisites, and sends. The UI and
// scripts/e2e.ts both call these, so the e2e run demonstrates exactly what the buttons do.
import { Connection, Keypair, PublicKey, TransactionInstruction } from '@solana/web3.js';
import { Buffer } from 'buffer';
import { b64, send, sendBatch, simulate, tokenAmount, type Group, type Sent, type Wallet } from './chain.ts';
import { build, szr, toIx, type IxJson } from './szr.ts';

export const TOKEN = new PublicKey('TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA');
export const TOKEN_2022 = new PublicKey('TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb');
export const LEAN_AMM_V2 = new PublicKey('E7t84KhzNoYonT5UmzYKPVvW3WJKazj2Q34A1fhiCDJs');
export const WAD = 10n ** 18n;
export const POOL_SIZE = 6728;

export type Ctx = {
  conn: Connection;
  program: PublicKey;
  wallet: Wallet;
  /** Other local keys that may co-sign (opcode 15 needs the manager and the new adapter). */
  cosigners?: Keypair[];
};

export type Token = {
  mint: string; tokenProgram: string; vault: string; weight: string; decimals: number; reserve: string;
  holderFeesOwed: string; protocolOwed: string; donationAmount: string; donationEnd: string; innerPool: string | null;
};
export type PoolView = {
  address: string; id: string; started: boolean; tokenCount: number; feeCount: number; supply: string;
  shareMint: string; authority: string; creator: string; swapFee: string; shareDecimals: number;
  innerPoolCount: number; hookProgram: string | null; hookFlags: number; innerPools: string[];
  tokens: Token[]; protocolOwedByFeeToken: string[]; feeTokens: string[] | null;
};
/** A pool with the raw bytes the builders need. */
export type Pool = { view: PoolView; data: string; inner: { address: string; data: string }[]; name?: string; symbol?: string };

const me = (ctx: Ctx) => ctx.wallet.publicKey;
const pk = (x: string | PublicKey) => (typeof x === 'string' ? new PublicKey(x) : x);
export const pda = (ctx: Ctx, kind: string, args: Record<string, unknown> = {}) =>
  new PublicKey(szr<{ address: string }>('pda', { program: ctx.program, kind, ...args }).address);
export const ata = (owner: PublicKey | string, mint: PublicKey | string, tokenProgram: PublicKey | string) =>
  new PublicKey(szr<{ address: string }>('pda', { kind: 'ata', owner, mint, tokenProgram }).address);
const rent = (ctx: Ctx, n: number) => ctx.conn.getMinimumBalanceForRentExemption(n);
/** One wallet prompt for `pre` (prerequisites) and `ixs` (see chain.ts `send`). */
const tx = (ctx: Ctx, ixs: TransactionInstruction[], signers: Keypair[] = [], pre: Group[] = []) => send(ctx.conn, ctx.wallet, ixs, signers, pre);
const base = (ctx: Ctx, p: Pool) => ({ program: ctx.program, pool: p.view.address, poolData: p.data, inner: p.inner });
/** Validator clock, for wasm views that release donations over time. */
const now = async (ctx: Ctx) => BigInt((await ctx.conn.getBlockTime(await ctx.conn.getSlot('confirmed'))) ?? Math.floor(Date.now() / 1000));

async function exists(ctx: Ctx, keys: PublicKey[]): Promise<boolean[]> {
  const out: boolean[] = [];
  for (let i = 0; i < keys.length; i += 100) {
    const infos = await ctx.conn.getMultipleAccountsInfo(keys.slice(i, i + 100), 'confirmed');
    out.push(...infos.map(a => a !== null));
  }
  return out;
}

// ------------------------------------------------------------------ reads

export async function globalState(ctx: Ctx) {
  const acc = await ctx.conn.getAccountInfo(pda(ctx, 'global'), 'confirmed');
  if (!acc) throw new Error('IndexPools is not initialized for this program id');
  return szr<{ poolCount: string; manager: string; protocol: string; pendingManager: string }>('decodeGlobal', { data: b64(acc.data) });
}

function decode(ctx: Ctx, address: string, data: string, raw: Map<string, string>): Pool {
  const bare = szr<PoolView>('decodePool', { pool: address, poolData: data });
  const inner = bare.innerPools.map(a => ({ address: a, data: raw.get(a)! })).filter(x => x.data);
  return { view: szr<PoolView>('decodePool', { pool: address, poolData: data, inner }), data, inner };
}

async function names(ctx: Ctx, pools: Pool[]) {
  const mints = pools.map(p => new PublicKey(p.view.shareMint));
  for (let i = 0; i < mints.length; i += 100) {
    const infos = await ctx.conn.getMultipleAccountsInfo(mints.slice(i, i + 100), 'confirmed');
    infos.forEach((a, k) => {
      if (!a) return;
      try { Object.assign(pools[i + k], szr('decodeShareMeta', { program: ctx.program, mint: mints[i + k], data: b64(a.data) })); } catch { /* not initialized yet */ }
    });
  }
  return pools;
}

/** Every Pool PDA of the program, decoded, with share name and symbol. */
export async function listPools(ctx: Ctx): Promise<Pool[]> {
  const accs = await ctx.conn.getProgramAccounts(ctx.program, { commitment: 'confirmed', filters: [{ dataSize: POOL_SIZE }] });
  const raw = new Map(accs.map(a => [a.pubkey.toBase58(), b64(a.account.data)]));
  const pools = [...raw].map(([k, d]) => decode(ctx, k, d, raw)).sort((a, b) => Number(a.view.id) - Number(b.view.id));
  return names(ctx, pools);
}

export async function getPool(ctx: Ctx, address: string | PublicKey): Promise<Pool> {
  const acc = await ctx.conn.getAccountInfo(pk(address), 'confirmed');
  if (!acc) throw new Error(`no pool at ${address}`);
  const raw = new Map([[pk(address).toBase58(), b64(acc.data)]]);
  const bare = szr<PoolView>('decodePool', { pool: address, poolData: b64(acc.data) });
  if (bare.innerPools.length) {
    const inner = await ctx.conn.getMultipleAccountsInfo(bare.innerPools.map(pk), 'confirmed');
    inner.forEach((a, i) => a && raw.set(bare.innerPools[i], b64(a.data)));
  }
  return (await names(ctx, [decode(ctx, pk(address).toBase58(), b64(acc.data), raw)]))[0];
}

/** Registered venues (Venue PDAs) with their pool and staking state. */
export async function listVenues(ctx: Ctx) {
  const accs = await ctx.conn.getProgramAccounts(ctx.program, { commitment: 'confirmed', filters: [{ dataSize: 80 }] });
  const venues = accs.flatMap(a => {
    try { return [{ address: a.pubkey.toBase58(), ...szr<{ owner: string; registered: boolean; adapter: string; activationSlot: string; staked: boolean }>('decodeVenue', { data: b64(a.account.data) }) }]; } catch { return []; }
  // Deferred records are 80 bytes too: keep only accounts at their owner's Venue PDA.
  }).filter(v => pda(ctx, 'venue', { account: v.owner }).toBase58() === v.address);
  const holders = await ctx.conn.getMultipleAccountsInfo(venues.map(v => pda(ctx, 'holder', { account: v.owner })), 'confirmed');
  const stakes = await ctx.conn.getMultipleAccountsInfo(venues.map(v => pda(ctx, 'stakePool', { account: v.owner })), 'confirmed');
  return venues.map((v, i) => ({
    ...v,
    pool: holders[i] ? szr<{ pool: string }>('decodeHolder', { data: b64(holders[i]!.data) }).pool : null,
    stakePool: stakes[i] ? szr<{ stakedLiquidity: string; ammPool: string; reserved: string[] }>('decodeStakePool', { data: b64(stakes[i]!.data) }) : null,
  }));
}

/** The signer's share holdings, claimable fees, deferred exits and staked positions. */
export async function portfolio(ctx: Ctx, pools?: Pool[]) {
  pools ??= await listPools(ctx);
  const t = await now(ctx);
  const byMint = new Map(pools.map(p => [p.view.shareMint, p]));
  const accs = await ctx.conn.getTokenAccountsByOwner(me(ctx), { programId: TOKEN_2022 }, 'confirmed');
  const shares = accs.value.filter(a => byMint.has(new PublicKey(a.account.data.subarray(0, 32)).toBase58()));
  const holders = await ctx.conn.getMultipleAccountsInfo(shares.map(a => pda(ctx, 'holder', { account: a.pubkey })), 'confirmed');
  const holdings = shares.map((a, i) => {
    const pool = byMint.get(new PublicKey(a.account.data.subarray(0, 32)).toBase58())!;
    const balance = tokenAmount(a.account.data);
    const earned = holders[i] ? szr<string[]>('earned', { ...base(ctx, pool), holderData: b64(holders[i]!.data), balance, now: t }) : null;
    return { pool, account: a.pubkey.toBase58(), balance, registered: !!holders[i], earned };
  });
  const mints = [...new Map(pools.flatMap(p => p.view.tokens.filter(x => !x.innerPool).map(x => [x.mint, x.tokenProgram]))).entries()];
  const defs = await ctx.conn.getMultipleAccountsInfo(mints.map(([m]) => pda(ctx, 'deferred', { owner: me(ctx), mint: m })), 'confirmed');
  const deferred = mints.flatMap(([mint, tokenProgram], i) => {
    if (!defs[i]) return [];
    const amount = BigInt(szr<{ amount: string }>('decodeDeferred', { data: b64(defs[i]!.data) }).amount);
    return amount > 0n ? [{ mint, tokenProgram, amount }] : [];
  });
  const stakers = await ctx.conn.getProgramAccounts(ctx.program, { commitment: 'confirmed', filters: [{ dataSize: 784 }, { memcmp: { offset: 40, bytes: me(ctx).toBase58() } }] });
  const staked = await Promise.all(stakers.map(async s => {
    const st = szr<{ stakePool: string; position: string; liquidity: string; nftMint: string; fees: { settledAt: string; earned: string }[] }>('decodeStaker', { data: b64(s.account.data) });
    const spAcc = await ctx.conn.getAccountInfo(pk(st.stakePool), 'confirmed');
    const sp = spAcc && szr<{ pool: string; venue: string; ammPool: string; accPerLiquidity: string[] }>('decodeStakePool', { data: b64(spAcc.data) });
    const custody = sp ? tokenAmount((await ctx.conn.getAccountInfo(ata(st.stakePool, st.nftMint, TOKEN), 'confirmed'))?.data) : 0n;
    // ponytail: as of the last harvest (any stake/unstake/claim on the venue); the venue's newer fees are not projected.
    const claimable = st.fees.map((f, i) => BigInt(f.earned) + (sp ? ((BigInt('0x' + sp.accPerLiquidity[i]) - BigInt('0x' + f.settledAt)) * (custody ? BigInt(st.liquidity) : 0n)) >> 128n : 0n));
    // The stake pool's venue key is the venue share account itself.
    return { record: s.pubkey.toBase58(), ...st, stakePoolState: sp, staked: custody > 0n, claimable, venueShareAccount: sp?.venue ?? null };
  }));
  return { holdings, deferred, staked };
}

export const fmt = (raw: bigint | string, decimals: number) => {
  const v = BigInt(raw);
  const s = v.toString().padStart(decimals + 1, '0');
  const [i, f] = [s.slice(0, s.length - decimals), s.slice(s.length - decimals).replace(/0+$/, '')];
  return f ? `${i}.${f}` : i;
};
export const parse = (text: string, decimals: number): bigint => {
  const [i, f = ''] = text.trim().split('.');
  if (!/^\d*$/.test(i) || !/^\d*$/.test(f) || f.length > decimals) throw new Error(`bad amount "${text}"`);
  return BigInt(i || '0') * 10n ** BigInt(decimals) + BigInt(f.padEnd(decimals, '0') || '0');
};

// ------------------------------------------------------------------ prerequisites

type AtaNeed = { owner: PublicKey | string; mint: string; tokenProgram: string };
type HolderNeed = { pool: string; shareMint: string; account: PublicKey };

/** Transactions creating the missing token accounts (idempotent), then the missing holder
 * records (opcode 3). Flows send them in the same wallet prompt as their main transaction. */
export async function needs(ctx: Ctx, atas: AtaNeed[], holders: HolderNeed[] = []): Promise<Group[]> {
  const groups: Group[] = [];
  const keys = atas.map(a => ata(a.owner, a.mint, a.tokenProgram));
  const uniq = [...new Map(atas.map((a, i) => [keys[i].toBase58(), a])).entries()];
  const have = await exists(ctx, uniq.map(([k]) => pk(k)));
  const make = uniq.filter((_, i) => !have[i]).flatMap(([, a]) => build('createAta', { payer: me(ctx), ...a }));
  for (let i = 0; i < make.length; i += 6) groups.push({ ixs: make.slice(i, i + 6), signers: [] });
  const hs = [...new Map(holders.map(h => [h.account.toBase58(), h])).values()];
  const hk = await exists(ctx, hs.map(h => pda(ctx, 'holder', { account: h.account })));
  const r = await rent(ctx, 1024);
  const regs = hs.filter((_, i) => !hk[i]).flatMap(h => build('registerHolder', { program: ctx.program, payer: me(ctx), pool: h.pool, shareMint: h.shareMint, shareAccount: h.account, rent: r }));
  for (let i = 0; i < regs.length; i += 6) groups.push({ ixs: regs.slice(i, i + 6), signers: [] });
  return groups;
}

/** Create missing token accounts and holder records now, in one wallet prompt. */
export const ensure = async (ctx: Ctx, atas: AtaNeed[], holders: HolderNeed[] = []): Promise<Sent[]> =>
  sendBatch(ctx.conn, ctx.wallet, await needs(ctx, atas, holders));

/** `owner`'s share account + holder for `p`, plus its nested-share accounts + holders. */
function shareNeeds(p: Pool, owner: PublicKey): { atas: AtaNeed[]; holders: HolderNeed[] } {
  const atas: AtaNeed[] = [{ owner, mint: p.view.shareMint, tokenProgram: TOKEN_2022.toBase58() }];
  const holders: HolderNeed[] = [{ pool: p.view.address, shareMint: p.view.shareMint, account: ata(owner, p.view.shareMint, TOKEN_2022) }];
  for (const t of p.view.tokens) if (t.innerPool) holders.push({ pool: t.innerPool, shareMint: t.mint, account: ata(owner, t.mint, t.tokenProgram) });
  return { atas, holders };
}

/** Everything a wallet needs to trade, join or exit `p`: token accounts for every pool token and
 * the share mint, and holder records for the share and every nested share. */
function poolNeeds(p: Pool, owner: PublicKey) {
  const s = shareNeeds(p, owner);
  return { atas: [...s.atas, ...p.view.tokens.map(t => ({ owner, mint: t.mint, tokenProgram: t.tokenProgram }))], holders: s.holders };
}
export async function prepare(ctx: Ctx, ...pools: Pool[]): Promise<Group[]> {
  const all = pools.map(p => poolNeeds(p, me(ctx)));
  return needs(ctx, all.flatMap(x => x.atas), all.flatMap(x => x.holders));
}

// ------------------------------------------------------------------ launch

export type LaunchToken = { mint: string; weight: bigint; innerPool?: string | null };

/** Opcode 1 (after the four share-mint instructions): returns the new pool address. */
export async function createPool(ctx: Ctx, a: { tokens: LaunchToken[]; swapFee: bigint; hookProgram?: string | null; name: string; symbol: string }) {
  const poolId = BigInt((await globalState(ctx)).poolCount) + 1n;
  const mintInfos = await ctx.conn.getMultipleAccountsInfo(a.tokens.map(t => pk(t.mint)), 'confirmed');
  const assets = await exists(ctx, a.tokens.map(t => pda(ctx, 'asset', { mint: t.mint })));
  const assetRent = await rent(ctx, 256);
  const tokens = a.tokens.map((t, i) => {
    if (!mintInfos[i]) throw new Error(`mint ${t.mint} not found`);
    return { mint: t.mint, tokenProgram: mintInfos[i]!.owner.toBase58(), weight: t.weight, innerPool: t.innerPool ?? null, assetRent: assets[i] ? 0 : assetRent };
  });
  const share = Keypair.generate();
  const mintLen = szr<number>('shareMintLen', { name: a.name, symbol: a.symbol });
  const mintIxs = build('createShareMint', { program: ctx.program, payer: me(ctx), mint: share.publicKey, poolId, rent: await rent(ctx, mintLen), name: a.name, symbol: a.symbol });
  const r = szr<{ pool: string; instructions: IxJson[] }>('createPool', {
    program: ctx.program, payer: me(ctx), poolId, shareMint: share.publicKey, tokens, hookProgram: a.hookProgram ?? null,
    poolRent: await rent(ctx, POOL_SIZE), authorityRent: await rent(ctx, 0), swapFee: a.swapFee, name: a.name, symbol: a.symbol,
  });
  // The share mint's four instructions go in the same wallet prompt, partially signed by the mint key.
  const sent = await tx(ctx, r.instructions.map(toIx), [], [{ ixs: mintIxs, signers: [share] }]);
  return { pool: r.pool, shareMint: share.publicKey.toBase58(), sent: [sent] };
}

/** Opcode 12: the share mint's transfer-hook ExtraAccountMetaList. */
export async function initHookMeta(ctx: Ctx, p: Pool) {
  const validation = pda(ctx, 'validation', { mint: p.view.shareMint });
  const [has] = await exists(ctx, [validation]);
  return tx(ctx, build('initHookMeta', { program: ctx.program, payer: me(ctx), pool: p.view.address, shareMint: p.view.shareMint, rent: has ? 0 : await rent(ctx, 1024) }));
}

/** Opcode 3 for the launch: the creator's share account, and Global's custody account of each
 * nested share (the "Global holder" that every nested transfer into the pool settles against). */
function launchNeeds(ctx: Ctx, p: Pool) {
  const g = pda(ctx, 'global');
  const s = shareNeeds(p, me(ctx));
  const nested = p.view.tokens.filter(t => t.innerPool).map(t => ({ pool: t.innerPool!, shareMint: t.mint, account: pk(t.vault) }));
  return { atas: s.atas, holders: [...s.holders, ...nested].filter(h => !h.account.equals(g)) };
}
export async function registerLaunchHolders(ctx: Ctx, p: Pool) {
  const n = launchNeeds(ctx, p);
  return ensure(ctx, n.atas, n.holders);
}

/** Opcode 2: the initial deposit (amounts in pool token order) mints `shares` to the creator. */
export async function startPool(ctx: Ctx, p: Pool, shares: bigint, amounts: bigint[]) {
  const dead = pda(ctx, 'dead');
  const n = launchNeeds(ctx, p);
  const pre = await needs(ctx, [{ owner: dead, mint: p.view.shareMint, tokenProgram: TOKEN_2022.toBase58() }, ...n.atas], n.holders);
  return tx(ctx, build('start', { ...base(ctx, p), creator: me(ctx), shares, amounts }), [], pre);
}

// ------------------------------------------------------------------ liquidity

const slip = (x: bigint, bps: number, up: boolean) => (up ? (x * BigInt(10_000 + bps) + 9_999n) / 10_000n : (x * BigInt(10_000 - bps)) / 10_000n);

export const previewJoin = (ctx: Ctx, p: Pool, shares: bigint) => szr<string[]>('previewJoin', { ...base(ctx, p), shares }).map(BigInt);
export const previewExit = (ctx: Ctx, p: Pool, shares: bigint) => szr<string[]>('previewExit', { ...base(ctx, p), shares }).map(BigInt);

/** Opcode 4: mint `shares`, paying at most preview + `slippageBps` of each token. */
export async function join(ctx: Ctx, p: Pool, shares: bigint, slippageBps = 50) {
  const pre = await prepare(ctx, p);
  const maxIn = previewJoin(ctx, p, shares).map(x => slip(x, slippageBps, true));
  return tx(ctx, build('join', { ...base(ctx, p), user: me(ctx), shares, maxIn }), [], pre);
}

/** Opcode 5: burn `shares`; tokens whose bit is set in `deferMask` are deferred (claim later). */
export async function exit(ctx: Ctx, p: Pool, shares: bigint, deferMask = 0, slippageBps = 50) {
  const pre = await prepare(ctx, p);
  const minOut = previewExit(ctx, p, shares).map(x => slip(x, slippageBps, false));
  const defs = await exists(ctx, p.view.tokens.map(t => pda(ctx, 'deferred', { owner: me(ctx), mint: t.mint })));
  const r = await rent(ctx, 256);
  const deferredRent = defs.map(has => (has ? 0 : r));
  return tx(ctx, build('exit', { ...base(ctx, p), user: me(ctx), shares, minOut, deferMask, deferredRent }), [], pre);
}

/** Opcode 10: the wallet's whole deferred balance of `mint` across pools. */
export async function claimDeferred(ctx: Ctx, mint: string, tokenProgram: string) {
  const pre = await needs(ctx, [{ owner: me(ctx), mint, tokenProgram }]);
  return tx(ctx, build('claimDeferred', { program: ctx.program, owner: me(ctx), mint, tokenProgram }), [], pre);
}

// ------------------------------------------------------------------ trading

export type Quote = { amountIn: bigint; amountOut: bigint; paidFee: bigint };
const q = (x: { amountIn: string; amountOut: string; paidFee: string }): Quote => ({ amountIn: BigInt(x.amountIn), amountOut: BigInt(x.amountOut), paidFee: BigInt(x.paidFee) });

/** Opcode 21, simulated: the program's own quote at the current clock. */
export async function quote(ctx: Ctx, p: Pool, i: number, o: number, exactIn: boolean, amount: bigint): Promise<Quote> {
  const logs = await simulate(ctx.conn, me(ctx), build('quoteIx', { ...base(ctx, p), i, o, exactIn, amount }));
  return q(szr('parseQuoteLogs', { logs }));
}

/** The Rust port of the pricing (client/src/quote.rs), for instant previews; null if rejected. */
export function quoteOffline(ctx: Ctx, p: Pool, i: number, o: number, exactIn: boolean, amount: bigint, nowSecs: bigint): Quote | null {
  try { return q(szr('quote', { ...base(ctx, p), i, o, exactIn, amount, now: nowSecs })); } catch { return null; }
}

/** Opcode 8 (with the pool's callbacks around it when it has a hook). */
export async function swap(ctx: Ctx, p: Pool, i: number, o: number, exactIn: boolean, amount: bigint, slippageBps = 50) {
  const pre = await prepare(ctx, p);
  const qt = await quote(ctx, p, i, o, exactIn, amount);
  const limit = exactIn ? slip(qt.amountOut, slippageBps, false) : slip(qt.amountIn, slippageBps, true);
  const sent = await tx(ctx, build('swap', { ...base(ctx, p), trader: me(ctx), i, o, exactIn, amount, limit, quoteIn: qt.amountIn, quoteOut: qt.amountOut }), [], pre);
  return { ...sent, quote: qt };
}

export type Step = { pool: Pool; i: number; o: number; exactIn: boolean; amount: bigint | 'max' };

/** Quote a route step by step ('max' chains the previous output), offline at the chain clock. */
export async function quoteRoute(ctx: Ctx, steps: Step[]) {
  const t = await now(ctx);
  let prev = 0n;
  return steps.map(s => {
    const amount = s.amount === 'max' ? prev : s.amount;
    const r = quoteOffline(ctx, s.pool, s.i, s.o, s.exactIn, amount, t);
    if (!r) throw new Error(`step on pool #${s.pool.view.id} would be rejected`);
    prev = r.amountOut;
    return r;
  });
}

/** Opcode 11: up to 8 steps, netted per mint. Wide routes go out as v0 with a lookup table. */
export async function route(ctx: Ctx, steps: Step[], slippageBps = 50) {
  // Fresh pool state: after-swap callbacks must carry the exact amounts, so quotes cannot be stale.
  steps = await Promise.all(steps.map(async s => ({ ...s, pool: await getPool(ctx, s.pool.view.address) })));
  const pre = await prepare(ctx, ...steps.map(s => s.pool));
  const qs = await quoteRoute(ctx, steps);
  const json = steps.map((s, k) => ({
    pool: s.pool.view.address, poolData: s.pool.data, i: s.i, o: s.o, exactIn: s.exactIn,
    amount: s.amount === 'max' ? 'max' : s.amount,
    limit: s.exactIn ? slip(qs[k].amountOut, slippageBps, false) : slip(qs[k].amountIn, slippageBps, true),
    quoteIn: qs[k].amountIn, quoteOut: qs[k].amountOut,
  }));
  const sent = await tx(ctx, build('route', { program: ctx.program, trader: me(ctx), steps: json }), [], pre);
  return { ...sent, quotes: qs };
}

// ------------------------------------------------------------------ fees, donations, transfers

/** Opcode 6 for each fee slot index (any registered fee token, including inner pools' tokens). */
export async function claimFees(ctx: Ctx, p: Pool, indexes: number[]) {
  const mints = p.view.feeTokens ?? p.view.tokens.map(t => t.mint);
  const owners = await ctx.conn.getMultipleAccountsInfo(indexes.map(i => pk(mints[i])), 'confirmed');
  const s = shareNeeds(p, me(ctx));
  const pre = await needs(ctx, [...s.atas, ...indexes.map((i, k) => ({ owner: me(ctx), mint: mints[i], tokenProgram: owners[k]!.owner.toBase58() }))], s.holders);
  return tx(ctx, indexes.flatMap(index => build('claimFees', { ...base(ctx, p), owner: me(ctx), index })), [], pre);
}

/** Opcode 7 (permissionless): pay fee slot `index`'s protocol debt to the Global protocol recipient. */
export async function payProtocol(ctx: Ctx, p: Pool, index: number) {
  const protocol = new PublicKey((await globalState(ctx)).protocol);
  const mints = p.view.feeTokens ?? p.view.tokens.map(t => t.mint);
  const owner = (await ctx.conn.getAccountInfo(pk(mints[index]), 'confirmed'))!.owner.toBase58();
  const t = p.view.tokens[index];
  const holders = t?.innerPool ? [{ pool: t.innerPool, shareMint: t.mint, account: ata(protocol, t.mint, t.tokenProgram) }] : [];
  const pre = await needs(ctx, [{ owner: protocol, mint: mints[index], tokenProgram: owner }], holders);
  return tx(ctx, build('payProtocol', { ...base(ctx, p), caller: me(ctx), protocol, index }), [], pre);
}

/** Opcode 9: 30% to protocol debt, 70% released to holders over 24 hours. */
export async function donate(ctx: Ctx, p: Pool, index: number, amount: bigint) {
  const pre = await prepare(ctx, p);
  return tx(ctx, build('donate', { ...base(ctx, p), donor: me(ctx), index, amount }), [], pre);
}

/** Token-2022 TransferChecked of pool shares, with the hook's extra accounts. */
export async function transferShares(ctx: Ctx, p: Pool, toOwner: string, amount: bigint) {
  const s = shareNeeds(p, pk(toOwner));
  const pre = await needs(ctx, s.atas, s.holders.slice(0, 1));
  return tx(ctx, build('shareTransfer', { ...base(ctx, p), from: me(ctx), toOwner, amount }), [], pre);
}

// ------------------------------------------------------------------ manager (needed to approve adapters and hooks)

export const setAdapter = async (ctx: Ctx, adapterAuthority: string, approved: boolean) =>
  tx(ctx, build('setAdapter', { program: ctx.program, manager: me(ctx), adapterAuthority, approved, rent: (await exists(ctx, [pda(ctx, 'adapter', { authority: adapterAuthority })]))[0] ? 0 : await rent(ctx, 256) }));

export const setHookApproved = async (ctx: Ctx, hookProgram: string, approved: boolean, mode: number) =>
  tx(ctx, build('setHookApproved', { program: ctx.program, manager: me(ctx), hookProgram, approved, mode, rent: (await exists(ctx, [pda(ctx, 'hook', { hookProgram })]))[0] ? 0 : await rent(ctx, 256) }));

// ------------------------------------------------------------------ LeanAMM V2 venues (13–17) and staking (25–28)

/** LeanAMM V2 keys of `ammPool`: its authority `['auth', pool]` and the share vault it would use. */
export function leanAmmVault(p: Pool, ammPool: string) {
  const [auth] = PublicKey.findProgramAddressSync([Buffer.from('auth'), pk(ammPool).toBuffer()], LEAN_AMM_V2);
  return { authority: auth, vault: ata(auth, p.view.shareMint, TOKEN_2022) };
}

/** Opcode 14 (signed by an approved adapter): create the empty share vault + holder for
 * `owner`, then mark it a venue. Register a LeanAMM vault before LeanAMM funds it. */
export async function registerVenue(ctx: Ctx, p: Pool, owner: string) {
  const s = shareNeeds(p, pk(owner));
  const pre = await needs(ctx, s.atas, s.holders.slice(0, 1));
  const account = ata(owner, p.view.shareMint, TOKEN_2022);
  const sent = await tx(ctx, build('registerVenue', { program: ctx.program, adapterAuthority: me(ctx), venueShareAccount: account, rent: await rent(ctx, 256) }), [], pre);
  return { ...sent, venueShareAccount: account.toBase58() };
}

/** Opcode 15: the manager (this wallet) moves a venue to another approved adapter, which co-signs. */
export async function setVenueAdapter(ctx: Ctx, venueShareAccount: string, adapterAuthority: string) {
  const signer = (ctx.cosigners ?? []).find(k => k.publicKey.toBase58() === adapterAuthority);
  if (!signer) throw new Error('the new adapter must co-sign: add its key to this browser');
  return tx(ctx, build('setVenueAdapter', { program: ctx.program, manager: me(ctx), venueShareAccount, adapterAuthority }), [signer]);
}

/** Opcode 16: the venue's adapter (this wallet) collects the venue's fees for slot `index`. */
export async function claimVenueFees(ctx: Ctx, p: Pool, venueShareAccount: string, index: number) {
  const mints = p.view.feeTokens ?? p.view.tokens.map(t => t.mint);
  const owner = (await ctx.conn.getAccountInfo(pk(mints[index]), 'confirmed'))!.owner.toBase58();
  const t = p.view.tokens[index];
  const pre = await needs(ctx, [{ owner: me(ctx), mint: mints[index], tokenProgram: owner }],
    t?.innerPool ? [{ pool: t.innerPool, shareMint: t.mint, account: ata(me(ctx), t.mint, t.tokenProgram) }] : []);
  return tx(ctx, build('claimVenueFees', { ...base(ctx, p), adapterAuthority: me(ctx), venueShareAccount, index }), [], pre);
}

/** Opcode 17 (anyone): once the venue's adapter is revoked, its fees become protocol debt. */
export async function venueFeesToProtocol(ctx: Ctx, p: Pool, venueShareAccount: string, index: number) {
  const venue = szr<{ adapter: string }>('decodeVenue', { data: b64((await ctx.conn.getAccountInfo(pda(ctx, 'venue', { account: venueShareAccount }), 'confirmed'))!.data) });
  return tx(ctx, build('venueFeesToProtocol', { ...base(ctx, p), caller: me(ctx), venueShareAccount, adapterAuthority: venue.adapter, index }));
}

const stakeArgs = (ctx: Ctx, p: Pool, venueShareAccount: string, ammPool: string) => ({ ...base(ctx, p), signer: me(ctx), venueShareAccount, ammPool });

/** Opcode 25 (the venue's adapter): the venue's fees go to staked LeanAMM LPs from now on. */
export async function initStaking(ctx: Ctx, p: Pool, venueShareAccount: string, ammPool: string) {
  return tx(ctx, build('initStaking', { ...stakeArgs(ctx, p, venueShareAccount, ammPool), rent: await rent(ctx, 752) }));
}

/** A LeanAMM V2 position's NFT mint (bytes 40..72 of the position account). */
export async function positionNft(ctx: Ctx, position: string) {
  const acc = await ctx.conn.getAccountInfo(pk(position), 'confirmed');
  if (!acc || !acc.owner.equals(LEAN_AMM_V2)) throw new Error('not a LeanAMM V2 position');
  return new PublicKey(acc.data.subarray(40, 72)).toBase58();
}

/** Opcode 26: hand the position NFT to the stake pool. */
export async function stake(ctx: Ctx, p: Pool, venueShareAccount: string, ammPool: string, position: string) {
  const nftMint = await positionNft(ctx, position);
  const sp = pda(ctx, 'stakePool', { account: venueShareAccount });
  const pre = await needs(ctx, [{ owner: sp, mint: nftMint, tokenProgram: TOKEN.toBase58() }]);
  const [has] = await exists(ctx, [pda(ctx, 'staker', { position })]);
  return tx(ctx, build('stake', { ...stakeArgs(ctx, p, venueShareAccount, ammPool), position, nftMint, rent: has ? 0 : await rent(ctx, 784) }), [], pre);
}

/** Opcode 27: the NFT comes back to this wallet. */
export async function unstake(ctx: Ctx, p: Pool, venueShareAccount: string, ammPool: string, position: string, nftMint: string) {
  const pre = await needs(ctx, [{ owner: me(ctx), mint: nftMint, tokenProgram: TOKEN.toBase58() }]);
  return tx(ctx, build('unstake', { ...stakeArgs(ctx, p, venueShareAccount, ammPool), position, nftMint }), [], pre);
}

/** Opcode 28: claim a staked (or formerly staked) position's fees in slot `index`. */
export async function claimStaked(ctx: Ctx, p: Pool, venueShareAccount: string, ammPool: string, position: string, index: number) {
  const mints = p.view.feeTokens ?? p.view.tokens.map(t => t.mint);
  const owner = (await ctx.conn.getAccountInfo(pk(mints[index]), 'confirmed'))!.owner.toBase58();
  const pre = await needs(ctx, [{ owner: me(ctx), mint: mints[index], tokenProgram: owner }]);
  return tx(ctx, build('claimStaked', { ...stakeArgs(ctx, p, venueShareAccount, ammPool), position, index }), [], pre);
}

/** Opcode 0, run once per deployment by the program's upgrade authority (scripts/localnet.ts). */
export const initialize = async (ctx: Ctx, protocol: PublicKey) =>
  tx(ctx, build('initialize', { program: ctx.program, payer: me(ctx), protocol, rent: await rent(ctx, 256) }));
