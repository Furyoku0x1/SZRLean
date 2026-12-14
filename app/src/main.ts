// The UI: hash-routed pages over src/flows.ts. No framework; `h` builds DOM with textContent,
// so on-chain names and symbols are never parsed as HTML.
import { Connection, Keypair, LAMPORTS_PER_SOL, PublicKey } from '@solana/web3.js';
import { keypairWallet, type Sent, type Wallet } from './chain.ts';
import * as F from './flows.ts';
import { initSzr } from './szr.ts';
import { connectStandard, standardWallets, type Chain } from './wallets.ts';

// ------------------------------------------------------------------ settings, keys, context

type Local = { rpc: string; program: string; protocol: string; manager: string; noopHook: string; mints: { mint: string; symbol: string; decimals: number; tokenProgram: string }[] };
let local: Local | null = null;
const store = {
  get: <T>(k: string, d: T): T => JSON.parse(localStorage.getItem(`szr.${k}`) ?? 'null') ?? d,
  set: (k: string, v: unknown) => localStorage.setItem(`szr.${k}`, JSON.stringify(v)),
};
type Saved = { name: string; secret: number[] };
const keys = () => store.get<Saved[]>('keys', []);
const keypairs = () => keys().map(k => Keypair.fromSecretKey(Uint8Array.from(k.secret)));

// Cluster and program. Localnet takes its program id from public/localnet.json (npm run localnet).
type Cluster = 'localnet' | 'devnet' | 'custom';
type Settings = { cluster: Cluster; rpc: string; program: string };
const RPCS: Record<Exclude<Cluster, 'custom'>, string> = { localnet: 'http://127.0.0.1:8899', devnet: 'https://api.devnet.solana.com' };
const settings = (): Settings => {
  const s = store.get<Partial<Settings>>('settings', {});
  const cluster = s.cluster ?? 'localnet';
  if (cluster === 'localnet' && local) return { cluster, rpc: local.rpc, program: local.program };
  return { cluster, rpc: cluster === 'custom' ? s.rpc ?? RPCS.localnet : RPCS[cluster], program: s.program ?? '' };
};
const chain = (): Chain => {
  const { cluster, rpc } = settings();
  return cluster === 'devnet' || /devnet/.test(rpc) ? 'solana:devnet' : /mainnet/.test(rpc) ? 'solana:mainnet' : 'solana:localnet';
};

// Wallets: Wallet Standard extensions (`std:<name>`), or dev keys kept in localStorage.
let std: Awaited<ReturnType<typeof connectStandard>> | null = null;

function wallet(): Wallet | null {
  const active = store.get<string | null>('active', null);
  if (active?.startsWith('std:')) return std && `std:${std.name}` === active ? std : null;
  const kp = keypairs().find(k => k.publicKey.toBase58() === active);
  return kp ? keypairWallet(kp) : null;
}

async function useStandard(name: string, silent = false) {
  const w = standardWallets().find(x => x.name === name);
  if (!w) return;
  try {
    std = await connectStandard(w, chain(), silent);
    store.set('active', `std:${name}`);
  } catch (e) {
    if (!silent) log(`${name}: ${(e as Error).message}`, 'err');
  }
  route();
}

function ctx(): F.Ctx {
  const w = wallet();
  const s = settings();
  return {
    conn: new Connection(s.rpc, 'confirmed'),
    program: new PublicKey(s.program || PublicKey.default),
    // Read-only pages work without a wallet: reads use a throwaway key as the simulation payer.
    wallet: w ?? keypairWallet(Keypair.generate()),
    cosigners: keypairs(),
  };
}
const signedIn = () => !!wallet();

// ------------------------------------------------------------------ DOM helpers

type Child = Node | string | number | bigint | null | undefined | false;
function h<K extends keyof HTMLElementTagNameMap>(tag: K, attrs: Record<string, any> = {}, ...kids: Child[]): HTMLElementTagNameMap[K] {
  const el = document.createElement(tag);
  for (const [k, v] of Object.entries(attrs)) {
    if (k.startsWith('on')) el.addEventListener(k.slice(2), v);
    else if (v === true) el.setAttribute(k, '');
    else if (v !== false && v != null) el.setAttribute(k, String(v));
  }
  for (const c of kids.flat()) if (c !== null && c !== undefined && c !== false) el.append(c instanceof Node ? c : String(c));
  return el;
}
const $ = (id: string) => document.getElementById(id)!;
const short = (k: string) => `${k.slice(0, 4)}…${k.slice(-4)}`;
const input = (attrs: Record<string, any> = {}) => h('input', attrs);
const field = (label: string, el: HTMLElement) => h('label', {}, h('span', {}, label), el);
const val = (el: HTMLInputElement | HTMLSelectElement) => el.value.trim();

function log(msg: string, cls = '') {
  const line = h('div', { class: cls }, `${new Date().toLocaleTimeString()}  ${msg}`);
  $('log').prepend(line);
}
const explorer = (sig: string) => `https://explorer.solana.com/tx/${sig}?cluster=custom&customUrl=${encodeURIComponent(ctx().conn.rpcEndpoint)}`;

/** A button that runs `f`, logs its signatures or error, then re-renders the page. */
function action(label: string, f: () => Promise<unknown>, primary = true) {
  const b = h('button', { class: primary ? 'primary' : '' }, label);
  b.onclick = async () => {
    if (!signedIn()) return log('pick a wallet first (top right)', 'err');
    b.disabled = true;
    try {
      const out = await f();
      const sent = ([] as unknown[]).concat(out ?? []).flatMap((x: any) => (x?.sent ?? [x])).filter((x: any) => x?.signature) as Sent[];
      log(`${label}: ok ${sent.map(s => `${s.signature}${s.lookupTable ? ' (v0+ALT)' : ''}`).join(' ')}`, 'ok');
      sent.slice(-1).forEach(s => $('log').firstElementChild!.append(' ', h('a', { href: explorer(s.signature), target: '_blank' }, 'explorer')));
      await render();
    } catch (e) {
      log(`${label}: ${(e as Error).message}`, 'err');
      console.error(e);
    } finally { b.disabled = false; }
  };
  return b;
}

// ------------------------------------------------------------------ names and amounts

let poolCache: F.Pool[] = [];
function sym(mint: string): string {
  const l = local?.mints.find(m => m.mint === mint);
  if (l) return l.symbol;
  const p = poolCache.find(x => x.view.shareMint === mint);
  return p?.symbol ?? short(mint);
}
const pct = (wad: string | bigint) => `${(Number(BigInt(wad)) / 1e16).toFixed(2)}%`;
const shareDecimals = 18;
const tokenDecimals = (p: F.Pool, mint: string) => p.view.tokens.find(t => t.mint === mint)?.decimals
  ?? local?.mints.find(m => m.mint === mint)?.decimals ?? poolCache.find(x => x.view.shareMint === mint)?.view.shareDecimals ?? 0;
const feeMints = (p: F.Pool) => p.view.feeTokens ?? p.view.tokens.map(t => t.mint);
const poolName = (p: F.Pool) => `#${p.view.id} ${p.symbol ?? ''}`;

// ------------------------------------------------------------------ wallet bar

async function renderWallet() {
  const box = $('wallet');
  box.replaceChildren();
  const active = store.get<string | null>('active', null);
  const sel = h('select', { onchange: (e: Event) => {
      const v = (e.target as HTMLSelectElement).value;
      if (v.startsWith('std:')) return useStandard(v.slice(4));
      std?.disconnect(); std = null;
      store.set('active', v || null); route();
    } },
    h('option', { value: '' }, '— no wallet —'),
    ...standardWallets().map(w => h('option', { value: `std:${w.name}`, selected: active === `std:${w.name}` }, `${w.name}${std?.name === w.name ? ` ${short(std.publicKey.toBase58())}` : ''}`)),
    ...keys().map((k, i) => h('option', { value: keypairs()[i].publicKey.toBase58(), selected: active === keypairs()[i].publicKey.toBase58() }, `${k.name} ${short(keypairs()[i].publicKey.toBase58())}`)),
  );
  const cl = settings().cluster;
  const cluster = h('select', { title: 'cluster', onchange: (e: Event) => {
      const c = (e.target as HTMLSelectElement).value as Cluster;
      store.set('settings', { ...store.get('settings', {}), cluster: c });
      location.reload(); // drops localnet.json and the pool cache; the wallet reconnects silently
    } }, ...(['localnet', 'devnet', 'custom'] as const).map(c => h('option', { value: c, selected: c === cl }, c)));
  const w = wallet();
  let bal = '';
  if (w) try { bal = `${((await ctx().conn.getBalance(w.publicKey)) / LAMPORTS_PER_SOL).toFixed(2)} SOL`; } catch { bal = 'RPC down'; }
  box.append(...[
    cluster,
    sel,
    w ? h('span', { class: 'mono', title: w.publicKey.toBase58() }, short(w.publicKey.toBase58())) : null,
    h('span', { class: 'muted' }, bal),
    h('button', { title: 'dev wallet: a key kept in this browser', onclick: () => { const kp = Keypair.generate(); store.set('keys', [...keys(), { name: `key${keys().length + 1}`, secret: [...kp.secretKey] }]); store.set('active', kp.publicKey.toBase58()); route(); } }, 'New key'),
    h('button', { onclick: () => {
      const text = prompt('Paste a keypair JSON array (e.g. app/.localnet/manager.json):');
      if (!text) return;
      try {
        const kp = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(text)));
        store.set('keys', [...keys(), { name: prompt('Name for this key:', 'imported') ?? 'imported', secret: [...kp.secretKey] }]);
        store.set('active', kp.publicKey.toBase58());
        route();
      } catch { log('not a keypair JSON array', 'err'); }
    } }, 'Import'),
    w ? h('button', { onclick: async () => {
      try { const c = ctx(); await c.conn.confirmTransaction(await c.conn.requestAirdrop(w.publicKey, 10 * LAMPORTS_PER_SOL)); log('airdropped 10 SOL', 'ok'); renderWallet(); }
      catch (e) { log(`airdrop: ${(e as Error).message}`, 'err'); }
    } }, 'Airdrop') : null,
  ].filter((x): x is HTMLElement => !!x));
}

// ------------------------------------------------------------------ pages

async function pools() {
  const c = ctx();
  poolCache = await F.listPools(c);
  const venues = await F.listVenues(c).catch(() => []);
  const q = input({ placeholder: 'search name, symbol, token, address', class: 'wide' });
  const body = h('tbody');
  const fill = () => {
    const s = q.value.trim().toLowerCase();
    body.replaceChildren(...poolCache.filter(p => !s || [p.view.id, p.name, p.symbol, p.view.address, p.view.shareMint, ...p.view.tokens.flatMap(t => [t.mint, sym(t.mint)])]
      .some(x => String(x ?? '').toLowerCase().includes(s))).map(p => h('tr', { class: 'click', onclick: () => (location.hash = `#/pool/${p.view.address}`) },
      h('td', {}, p.view.id), h('td', {}, p.name ?? '', h('div', { class: 'muted' }, p.symbol ?? '')),
      h('td', {}, ...p.view.tokens.map(t => h('div', {}, `${sym(t.mint)} ${pct(t.weight)} · ${F.fmt(t.reserve, t.decimals)}`, t.innerPool ? h('span', { class: 'muted' }, ' (nested)') : null))),
      h('td', {}, F.fmt(p.view.supply, shareDecimals)), h('td', {}, pct(p.view.swapFee)),
      h('td', {}, p.view.started ? 'live' : 'not started', p.view.hookProgram ? h('div', { class: 'muted' }, `hook ${short(p.view.hookProgram)}`) : null),
      h('td', {}, String(venues.filter(v => v.pool === p.view.address).length)))));
  };
  q.oninput = fill;
  fill();
  return [h('h2', {}, `Pools (${poolCache.length})`), q,
    h('table', {}, h('thead', {}, h('tr', {}, ...['#', 'Share', 'Tokens · weight · reserve', 'Supply', 'Fee', 'Status', 'Venues'].map(x => h('th', {}, x)))), body)];
}

async function pool(address: string) {
  const c = ctx();
  if (!poolCache.length) poolCache = await F.listPools(c);
  const p = await F.getPool(c, address);
  const v = p.view;
  const me = wallet()?.publicKey;
  const venues = (await F.listVenues(c)).filter(x => x.pool === v.address);
  const pf = me ? await F.portfolio(c, poolCache) : null;
  const mine = pf?.holdings.find(x => x.pool.view.address === v.address);
  const t = BigInt((await c.conn.getBlockTime(await c.conn.getSlot()).catch(() => null)) ?? Math.floor(Date.now() / 1000));

  const info = h('table', {}, h('tbody', {},
    ...([['Pool', v.address], ['Share mint', v.shareMint], ['Name', `${p.name ?? ''} (${p.symbol ?? ''})`], ['Supply', F.fmt(v.supply, shareDecimals)], ['Swap fee', pct(v.swapFee)],
      ['Creator', v.creator], ['Hook', v.hookProgram ? `${v.hookProgram} (flags ${v.hookFlags})` : 'none'], ['Inner pools', v.innerPools.join(', ') || 'none'],
      ['Your shares', mine ? F.fmt(mine.balance, shareDecimals) : '0']] as [string, string][]).map(([k, x]) => h('tr', {}, h('th', {}, k), h('td', { class: 'mono' }, x)))));
  const tokens = h('table', {}, h('thead', {}, h('tr', {}, ...['#', 'Token', 'Weight', 'Reserve', 'Holder fees owed', 'Protocol owed', 'Donation'].map(x => h('th', {}, x)))),
    h('tbody', {}, ...v.tokens.map((x, i) => h('tr', {}, h('td', {}, i), h('td', {}, sym(x.mint), x.innerPool ? h('a', { href: `#/pool/${x.innerPool}`, class: 'muted' }, ' nested →') : null, h('div', { class: 'mono muted' }, x.mint)),
      h('td', {}, pct(x.weight)), h('td', {}, F.fmt(x.reserve, x.decimals)), h('td', {}, F.fmt(x.holderFeesOwed, x.decimals)), h('td', {}, F.fmt(x.protocolOwed, x.decimals)),
      h('td', {}, BigInt(x.donationAmount) ? `${F.fmt(x.donationAmount, x.decimals)} until ${new Date(Number(x.donationEnd) * 1000).toLocaleString()}` : '—')))));
  const tokenSelect = (sel = 0, filter: (t: F.Token) => boolean = () => true) => h('select', {}, ...v.tokens.map((x, i) => filter(x) ? h('option', { value: i, selected: i === sel }, sym(x.mint)) : null));
  const cards: HTMLElement[] = [];

  if (!v.started) {
    const amounts = v.tokens.map(x => input({ placeholder: `${sym(x.mint)} amount` }));
    const shares = input({ value: '1' });
    cards.push(h('section', { class: 'card' }, h('h3', {}, 'Finish the launch'),
      h('p', { class: 'muted' }, 'Run in order. Holder records are needed before any share can move; Start makes the initial deposit.'),
      h('div', { class: 'row' }, action('1. Hook metadata', () => F.initHookMeta(c, p), false), action('2. Register holders', () => F.registerLaunchHolders(c, p), false)),
      ...v.tokens.map((x, i) => field(sym(x.mint), amounts[i])), field('Shares', shares),
      action('3. Start', () => F.startPool(c, p, F.parse(val(shares), shareDecimals), v.tokens.map((x, i) => F.parse(val(amounts[i]), x.decimals))))));
  } else {
    // Swap
    const si = tokenSelect(0), so = tokenSelect(1), amt = input({ placeholder: 'amount' }), mode = h('select', {}, h('option', { value: 'in' }, 'exact in'), h('option', { value: 'out' }, 'exact out'));
    const slipIn = input({ value: '50', style: 'width:5rem' }), out = h('div', { class: 'out muted' });
    const preview = () => {
      try {
        const [i, o] = [Number(si.value), Number(so.value)];
        const exactIn = mode.value === 'in';
        const a = F.parse(val(amt) || '0', v.tokens[exactIn ? i : o].decimals);
        if (!a) return out.replaceChildren();
        const r = F.quoteOffline(c, p, i, o, exactIn, a, t);
        out.textContent = r ? `in ${F.fmt(r.amountIn, v.tokens[i].decimals)} ${sym(v.tokens[i].mint)} → out ${F.fmt(r.amountOut, v.tokens[o].decimals)} ${sym(v.tokens[o].mint)} (fee ${F.fmt(r.paidFee, v.tokens[i].decimals)})` : 'the pool would reject this swap';
      } catch (e) { out.textContent = (e as Error).message; }
    };
    [si, so, amt, mode].forEach(e => (e.oninput = preview));
    const args = () => { const [i, o] = [Number(si.value), Number(so.value)]; const exactIn = mode.value === 'in'; return [i, o, exactIn, F.parse(val(amt), v.tokens[exactIn ? i : o].decimals)] as const; };
    cards.push(h('section', { class: 'card' }, h('h3', {}, 'Swap'), field('From', si), field('To', so), field('Mode', mode), field('Amount', amt), field('Slippage (bps)', slipIn), out,
      h('div', { class: 'row' },
        h('button', { onclick: async () => { try { const [i, o, e, a] = args(); const r = await F.quote(c, p, i, o, e, a); out.textContent = `on-chain quote: in ${F.fmt(r.amountIn, v.tokens[i].decimals)} → out ${F.fmt(r.amountOut, v.tokens[o].decimals)} (fee ${F.fmt(r.paidFee, v.tokens[i].decimals)})`; } catch (e) { out.textContent = (e as Error).message; } } }, 'Quote on-chain'),
        action('Swap', () => { const [i, o, e, a] = args(); return F.swap(c, p, i, o, e, a, Number(val(slipIn))); }))));

    // Join / exit
    const js = input({ placeholder: 'shares' }), jout = h('div', { class: 'out muted' });
    js.oninput = () => { try { jout.textContent = F.previewJoin(c, p, F.parse(val(js) || '0', shareDecimals)).map((x, i) => `${F.fmt(x, v.tokens[i].decimals)} ${sym(v.tokens[i].mint)}`).join(' + '); } catch (e) { jout.textContent = (e as Error).message; } };
    cards.push(h('section', { class: 'card' }, h('h3', {}, 'Join'), field('Shares', js), jout, action('Join', () => F.join(c, p, F.parse(val(js), shareDecimals)))));
    const xs = input({ placeholder: 'shares' }), xout = h('div', { class: 'out muted' });
    const defer = v.tokens.map(x => input({ type: 'checkbox', disabled: !!x.innerPool, title: x.innerPool ? 'nested shares cannot be deferred' : '' }));
    xs.oninput = () => { try { xout.textContent = F.previewExit(c, p, F.parse(val(xs) || '0', shareDecimals)).map((x, i) => `${F.fmt(x, v.tokens[i].decimals)} ${sym(v.tokens[i].mint)}`).join(' + '); } catch (e) { xout.textContent = (e as Error).message; } };
    cards.push(h('section', { class: 'card' }, h('h3', {}, 'Exit'), field('Shares', xs), xout,
      h('div', { class: 'row' }, h('span', { class: 'muted' }, 'Defer:'), ...v.tokens.map((x, i) => h('label', {}, defer[i], ` ${sym(x.mint)}`))),
      h('p', { class: 'muted' }, 'Deferred tokens stay in custody; claim them from Portfolio.'),
      action('Exit', () => F.exit(c, p, F.parse(val(xs), shareDecimals), defer.reduce((m, d, i) => m | (d.checked ? 1 << i : 0), 0)))));

    // Fees
    const mints = feeMints(p);
    const earned = mine?.earned ?? [];
    const picks = mints.map((_, i) => input({ type: 'checkbox', checked: BigInt(earned[i] ?? 0) > 0n }));
    cards.push(h('section', { class: 'card' }, h('h3', {}, 'Holder fees'),
      mine?.registered ? h('table', {}, h('tbody', {}, ...mints.map((m, i) => h('tr', {}, h('td', {}, picks[i]), h('td', {}, sym(m), i >= v.tokenCount ? h('span', { class: 'muted' }, ' (inner)') : null), h('td', {}, F.fmt(earned[i] ?? '0', tokenDecimals(p, m)))))))
        : h('p', { class: 'muted' }, 'No registered share account for this wallet.'),
      action('Claim selected', () => F.claimFees(c, p, picks.flatMap((x, i) => (x.checked ? [i] : []))))));

    // Donate / protocol
    const di = tokenSelect(0), da = input({ placeholder: 'amount' });
    cards.push(h('section', { class: 'card' }, h('h3', {}, 'Donate'), h('p', { class: 'muted' }, '30% protocol, 70% released to holders over 24h.'), field('Token', di), field('Amount', da),
      action('Donate', () => F.donate(c, p, Number(di.value), F.parse(val(da), v.tokens[Number(di.value)].decimals)))));
    cards.push(h('section', { class: 'card' }, h('h3', {}, 'Pay protocol (permissionless)'),
      h('table', {}, h('tbody', {}, ...mints.map((m, i) => h('tr', {}, h('td', {}, sym(m)), h('td', {}, F.fmt(v.protocolOwedByFeeToken[i] ?? '0', tokenDecimals(p, m))),
        h('td', {}, BigInt(v.protocolOwedByFeeToken[i] ?? 0) > 0n ? action('Pay', () => F.payProtocol(c, p, i), false) : null)))))));

    // Transfer shares
    const to = input({ placeholder: 'recipient wallet' }), ta = input({ placeholder: 'shares' });
    cards.push(h('section', { class: 'card' }, h('h3', {}, 'Send shares'), h('p', { class: 'muted' }, 'Token-2022 transfer with the hook accounts; registers the recipient holder if needed.'),
      field('To', to), field('Shares', ta), action('Send', () => F.transferShares(c, p, val(to), F.parse(val(ta), shareDecimals)))));
  }

  // Routes start from this pool's page but may use any pool.
  if (v.started) cards.push(routeCard(c, p));

  return [h('h2', {}, `${p.name ?? 'Pool'} `, h('span', { class: 'muted' }, `#${v.id} ${p.symbol ?? ''}`)), info, h('h3', {}, 'Tokens'), tokens,
    venues.length ? h('p', {}, `Venues: ${venues.map(x => `${short(x.owner)}${x.stakePool ? ' (staked)' : ''}`).join(', ')}`) : null,
    h('div', { class: 'grid' }, ...cards)];
}

function routeCard(c: F.Ctx, first: F.Pool) {
  type Row = { pool: HTMLSelectElement; i: HTMLSelectElement; o: HTMLSelectElement };
  const live = poolCache.filter(p => p.view.started);
  const rows: Row[] = [];
  const list = h('div'), amount = input({ placeholder: 'first step amount in' }), out = h('div', { class: 'out muted' });
  const fillTokens = (r: Row) => {
    const p = live.find(x => x.view.address === r.pool.value)!;
    for (const s of [r.i, r.o]) s.replaceChildren(...p.view.tokens.map((t, k) => h('option', { value: k }, sym(t.mint))));
    r.o.value = '1';
  };
  const add = () => {
    if (rows.length >= 8) return;
    const r: Row = { pool: h('select', {}, ...live.map(p => h('option', { value: p.view.address, selected: p.view.address === first.view.address }, poolName(p)))), i: h('select'), o: h('select') };
    r.pool.onchange = () => fillTokens(r);
    fillTokens(r);
    rows.push(r);
    list.append(h('div', { class: 'row' }, `${rows.length}.`, r.pool, r.i, '→', r.o));
  };
  add();
  const steps = (): F.Step[] => rows.map((r, k) => {
    const pool = live.find(x => x.view.address === r.pool.value)!;
    const i = Number(r.i.value);
    return { pool, i, o: Number(r.o.value), exactIn: true, amount: k === 0 ? F.parse(val(amount), pool.view.tokens[i].decimals) : 'max' };
  });
  return h('section', { class: 'card' }, h('h3', {}, 'Route (multi-step)'),
    h('p', { class: 'muted' }, 'Exact-in steps; each later step spends the previous output. Over ~3 steps goes out as v0 with a lookup table.'),
    list, h('div', { class: 'row' }, h('button', { onclick: add }, '+ step'), h('button', { onclick: () => { rows.pop(); list.lastElementChild?.remove(); } }, '− step')),
    field('Amount', amount), out,
    h('div', { class: 'row' },
      h('button', { onclick: async () => { try { const s = steps(); const q = await F.quoteRoute(c, s); const last = s.at(-1)!; out.textContent = `out ${F.fmt(q.at(-1)!.amountOut, last.pool.view.tokens[last.o].decimals)} ${sym(last.pool.view.tokens[last.o].mint)}`; } catch (e) { out.textContent = (e as Error).message; } } }, 'Quote'),
      action('Send route', () => F.route(c, steps()))));
}

async function launch() {
  const c = ctx();
  if (!poolCache.length) poolCache = await F.listPools(c);
  const known = [...(local?.mints ?? []).map(m => ({ mint: m.mint, label: m.symbol })), ...poolCache.filter(p => p.view.started).map(p => ({ mint: p.view.shareMint, label: `${p.symbol} share (nested)` }))];
  const rows = h('div');
  const add = () => {
    if (rows.children.length >= 8) return;
    const mint = input({ placeholder: 'mint address', list: 'mints', class: 'mono' }), weight = input({ placeholder: 'weight %', style: 'width:6rem' });
    rows.append(h('div', { class: 'row' }, mint, weight));
  };
  add(); add();
  const fee = input({ value: '0.3' }), name = input({ value: 'My Index' }), symbol = input({ value: 'MIDX' }), hook = input({ placeholder: local?.noopHook ? `optional, e.g. ${local.noopHook}` : 'optional approved hook program', class: 'mono' });
  const create = action('Create pool', async () => {
    const tokens = Array.from(rows.children).map(r => {
      const [m, w] = [...r.querySelectorAll('input')] as HTMLInputElement[];
      const inner = poolCache.find(p => p.view.shareMint === val(m));
      return { mint: val(m), weight: F.parse(val(w), 16), innerPool: inner?.view.address ?? null };
    });
    const sum = tokens.reduce((s, t) => s + t.weight, 0n);
    if (sum !== F.WAD) throw new Error(`weights must sum to 100% (got ${F.fmt(sum, 16)}%)`);
    const r = await F.createPool(c, { tokens, swapFee: F.parse(val(fee), 16), hookProgram: val(hook) || null, name: val(name), symbol: val(symbol) });
    poolCache = [];
    location.hash = `#/pool/${r.pool}`;
    return r;
  });
  return [h('h2', {}, 'Launch a pool'),
    h('datalist', { id: 'mints' }, ...known.map(k => h('option', { value: k.mint }, k.label))),
    h('section', { class: 'card' },
      h('p', { class: 'muted' }, '2–8 tokens, weights summing to 100%. A share mint of another pool becomes a nested (inner) pool. The pool page then walks you through hook metadata, holder records and the initial deposit.'),
      rows, h('div', { class: 'row' }, h('button', { onclick: add }, '+ token'), h('button', { onclick: () => rows.children.length > 2 && rows.lastElementChild!.remove() }, '− token')),
      field('Swap fee %', fee), field('Pool hook', hook), field('Share name', name), field('Share symbol', symbol), create)];
}

async function portfolio() {
  const c = ctx();
  if (!signedIn()) return [h('p', {}, 'Pick or create a wallet (top right).')];
  poolCache = await F.listPools(c);
  const pf = await F.portfolio(c, poolCache);
  const me = wallet()!.publicKey.toBase58();
  return [h('h2', {}, 'Portfolio'),
    local ? h('p', { class: 'muted' }, 'Localnet test tokens: ', h('code', {}, `npm run localnet -- fund ${me}`)) : null,
    h('h3', {}, 'Shares'),
    h('table', {}, h('thead', {}, h('tr', {}, ...['Pool', 'Shares', 'Claimable fees', ''].map(x => h('th', {}, x)))),
      h('tbody', {}, ...pf.holdings.map(x => {
        const slots = (x.earned ?? []).map((e, i) => [i, BigInt(e)] as const).filter(([, e]) => e > 0n);
        return h('tr', {}, h('td', {}, h('a', { href: `#/pool/${x.pool.view.address}` }, poolName(x.pool))), h('td', {}, F.fmt(x.balance, shareDecimals)),
          h('td', {}, x.registered ? (slots.map(([i, e]) => `${F.fmt(e, tokenDecimals(x.pool, feeMints(x.pool)[i]))} ${sym(feeMints(x.pool)[i])}`).join(', ') || '—') : 'not registered'),
          h('td', {}, slots.length ? action('Claim all', () => F.claimFees(c, x.pool, slots.map(([i]) => i)), false) : null));
      }))),
    h('h3', {}, 'Deferred exits'),
    pf.deferred.length ? h('table', {}, h('tbody', {}, ...pf.deferred.map(d => h('tr', {}, h('td', {}, sym(d.mint)), h('td', {}, F.fmt(d.amount, local?.mints.find(m => m.mint === d.mint)?.decimals ?? 0)),
      h('td', {}, action('Claim', () => F.claimDeferred(c, d.mint, d.tokenProgram), false)))))) : h('p', { class: 'muted' }, 'None.'),
    h('h3', {}, 'Staked LeanAMM positions'),
    pf.staked.length ? h('table', {}, h('tbody', {}, ...pf.staked.map(s => {
      const p = poolCache.find(x => x.view.address === s.stakePoolState?.pool);
      if (!p || !s.stakePoolState || !s.venueShareAccount) return h('tr', {}, h('td', {}, s.position));
      const vsa = s.venueShareAccount, amm = s.stakePoolState.ammPool;
      // Claimable is as of the last harvest, so every non-nested slot gets a button (the claim harvests first).
      const slots = s.claimable.map((e, i) => [i, e] as const).filter(([i]) => !p.view.tokens[i]?.innerPool);
      const claimable = slots.filter(([, e]) => e > 0n);
      return h('tr', {}, h('td', { class: 'mono' }, short(s.position)), h('td', {}, poolName(p)), h('td', {}, s.staked ? `staked, liquidity ${s.liquidity}` : 'unstaked'),
        h('td', {}, claimable.map(([i, e]) => `${F.fmt(e, tokenDecimals(p, feeMints(p)[i]))} ${sym(feeMints(p)[i])}`).join(', ') || '—'),
        h('td', { class: 'row' }, ...slots.map(([i]) => action(`Claim ${sym(feeMints(p)[i])}`, () => F.claimStaked(c, p, vsa, amm, s.position, i), false)),
          s.staked ? action('Unstake', () => F.unstake(c, p, vsa, amm, s.position, s.nftMint), false) : action('Restake', () => F.stake(c, p, vsa, amm, s.position), false)));
    }))) : h('p', { class: 'muted' }, 'None.')];
}

async function venues() {
  const c = ctx();
  poolCache = await F.listPools(c);
  const list = await F.listVenues(c);
  const live = poolCache;
  const poolSel = () => h('select', {}, ...live.map(p => h('option', { value: p.view.address }, poolName(p))));
  const venueSel = () => h('select', {}, ...list.map(v => h('option', { value: v.owner }, `${short(v.owner)} · ${poolName(live.find(p => p.view.address === v.pool)!)}`)));
  const poolOf = (vsa: string) => live.find(p => p.view.address === list.find(v => v.owner === vsa)?.pool)!;
  const slotSel = (vs: HTMLSelectElement) => {
    const s = h('select');
    const fill = () => { const p = poolOf(vs.value); s.replaceChildren(...(p ? feeMints(p).map((m, i) => h('option', { value: i }, sym(m))) : [])); };
    vs.addEventListener('change', fill); fill();
    return s;
  };

  const rp = poolSel(), amm = input({ placeholder: 'LeanAMM V2 pool address', class: 'mono' }), owner = input({ placeholder: 'or: any owner wallet', class: 'mono' });
  const cv = venueSel(), cs = slotSel(cv);
  const sv = venueSel(), samm = input({ placeholder: 'LeanAMM V2 pool address', class: 'mono' });
  const kv = venueSel(), pos = input({ placeholder: 'LeanAMM position address', class: 'mono' });
  const av = venueSel(), na = input({ placeholder: 'new adapter (key in this browser)', class: 'mono' });
  const tv = venueSel(), ts = slotSel(tv);
  const ammOf = (vsa: string) => list.find(v => v.owner === vsa)?.stakePool?.ammPool;
  return [h('h2', {}, 'LeanAMM V2 venues'),
    h('table', {}, h('thead', {}, h('tr', {}, ...['Venue share account', 'Pool', 'Adapter', 'Active from slot', 'Staking'].map(x => h('th', {}, x)))),
      h('tbody', {}, ...list.map(v => h('tr', {}, h('td', { class: 'mono' }, v.owner), h('td', {}, v.pool ? poolName(live.find(p => p.view.address === v.pool)!) : '?'),
        h('td', { class: 'mono' }, short(v.adapter)), h('td', {}, v.activationSlot), h('td', {}, v.stakePool ? `LeanAMM ${short(v.stakePool.ammPool)}, liquidity ${v.stakePool.stakedLiquidity}` : v.staked ? 'staked' : '—'))))),
    h('div', { class: 'grid' },
      h('section', { class: 'card' }, h('h3', {}, 'Register a venue (adapter)'),
        h('p', { class: 'muted' }, 'Signed by an approved adapter. Creates the empty share vault and its holder record, then flags it. Register a LeanAMM vault before LeanAMM funds it.'),
        field('Pool', rp), field('LeanAMM pool', amm), field('Owner', owner),
        action('Register venue', () => {
          const p = live.find(x => x.view.address === rp.value)!;
          return F.registerVenue(c, p, val(amm) ? F.leanAmmVault(p, val(amm)).authority.toBase58() : val(owner));
        })),
      h('section', { class: 'card' }, h('h3', {}, 'Collect venue fees (adapter)'), field('Venue', cv), field('Fee token', cs),
        action('Collect', () => F.claimVenueFees(c, poolOf(cv.value), cv.value, Number(cs.value)))),
      h('section', { class: 'card' }, h('h3', {}, 'Open staking (adapter)'), h('p', { class: 'muted' }, 'From now on the venue\'s fees go to staked LeanAMM LPs; what it earned before goes to the protocol. Once only.'),
        field('Venue', sv), field('LeanAMM pool', samm), action('Open staking', () => F.initStaking(c, poolOf(sv.value), sv.value, val(samm)))),
      h('section', { class: 'card' }, h('h3', {}, 'Stake a LeanAMM position'), field('Venue', kv), field('Position', pos),
        h('div', { class: 'row' },
          action('Stake NFT', () => F.stake(c, poolOf(kv.value), kv.value, ammOf(kv.value)!, val(pos))),
          action('Unstake', async () => F.unstake(c, poolOf(kv.value), kv.value, ammOf(kv.value)!, val(pos), await F.positionNft(c, val(pos))), false)),
        h('p', { class: 'muted' }, 'Claim staked fees from Portfolio.')),
      h('section', { class: 'card' }, h('h3', {}, 'Change a venue adapter (manager)'), h('p', { class: 'muted' }, 'The new adapter co-signs, so its key must be in this browser.'),
        field('Venue', av), field('New adapter', na), action('Change adapter', () => F.setVenueAdapter(c, av.value, val(na)))),
      h('section', { class: 'card' }, h('h3', {}, 'Revoked venue fees → protocol'), h('p', { class: 'muted' }, 'Anyone, after the venue\'s adapter is revoked.'),
        field('Venue', tv), field('Fee token', ts), action('Route to protocol', () => F.venueFeesToProtocol(c, poolOf(tv.value), tv.value, Number(ts.value)))))];
}

async function admin() {
  const c = ctx();
  const s = settings();
  const rpc = input({ value: s.rpc, class: 'wide', disabled: s.cluster !== 'custom' }), prog = input({ value: s.program, class: 'wide mono', disabled: s.cluster === 'localnet' && !!local });
  const conn = h('section', { class: 'card' }, h('h3', {}, 'Connection'),
    h('p', { class: 'muted' }, 'Pick the cluster at the top right. Localnet takes its program id from npm run localnet; devnet and custom need the deployed program id.'),
    field('RPC', rpc), field('Program id', prog),
    h('button', { onclick: () => { store.set('settings', { ...store.get('settings', {}), cluster: s.cluster, rpc: val(rpc), program: val(prog) }); route(); } }, 'Save'));
  let g;
  try { g = await F.globalState(c); } catch (e) { return [h('h2', {}, 'Admin'), h('p', { class: 'err' }, (e as Error).message), conn]; }
  const ad = input({ placeholder: 'adapter authority', class: 'mono' }), hp = input({ placeholder: 'hook program', class: 'mono', value: local?.noopHook ?? '' });
  const mode = h('select', {}, h('option', { value: 0 }, 'before + after'), h('option', { value: 1 }, 'before only'), h('option', { value: 2 }, 'after only'));
  return [h('h2', {}, 'Admin'),
    h('table', {}, h('tbody', {}, ...([['Program', c.program.toBase58()], ['Manager', g.manager], ['Protocol recipient', g.protocol], ['Pools', g.poolCount]] as [string, string][])
      .map(([k, x]) => h('tr', {}, h('th', {}, k), h('td', { class: 'mono' }, x))))),
    h('div', { class: 'grid' },
      h('section', { class: 'card' }, h('h3', {}, 'Adapters (manager)'), field('Authority', ad),
        h('div', { class: 'row' }, action('Approve', () => F.setAdapter(c, val(ad), true)), action('Revoke', () => F.setAdapter(c, val(ad), false), false))),
      h('section', { class: 'card' }, h('h3', {}, 'Pool hooks (manager)'), field('Program', hp), field('Mode', mode),
        h('div', { class: 'row' }, action('Approve', () => F.setHookApproved(c, val(hp), true, Number(mode.value))), action('Revoke', () => F.setHookApproved(c, val(hp), false, Number(mode.value)), false))),
      conn)];
}

// ------------------------------------------------------------------ router

async function render() {
  const hash = location.hash.slice(1) || '/';
  document.querySelectorAll('nav a').forEach(a => a.classList.toggle('on', a.getAttribute('href') === `#${hash.startsWith('/pool/') ? '/' : hash}`));
  const view = $('view');
  try {
    const page = hash.startsWith('/pool/') ? await pool(hash.slice(6))
      : hash === '/launch' ? await launch() : hash === '/portfolio' ? await portfolio() : hash === '/venues' ? await venues() : hash === '/admin' ? await admin() : await pools();
    view.replaceChildren(...page.filter((x): x is HTMLElement => !!x));
  } catch (e) {
    view.replaceChildren(h('p', { class: 'err' }, (e as Error).message), h('p', { class: 'muted' }, 'Check the RPC and program id on the Admin page.'));
  }
}
function route() { renderWallet(); render(); }

await initSzr(await (await fetch('/szr.wasm')).arrayBuffer());
// localnet.json (test mints, program id) applies only to the localnet cluster.
if ((store.get<Partial<Settings>>('settings', {}).cluster ?? 'localnet') === 'localnet') local = await fetch('/localnet.json').then(r => (r.ok ? r.json() : null)).catch(() => null);
// Dev only: `?mockwallet` registers a keypair-backed Wallet Standard wallet (src/mockWallet.ts).
if (import.meta.env.DEV && new URLSearchParams(location.search).has('mockwallet')) {
  const secret = store.get<number[] | null>('mockSecret', null) ?? [...Keypair.generate().secretKey];
  store.set('mockSecret', secret);
  (await import('./mockWallet.ts')).registerMock(Keypair.fromSecretKey(Uint8Array.from(secret)));
}
// Extensions register asynchronously: refresh the list, and reconnect the last one silently.
standardWallets(() => {
  const active = store.get<string | null>('active', null);
  if (active?.startsWith('std:') && !std) useStandard(active.slice(4), true); else renderWallet();
});
window.addEventListener('hashchange', route);
const last = store.get<string | null>('active', null);
if (last?.startsWith('std:') && standardWallets().some(w => `std:${w.name}` === last)) await useStandard(last.slice(4), true); else route();
