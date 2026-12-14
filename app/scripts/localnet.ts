// npm run localnet              start a fresh solana-test-validator with IndexPools, LeanAMM V2 and a
//                               no-op pool hook, initialize Global, create 8 test mints, write public/localnet.json
// npm run localnet -- fund ADDR send ADDR 100 SOL and 1,000,000 of every test token
// npm run localnet -- stop      stop the validator this script started
import { spawn } from 'node:child_process';
import { existsSync, mkdirSync, openSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { Keypair, PublicKey } from '@solana/web3.js';
import { szr } from '../src/szr.ts';
import { initialize, setHookApproved, LEAN_AMM_V2, TOKEN, TOKEN_2022 } from '../src/flows.ts';
import { airdrop, conn, createMint, ctxFor, fund, keyPath, keypair, loadWasm, REPO, RPC, STATE, CONFIG, type LocalConfig, type MintInfo } from './lib.ts';

const PID = join(STATE, 'validator.pid');

function stop() {
  if (!existsSync(PID)) return;
  try { process.kill(Number(readFileSync(PID, 'utf8')), 'SIGTERM'); } catch { /* already gone */ }
  rmSync(PID);
}

async function waitForRpc() {
  for (let i = 0; i < 120; i++) {
    try { await conn().getSlot(); return; } catch { await new Promise(r => setTimeout(r, 500)); }
  }
  throw new Error(`validator did not come up; see ${join(STATE, 'validator.log')}`);
}

async function start() {
  await loadWasm();
  stop();
  rmSync(STATE, { recursive: true, force: true });
  // Global uses the fixed bump 255, so the program id must make ["glob", 0^32, 255] off-curve.
  let program: Keypair;
  do program = Keypair.generate(); while (!offCurve(program.publicKey));
  mkdirSync(STATE, { recursive: true });
  writeFileSync(keyPath('program'), JSON.stringify([...program.secretKey]));
  const manager = keypair('manager');
  const protocol = keypair('protocol');
  const noop = keypair('noop-hook');
  const log = openSync(join(STATE, 'validator.log'), 'w');
  const v = spawn('solana-test-validator', [
    '--reset', '--quiet', '--ledger', join(STATE, 'ledger'),
    '--upgradeable-program', keyPath('program'), join(REPO, 'build', 'szr_index_pools.so'), manager.publicKey.toBase58(),
    '--bpf-program', LEAN_AMM_V2.toBase58(), join(REPO, 'client', 'tests', 'programs', 'lean_amm_v2.so'),
    '--bpf-program', keyPath('noop-hook'), join(REPO, 'client', 'tests', 'fixtures', 'noop.so'),
  ], { detached: true, stdio: ['ignore', log, log] });
  writeFileSync(PID, String(v.pid));
  v.unref();
  await waitForRpc();
  const c = conn();
  await airdrop(c, manager.publicKey, 10_000);
  const ctx = ctxFor(manager, { program: program.publicKey.toBase58() } as LocalConfig);
  await initialize(ctx, protocol.publicKey);
  await setHookApproved(ctx, noop.publicKey.toBase58(), true, 0);
  const mints: MintInfo[] = [];
  const specs: [string, number, PublicKey][] = [
    ['USDC', 6, TOKEN], ['WSOL', 9, TOKEN], ['JUP', 6, TOKEN_2022], ['BONK', 5, TOKEN],
    ['PYUSD', 6, TOKEN_2022], ['WIF', 6, TOKEN], ['RAY', 6, TOKEN], ['JTO', 9, TOKEN_2022],
  ];
  for (const [symbol, decimals, tp] of specs) {
    const mint = await createMint(ctx, manager.publicKey, decimals, tp);
    mints.push({ mint: mint.toBase58(), symbol, decimals, tokenProgram: tp.toBase58() });
  }
  const cfg: LocalConfig = { rpc: RPC, program: program.publicKey.toBase58(), protocol: protocol.publicKey.toBase58(), manager: manager.publicKey.toBase58(), noopHook: noop.publicKey.toBase58(), mints };
  writeFileSync(CONFIG, JSON.stringify(cfg, null, 2));
  await fund(manager.publicKey, 1_000_000n, cfg);
  console.log(`validator pid ${v.pid}, rpc ${RPC}`);
  console.log(`program ${cfg.program} (Global initialized, manager ${cfg.manager})`);
  console.log(`manager key: ${keyPath('manager')} (import it in the app's wallet menu for admin actions)`);
  console.log(`test mints: ${mints.map(m => m.symbol).join(', ')}; fund a wallet with: npm run localnet -- fund <address>`);
}

function offCurve(program: PublicKey) {
  try { szr('pda', { program, kind: 'global' }); return true; } catch { return false; }
}

const [cmd, arg] = process.argv.slice(2);
if (cmd === 'stop') stop();
else if (cmd === 'fund') { await loadWasm(); await fund(new PublicKey(arg)); console.log(`funded ${arg}`); }
else await start();
