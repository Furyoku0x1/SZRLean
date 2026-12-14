// Node-side helpers shared by scripts/localnet.ts and scripts/e2e.ts.
import { readFileSync, writeFileSync, existsSync, mkdirSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { Connection, Keypair, PublicKey, SystemProgram, TransactionInstruction, type Signer } from '@solana/web3.js';
import { Buffer } from 'buffer';
import { initSzr } from '../src/szr.ts';
import { keypairWallet, send } from '../src/chain.ts';
import { ata, TOKEN, type Ctx } from '../src/flows.ts';
import { build } from '../src/szr.ts';

export const APP = join(dirname(fileURLToPath(import.meta.url)), '..');
export const REPO = join(APP, '..');
export const STATE = join(APP, '.localnet');
export const CONFIG = join(APP, 'public', 'localnet.json');
export const RPC = 'http://127.0.0.1:8899';

export type MintInfo = { mint: string; symbol: string; decimals: number; tokenProgram: string };
export type LocalConfig = { rpc: string; program: string; protocol: string; manager: string; noopHook: string; mints: MintInfo[] };

export async function loadWasm() {
  await initSzr(readFileSync(join(APP, 'public', 'szr.wasm')));
}

export function keypair(name: string, make = true): Keypair {
  mkdirSync(STATE, { recursive: true });
  const path = join(STATE, `${name}.json`);
  if (existsSync(path)) return Keypair.fromSecretKey(Uint8Array.from(JSON.parse(readFileSync(path, 'utf8'))));
  if (!make) throw new Error(`${path} missing: run npm run localnet first`);
  const kp = Keypair.generate();
  writeFileSync(path, JSON.stringify([...kp.secretKey]));
  return kp;
}
export const keyPath = (name: string) => join(STATE, `${name}.json`);

export const config = (): LocalConfig => JSON.parse(readFileSync(CONFIG, 'utf8'));
export const conn = () => new Connection(RPC, 'confirmed');
export const ctxFor = (kp: Keypair, cfg = config()): Ctx => ({ conn: conn(), program: new PublicKey(cfg.program), wallet: keypairWallet(kp) });

export async function airdrop(c: Connection, to: PublicKey, sol: number) {
  const sig = await c.requestAirdrop(to, sol * 1e9);
  await c.confirmTransaction({ signature: sig, ...(await c.getLatestBlockhash()) }, 'confirmed');
}

/** A classic or Token-2022 mint whose authority is `authority`. */
export async function createMint(ctx: Ctx, authority: PublicKey, decimals: number, tokenProgram: PublicKey, mint = Keypair.generate()) {
  const space = 82;
  const create = SystemProgram.createAccount({
    fromPubkey: ctx.wallet.publicKey, newAccountPubkey: mint.publicKey, space, programId: tokenProgram,
    lamports: await ctx.conn.getMinimumBalanceForRentExemption(space),
  });
  const init = new TransactionInstruction({
    programId: tokenProgram, keys: [{ pubkey: mint.publicKey, isSigner: false, isWritable: true }],
    data: Buffer.concat([Buffer.from([20, decimals]), authority.toBuffer(), Buffer.from([0])]),
  });
  await send(ctx.conn, ctx.wallet, [create, init], [mint]);
  return mint.publicKey;
}

export function mintToIx(mint: PublicKey, dest: PublicKey, authority: PublicKey, amount: bigint, tokenProgram: PublicKey) {
  const data = Buffer.alloc(9);
  data[0] = 7;
  data.writeBigUInt64LE(amount, 1);
  return new TransactionInstruction({
    programId: tokenProgram, data,
    keys: [{ pubkey: mint, isSigner: false, isWritable: true }, { pubkey: dest, isSigner: false, isWritable: true }, { pubkey: authority, isSigner: true, isWritable: false }],
  });
}

/** Faucet: SOL plus `units` whole tokens of every test mint to `owner`. Signed by the manager (mint authority). */
export async function fund(owner: PublicKey, units = 1_000_000n, cfg = config()) {
  const manager = keypair('manager', false);
  const ctx = ctxFor(manager, cfg);
  await airdrop(ctx.conn, owner, 100);
  const ixs = cfg.mints.flatMap(m => [
    ...build('createAta', { payer: manager.publicKey, owner, mint: m.mint, tokenProgram: m.tokenProgram }),
    mintToIx(new PublicKey(m.mint), ata(owner, m.mint, m.tokenProgram), manager.publicKey, units * 10n ** BigInt(m.decimals), new PublicKey(m.tokenProgram)),
  ]);
  for (let i = 0; i < ixs.length; i += 8) await send(ctx.conn, ctx.wallet, ixs.slice(i, i + 8));
}

export const TOKEN_CLASSIC = TOKEN;
export type { Signer };
