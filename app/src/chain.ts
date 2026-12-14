// RPC and transaction plumbing: signing, v0 + address lookup tables for wide transactions.
import {
  AddressLookupTableAccount, AddressLookupTableProgram, ComputeBudgetProgram, Connection, Keypair, PublicKey,
  SendTransactionError, TransactionInstruction, TransactionMessage, VersionedTransaction,
} from '@solana/web3.js';
import { Buffer } from 'buffer';

/** A signer: a dev keypair, or a Wallet Standard wallet (src/wallets.ts). */
export interface Wallet {
  publicKey: PublicKey;
  sign(tx: VersionedTransaction): Promise<VersionedTransaction>;
  /** Several transactions in one wallet prompt. */
  signAll(txs: VersionedTransaction[]): Promise<VersionedTransaction[]>;
}

export const keypairWallet = (kp: Keypair): Wallet => ({
  publicKey: kp.publicKey,
  sign: async tx => { tx.sign([kp]); return tx; },
  signAll: async txs => { txs.forEach(tx => tx.sign([kp])); return txs; },
});

export type Sent = { signature: string; logs: string[]; lookupTable?: string };

const MAX_TX = 1232;
const budget = () => ComputeBudgetProgram.setComputeUnitLimit({ units: 1_400_000 });

function compile(payer: PublicKey, blockhash: string, ixs: TransactionInstruction[], alts: AddressLookupTableAccount[] = []) {
  return new VersionedTransaction(new TransactionMessage({ payerKey: payer, recentBlockhash: blockhash, instructions: ixs }).compileToV0Message(alts));
}

function fits(tx: VersionedTransaction): boolean {
  try { return tx.serialize().length <= MAX_TX; } catch { return false; }
}

const sleep = (ms: number) => new Promise(r => setTimeout(r, ms));

/** A lookup table holding every non-signer, non-program key of `ixs`, ready to use. */
async function lookupTable(conn: Connection, wallet: Wallet, ixs: TransactionInstruction[], pre: Group[]): Promise<AddressLookupTableAccount> {
  const programs = new Set(ixs.map(i => i.programId.toBase58()));
  const keys = [...new Set(ixs.flatMap(i => i.keys.filter(k => !k.isSigner).map(k => k.pubkey.toBase58())))]
    .filter(k => !programs.has(k)).map(k => new PublicKey(k));
  const slot = await conn.getSlot('confirmed');
  const [create, table] = AddressLookupTableProgram.createLookupTable({ authority: wallet.publicKey, payer: wallet.publicKey, recentSlot: slot - 1 });
  const extends_: TransactionInstruction[] = [];
  for (let i = 0; i < keys.length; i += 25) {
    extends_.push(AddressLookupTableProgram.extendLookupTable({ authority: wallet.publicKey, payer: wallet.publicKey, lookupTable: table, addresses: keys.slice(i, i + 25) }));
  }
  // Prerequisites, create and every extension: one wallet prompt, sent in order.
  const groups = [[create, extends_[0]], ...extends_.slice(1).map(ix => [ix])];
  await sendBatch(conn, wallet, [...pre, ...groups.map(g => ({ ixs: g, signers: [] }))]);
  // A table is usable from the slot after its last extension.
  const last = await conn.getSlot('confirmed');
  while ((await conn.getSlot('confirmed')) <= last) await sleep(200);
  const acc = (await conn.getAddressLookupTable(table)).value;
  if (!acc) throw new Error('lookup table not found');
  return acc;
}

/** Partially sign each with its local keypairs (fresh mint/pool/position accounts), then have
 * the wallet sign them all at once. A wallet may return a modified transaction; if it changed
 * the message, the local signatures no longer hold, so refuse it instead of sending. */
async function signBatch(wallet: Wallet, items: { tx: VersionedTransaction; signers: Keypair[] }[]) {
  for (const { tx, signers } of items) if (signers.length) tx.sign(signers);
  const messages = items.map(i => Buffer.from(i.tx.message.serialize()).toString('base64'));
  const out = await wallet.signAll(items.map(i => i.tx));
  out.forEach((tx, k) => {
    if (items[k].signers.length && Buffer.from(tx.message.serialize()).toString('base64') !== messages[k]) throw new Error('the wallet changed a transaction that other keys had already signed');
    if (tx.signatures.some(sig => sig.every(b => b === 0))) throw new Error('transaction is missing a signature');
  });
  return out;
}

async function submit(conn: Connection, tx: VersionedTransaction, blockhash: string, lastValidBlockHeight: number): Promise<Sent> {
  let signature: string;
  try {
    signature = await conn.sendRawTransaction(tx.serialize(), { preflightCommitment: 'confirmed' });
  } catch (e) {
    if (e instanceof SendTransactionError) {
      const logs = (await e.getLogs(conn).catch(() => null)) ?? e.logs ?? [];
      throw Object.assign(new Error(`${e.message}\n${logs.slice(-12).join('\n')}`), { logs });
    }
    throw e;
  }
  const res = await conn.confirmTransaction({ signature, blockhash, lastValidBlockHeight }, 'confirmed');
  const info = await conn.getTransaction(signature, { commitment: 'confirmed', maxSupportedTransactionVersion: 0 });
  const logs = info?.meta?.logMessages ?? [];
  if (res.value.err) throw Object.assign(new Error(`failed: ${JSON.stringify(res.value.err)}\n${logs.slice(-12).join('\n')}`), { logs });
  return { signature, logs };
}


/**
 * Send `ixs` as one transaction, the compute budget appended (program instructions keep their
 * indexes, which pool-hook callbacks and the quote check depend on). If it does not fit in 1232
 * bytes it goes out as v0 with a fresh address lookup table.
 */
export type Group = { ixs: TransactionInstruction[]; signers: Keypair[] };

/** Sign `groups` in one wallet prompt, then send them in order. */
export async function sendBatch(conn: Connection, wallet: Wallet, groups: Group[], alts: AddressLookupTableAccount[] = []): Promise<Sent[]> {
  if (!groups.length) return [];
  const { blockhash, lastValidBlockHeight } = await conn.getLatestBlockhash('confirmed');
  const signed = await signBatch(wallet, groups.map(g => ({ tx: compile(wallet.publicKey, blockhash, g.ixs, alts), signers: g.signers })));
  const out: Sent[] = [];
  for (const tx of signed) out.push(await submit(conn, tx, blockhash, lastValidBlockHeight));
  return out;
}

/**
 * Send `ixs` as one transaction, the compute budget appended (program instructions keep their
 * indexes, which pool-hook callbacks and the quote check depend on), after the prerequisite
 * transactions `pre` (token accounts, holder records, a fresh mint). All of them are signed in
 * one wallet prompt. If the main transaction does not fit in 1232 bytes it goes out as v0 with
 * a fresh address lookup table: the prerequisites and the table are one prompt, the main one a second.
 */
export async function send(conn: Connection, wallet: Wallet, ixs: TransactionInstruction[], signers: Keypair[] = [], pre: Group[] = []): Promise<Sent> {
  const all = [...ixs, budget()];
  const probe = compile(wallet.publicKey, PublicKey.default.toBase58(), all);
  if (fits(probe)) return (await sendBatch(conn, wallet, [...pre, { ixs: all, signers }])).at(-1)!;
  // ponytail: one table per wide transaction; cache per pool if the extra transactions matter.
  const alt = await lookupTable(conn, wallet, all, pre);
  const [out] = await sendBatch(conn, wallet, [{ ixs: all, signers }], [alt]);
  return { ...out, lookupTable: alt.key.toBase58() };
}

/** Simulate without signing (quotes): the logs, or the error with its logs. */
export async function simulate(conn: Connection, payer: PublicKey, ixs: TransactionInstruction[]): Promise<string[]> {
  const tx = compile(payer, PublicKey.default.toBase58(), [...ixs, budget()]);
  const r = await conn.simulateTransaction(tx, { sigVerify: false, replaceRecentBlockhash: true, commitment: 'confirmed' });
  if (r.value.err) throw Object.assign(new Error(`simulation failed: ${JSON.stringify(r.value.err)}\n${(r.value.logs ?? []).slice(-12).join('\n')}`), { logs: r.value.logs });
  return r.value.logs ?? [];
}

export const b64 = (d: Uint8Array) => Buffer.from(d).toString('base64');

/** SPL token account amount (offset 64), 0 if missing. */
export const tokenAmount = (data?: Uint8Array | null) =>
  data && data.length >= 72 ? Buffer.from(data).readBigUInt64LE(64) : 0n;
