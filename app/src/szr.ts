// The Rust client (client/src) compiled to wasm by app/wasm: `szr(op, args)` returns its JSON.
import { PublicKey, TransactionInstruction } from '@solana/web3.js';
import { Buffer } from 'buffer';

type Exports = {
  memory: WebAssembly.Memory;
  alloc(n: number): number;
  free(p: number, n: number): void;
  call(p: number, n: number): bigint;
};
let wasm: Exports | undefined;

export async function initSzr(bytes: BufferSource) {
  const module = await WebAssembly.compile(bytes);
  // ponytail: spl-transfer-hook-interface links a wasm-bindgen crate (zk-sdk) we never call;
  // its imports get throwing stubs instead of running wasm-bindgen-cli over the module.
  const imports: Record<string, Record<string, () => never>> = {};
  for (const i of WebAssembly.Module.imports(module)) {
    (imports[i.module] ??= {})[i.name] = () => { throw new Error(`wasm import ${i.name} called`); };
  }
  wasm = (await WebAssembly.instantiate(module, imports)).exports as unknown as Exports;
}

export function szr<T = any>(op: string, args: Record<string, unknown> = {}): T {
  if (!wasm) throw new Error('szr wasm not loaded');
  const input = new TextEncoder().encode(JSON.stringify({ op, ...args }, (_, v) =>
    typeof v === 'bigint' ? v.toString() : v instanceof PublicKey ? v.toBase58() : v));
  const p = wasm.alloc(input.length);
  new Uint8Array(wasm.memory.buffer, p, input.length).set(input);
  const r = wasm.call(p, input.length);
  const [op_, n] = [Number(r >> 32n), Number(r & 0xffffffffn)];
  const out = JSON.parse(new TextDecoder().decode(new Uint8Array(wasm.memory.buffer, op_, n)));
  wasm.free(op_, n);
  if ('error' in out) throw new Error(`${op}: ${out.error}`);
  return out.ok;
}

export type IxJson = { programId: string; keys: { pubkey: string; isSigner: boolean; isWritable: boolean }[]; data: string };

export function toIx(j: IxJson): TransactionInstruction {
  return new TransactionInstruction({
    programId: new PublicKey(j.programId),
    keys: j.keys.map(k => ({ pubkey: new PublicKey(k.pubkey), isSigner: k.isSigner, isWritable: k.isWritable })),
    data: Buffer.from(j.data, 'base64'),
  });
}

/** `szr` for builder ops: the returned instructions as web3.js instructions. */
export const build = (op: string, args: Record<string, unknown>) => szr<IxJson[]>(op, args).map(toIx);
