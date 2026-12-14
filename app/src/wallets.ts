// Wallet Standard (Phantom, Solflare, Backpack, ...): detect wallets that can sign Solana
// transactions and adapt one to chain.ts's `Wallet`. Signing goes through
// `solana:signTransaction`, one call per batch, so a batch is one wallet prompt.
import { getWallets } from '@wallet-standard/app';
import type { Wallet as StdWallet, WalletAccount } from '@wallet-standard/base';
import { StandardConnect, StandardDisconnect, type StandardConnectFeature, type StandardDisconnectFeature } from '@wallet-standard/features';
import { SolanaSignTransaction, type SolanaSignTransactionFeature } from '@solana/wallet-standard-features';
import { PublicKey, VersionedTransaction } from '@solana/web3.js';
import type { Wallet } from './chain.ts';

export type Chain = 'solana:mainnet' | 'solana:devnet' | 'solana:testnet' | 'solana:localnet';

const canSign = (w: StdWallet) => SolanaSignTransaction in w.features && StandardConnect in w.features;

/** Installed wallets that can sign Solana transactions; `onChange` fires as extensions register. */
export function standardWallets(onChange?: () => void): StdWallet[] {
  const api = getWallets();
  if (onChange) { api.on('register', onChange); api.on('unregister', onChange); }
  return api.get().filter(canSign);
}

/** Connect `w` (prompting if needed) and return a chain.ts Wallet signing through it. */
export async function connectStandard(w: StdWallet, chain: Chain, silent = false): Promise<Wallet & { name: string; disconnect(): Promise<void> }> {
  const connect = (w.features as StandardConnectFeature)[StandardConnect];
  const { accounts } = await connect.connect({ silent });
  const account = accounts.find(a => a.chains.some(c => c.startsWith('solana:'))) ?? accounts[0];
  if (!account) throw new Error(`${w.name}: no account connected`);
  return { ...adapt(w, account, chain), name: w.name, disconnect: async () => { await (w.features as Partial<StandardDisconnectFeature>)[StandardDisconnect]?.disconnect(); } };
}

/** The signing half, also used directly by scripts/e2e.ts with the mock wallet. */
export function adapt(w: StdWallet, account: WalletAccount, chain: Chain): Wallet {
  const feature = (w.features as SolanaSignTransactionFeature)[SolanaSignTransaction];
  const signAll = async (txs: VersionedTransaction[]) => {
    for (const tx of txs) {
      const v = tx.version === 'legacy' ? 'legacy' : tx.version;
      if (!feature.supportedTransactionVersions.includes(v)) throw new Error(`${w.name} cannot sign ${v} transactions`);
    }
    const out = await feature.signTransaction(...txs.map(tx => ({ account, transaction: tx.serialize(), chain })));
    return out.map(o => VersionedTransaction.deserialize(o.signedTransaction));
  };
  return { publicKey: new PublicKey(account.address), sign: async tx => (await signAll([tx]))[0], signAll };
}
