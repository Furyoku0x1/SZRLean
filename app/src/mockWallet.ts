// A Wallet Standard wallet backed by a local keypair, for testing the real-wallet code path
// (detection, connect, `solana:signTransaction` on serialized bytes) without an extension.
// Loaded by the app only in dev with `?mockwallet`, and by scripts/e2e.ts with WALLET=standard.
import { registerWallet } from '@wallet-standard/wallet';
import type { Wallet as StdWallet, WalletAccount } from '@wallet-standard/base';
import { Keypair, VersionedTransaction } from '@solana/web3.js';

const ICON = 'data:image/svg+xml;base64,PHN2ZyB4bWxucz0iaHR0cDovL3d3dy53My5vcmcvMjAwMC9zdmciIHZpZXdCb3g9IjAgMCAxIDEiLz4=' as const;
const CHAINS = ['solana:mainnet', 'solana:devnet', 'solana:testnet', 'solana:localnet'] as const;

export function mockWallet(kp: Keypair, name = 'Mock Wallet'): StdWallet & { prompts: number } {
  const account: WalletAccount = { address: kp.publicKey.toBase58(), publicKey: kp.publicKey.toBytes(), chains: CHAINS, features: ['solana:signTransaction'] };
  const w = {
    version: '1.0.0' as const, name, icon: ICON, chains: CHAINS, accounts: [] as WalletAccount[], prompts: 0,
    features: {
      'standard:connect': { version: '1.0.0', connect: async () => { w.accounts = [account]; return { accounts: w.accounts }; } },
      'standard:disconnect': { version: '1.0.0', disconnect: async () => { w.accounts = []; } },
      'standard:events': { version: '1.0.0', on: () => () => {} },
      'solana:signTransaction': {
        version: '1.0.0', supportedTransactionVersions: ['legacy', 0],
        // Like a real wallet: bytes in, bytes out, other signers' signatures kept.
        signTransaction: async (...inputs: { account: WalletAccount; transaction: Uint8Array }[]) => {
          w.prompts++;
          return inputs.map(i => {
            if (i.account.address !== account.address) throw new Error('unknown account');
            const tx = VersionedTransaction.deserialize(i.transaction);
            tx.sign([kp]);
            return { signedTransaction: tx.serialize() };
          });
        },
      },
    },
  };
  return w as unknown as StdWallet & { prompts: number };
}

/** Make `mockWallet(kp)` discoverable through `getWallets()`, as an extension would. */
export const registerMock = (kp: Keypair) => registerWallet(mockWallet(kp));
