import { defineConfig } from 'vite';

// Top-level await loads the wasm before the first render.
export default defineConfig({ build: { target: 'esnext' }, optimizeDeps: { esbuildOptions: { target: 'esnext' } } });
