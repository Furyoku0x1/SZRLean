#!/usr/bin/env bash
# Builds the Lean library and the sBPF program used by the LiteSVM tests in client/tests.
set -euo pipefail
cd "$(dirname "$0")/.."
./scripts/prepare-lean-svm.sh
lake build SZRLean 2>&1 | grep -E "^error|error:" && exit 1 || true
lake exe lean-svm build SZRLean.Program SZRLean.Program.entrypoint -o build/szr_index_pools.so | grep -E "stack frame|ELF"
lake exe lean-svm build SZRLean.Launcher SZRLean.Launcher.entrypoint -o build/szr_share_launch.so | grep -E "stack frame|ELF"
lake exe lean-svm build SZRLean.Treasury SZRLean.Treasury.entrypoint -o build/szr_treasury.so | grep -E "stack frame|ELF"
