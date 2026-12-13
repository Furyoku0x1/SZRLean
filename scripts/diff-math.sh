#!/usr/bin/env bash
# Differential check: on-chain swap quotes (LiteSVM) vs the EVM IndexMath.sol + Solady.
# Usage: scripts/diff-math.sh [seed...]   (SZR=path to the Solidity repo, default ~/SZR)
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
szr="${SZR:-$HOME/SZR}"
cat > "$root/evm-diff/foundry.toml" <<TOML
[profile.default]
src = "test"
test = "test"
out = "out"
libs = []
evm_version = "cancun"
optimizer = true
via_ir = true
auto_detect_remappings = false
remappings = ["solady/=$szr/lib/solady/src/", "forge-std/=$szr/lib/forge-std/src/", "szr/=$szr/src/"]
allow_paths = ["$szr"]
TOML
for seed in "${@:-24301}"; do
  (cd "$root/client" && DIFF_SEED="$seed" DIFF_OUT="$root/evm-diff/test/SwapDiff.t.sol" \
    GROWTH_OUT="$root/evm-diff/test/GrowthDiff.t.sol" cargo test --offline --test diff -q >/dev/null)
  (cd "$root/evm-diff" && forge test -vv | grep -E "matched|total|FAIL|\[PASS\]|Suite result")
done
