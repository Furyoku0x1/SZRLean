#!/usr/bin/env bash
# Builds the test-only math probe used by client/tests/mathprobe.rs.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build SZRLean.MathProbe 2>&1 | grep -E "^error|error:" && exit 1 || true
lake exe lean-svm build SZRLean.MathProbe SZRLean.MathProbe.entrypoint -o build/math_probe.so | grep -E "ELF"
