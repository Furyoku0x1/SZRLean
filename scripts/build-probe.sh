#!/usr/bin/env bash
# Builds the test-only math probe used by client/tests/mathprobe.rs.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build SZRLean.MathProbe
lake exe lean-svm build SZRLean.MathProbe SZRLean.MathProbe.entrypoint -o build/math_probe.so | grep -E "ELF"
