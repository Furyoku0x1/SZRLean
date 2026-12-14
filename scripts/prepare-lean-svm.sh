#!/usr/bin/env bash
set -euo pipefail

project_root="$(cd "$(dirname "$0")/.." && pwd)"
lean_svm_root="$project_root/.lake/packages/lean-svm"
patch_file="$project_root/patches/lean-svm-canonical-pda.patch"
log_data_patch_file="$project_root/patches/lean-svm-log-data.patch"

if [[ ! -d "$lean_svm_root/.git" ]]; then
  printf 'LeanSVM source not found at %s; run lake update first.\n' "$lean_svm_root" >&2
  exit 1
fi

if ! rg -q 'sysTryFindProgramAddress' "$lean_svm_root/LeanSVM/Runtime.lean" ||
  ! rg -q 'sol_try_find_program_address' "$lean_svm_root/LeanSVM/Compiler/Lower.lean"; then
  if ! git -C "$lean_svm_root" apply --reverse --check "$patch_file" 2>/dev/null; then
    git -C "$lean_svm_root" apply --check "$patch_file"
    git -C "$lean_svm_root" apply "$patch_file"
  fi
fi

if ! rg -q 'sysLogData' "$lean_svm_root/LeanSVM/Runtime.lean" ||
  ! rg -q 'sol_log_data' "$lean_svm_root/LeanSVM/Compiler/Lower.lean"; then
  if ! git -C "$lean_svm_root" apply --reverse --check "$log_data_patch_file" 2>/dev/null; then
    git -C "$lean_svm_root" apply --check "$log_data_patch_file"
    git -C "$lean_svm_root" apply "$log_data_patch_file"
  fi
fi
