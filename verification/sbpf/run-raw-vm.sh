#!/usr/bin/env bash
# Differential check of build/transfer_hook.so: Solanalib's sBPF model (+ v3 layer) vs the Lean
# source (hook-sbpf-diff), then solana-sbpf 0.23 (the VM inside LiteSVM 0.18) vs the Lean source
# on the same input bytes (raw-vm). Output is evidence, not proof.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
cd "$here"
# HOOK_SO selects another binary, e.g. HOOK_SO=build/transfer_hook.cert.so (repo-relative).
so="$here/../../${HOOK_SO:-build/transfer_hook.so}"
out="${CASES_DIR:-$(mktemp -d)}"
target="${RAW_VM_TARGET:-$(mktemp -d)}"
lake build hook-sbpf-diff >/dev/null
"$here/.lake/build/bin/hook-sbpf-diff" "$so" "$out"
cargo build --release --offline --manifest-path "$here/raw-vm/Cargo.toml" --target-dir "$target" -q
fail=0
for f in "$out"/case*.bin; do
  c="${f%.bin}"
  printf '%s: ' "$(basename "$c")"
  "$target/release/hook-raw-vm" "$so" "$f" "$(cat "$c.r0")" "$c.out" || fail=1
done
exit $fail
