#!/usr/bin/env bash
# Seeded generated corpus: N mutated copies of the ten witness inputs (1-4 random bytes changed
# each), run by the Lean source, by solana-sbpf 0.23 (all N) and by Solanalib's model + v3
# layer (the first M; it is slow). Usage: run-corpus.sh [N] [SEED] [M]. Evidence, not proof.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
cd "$here"
n="${1:-2000}"; seed="${2:-20261201}"; m="${3:-100}"
# HOOK_SO selects another binary, e.g. HOOK_SO=build/transfer_hook.cert.so (repo-relative).
so="$here/../../${HOOK_SO:-build/transfer_hook.so}"
out="${CASES_DIR:-$(mktemp -d)}"
target="${RAW_VM_TARGET:-$(mktemp -d)}"
lake build hook-sbpf-diff >/dev/null
"$here/.lake/build/bin/hook-sbpf-diff" corpus "$out" "$n" "$seed"
cargo build --release --offline --manifest-path "$here/raw-vm/Cargo.toml" --target-dir "$target" -q
bad=0
for ((i = 0; i < n; i++)); do
  "$target/release/hook-raw-vm" "$so" "$out/g$i.bin" "$(cat "$out/g$i.r0")" "$out/g$i.out" \
    >/dev/null || { echo "g$i: solana-sbpf differs"; bad=$((bad + 1)); }
done
echo "solana-sbpf: $n inputs, differing=$bad"
"$here/.lake/build/bin/hook-sbpf-diff" model "$so" "$out" "$m" || bad=$((bad + 1))
exit $((bad > 0))
