#!/usr/bin/env bash
# End-to-end: Examples.TransferHook on a real `solana-test-validator`, driven by the official
# `spl-token` CLI (which resolves the hook's extra accounts itself) + scripts/hook_client.py.
# Needs: build/transfer_hook.so, solana-test-validator, solana-keygen, spl-token, python3 + cryptography.
set -euo pipefail

BIN="${SOLANA_BIN:-$HOME/.local/share/solana/install/active_release/bin}"
export PATH="$BIN:$PATH"
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
SO="$ROOT/build/transfer_hook.so"
PORT="${HOOK_E2E_PORT:-18899}"
URL="http://127.0.0.1:$PORT"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/hook-e2e.XXXXXX")"
VPID=""
cleanup() {
  local rc=$?
  set +e
  if [ -n "$VPID" ]; then kill "$VPID" 2>/dev/null; wait "$VPID" 2>/dev/null; fi
  rm -rf "$WORK"
  exit "$rc"
}
trap cleanup EXIT
[ -f "$SO" ] || { echo "missing $SO (run scripts/build-and-test.sh first)" >&2; exit 1; }

key() { solana-keygen new --no-bip39-passphrase --silent --force -o "$WORK/$1.json" >/dev/null; solana-keygen pubkey "$WORK/$1.json"; }
PAYER=$(key payer); HOOK=$(key hook); MINT_KP=$(key mint); BOB=$(key bob)
echo "=== hook-e2e: payer=$PAYER hook=$HOOK"

solana-test-validator --ledger "$WORK/ledger" --reset --quiet --rpc-port "$PORT" \
  --faucet-port $((PORT + 1000)) --gossip-port $((PORT + 2)) --dynamic-port-range $((PORT + 10))-$((PORT + 60)) \
  --bpf-program "$HOOK" "$SO" >"$WORK/validator.log" 2>&1 &
VPID=$!
for _ in $(seq 1 120); do solana -u "$URL" cluster-version >/dev/null 2>&1 && break; sleep 0.5; done
solana -u "$URL" cluster-version

solana config set --config "$WORK/cli.yml" --url "$URL" --keypair "$WORK/payer.json" --commitment confirmed >/dev/null
S="solana --config $WORK/cli.yml"
T="spl-token --config $WORK/cli.yml --fee-payer $WORK/payer.json --program-2022"
C="python3 $ROOT/scripts/hook_client.py $URL $WORK/payer.json $HOOK"
$S airdrop 100 >/dev/null

echo "=== 1. spl-token create-token --transfer-hook (Token-2022)"
MINT=$($T create-token --transfer-hook "$HOOK" --decimals 6 "$WORK/mint.json" --output json | python3 -c 'import json,sys; print(json.load(sys.stdin)["commandOutput"]["address"])')
echo "mint=$MINT"

echo "=== 2. InitializeExtraAccountMetaList (shape 0, cap = 1000 base units)"
$C "$MINT" init 0 1000

echo "=== 3. accounts + mint"
$T create-account "$MINT" >/dev/null
$T create-account "$MINT" --owner "$BOB" >/dev/null
$T mint "$MINT" 1 >/dev/null

expect_ok()   { if "$@" >"$WORK/out" 2>&1; then echo "  OK   : ${*: -3}"; else cat "$WORK/out"; echo "FAIL: expected success" >&2; exit 1; fi; }
expect_deny() { if "$@" >"$WORK/out" 2>&1; then cat "$WORK/out"; echo "FAIL: expected the hook to deny" >&2; exit 1; fi
                grep -q "0x7444" "$WORK/out" || { cat "$WORK/out"; echo "FAIL: denied, but not by the hook (0x7444)" >&2; exit 1; }
                echo "  DENY : ${*: -3} (custom program error 0x7444)"; }

echo "=== 4. spl-token transfer under / at / over the cap"
expect_ok   $T transfer --allow-unfunded-recipient "$MINT" 0.0005 "$BOB"
expect_ok   $T transfer --allow-unfunded-recipient "$MINT" 0.001 "$BOB"
expect_deny $T transfer --allow-unfunded-recipient "$MINT" 0.0011 "$BOB"

echo "=== 5. pause"
$C "$MINT" set-config 1 0 0 0 1000 0
expect_deny $T transfer --allow-unfunded-recipient "$MINT" 0.000001 "$BOB"

echo "=== 6. UpdateExtraAccountMetaList -> wallet entries (AccountData seeds) + receiver allowlist"
$C "$MINT" update 1
$C "$MINT" set-config 0 0 1 0 1000 0
expect_deny $T transfer --allow-unfunded-recipient "$MINT" 0.000001 "$BOB"
$C "$MINT" set-wallet "$BOB" 2
expect_ok   $T transfer --allow-unfunded-recipient "$MINT" 0.000001 "$BOB"

echo "=== 7. cumulative per-wallet send limit (writable entry resolved by spl-token)"
$C "$MINT" set-wallet "$PAYER" 1
$C "$MINT" set-config 0 0 0 1 1000 300
expect_ok   $T transfer --allow-unfunded-recipient "$MINT" 0.0002 "$BOB"
expect_deny $T transfer --allow-unfunded-recipient "$MINT" 0.00011 "$BOB"
expect_ok   $T transfer --allow-unfunded-recipient "$MINT" 0.0001 "$BOB"

$T balance "$MINT" --owner "$BOB"
echo "=== hook-e2e PASSED (validator stopped and ledger removed on exit)"
