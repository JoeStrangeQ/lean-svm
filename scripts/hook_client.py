#!/usr/bin/env python3
"""Minimal JSON-RPC client for Examples.TransferHook (used by scripts/hook-e2e.sh).

Zero Solana SDK: legacy-message serialization, base58, PDA derivation (with the Ed25519
on-curve test) and Ed25519 signing via `cryptography`.

  hook_client.py RPC PAYER.json HOOK MINT init       SHAPE MAX
  hook_client.py RPC PAYER.json HOOK MINT update     SHAPE
  hook_client.py RPC PAYER.json HOOK MINT set-config PAUSED SMODE RMODE LIMIT MAX CAP
  hook_client.py RPC PAYER.json HOOK MINT set-wallet WALLET FLAGS

The payer is also the mint authority and the config authority.
"""
import base64, hashlib, json, struct, sys, time, urllib.request
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey

B58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"

def b58e(b: bytes) -> str:
    n = int.from_bytes(b, "big"); s = ""
    while n: n, r = divmod(n, 58); s = B58[r] + s
    return "1" * (len(b) - len(b.lstrip(b"\0"))) + s

def b58d(s: str) -> bytes:
    n = 0
    for c in s: n = n * 58 + B58.index(c)
    raw = n.to_bytes((n.bit_length() + 7) // 8, "big") if n else b""
    return b"\0" * (len(s) - len(s.lstrip("1"))) + raw

# --- Ed25519 point decompression (is a 32-byte string a curve point?) ---
P = 2**255 - 19
D = (-121665 * pow(121666, P - 2, P)) % P

def on_curve(b: bytes) -> bool:
    y = int.from_bytes(b, "little") & ((1 << 255) - 1)
    if y >= P: return False
    u, v = (y * y - 1) % P, (D * y * y + 1) % P
    x2 = u * pow(v, P - 2, P) % P
    if x2 == 0: return True
    x = pow(x2, (P + 3) // 8, P)
    if (x * x - x2) % P != 0:
        x = x * pow(2, (P - 1) // 4, P) % P
    return (x * x - x2) % P == 0

def find_pda(seeds, prog: bytes):
    for bump in range(255, -1, -1):
        h = hashlib.sha256(b"".join(seeds) + bytes([bump]) + prog + b"ProgramDerivedAddress").digest()
        if not on_curve(h): return h, bump
    raise SystemExit("no PDA")

def disc(name: str) -> bytes:
    return hashlib.sha256(name.encode()).digest()[:8]

def rpc(url, method, params):
    req = urllib.request.Request(url, json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params}).encode(),
                                 {"Content-Type": "application/json"})
    out = json.load(urllib.request.urlopen(req))
    if "error" in out: raise SystemExit(f"{method}: {out['error']}")
    return out["result"]

def cu16(n):
    out = b""
    while True:
        b = n & 0x7F; n >>= 7
        if n: out += bytes([b | 0x80])
        else: return out + bytes([b])

def send(url, payer_sk: Ed25519PrivateKey, payer: bytes, prog: bytes, metas, data: bytes):
    """metas: [(pubkey, is_signer, is_writable)] -> legacy message with the payer first."""
    keys = {payer: [True, True]}
    for k, s, w in metas:
        e = keys.setdefault(k, [False, False]); e[0] |= s; e[1] |= w
    keys.setdefault(prog, [False, False])
    order = sorted(keys, key=lambda k: (k != payer, not keys[k][0], not keys[k][1]))
    n_sig = sum(keys[k][0] for k in order)
    n_ro_signed = sum(keys[k][0] and not keys[k][1] for k in order)
    n_ro_unsigned = sum((not keys[k][0]) and not keys[k][1] for k in order)
    bh = b58d(rpc(url, "getLatestBlockhash", [{"commitment": "confirmed"}])["value"]["blockhash"])
    ix = bytes([order.index(prog)]) + cu16(len(metas)) + bytes(order.index(k) for k, _, _ in metas) + cu16(len(data)) + data
    msg = bytes([n_sig, n_ro_signed, n_ro_unsigned]) + cu16(len(order)) + b"".join(order) + bh + cu16(1) + ix
    assert n_sig == 1, "only the payer signs"
    tx = cu16(1) + payer_sk.sign(msg) + msg
    sig = rpc(url, "sendTransaction", [base64.b64encode(tx).decode(), {"encoding": "base64", "preflightCommitment": "confirmed"}])
    for _ in range(60):
        st = rpc(url, "getSignatureStatuses", [[sig]])["value"][0]
        if st and st.get("confirmationStatus") in ("confirmed", "finalized"):
            if st["err"]: raise SystemExit(f"tx failed: {st['err']}")
            return sig
        time.sleep(0.5)
    raise SystemExit("tx not confirmed")

def main():
    url, payer_path, hook, mint, cmd, *args = sys.argv[1:]
    raw = bytes(json.load(open(payer_path)))
    sk = Ed25519PrivateKey.from_private_bytes(raw[:32]); payer = raw[32:]
    hook, mint = b58d(hook), b58d(mint)
    validation, _ = find_pda([b"extra-account-metas", mint], hook)
    config, _ = find_pda([b"config", mint], hook)
    system = bytes(32)
    if cmd == "init":
        shape, mx = int(args[0]), int(args[1])
        data = disc("spl-transfer-hook-interface:initialize-extra-account-metas") + bytes([shape, 0]) + struct.pack("<Q", mx) + payer
        metas = [(validation, False, True), (mint, False, False), (payer, True, False), (system, False, False), (config, False, True), (payer, True, True)]
    elif cmd == "update":
        data = disc("spl-transfer-hook-interface:update-extra-account-metas") + bytes([int(args[0])])
        metas = [(validation, False, True), (mint, False, False), (payer, True, False), (system, False, False), (config, False, True), (payer, True, True)]
    elif cmd == "set-config":
        p, sm, rm, lim, mx, cap = map(int, args)
        data = disc("lean-svm-transfer-hook:set-config") + bytes([p, sm, rm, lim]) + struct.pack("<QQ", mx, cap) + payer
        metas = [(config, False, True), (payer, True, False)]
    elif cmd == "set-wallet":
        wallet, flags = b58d(args[0]), int(args[1])
        entry, _ = find_pda([b"wallet", mint, wallet], hook)
        data = disc("lean-svm-transfer-hook:set-wallet") + wallet + bytes([flags])
        metas = [(config, False, False), (entry, False, True), (payer, True, False), (system, False, False), (payer, True, True)]
    else:
        raise SystemExit(f"unknown command {cmd}")
    print(f"{cmd}: {send(url, sk, payer, hook, metas, data)}")

if __name__ == "__main__":
    main()
