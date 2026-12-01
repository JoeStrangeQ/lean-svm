/-
  HookVerif.Witness
  Non-vacuity and negative controls for the `Execute` theorem, kernel-checked by evaluation
  (`rfl` / `decide`, no `native_decide`).

  * `wState cfgPaused` : a concrete input buffer for a shape-0 `Execute` (6 accounts: a
    Token-2022 source account mid-transfer, the mint, the destination as a duplicate of the
    source, an authority, the canonical validation PDA, the config PDA) at `0x400000000`.
  * `witness_ok`       : the REAL `handleExecute` returns `ok` on it and `ExecRegions` holds, so
    the hypotheses of `execute_ok_policy` are satisfiable (the theorem is not vacuous).
  * `witness_paused_denied` : flipping only the config's `paused` byte makes the real handler fail
    with `errTransferDenied`.
  * `handleExecuteNoPolicy` : a copy of `handleExecute` with the final policy check removed.
    `control_no_policy_ok` shows it returns `ok` on the paused state although `policy = false`, so
    the statement of `execute_ok_policy` is FALSE for it — the theorem depends on the check.
-/
import HookVerif.Execute

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI LeanSVM.TransferHook Examples.TransferHook

/-! ### A byte-segment memory -/

def u64b (v : Nat) : List UInt8 := (List.range 8).map fun i => UInt8.ofNat (v / 256 ^ i)
def u32b (v : Nat) : List UInt8 := (List.range 4).map fun i => UInt8.ofNat (v / 256 ^ i)
def u16b (v : Nat) : List UInt8 := (List.range 2).map fun i => UInt8.ofNat (v / 256 ^ i)

/-- Memory made of byte segments `(addr, bytes)`; every other byte is zero. -/
def segMem (segs : List (Nat × List UInt8)) (a : UInt64) : UInt8 :=
  match segs.find? (fun (b, bs) => b ≤ a.toNat && a.toNat < b + bs.length) with
  | some (b, bs) => bs.getD (a.toNat - b) 0
  | none => 0

abbrev WBASE : Nat := 0x400000000

/-- Distinct 32-byte keys. -/
def wkey (tag : Nat) : List UInt8 := (List.range 32).map fun i => UInt8.ofNat (tag * 7 + i)
def wProg : List UInt8 := wkey 11
def wMint : List UInt8 := wkey 3
def wSrcKey : List UInt8 := wkey 1
def wAuth : List UInt8 := wkey 5
def wOwnerA : List UInt8 := wkey 21
def wCfgKey : List UInt8 := wkey 9
def wT22 : List UInt8 := u64b 0xde8f75eee1f6dd06 ++ u64b 0xdacd6ce4bc5d4218 ++
  u64b 0x270db9834dfc1ab6 ++ u64b 0xfc8ba1d828f9bdfe
def wBump : UInt8 := 254

/-- `create_program_address(["extra-account-metas", mint, [bump]], prog)` without the curve test. -/
def wValKey : List UInt8 :=
  Sha256.hash (ascii "extra-account-metas" ++ wMint ++ [wBump] ++ wProg ++ ascii
      "ProgramDerivedAddress")

/-- Aligned record header (non-duplicate). -/
def wRec (signer writable : Bool) (key owner : List UInt8) (lamports : Nat) (data : List UInt8) :
    List UInt8 :=
  [0xFF, if signer then 1 else 0, if writable then 1 else 0, 0, 0, 0, 0, 0] ++ key ++ owner ++
    u64b lamports ++ u64b data.length ++ data

def recLen (dataLen : Nat) : Nat := 96 + dataLen + 10240 + (8 - dataLen % 8) % 8

/-- Token-2022 token account of `wMint` owned by `wOwnerA`, mid-transfer (`transferring = 1`). -/
def wTokData : List UInt8 :=
  wMint ++ wOwnerA ++ u64b 1000 ++ List.replicate (165 - 72) 0 ++ [2] ++ u16b 15 ++ u16b 1 ++ [1]

/-- The shape-0 validation list (51 bytes). -/
def wValData : List UInt8 := shapeBytes 0

/-- Config: magic, bumps, paused flag, shape 0, modes off, mint, authority, caps. -/
def wCfgData (paused : UInt8) : List UInt8 :=
  [0x54, 0x48, 0x43, 0x46, 255, paused, wBump, 0, 0, 0, 0, 0, 0, 0, 0, 0] ++ wMint ++ wAuth ++
    u64b 500 ++ u64b 0

def wOff0 : Nat := 8
def wOff1 : Nat := wOff0 + recLen wTokData.length
def wOff2 : Nat := wOff1 + recLen 0
def wOff3 : Nat := wOff2 + 8
def wOff4 : Nat := wOff3 + recLen 0
def wOff5 : Nat := wOff4 + recLen wValData.length
def wOff6 : Nat := wOff5 + recLen 96

def wSegs (paused : UInt8) : List (Nat × List UInt8) :=
  [(WBASE, u64b 6),
   (WBASE + wOff0, wRec false true wSrcKey wT22 2039280 wTokData),
   (WBASE + wOff1, wRec false false wMint wT22 1461600 []),
   (WBASE + wOff2, [0, 0, 0, 0, 0, 0, 0, 0]),
   (WBASE + wOff3, wRec true false wAuth (List.replicate 32 0) 1000000000 []),
   (WBASE + wOff4, wRec false false wValKey wProg 1246800 wValData),
   (WBASE + wOff5, wRec false false wCfgKey wProg 1559040 (wCfgData paused)),
   (WBASE + wOff6, u64b 16 ++ u64b 0x1a66fb4bc5652569 ++ u64b 100 ++ wProg)]

def wState (paused : UInt8) : SvmState := { mem := segMem (wSegs paused) }

def wA0 : UInt64 := UInt64.ofNat (WBASE + wOff0)
def wN : UInt64 := 6
def wIx : LeanSVM.ByteSlice := ⟨UInt64.ofNat (WBASE + wOff6 + 8), 16⟩
def wProgPtr : Ptr := UInt64.ofNat (WBASE + wOff6 + 24)

/-- `true` iff the step returns `ok`. -/
def okB (r : SvmStep Unit) : Bool := match r with | .ok _ _ => true | .err _ _ => false
/-- The error code, or `0` on `ok`. -/
def errOf (r : SvmStep Unit) : UInt64 := match r with | .ok _ _ => 0 | .err c _ => c

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- **Non-vacuity**: the real `handleExecute` accepts the concrete allowed input. -/
theorem witness_ok : okB (handleExecute wA0 wN wProgPtr wIx (wState 0)) = true := by
  decide +kernel

end HookVerif

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI LeanSVM.TransferHook Examples.TransferHook

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- **Control**: the same input with `paused = 1` is rejected by the real handler with
`errTransferDenied` (Custom 0x7444). -/
theorem witness_paused_denied :
    errOf (handleExecute wA0 wN wProgPtr wIx (wState 1)) = errTransferDenied := by
  decide +kernel

/-- The decoded policy inputs of the paused witness: the policy says no. -/
theorem witness_paused_policy_false :
    policy (execCfg (wState 1) (execAccts (wState 1) wA0))
      (execXfer (wState 1) wIx wProgPtr (execAccts (wState 1) wA0)) = false := by
  decide +kernel

/-- The decoded policy inputs of the allowed witness: the policy says yes (consistent with
`execute_ok_policy`). -/
theorem witness_policy_true :
    policy (execCfg (wState 0) (execAccts (wState 0) wA0))
      (execXfer (wState 0) wIx wProgPtr (execAccts (wState 0) wA0)) = true := by
  decide +kernel

/-- `ExecRegions` holds for the witness (`n = 6`, so the entry clauses are vacuous). -/
theorem witness_regions0 : ExecRegions (wState 0) wA0 wN wProgPtr := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (intro h; exact absurd h (by decide))
    | (unfold OffStackRange; decide +kernel)

theorem witness_regions1 : ExecRegions (wState 1) wA0 wN wProgPtr := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (intro h; exact absurd h (by decide))
    | (unfold OffStackRange; decide +kernel)

/-- The allowed witness satisfies every hypothesis of `execute_ok_policy`. -/
theorem witness_hypotheses :
    (∃ t, handleExecute wA0 wN wProgPtr wIx (wState 0) = .ok () t) ∧
      (wState 0).stackSp.toNat = STACK_HI ∧ ExecRegions (wState 0) wA0 wN wProgPtr := by
  refine ⟨?_, rfl, witness_regions0⟩
  have h := witness_ok
  revert h
  cases handleExecute wA0 wN wProgPtr wIx (wState 0) with
  | ok u t => intro _; exact ⟨t, rfl⟩
  | err c t => intro h; cases h

/-! ### Negative control: the handler with its policy check removed -/

/-- Verbatim copy of `handleExecute` with `applyPolicy` replaced by `pure ()` (the private
offsets `offMint = 16`, `offListBump = 6`, `entSent = 72` written as literals). -/
def handleExecuteNoPolicy (a0 : AccountView) (n : UInt64) (progId : Ptr) (ix : LeanSVM.ByteSlice) :
    SolanaM Unit := do
  SolanaM.require (n >= 6) Err.notEnoughAccountKeys
  let _amount ← parseExecuteAmount ix
  let source     := a0
  let mint       ← AccountView.nextCursor source
  let destRaw    ← AccountView.nextCursor mint
  let authority  ← AccountView.nextCursor destRaw
  let validation ← AccountView.nextCursor authority
  let config     ← AccountView.nextCursor validation
  AccountView.requireNonDup source HookErr.incorrectAccount
  AccountView.requireNonDup mint HookErr.incorrectAccount
  AccountView.requireNonDup validation HookErr.incorrectAccount
  AccountView.requireNonDup config HookErr.incorrectAccount
  let dest ← AccountView.resolveDup destRaw 0 source HookErr.incorrectAccount
  let mintKey := AccountView.keyPtr mint
  requireTokenAccountOfMint source mintKey
  requireTokenAccountOfMint dest mintKey
  requireTransferring source
  requireTransferring dest
  checkConfig config progId
  SolanaM.require (← pubkeyEq (AccountView.dataPtr config + 16) mintKey) HookErr.incorrectAccount
  let count ← checkMetaListCount validation progId
  let lit ← stackAlloc 24
  writeValidationSeed lit
  SolanaM.require (← pdaMatches3 (AccountView.keyPtr validation) lit VALIDATION_SEED_LEN mintKey
    (AccountView.dataPtr config + 6) progId) HookErr.incorrectAccount
  let cfg ← loadPolicyConfig config
  if count == 1 then
    SolanaM.require (!needsEntries cfg) errListShape
    pure ()   -- `applyPolicy cfg … source` removed
  else
    SolanaM.require (count == 3 && n >= 8) HookErr.incorrectAccount
    pure ()   -- entry handling and `applyPolicy` removed

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- The check-removed handler ACCEPTS the paused input. -/
theorem control_no_policy_ok : okB (handleExecuteNoPolicy wA0 wN wProgPtr wIx (wState
    1)) = true := by
  decide +kernel

/-- **Negative control**: the statement of `execute_ok_policy` (its `allowed` conclusion) is
FALSE for the handler without the policy check, on an input satisfying all its hypotheses. -/
theorem control_no_policy_breaks_theorem :
    ¬ (∀ s s', handleExecuteNoPolicy wA0 wN wProgPtr wIx s = .ok () s' →
        s.stackSp.toNat = STACK_HI → ExecRegions s wA0 wN wProgPtr →
        policy (execCfg s (execAccts s wA0)) (execXfer s wIx wProgPtr (execAccts s
            wA0)) = true) := by
  intro H
  have h := control_no_policy_ok
  revert h
  cases hr : handleExecuteNoPolicy wA0 wN wProgPtr wIx (wState 1) with
  | ok u t =>
    intro _
    have := H (wState 1) t hr rfl witness_regions1
    rw [witness_paused_policy_false] at this
    cases this
  | err c t => intro h; cases h

end HookVerif

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI LeanSVM.TransferHook Examples.TransferHook

/-! ### Shape-1 witness: 8 accounts, receiver blocklist (non-owned entry proven canonical) and
the cumulative limit (owned sender entry) -/

def wOwnerB : List UInt8 := wkey 23
def wSrcEntryKey : List UInt8 := wkey 13
/-- Canonical `["wallet", mint, ownerB]` PDA with bump 255 (the model's curve oracle says
"off-curve" for every candidate, so the first bump tried is canonical). -/
def wDstEntryKey : List UInt8 :=
  Sha256.hash (ascii "wallet" ++ wMint ++ wOwnerB ++ [255] ++ wProg ++ ascii
      "ProgramDerivedAddress")
def wTokDataB : List UInt8 :=
  wMint ++ wOwnerB ++ u64b 5 ++ List.replicate (165 - 72) 0 ++ [2] ++ u16b 15 ++ u16b 1 ++ [1]
def wCfgData1 (amountCap : Nat) : List UInt8 :=
  [0x54, 0x48, 0x43, 0x46, 255, 0, wBump, 1, 0, 2, 1, 0, 0, 0, 0, 0] ++ wMint ++ wAuth ++
    u64b amountCap ++ u64b 1000
def wSrcEntryData : List UInt8 :=
  [0x54, 0x48, 0x57, 0x45, 200, 0, 0, 0] ++ wMint ++ wOwnerA ++ u64b 100 ++ u64b 0

def v0 : Nat := 8
def v1 : Nat := v0 + recLen wTokData.length
def v2 : Nat := v1 + recLen 0
def v3 : Nat := v2 + recLen wTokDataB.length
def v4 : Nat := v3 + recLen 0
def v5 : Nat := v4 + recLen (shapeBytes 1).length
def v6 : Nat := v5 + recLen 96
def v7 : Nat := v6 + recLen 88
def v8 : Nat := v7 + recLen 0

def wSegs1 (amountCap : Nat) : List (Nat × List UInt8) :=
  [(WBASE, u64b 8),
   (WBASE + v0, wRec false true wSrcKey wT22 2039280 wTokData),
   (WBASE + v1, wRec false false wMint wT22 1461600 []),
   (WBASE + v2, wRec false true (wkey 2) wT22 2039280 wTokDataB),
   (WBASE + v3, wRec true false wAuth (List.replicate 32 0) 1000000000 []),
   (WBASE + v4, wRec false false wValKey wProg 1733040 (shapeBytes 1)),
   (WBASE + v5, wRec false false wCfgKey wProg 1559040 (wCfgData1 amountCap)),
   (WBASE + v6, wRec false true wSrcEntryKey wProg 1503360 wSrcEntryData),
   (WBASE + v7, wRec false false wDstEntryKey (List.replicate 32 0) 0 []),
   (WBASE + v8, u64b 16 ++ u64b 0x1a66fb4bc5652569 ++ u64b 100 ++ wProg)]

def wState1 (amountCap : Nat) : SvmState := { mem := segMem (wSegs1 amountCap) }
def wA0' : UInt64 := UInt64.ofNat (WBASE + v0)
def wIx' : LeanSVM.ByteSlice := ⟨UInt64.ofNat (WBASE + v8 + 8), 16⟩
def wProgPtr' : Ptr := UInt64.ofNat (WBASE + v8 + 24)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- **Non-vacuity, shape 1**: the real handler accepts it (both `readEntry` branches run). -/
theorem witness1_ok : okB (handleExecute wA0' 8 wProgPtr' wIx' (wState1 500)) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- Same input with the per-transfer cap lowered to 99 (< amount 100): denied. -/
theorem witness1_cap_denied :
    errOf (handleExecute wA0' 8 wProgPtr' wIx' (wState1 99)) = errTransferDenied := by
  decide +kernel

theorem witness1_regions : ExecRegions (wState1 500) wA0' 8 wProgPtr' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (unfold OffStackRange; decide +kernel)
    | (intro _; unfold OffStackRange; decide +kernel)

theorem witness1_decoded :
    listCount (wState1 500) (execAccts (wState1 500) wA0') = 3 ∧
    (execXfer (wState1 500) wIx' wProgPtr' (execAccts (wState1 500) wA0')).srcSent = 100 ∧
    policy (execCfg (wState1 500) (execAccts (wState1 500) wA0'))
      (execXfer (wState1 500) wIx' wProgPtr' (execAccts (wState1 500) wA0')) = true := by
  decide +kernel

end HookVerif
