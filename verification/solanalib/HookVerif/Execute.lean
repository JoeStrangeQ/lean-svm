/-
  HookVerif.Execute
  The `Execute` theorem over the bytes actually in memory: if `handleExecute` returns `ok`,
  then `policy cfg t = true`, where `cfg` is decoded from the config account's data and `t`
  from the instruction data, the token accounts' owner fields and (list shape 1) the wallet
  entries, all read from the ENTRY memory `s`. Plus the converse-direction safety facts.

  Assumptions (explicit hypotheses, nothing else):
  * `hsp`  : the stack pointer is at the top of the 4 KiB frame on entry
             (`SvmState.stackSp = 0x200001000`, the model's default at program entry);
  * `ExecRegions` : the accounts the handler reads AFTER its first stack write lie outside the
             stack window `[0x200000000, 0x200001000)` and do not wrap around 2^64. For a real
             input buffer at `MM_INPUT_START = 0x400000000` this is discharged by the bridge
             (`HookVerif.Bridge`).
-/
import HookVerif.Steps

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI LeanSVM.TransferHook Examples.TransferHook

/-! ### The accounts `Execute` reads, as pure functions of entry memory -/

/-- `AccountView.nextCursor` as a pure function of memory (see `nextCursor_exact`). -/
def nxt (s : SvmState) (a : UInt64) : UInt64 :=
  if s.mem a = ABI.nonDupMarker then
    a + ((s.readU64 (a + ABI.accDataLenOffset) + ABI.accStrideRoundAdd) &&& ABI.align8Mask)
  else a + 8

/-- The `Execute` account cursors, decoded from memory exactly as the handler walks them. -/
structure ExecAccts where
  source : UInt64
  mint : UInt64
  destRaw : UInt64
  authority : UInt64
  validation : UInt64
  config : UInt64
  dest : UInt64
  srcEntry : UInt64
  dstRaw : UInt64
  dstEntry : UInt64

def execAccts (s : SvmState) (a0 : UInt64) : ExecAccts :=
  let mint := nxt s a0
  let destRaw := nxt s mint
  let authority := nxt s destRaw
  let validation := nxt s authority
  let config := nxt s validation
  let srcEntry := nxt s config
  let dstRaw := nxt s srcEntry
  { source := a0, mint, destRaw, authority, validation, config,
    dest := if s.mem destRaw = ABI.nonDupMarker then destRaw else a0,
    srcEntry, dstRaw,
    dstEntry := if s.mem dstRaw = ABI.nonDupMarker then dstRaw else srcEntry }

/-- Number of metas in the validation list (`u32` at data offset 12). -/
def listCount (s : SvmState) (A : ExecAccts) : UInt64 :=
  (s.readU32 (A.validation + (88 + 12))).toUInt64

/-- The policy config decoded from the config account's data. -/
def execCfg (s : SvmState) (A : ExecAccts) : PolicyConfig := cfgOf s A.config

/-- The transfer the policy is asked about, decoded from entry memory: amount from the
instruction data, both owners from the token accounts (data bytes 32..64), and for list shape
`3` metas the wallet-entry flags and the sender's running total. -/
def execXfer (s : SvmState) (ix : LeanSVM.ByteSlice) (progId : Ptr) (A : ExecAccts) : Transfer :=
  if listCount s A = 1 then
    { amount := s.readU64 (ix.ptr + 8),
      srcOwner := keyAt s (A.source + 120), dstOwner := keyAt s (A.dest + 120),
      srcListed := false, dstListed := false, srcSent := 0 }
  else
    { amount := s.readU64 (ix.ptr + 8),
      srcOwner := keyAt s (A.source + 120), dstOwner := keyAt s (A.dest + 120),
      srcListed := (entryStatus s A.srcEntry progId &&& FLAG_SENDER.toUInt64) != 0,
      dstListed := (entryStatus s A.dstEntry progId &&& FLAG_RECEIVER.toUInt64) != 0,
      srcSent := if (execCfg s A).limitOn then s.readU64 (A.srcEntry + (88 + 72)) else 0 }

/-- Where the handler reads after its first stack write: outside the stack window, no wrap. -/
structure ExecRegions (s : SvmState) (a0 n progId : UInt64) : Prop where
  source : OffStackRange a0 152
  dest : OffStackRange (execAccts s a0).dest 152
  mint : OffStackRange (execAccts s a0).mint 40
  config : OffStackRange (execAccts s a0).config 184
  prog : OffStackRange progId 32
  /-- Only needed (and only true for real inputs) when at least 8 accounts were passed. -/
  srcEntry : 8 ≤ n → OffStackRange (execAccts s a0).srcEntry 168
  dstEntry : 8 ≤ n → OffStackRange (execAccts s a0).dstEntry 168
  dstRaw : 8 ≤ n → OffStackRange (execAccts s a0).dstRaw 1

/-- Everything a successful `Execute` establishes about the entry memory. -/
structure ExecOk (s : SvmState) (n : UInt64) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (A : ExecAccts) : Prop where
  ixLen : 16 ≤ ix.len
  disc : s.readU64 (ix.ptr + 0) = EXECUTE_DISC
  sourceND : s.mem A.source = ABI.nonDupMarker
  mintND : s.mem A.mint = ABI.nonDupMarker
  validationND : s.mem A.validation = ABI.nonDupMarker
  configND : s.mem A.config = ABI.nonDupMarker
  destOk : s.mem A.destRaw = ABI.nonDupMarker ∨ s.mem A.destRaw = 0
  shape : listCount s A = 1 ∨
    (listCount s A = 3 ∧ 8 ≤ n ∧ s.mem A.srcEntry = ABI.nonDupMarker ∧
      (s.mem A.dstRaw = ABI.nonDupMarker ∨ s.mem A.dstRaw = 6))
  allowed : policy (execCfg s A) (execXfer s ix progId A) = true

/-! ### Agreement of the decoders on off-stack memory -/

theorem keyEq_agree {s t : SvmState} (h : Agree s t) {p q : Ptr} (hp : OffStackRange p 32)
    (hq : OffStackRange q 32) : keyEq t p q = keyEq s p q := by
  unfold keyEq
  rw [readU64_agree h (hp.mono (by decide)), readU64_agree h (hq.mono (by decide)),
    readU64_agree h (hp.sub 8 8 (by decide)), readU64_agree h (hq.sub 8 8 (by decide)),
    readU64_agree h (hp.sub 16 8 (by decide)), readU64_agree h (hq.sub 16 8 (by decide)),
    readU64_agree h (hp.sub 24 8 (by decide)), readU64_agree h (hq.sub 24 8 (by decide))]

theorem keyAt_agree {s t : SvmState} (h : Agree s t) {p : Ptr} (hp : OffStackRange p 32) :
    keyAt t p = keyAt s p := by
  unfold keyAt
  rw [readU64_agree h (hp.sub 0 8 (by decide)), readU64_agree h (hp.sub 8 8 (by decide)),
    readU64_agree h (hp.sub 16 8 (by decide)), readU64_agree h (hp.sub 24 8 (by decide))]

theorem cfgOf_agree {s t : SvmState} (h : Agree s t) {c : Ptr} (hc : OffStackRange c 184) :
    cfgOf t c = cfgOf s c := by
  unfold cfgOf
  rw [readU8_agree h (hc.sub (88 + 5) 1 (by decide)),
    readU64_agree h (hc.sub (88 + 80) 8 (by decide)),
    readU8_agree h (hc.sub (88 + 8) 1 (by decide)), readU8_agree h (hc.sub (88 + 9) 1 (by decide)),
    readU8_agree h (hc.sub (88 + 10) 1 (by decide)),
    readU64_agree h (hc.sub (88 + 88) 8 (by decide))]

theorem entryStatus_agree {s t : SvmState} (h : Agree s t) {e p : Ptr}
    (he : OffStackRange e 168) (hp : OffStackRange p 32) :
    entryStatus t e p = entryStatus s e p := by
  unfold entryStatus
  rw [keyEq_agree h (he.sub 40 32 (by decide)) hp,
    readU8_agree h (he.sub (88 + 5) 1 (by decide))]

/-! ### Small step lemmas used by the main proof -/

theorem nxt_agree {s t : SvmState} (h : Agree s t) {c : UInt64} (hc : OffStackRange c 88) :
    nxt t c = nxt s c := by
  unfold nxt
  rw [h c (hc.byte0 (by decide)), readU64_agree h (hc.sub 80 8 (by decide))]

/-- The token-account owner field: account data offset 32. -/
theorem ownerField_eq (x : UInt64) : x + 88 + Token2022.accOwnerOffset = x + 120 := by
  rw [UInt64.add_assoc]; rfl

theorem nextCursor_bind {β : Type} (a : AccountView) (f : Ptr → SolanaM β) (s : SvmState) :
    (AccountView.nextCursor a >>= f) s = f (nxt s a) s := by
  rw [bind_eq_of_ok (AccountView.nextCursor_exact a s)]; rfl

theorem requireNonDup_bind_ok {β : Type} {a : AccountView} {e : UInt64} {f : Unit → SolanaM β}
    {s s' : SvmState} {b : β} (h : (AccountView.requireNonDup a e >>= f) s = .ok b s') :
    s.mem a = ABI.nonDupMarker ∧ f () s = .ok b s' := by
  obtain ⟨_, s1, h1, h2⟩ := bind_ok h
  obtain ⟨hm, rfl⟩ := (AccountView.requireNonDup_ok_iff a e s s1).mp h1
  exact ⟨hm, h2⟩

theorem resolveDup_bind_ok {β : Type} {a : AccountView} {i : UInt8} {p : AccountView}
    {e : UInt64} {f : AccountView → SolanaM β} {s s' : SvmState} {b : β}
    (h : (AccountView.resolveDup a i p e >>= f) s = .ok b s') :
    (s.mem a = ABI.nonDupMarker ∨ s.mem a = i) ∧
      f (if s.mem a = ABI.nonDupMarker then a else p) s = .ok b s' := by
  obtain ⟨r, s1, h1, h2⟩ := bind_ok h
  obtain ⟨rfl, hc⟩ := (AccountView.resolveDup_ok_iff a i p e s s1 r).mp h1
  rcases hc with ⟨hm, rfl⟩ | ⟨hm, hi, rfl⟩
  · exact ⟨Or.inl hm, by simpa [hm] using h2⟩
  · exact ⟨Or.inr hi, by simpa [hm] using h2⟩

theorem nowrite_bind_ok {α β : Type} {m : SolanaM α} (hm : NoWrite m) {f : α → SolanaM β}
    {s s' : SvmState} {b : β} (h : (m >>= f) s = .ok b s') :
    ∃ a, m s = .ok a s ∧ f a s = .ok b s' := by
  obtain ⟨a, s1, h1, h2⟩ := bind_ok h
  cases hm.ok h1
  exact ⟨a, h1, h2⟩

/-! ### The headline theorem -/

set_option maxHeartbeats 4000000 in
/-- **`Execute` succeeds only if the policy allows the transfer encoded in memory.**
For any entry memory `s` (any bytes) and any arguments: if `handleExecute` returns `ok`, then
`policy (execCfg s A) (execXfer s ix progId A) = true`, where `A` are the account cursors the
handler walks from `a0`, `execCfg` decodes the config account's data and `execXfer` decodes
the instruction amount, the token accounts' owner fields and, for a 3-meta list, the wallet
entries — all from the ENTRY memory. Moreover the list has 1 or 3 metas. -/
theorem execute_ok_policy (a0 : AccountView) (n : UInt64) (progId : Ptr) (ix : LeanSVM.ByteSlice)
    (s s' : SvmState) (h : handleExecute a0 n progId ix s = .ok () s')
    (hsp : s.stackSp.toNat = STACK_HI) (hR : ExecRegions s a0 n progId) :
    ExecOk s n ix progId (execAccts s a0) := by
  have Rsrc := hR.source
  have Rdst := hR.dest
  have Rmint := hR.mint
  have Rcfg := hR.config
  have Rprog := hR.prog
  simp only [execAccts] at Rdst Rmint Rcfg
  unfold handleExecute at h
  obtain ⟨hn, h⟩ := require_bind_ok h
  obtain ⟨amount, s1, h1, h⟩ := bind_ok h
  obtain ⟨hs1, hamt, hix, hdisc⟩ := parseExecuteAmount_ok h1
  rw [hs1] at h
  try dsimp only at h
  simp only [nextCursor_bind] at h
  obtain ⟨hd0, h⟩ := requireNonDup_bind_ok h
  obtain ⟨hd1, h⟩ := requireNonDup_bind_ok h
  obtain ⟨hd4, h⟩ := requireNonDup_bind_ok h
  obtain ⟨hd5, h⟩ := requireNonDup_bind_ok h
  obtain ⟨hd2, h⟩ := resolveDup_bind_ok h
  try dsimp only at h
  obtain ⟨_, _, h⟩ := nowrite_bind_ok (nw_requireTokenAccountOfMint _ _) h
  obtain ⟨_, _, h⟩ := nowrite_bind_ok (nw_requireTokenAccountOfMint _ _) h
  obtain ⟨_, _, h⟩ := nowrite_bind_ok (nw_requireTransferring _) h
  obtain ⟨_, _, h⟩ := nowrite_bind_ok (nw_requireTransferring _) h
  obtain ⟨_, _, h⟩ := nowrite_bind_ok (nw_checkConfig _ _) h
  rw [bind_eq_of_ok (pubkeyEq_eq _ _ _)] at h
  obtain ⟨_, h⟩ := require_bind_ok h
  obtain ⟨count, s2, h2, h⟩ := bind_ok h
  obtain ⟨hs2, hcount, _⟩ := checkMetaListCount_ok h2
  rw [hs2] at h
  try dsimp only at h
  -- first stack write: `lit ← stackAlloc 24; writeValidationSeed lit`
  have h3 := stackAlloc_bind_ok _ _ _ _ _ h
  rw [aligned24] at h3
  try dsimp only at h3
  have hb24 : (s.stackSp - 24).toNat = s.stackSp.toNat - 24 := sp_sub s.stackSp 24 (by somega)
  obtain ⟨_, s4, h4, h⟩ := bind_ok h3
  rw [writeValidationSeed_eq] at h4
  cases h4
  have ag4 : Agree s ((({ s with stackSp := s.stackSp - 24 } : SvmState).writeU64
      (s.stackSp - 24 + 0) VALIDATION_SEED_W0).writeU64 (s.stackSp - 24 + 8) VALIDATION_SEED_W1
      |>.writeU64 (s.stackSp - 24 + 16) VALIDATION_SEED_W2) := by
    refine Agree.trans (t := { s with stackSp := s.stackSp - 24 }) (fun _ _ => rfl) ?_
    refine Agree.trans (agree_writeU64 _ _ _ ?h1)
      (Agree.trans (agree_writeU64 _ _ _ ?h2) (agree_writeU64 _ _ _ ?h3))
    all_goals addr_bounds
  -- `pdaMatches3` (136-byte stack buffer)
  obtain ⟨_, s5, h5, h⟩ := bind_ok h
  obtain ⟨ag5, sp5⟩ := pdaMatches3_ok h5 (by
      show STACK_LO + 136 ≤ (s.stackSp - 24).toNat; rw [hb24]; somega) (by
      show (s.stackSp - 24).toNat ≤ STACK_HI; rw [hb24]; somega)
  have hsp5 : s5.stackSp.toNat = STACK_HI - 160 := by
    rw [sp5]; show (s.stackSp - 24).toNat - 136 = _; rw [hb24, hsp]; decide
  have ag := ag4.trans ag5
  obtain ⟨_, h⟩ := require_bind_ok h
  rw [bind_eq_of_ok (loadPolicyConfig_eq _ _), cfgOf_agree ag Rcfg] at h
  rw [bind_eq_of_ok (loadKey_eq _ _)] at h
  rw [bind_eq_of_ok (loadKey_eq _ _)] at h
  simp only [dataPtr_eq, ownerField_eq] at h
  rw [keyAt_agree ag (Rsrc.sub 120 32 (by decide)),
      keyAt_agree ag (Rdst.sub 120 32 (by decide))] at h
  try dsimp only at h
  have hc : count = listCount s (execAccts s a0) := hcount
  split at h
  · -- list shape 0: one meta
    next hc1 =>
    obtain ⟨_, h⟩ := require_bind_ok h
    have hp := applyPolicy_ok_allows _ _ _ _ _ h
    have hl : listCount s (execAccts s a0) = 1 := by rw [← hc]; simpa using hc1
    refine ⟨hix, hdisc, hd0, hd1, hd4, hd5, hd2, Or.inl hl, ?_⟩
    simp only [execXfer, hl, ite_true, execCfg]
    rw [← hamt]
    exact hp
  · -- list shape 1: three metas
    next hc1 =>
    obtain ⟨h3c, h⟩ := require_bind_ok h
    have h8 : 8 ≤ n := by simp only [Bool.and_eq_true, decide_eq_true_eq] at h3c; exact h3c.2
    have Rse := hR.srcEntry h8
    have Rde := hR.dstEntry h8
    have Rdr := hR.dstRaw h8
    simp only [execAccts] at Rse Rde Rdr
    rw [nextCursor_bind, nxt_agree ag (Rcfg.mono (by decide))] at h
    rw [nextCursor_bind, nxt_agree ag (Rse.mono (by decide))] at h
    obtain ⟨hse, h⟩ := requireNonDup_bind_ok h
    obtain ⟨hd7, h⟩ := resolveDup_bind_ok h
    rw [ag _ (Rdr.byte0 (by decide))] at h
    -- the two `readEntry` calls (stack-only writes, values read from entry memory)
    obtain ⟨r1, s6, h6, h⟩ := bind_ok h
    obtain ⟨ag6, sp6a, sp6b, hr1,
        _⟩ := readEntry_ok h6 (by rw [hsp5]; somega) (by rw [hsp5]; somega)
    obtain ⟨r2, s7, h7, h⟩ := bind_ok h
    obtain ⟨ag7, sp7a, sp7b, hr2, _⟩ := readEntry_ok h7 (by rw [hsp5] at sp6a sp6b; somega)
      (by rw [hsp5] at sp6b; somega)
    rw [hr1, entryStatus_agree ag Rse Rprog] at h
    rw [hr2, entryStatus_agree (ag.trans ag6) Rde Rprog] at h
    have ag' := (ag.trans ag6).trans ag7
    have hl : listCount s (execAccts s a0) = 3 := by
      rw [← hc]; simp only [Bool.and_eq_true, beq_iff_eq] at h3c; exact h3c.1
    have hl1 : listCount s (execAccts s a0) ≠ 1 := by rw [hl]; decide
    rw [ag _ (Rdr.byte0 (by decide))] at hd7
    refine ⟨hix, hdisc, hd0, hd1, hd4, hd5, hd2, Or.inr ⟨hl, h8, ?_, hd7⟩, ?_⟩
    · rw [ag _ (Rse.byte0 (by decide))] at hse; exact hse
    simp only [execXfer, hl1, ite_false, execCfg]
    split at h
    · next hlim =>
      obtain ⟨_, h⟩ := require_bind_ok h
      loads at h
      obtain ⟨_, h⟩ := require_bind_ok h
      loads at h
      have hp := applyPolicy_ok_allows _ _ _ _ _ h
      rw [readU64_agree ag' (Rse.sub (88 + 72) 8 (by decide))] at hp
      simp only [execAccts, hlim, ite_true]
      rw [← hamt]
      exact hp
    · next hlim =>
      rw [pure_bind'] at h
      have hp := applyPolicy_ok_allows _ _ _ _ _ h
      simp only [execAccts, hlim, Bool.false_eq_true, ite_false]
      rw [← hamt]
      exact hp

end HookVerif
