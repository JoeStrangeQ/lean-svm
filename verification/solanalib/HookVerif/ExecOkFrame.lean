/-
  HookVerif.ExecOkFrame
  Memory-level frame of `Execute`, success side: off the stack, the ONLY bytes a successful
  `Execute` may change are the 8 bytes of the sender wallet entry's running total
  (entry data bytes 72..80), and only when the list has 3 metas and the per-wallet limit is on;
  the new value is the old one plus the amount, with no wrap.
-/
import HookVerif.ExecFrame
import HookVerif.RAW

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI LeanSVM.TransferHook Examples.TransferHook

/-- The final step's state on `ok`: a write of the running total iff the limit is on. -/
theorem applyPolicy_ok_eq {cfg : PolicyConfig} {t : Transfer} {e : AccountView} {s s' : SvmState}
    (h : applyPolicy cfg t e s = .ok () s') :
    s' = if cfg.limitOn then s.writeU64 (e + (88 + 72)) (t.srcSent + t.amount) else s := by
  unfold applyPolicy at h
  obtain ⟨_, h⟩ := require_bind_ok h
  split at h
  · next hl => cases h; simp only [hl, ite_true]
  · next hl => cases h; simp [hl]

set_option maxHeartbeats 4000000 in
/-- The successful run, decomposed: a stack-only prefix `u`, then either the running-total write
(3 metas, limit on) or nothing. -/
theorem execute_ok_shape (a0 : AccountView) (n : UInt64) (progId : Ptr) (ix : LeanSVM.ByteSlice)
    (s s' : SvmState) (h : handleExecute a0 n progId ix s = .ok () s')
    (hsp : s.stackSp.toNat = STACK_HI) (hR : ExecRegions s a0 n progId) :
    ∃ u, Agree s u ∧
      ((listCount s (execAccts s a0) = 3 ∧ (execCfg s (execAccts s a0)).limitOn = true ∧
          s' = u.writeU64 ((execAccts s a0).srcEntry + (88 + 72))
            (s.readU64 ((execAccts s a0).srcEntry + (88 + 72)) + s.readU64 (ix.ptr + 8))) ∨
       (¬ (listCount s (execAccts s a0) = 3 ∧ (execCfg s (execAccts s a0)).limitOn = true) ∧
          s' = u)) := by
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
    obtain ⟨hne, h⟩ := require_bind_ok h
    have hl : listCount s (execAccts s a0) = 1 := by rw [← hc]; simpa using hc1
    have hlim : (cfgOf s (execAccts s a0).config).limitOn = false := by
      simp only [needsEntries, Bool.not_or, Bool.and_eq_true, Bool.not_eq_true'] at hne
      exact hne.2
    refine ⟨_, ag, Or.inr ⟨fun hh => by rw [hl] at hh; exact absurd hh.1 (by decide), ?_⟩⟩
    simp only [execAccts] at hlim
    rw [applyPolicy_ok_eq h]; simp [hlim]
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
    split at h
    · next hlim =>
      obtain ⟨_, h⟩ := require_bind_ok h
      loads at h
      obtain ⟨_, h⟩ := require_bind_ok h
      loads at h
      have e := applyPolicy_ok_eq h
      simp only [hlim, ite_true] at e
      rw [readU64_agree ag' (Rse.sub (88 + 72) 8 (by decide))] at e
      refine ⟨_, ag', Or.inl ⟨hl, by simpa [execCfg, execAccts] using hlim, ?_⟩⟩
      rw [e, ← hamt]; rfl
    · next hlim =>
      rw [pure_bind'] at h
      have e := applyPolicy_ok_eq h
      simp only [hlim, Bool.false_eq_true, ite_false] at e
      refine ⟨_, ag', Or.inr ⟨fun hh => by
        have := hh.2; simp only [execCfg, execAccts] at this; simp_all, e⟩⟩


/-- **What a successful `Execute` changes off the stack.** With the stack pointer at the top of
the frame and the accounts off the stack (`ExecRegions`; proven for real inputs), let `E` be the
address of the sender wallet entry's running total (entry data bytes 72..80):
1. every off-stack byte outside `[E, E + 8)` is as at entry: all other accounts, all lamports,
   the config, and the rest of the entry;
2. when the list has 3 metas and the per-wallet limit is on, the new total is the old total plus
   the amount, with no wrap, and at most `walletCap`;
3. otherwise nothing off the stack changes. -/
theorem execute_ok_frame (a0 : AccountView) (n : UInt64) (progId : Ptr) (ix : LeanSVM.ByteSlice)
    (s s' : SvmState) (h : handleExecute a0 n progId ix s = .ok () s')
    (hsp : s.stackSp.toNat = STACK_HI) (hR : ExecRegions s a0 n progId) :
    let A := execAccts s a0
    let E := A.srcEntry + (88 + 72)
    (∀ x, OffStack x → (x.toNat < E.toNat ∨ E.toNat + 8 ≤ x.toNat) → s'.mem x = s.mem x) ∧
    (listCount s A = 3 ∧ (execCfg s A).limitOn = true →
      s'.readU64 E = s.readU64 E + s.readU64 (ix.ptr + 8) ∧
      (s'.readU64 E).toNat = (s.readU64 E).toNat + (s.readU64 (ix.ptr + 8)).toNat ∧
      (s'.readU64 E).toNat ≤ (execCfg s A).walletCap.toNat) ∧
    (¬ (listCount s A = 3 ∧ (execCfg s A).limitOn = true) → Agree s s') := by
  intro A E
  have hok := execute_ok_policy a0 n progId ix s s' h hsp hR
  obtain ⟨u, ag, hc⟩ := execute_ok_shape a0 n progId ix s s' h hsp hR
  rcases hc with ⟨h3, hlim, rfl⟩ | ⟨hn, rfl⟩
  · have h8 : 8 ≤ n := by
      rcases hok.shape with h1 | ⟨_, h8, _⟩
      · exact absurd (h1.symm.trans h3) (by decide)
      · exact h8
    have RE : OffStackRange E 8 := (hR.srcEntry h8).sub (88 + 72) 8 (by decide)
    have hE8 : E.toNat + 8 ≤ 2 ^ 64 := RE.2
    refine ⟨fun x hx hxE => ?_, fun _ => ?_, fun hh => absurd ⟨h3, hlim⟩ hh⟩
    · rw [mem_writeU64_off _ _ _ _ hE8 hxE]; exact ag x hx
    · have hw : (u.writeU64 E (s.readU64 E + s.readU64 (ix.ptr + 8))).readU64 E =
          s.readU64 E + s.readU64 (ix.ptr + 8) := readU64_writeU64_self _ _ _ hE8
      have hal := hok.allowed
      have h1 : listCount s (execAccts s a0) ≠ 1 := by rw [h3]; decide
      have hb := policy_limit_bounded _ _ (by exact hlim) hal
      simp only [execXfer, h1, ite_false, hlim, ite_true] at hb
      rw [hw]
      exact ⟨rfl, hb.2, by rw [hb.2]; exact hb.1⟩
  · exact ⟨fun x hx _ => ag x hx, fun hh => absurd hh hn, fun _ => ag⟩

end HookVerif
