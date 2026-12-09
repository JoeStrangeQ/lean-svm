/-
  HookCore.CfAssign
  `systemAssignWithSeeds` run against lean-svm's built-in callee: on success, off the stack
  only the account's 32 owner bytes (record + 40) change, and they become the owner key.
-/
import HookCore.CfAlloc

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI

set_option maxHeartbeats 4000000 in
/-- **`systemAssignWithSeeds`, the call**, as the callee decodes it. -/
theorem cf_assign_shape (sys pda : AccountView) (owner sig : UInt64) (S : SvmState)
    (hsp : STACK_LO + 152 ≤ S.stackSp.toNat) (hsp2 : S.stackSp.toNat ≤ STACK_HI)
    (Rp : OffStackRange pda 96) (Ro : OffStackRange owner 32) :
    ∃ s1 : SvmState,
      SameOutside (S.stackSp - 152).toNat ((S.stackSp - 152).toNat + 152) S s1 ∧
      s1.cpiHandler = S.cpiHandler ∧ s1.stackSp = S.stackSp - 152 ∧
      s1.rentLamportsPerByte = S.rentLamportsPerByte ∧
      s1.rentExemptionThreshold = S.rentExemptionThreshold ∧
      systemAssignWithSeeds sys pda owner sig S =
        (sysInvokeSignedC (S.stackSp - 152) (S.stackSp - 152 + 56) 1 sig 1 >>= fun rc =>
          SolanaM.require (rc == 0) rc) s1 ∧
      memReadU64 s1.mem (S.stackSp - 152) = sys + 8 ∧
      memReadU64 s1.mem (S.stackSp - 152 + 32) = 36 ∧
      memReadU64 s1.mem (S.stackSp - 152 + 24) = S.stackSp - 152 + 112 ∧
      s1.mem (S.stackSp - 152 + 112) = 1 ∧ s1.mem (S.stackSp - 152 + 112 + 1) = 0 ∧
      s1.mem (S.stackSp - 152 + 112 + 2) = 0 ∧ s1.mem (S.stackSp - 152 + 112 + 3) = 0 ∧
      s1.readU64 (S.stackSp - 152 + 112 + 4) = S.readU64 owner ∧
      s1.readU64 (S.stackSp - 152 + 112 + 4 + 8) = S.readU64 (owner + 8) ∧
      s1.readU64 (S.stackSp - 152 + 112 + 4 + 16) = S.readU64 (owner + 16) ∧
      s1.readU64 (S.stackSp - 152 + 112 + 4 + 24) = S.readU64 (owner + 24) ∧
      memReadU64 s1.mem (S.stackSp - 152 + 56 + 8) = pda + 72 ∧
      memReadU64 s1.mem (S.stackSp - 152 + 56 + 16) = S.readU64 (pda + 80) ∧
      memReadU64 s1.mem (S.stackSp - 152 + 56 + 24) = pda + 88 ∧
      memReadU64 s1.mem (S.stackSp - 152 + 56 + 32) = pda + 40 ∧
      s1.mem (S.stackSp - 152 + 56 + 49) = S.mem (pda + 2) ∧
      s1.txDataAllocated = S.txDataAllocated := by
  have hb := sp_sub S.stackSp 152 hsp
  unfold systemAssignWithSeeds
  cpi_unfold
  refine ⟨?s1, ?ag, ?hd, ?sp, ?r1, ?r2, ?eq, ?f1, ?f2, ?f3, ?f4, ?f5, ?f6, ?f7, ?f8, ?f8b, ?f8c,
    ?f8d, ?f9, ?f10, ?f11, ?f12, ?f13, ?tx⟩
  case eq => rfl
  case hd => rfl
  case sp => rfl
  case r1 => rfl
  case r2 => rfl
  case tx => rfl
  all_goals generalize S.stackSp - 152 = b at hb ⊢
  all_goals simp only [STACK_LO, STACK_HI, OffStackRange] at hsp hsp2 Rp Ro
  case ag => cpi_frame
  all_goals simp only [ABI.accDataLenOffset, ABI.accIsWritableOffset, ABI.accKeyOffset]
  all_goals (try cf_read)
  case f4 => rw [(cf_writeU32_bytes _ _ _ (by cpi_disch)).1]; rfl
  case f5 => rw [(cf_writeU32_bytes _ _ _ (by cpi_disch)).2.1]; rfl
  case f6 => rw [(cf_writeU32_bytes _ _ _ (by cpi_disch)).2.2.1]; rfl
  case f7 => rw [(cf_writeU32_bytes _ _ _ (by cpi_disch)).2.2.2]; rfl
  all_goals rfl

/-- A `u64` read at `p` in `t` equals the one at `q` in `s` when the eight bytes match. -/
theorem cf_readU64_shift {s t : SvmState} {p q : UInt64}
    (h : ∀ k : Nat, k < 8 → t.mem (p + UInt64.ofNat k) = s.mem (q + UInt64.ofNat k)) :
    t.readU64 p = s.readU64 q := by
  have a : ∀ r : UInt64, r + 2 + 1 = r + UInt64.ofNat 3 := fun r => by rw [UInt64.add_assoc]; rfl
  have b : ∀ r : UInt64, r + 4 + 1 = r + UInt64.ofNat 5 := fun r => by rw [UInt64.add_assoc]; rfl
  have c : ∀ r : UInt64, r + 4 + 2 = r + UInt64.ofNat 6 := fun r => by rw [UInt64.add_assoc]; rfl
  have d : ∀ r : UInt64, r + 4 + 3 = r + UInt64.ofNat 7 := fun r => by rw [UInt64.add_assoc]; rfl
  have h0 : t.mem p = s.mem q := by simpa using h 0 (by decide)
  have h1 : t.mem (p + 1) = s.mem (q + 1) := h 1 (by decide)
  have h2 : t.mem (p + 2) = s.mem (q + 2) := h 2 (by decide)
  have h3 : t.mem (p + 2 + 1) = s.mem (q + 2 + 1) := by rw [a, a]; exact h 3 (by decide)
  have h4 : t.mem (p + 4) = s.mem (q + 4) := h 4 (by decide)
  have h5 : t.mem (p + 4 + 1) = s.mem (q + 4 + 1) := by rw [b, b]; exact h 5 (by decide)
  have h6 : t.mem (p + 4 + 2) = s.mem (q + 4 + 2) := by rw [c, c]; exact h 6 (by decide)
  have h7 : t.mem (p + 4 + 3) = s.mem (q + 4 + 3) := by rw [d, d]; exact h 7 (by decide)
  have e3 : ∀ r : UInt64, r + 3 = r + 2 + 1 := fun r => by rw [UInt64.add_assoc]; rfl
  unfold SvmState.readU64 SvmState.readU32
  rw [e3 p, e3 q, e3 (p + 4), e3 (q + 4), show p + 4 + 2 + 1 = p + 4 + 3 by
    rw [UInt64.add_assoc]; rfl, show q + 4 + 2 + 1 = q + 4 + 3 by rw [UInt64.add_assoc]; rfl]
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

set_option maxHeartbeats 4000000 in
/-- **System `Assign` with the built-in callee.** If `systemAssignWithSeeds sys pda owner`
succeeds (callee = `defaultCpiHandler`, `sys`'s key all zero), then off the stack every byte
outside the owner field `[pda + 40, pda + 72)` is unchanged, and the four owner words are the
four words of the key at `owner` at entry. -/
theorem cf_assign_ok (sys pda : AccountView) (owner sig : UInt64) (S T : SvmState)
    (hcpi : S.cpiHandler = defaultCpiHandler)
    (hsp : STACK_LO + 152 ≤ S.stackSp.toNat) (hsp2 : S.stackSp.toNat ≤ STACK_HI)
    (Rp : OffStackRange pda 96) (Ro : OffStackRange owner 32)
    (Rs : OffStackRange (sys + 8) 32) (hsys : CfSysKey S.mem (sys + 8))
    (h : systemAssignWithSeeds sys pda owner sig S = .ok () T) :
    T.stackSp = S.stackSp - 152 ∧ SameEnv S T ∧
      (∀ x : UInt64, OffStack x → (x.toNat < pda.toNat + 40 ∨ pda.toNat + 72 ≤ x.toNat) →
        T.mem x = S.mem x) ∧
      T.readU64 (pda + 40) = S.readU64 owner ∧ T.readU64 (pda + 40 + 8) = S.readU64 (owner + 8) ∧
      T.readU64 (pda + 40 + 16) = S.readU64 (owner + 16) ∧
      T.readU64 (pda + 40 + 24) = S.readU64 (owner + 24) ∧
      T.txDataAllocated = S.txDataAllocated := by
  obtain ⟨s1, ag, hc, hsp1, r1, r2, eq, f1, f2, f3, f4, f5, f6, f7, f8, f8b, f8c, f8d, f9, f10, f11,
    f12, f13, htx⟩ := cf_assign_shape sys pda owner sig S hsp hsp2 Rp Ro
  have hb := sp_sub S.stackSp 152 hsp
  rw [eq] at h
  obtain ⟨h0, _, rd, rp, hT⟩ := cf_invoke_ok h
  generalize hB : S.stackSp - 152 = b at *
  simp only [STACK_LO, STACK_HI, OffStackRange] at hsp hsp2 Rp Rs Ro
  simp only [UInt64.reduceToNat] at hb
  let info : CpiAccountInfo :=
    { infoPtr := b + 56, keyPtr := memReadU64 s1.mem (b + 56), lamportsPtr := pda + 72,
      dataLen := S.readU64 (pda + 80), dataPtr := pda + 88, ownerPtr := pda + 40,
      isSigner := s1.mem (b + 56 + 48) != 0, isWritable := S.mem (pda + 2) != 0 }
  let inv0 : CpiInvocation :=
    { progKeyPtr := sys + 8, metasPtr := memReadU64 s1.mem (b + 8),
      metasLen := memReadU64 s1.mem (b + 16), dataPtr := b + 112, dataLen := 36,
      infos := [info], seedsPtr := sig, seedsLen := 1, callerProgramId := s1.callerProgramId,
      txDataAllocated := s1.txDataAllocated }
  have hinv : decodeCpiInvocation s1.mem b (b + 56) 1 sig 1 s1.callerProgramId
      s1.txDataAllocated = inv0 := by
    simp only [decodeCpiInvocation, decodeCpiInfos, f1, f2, f3, f9, f10, f11, f12, f13,
      show (1 : UInt64).toNat = 1 from rfl, info, inv0]
  rw [hinv, hc, hcpi] at h0 hT
  have hk : CfSysKey s1.mem (sys + 8) := cf_sysKey_of ag hsys (by omega) (by omega)
  have hop : memReadU32 s1.mem (b + 112) = 1 := by
    rw [cf_memReadU32_of _ _ _ _ _ _ f4 f5 f6 f7]; rfl
  have e40 : (pda + 40).toNat = pda.toNat + 40 := by simp only [UInt64.toNat_add]; cpi_disch
  have e116 : (b + 112 + 4).toNat = b.toNat + 116 := by simp only [UInt64.toNat_add]; cpi_disch
  obtain ⟨hcase, hcm⟩ := cf_default_assign (inv := inv0) (acc := info) (rest := []) hk rfl hop rfl
    (by simp only [info]; rw [e40]; omega) (by simp only [inv0]; rw [e116]; omega)
    (by unfold SysModel.Apart; simp only [info, inv0]; rw [e40, e116]; omega) h0
  rw [hcm] at hT
  -- The info's length word (on the stack) is untouched, so the call adds nothing to the counter.
  have hg : cpiTotalDataIncrease s1.mem (defaultCpiHandler s1.mem inv0).2 inv0 inv0.infos = 0 := by
    apply cpiTotalDataIncrease_zero
    intro i hi
    simp only [inv0, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    have e72 : (b + 56 + 16).toNat = b.toNat + 72 := by simp only [UInt64.toNat_add]; cpi_disch
    have hlw : memReadU64 (defaultCpiHandler s1.mem inv0).2 (b + 56 + 16) =
        memReadU64 s1.mem (b + 56 + 16) := by
      rcases hcase with ⟨_, hpm⟩ | ⟨_, hpm⟩
      · rw [hpm]
      · rw [hpm]
        apply SysModel.memReadU64_congr _ _ _ (by omega)
        intro q h1 h2
        apply LeanSVM.Verify.memCopyBytes_outside _ _ _ _ _ (by simp only [info]; rw [e40]; omega)
        unfold LeanSVM.Verify.inSpanNat; show ¬ ((pda + 40).toNat ≤ q.toNat ∧ _); omega
    show memReadU64 _ (b + 56 + 16) ≤ S.readU64 (pda + 80)
    rw [hlw, f10]
    exact UInt64.le_refl _
  -- In both cases: off the owner field nothing changes, and the owner words are the request's.
  have key : (∀ x : UInt64, OffStack x → (x.toNat < pda.toNat + 40 ∨ pda.toNat + 72 ≤ x.toNat) →
      T.mem x = S.mem x) ∧
      ∀ o : UInt64, o.toNat ≤ 24 → o.toNat % 8 = 0 → T.readU64 (pda + 40 + o) = s1.readU64 (b + 112 + 4 + o) := by
    rcases hcase with ⟨heq, hpm⟩ | ⟨_, hpm⟩
    · simp only [inv0, info] at hpm heq
      rw [hpm] at hT
      subst hT
      refine ⟨fun x hx _ => ?_, fun o ho h8 => ?_⟩
      · simp only [OffStack, STACK_LO, STACK_HI] at hx
        exact ag x (by omega)
      · unfold memEq32 at heq
        simp only [Bool.and_eq_true, beq_iff_eq] at heq
        obtain ⟨⟨⟨w0, w1⟩, w2⟩, w3⟩ := heq
        show memReadU64 s1.mem (pda + 40 + o) = memReadU64 s1.mem (b + 112 + 4 + o)
        have : o = 0 ∨ o = 8 ∨ o = 16 ∨ o = 24 := by
          have : o.toNat = 0 ∨ o.toNat = 8 ∨ o.toNat = 16 ∨ o.toNat = 24 := by omega
          rcases this with h | h | h | h
          · exact Or.inl (UInt64.toNat_inj.mp h)
          · exact Or.inr (Or.inl (UInt64.toNat_inj.mp h))
          · exact Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h)))
          · exact Or.inr (Or.inr (Or.inr (UInt64.toNat_inj.mp h)))
        rcases this with rfl | rfl | rfl | rfl
        · simpa using w0
        · exact w1
        · exact w2
        · exact w3
    · simp only [inv0, info] at hpm
      rw [hpm] at hT
      subst hT
      have cm : ∀ x : UInt64, pda.toNat + 40 ≤ x.toNat → x.toNat < pda.toNat + 72 →
          memCopyBytes s1.mem (pda + 40) (b + 112 + 4) 32 x =
            s1.mem (b + 112 + 4 + (x - (pda + 40))) := by
        intro x h1 h2
        exact cf_memCopyBytes_in _ _ _ _ _ (by rw [e40]; omega) (by rw [e116]; omega)
          (by rw [e40, e116]; omega) ⟨by rw [e40]; omega, by rw [e40]; omega⟩
      refine ⟨fun x hx hout => ?_, fun o ho _ => ?_⟩
      · simp only [OffStack, STACK_LO, STACK_HI] at hx
        show memCopyBytes s1.mem _ _ _ x = _
        rw [cf_memCopyBytes_off _ _ _ _ _ (by rw [e40]; omega) (by rw [e40]; omega)]
        exact ag x (by omega)
      · apply cf_readU64_shift
        intro k hk
        have ek : (pda + 40 + o + UInt64.ofNat k).toNat = pda.toNat + 40 + o.toNat + k := by
          simp only [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat]
          rw [Nat.mod_eq_of_lt (a := k) (by omega)]; omega
        show memCopyBytes s1.mem _ _ _ _ = _
        rw [cm _ (by rw [ek]; omega) (by rw [ek]; omega)]
        congr 1
        apply UInt64.toNat_inj.mp
        have es : (pda + 40 + o + UInt64.ofNat k - (pda + 40)).toNat = o.toNat + k := by
          rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, ek, e40]; omega), ek, e40]
          omega
        simp only [UInt64.toNat_add, es, UInt64.toNat_ofNat', e116]
        rw [Nat.mod_eq_of_lt (a := k) (by omega)]
        omega
  obtain ⟨fr, word⟩ := key
  subst hT
  refine ⟨hsp1, ⟨by simp [hc, hcpi], r1, r2⟩, fr, ?_, ?_, ?_, ?_, ?_⟩
  · have := word 0 (by decide) (by decide); simp only [UInt64.add_zero] at this; exact this.trans f8
  · exact (word 8 (by decide) (by decide)).trans f8b
  · exact (word 16 (by decide) (by decide)).trans f8c
  · exact (word 24 (by decide) (by decide)).trans f8d
  · show s1.txDataAllocated + _ = _
    rw [hg, UInt64.add_zero, htx]

end HookVerif
