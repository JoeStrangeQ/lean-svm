/-
  HookVerif.CfTransfer
  `systemTransfer` run against lean-svm's built-in callee: on success, off the stack only the
  two lamport fields change, by exactly the amount, with no underflow and no wrap.
-/
import HookVerif.CfAssign

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI

set_option maxHeartbeats 4000000 in
/-- **`systemTransfer`, the call**, as the callee decodes it. -/
theorem cf_transfer_shape (sys f t : AccountView) (lam : UInt64) (S : SvmState)
    (hsp : STACK_LO + 200 ≤ S.stackSp.toNat) (hsp2 : S.stackSp.toNat ≤ STACK_HI)
    (Rf : OffStackRange f 96) (Rt : OffStackRange t 96) :
    ∃ s1 : SvmState,
      SameOutside (S.stackSp - 200).toNat ((S.stackSp - 200).toNat + 200) S s1 ∧
      s1.cpiHandler = S.cpiHandler ∧ s1.stackSp = S.stackSp - 200 ∧
      s1.rentLamportsPerByte = S.rentLamportsPerByte ∧
      s1.rentExemptionThreshold = S.rentExemptionThreshold ∧
      systemTransfer sys f t lam S =
        (sysInvokeSignedC (S.stackSp - 200) (S.stackSp - 200 + 72) 2 0 0 >>= fun rc =>
          SolanaM.require (rc == 0) rc) s1 ∧
      memReadU64 s1.mem (S.stackSp - 200) = sys + 8 ∧
      memReadU64 s1.mem (S.stackSp - 200 + 32) = 12 ∧
      memReadU64 s1.mem (S.stackSp - 200 + 24) = S.stackSp - 200 + 184 ∧
      s1.mem (S.stackSp - 200 + 184) = 2 ∧ s1.mem (S.stackSp - 200 + 184 + 1) = 0 ∧
      s1.mem (S.stackSp - 200 + 184 + 2) = 0 ∧ s1.mem (S.stackSp - 200 + 184 + 3) = 0 ∧
      memReadU64 s1.mem (S.stackSp - 200 + 184 + 4) = lam ∧
      memReadU64 s1.mem (S.stackSp - 200 + 72 + 8) = f + 72 ∧
      s1.mem (S.stackSp - 200 + 72 + 49) = S.mem (f + 2) ∧
      memReadU64 s1.mem (S.stackSp - 200 + 72 + 56 + 8) = t + 72 ∧
      s1.mem (S.stackSp - 200 + 72 + 56 + 49) = S.mem (t + 2) := by
  have hb := sp_sub S.stackSp 200 hsp
  unfold systemTransfer
  cpi_unfold
  refine ⟨?s1, ?ag, ?hd, ?sp, ?r1, ?r2, ?eq, ?f1, ?f2, ?f3, ?f4, ?f5, ?f6, ?f7, ?f8, ?f9, ?f10,
    ?f11, ?f12⟩
  case eq => rfl
  case hd => rfl
  case sp => rfl
  case r1 => rfl
  case r2 => rfl
  all_goals generalize S.stackSp - 200 = b at hb ⊢
  all_goals simp only [STACK_LO, STACK_HI, OffStackRange] at hsp hsp2 Rf Rt
  case ag => cpi_frame
  all_goals simp only [ABI.accDataLenOffset, ABI.accIsWritableOffset, ABI.accKeyOffset,
    ABI.accLamportsOffset]
  all_goals (try cf_read)
  case f4 => rw [(cf_writeU32_bytes _ _ _ (by cpi_disch)).1]; rfl
  case f5 => rw [(cf_writeU32_bytes _ _ _ (by cpi_disch)).2.1]; rfl
  case f6 => rw [(cf_writeU32_bytes _ _ _ (by cpi_disch)).2.2.1]; rfl
  case f7 => rw [(cf_writeU32_bytes _ _ _ (by cpi_disch)).2.2.2]; rfl
  all_goals rfl

theorem cf_aw_lam {pm : UInt64 → UInt8} {info : CpiAccountInfo} {a : UInt64}
    (hw : info.isWritable = true) (h : (decide (a - info.lamportsPtr < 8)) = true) :
    cpiAccountWritable pm info a = true := by
  simp only [cpiAccountWritable, hw]
  simp only [decide_eq_true_eq] at h; simp [h]

set_option maxHeartbeats 4000000 in
/-- **System `Transfer` with the built-in callee.** If `systemTransfer sys f t lam` succeeds
(callee = `defaultCpiHandler`, `sys`'s key all zero, the two lamport fields disjoint), then both
accounts were writable, `f` held at least `lam`, `t + lam` does not wrap; off the stack every
byte outside the two lamport fields is unchanged; `f` loses `lam` and `t` gains `lam`. -/
theorem cf_transfer_ok (sys f t : AccountView) (lam : UInt64) (S T : SvmState)
    (hcpi : S.cpiHandler = defaultCpiHandler)
    (hsp : STACK_LO + 200 ≤ S.stackSp.toNat) (hsp2 : S.stackSp.toNat ≤ STACK_HI)
    (Rf : OffStackRange f 96) (Rt : OffStackRange t 96)
    (Rs : OffStackRange (sys + 8) 32) (hsys : CfSysKey S.mem (sys + 8))
    (hdis : f.toNat + 80 ≤ t.toNat + 72 ∨ t.toNat + 80 ≤ f.toNat + 72)
    (h : systemTransfer sys f t lam S = .ok () T) :
    T.stackSp = S.stackSp - 200 ∧ SameEnv S T ∧ S.mem (f + 2) ≠ 0 ∧ S.mem (t + 2) ≠ 0 ∧
      lam ≤ S.readU64 (f + 72) ∧ (S.readU64 (t + 72)).toNat + lam.toNat < 2 ^ 64 ∧
      (∀ x : UInt64, OffStack x →
        (x.toNat < f.toNat + 72 ∨ f.toNat + 80 ≤ x.toNat) →
        (x.toNat < t.toNat + 72 ∨ t.toNat + 80 ≤ x.toNat) → T.mem x = S.mem x) ∧
      T.readU64 (f + 72) = S.readU64 (f + 72) - lam ∧
      T.readU64 (t + 72) = S.readU64 (t + 72) + lam := by
  obtain ⟨s1, ag, hc, hsp1, r1, r2, eq, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩ :=
    cf_transfer_shape sys f t lam S hsp hsp2 Rf Rt
  have hb := sp_sub S.stackSp 200 hsp
  rw [eq] at h
  obtain ⟨h0, hT⟩ := cf_invoke_ok h
  generalize hB : S.stackSp - 200 = b at *
  simp only [STACK_LO, STACK_HI, OffStackRange] at hsp hsp2 Rf Rt Rs
  simp only [UInt64.reduceToNat] at hb
  let src : CpiAccountInfo :=
    { infoPtr := b + 72, keyPtr := memReadU64 s1.mem (b + 72), lamportsPtr := f + 72,
      dataLen := memReadU64 s1.mem (b + 72 + 16), dataPtr := memReadU64 s1.mem (b + 72 + 24),
      ownerPtr := memReadU64 s1.mem (b + 72 + 32),
      isSigner := s1.mem (b + 72 + 48) != 0, isWritable := S.mem (f + 2) != 0 }
  let dst : CpiAccountInfo :=
    { infoPtr := b + 72 + 56, keyPtr := memReadU64 s1.mem (b + 72 + 56), lamportsPtr := t + 72,
      dataLen := memReadU64 s1.mem (b + 72 + 56 + 16),
      dataPtr := memReadU64 s1.mem (b + 72 + 56 + 24),
      ownerPtr := memReadU64 s1.mem (b + 72 + 56 + 32),
      isSigner := s1.mem (b + 72 + 56 + 48) != 0, isWritable := S.mem (t + 2) != 0 }
  let inv0 : CpiInvocation :=
    { progKeyPtr := sys + 8, metasPtr := memReadU64 s1.mem (b + 8),
      metasLen := memReadU64 s1.mem (b + 16), dataPtr := b + 184, dataLen := 12,
      infos := [src, dst], seedsPtr := 0, seedsLen := 0 }
  have hinv : decodeCpiInvocation s1.mem b (b + 72) 2 0 0 = inv0 := by
    simp only [decodeCpiInvocation, decodeCpiInfos, f1, f2, f3, f9, f10, f11, f12,
      show (2 : UInt64).toNat = 2 from rfl, src, dst, inv0]
  rw [hinv, hc, hcpi] at h0 hT
  have hk : CfSysKey s1.mem (sys + 8) := cf_sysKey_of ag hsys (by omega) (by omega)
  have hop : memReadU32 s1.mem (b + 184) = 2 := by
    rw [cf_memReadU32_of _ _ _ _ _ _ f4 f5 f6 f7]; rfl
  obtain ⟨hws, hwd, hle, hpm, hnw⟩ :=
    cf_default_transfer (inv := inv0) (src := src) (dst := dst) (rest := []) hk rfl hop rfl h0
  simp only [inv0, f8] at hle hpm hnw
  rw [hpm] at hT
  subst hT
  have e72 : (f + 72).toNat = f.toNat + 72 := by simp only [UInt64.toNat_add]; cpi_disch
  have t72 : (t + 72).toNat = t.toNat + 72 := by simp only [UInt64.toNat_add]; cpi_disch
  have fl : memReadU64 s1.mem (f + 72) = S.readU64 (f + 72) :=
    cf_sameOutside_readU64 ag (by omega) (by omega)
  have tl : memReadU64 (memWriteU64 s1.mem (f + 72) (S.readU64 (f + 72) - lam)) (t + 72) =
      S.readU64 (t + 72) := by
    rw [← cf_sameOutside_readU64 ag (p := t + 72) (by omega) (by omega)]
    show ({ mem := memWriteU64 s1.mem (f + 72) (S.readU64 (f + 72) - lam) } : SvmState).readU64
      (t + 72) = s1.readU64 (t + 72)
    apply readU64_congr (by omega)
    intro x h1 h2
    show memWriteU64 _ _ _ x = _
    rw [cf_memWriteU64_gen _ _ _ _ (by omega), if_neg (by omega)]
  simp only [src, dst, fl, tl] at hle hnw ⊢
  have hws' : S.mem (f + 2) ≠ 0 := by simpa [src] using hws
  have hwd' : S.mem (t + 2) ≠ 0 := by simpa [dst] using hwd
  have pm_eq : ∀ x : UInt64, cfTransferMem s1.mem src dst lam x =
      if t.toNat + 72 ≤ x.toNat ∧ x.toNat < t.toNat + 72 + 8 then
        UInt8.ofNat ((S.readU64 (t + 72) + lam).toNat / 256 ^ (x.toNat - (t.toNat + 72)) % 256)
      else if f.toNat + 72 ≤ x.toNat ∧ x.toNat < f.toNat + 72 + 8 then
        UInt8.ofNat ((S.readU64 (f + 72) - lam).toNat / 256 ^ (x.toNat - (f.toNat + 72)) % 256)
      else s1.mem x := by
    intro x
    simp only [cfTransferMem, src, dst, fl, tl]
    rw [cf_memWriteU64_gen _ _ _ _ (by omega), t72, cf_memWriteU64_gen _ _ _ _ (by omega), e72]
  have cw : ∀ x : UInt64, ((t.toNat + 72 ≤ x.toNat ∧ x.toNat < t.toNat + 80) ∨
      (f.toNat + 72 ≤ x.toNat ∧ x.toNat < f.toNat + 80)) →
      cpiAddrWritable (cfTransferMem s1.mem src dst lam) [src, dst] x = true := by
    intro x hx
    simp only [cpiAddrWritable, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true]
    rcases hx with hx | hx
    · exact Or.inr (cf_aw_lam (by simpa [dst] using hwd')
        (by simp only [dst]; exact cf_sub_lt (by rw [t72]; omega) (by rw [t72]; simp; omega)))
    · exact Or.inl (cf_aw_lam (by simpa [src] using hws')
        (by simp only [src]; exact cf_sub_lt (by rw [e72]; omega) (by rw [e72]; simp; omega)))
  have hnw' : (S.readU64 (t + 72)).toNat + lam.toNat < 2 ^ 64 := by
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add] at hnw
    have := (S.readU64 (t + 72)).toNat_lt
    have := lam.toNat_lt
    rcases Nat.lt_or_ge ((S.readU64 (t + 72)).toNat + lam.toNat) (2 ^ 64) with hlt | hc2
    · exact hlt
    exfalso
    simp only [Nat.reducePow] at hnw hc2 ⊢
    omega
  refine ⟨hsp1, ⟨by simp [hc, hcpi], r1, r2⟩, hws', hwd', hle, hnw', ?_, ?_, ?_⟩
  · intro x hx o1 o2
    simp only [OffStack, STACK_LO, STACK_HI] at hx
    show cfCommit s1.mem _ _ x = _
    have hp : cfTransferMem s1.mem src dst lam x = s1.mem x := by
      rw [pm_eq, if_neg (by omega), if_neg (by omega)]
    have hs : s1.mem x = S.mem x := ag x (by omega)
    unfold cfCommit; split <;> rw [← hs] <;> first | exact hp | rfl
  · apply readU64_of_bytes _ _ _ (by omega)
    intro q h1 h2
    rw [e72] at h1 h2
    show cfCommit s1.mem _ _ q = _
    unfold cfCommit
    rw [if_pos (cw q (Or.inr ⟨h1, h2⟩)), pm_eq, if_neg (by omega), if_pos ⟨h1, h2⟩, e72]
  · apply readU64_of_bytes _ _ _ (by omega)
    intro q h1 h2
    rw [t72] at h1 h2
    show cfCommit s1.mem _ _ q = _
    unfold cfCommit
    rw [if_pos (cw q (Or.inl ⟨h1, h2⟩)), pm_eq, if_pos ⟨h1, h2⟩, t72]

end HookVerif
