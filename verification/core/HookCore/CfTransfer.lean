/-
  HookCore.CfTransfer
  `systemTransfer` run against lean-svm's built-in callee: on success, off the stack only the
  two lamport fields change, by exactly the amount, with no underflow and no wrap.
-/
import HookCore.CfAssign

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
      s1.mem (S.stackSp - 200 + 72 + 56 + 49) = S.mem (t + 2) ∧
      s1.txDataAllocated = S.txDataAllocated := by
  have hb := sp_sub S.stackSp 200 hsp
  unfold systemTransfer
  cpi_unfold
  refine ⟨?s1, ?ag, ?hd, ?sp, ?r1, ?r2, ?eq, ?f1, ?f2, ?f3, ?f4, ?f5, ?f6, ?f7, ?f8, ?f9, ?f10,
    ?f11, ?f12, ?tx⟩
  case eq => rfl
  case tx => rfl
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
      T.readU64 (t + 72) = S.readU64 (t + 72) + lam ∧
      T.txDataAllocated = S.txDataAllocated := by
  obtain ⟨s1, ag, hc, hsp1, r1, r2, eq, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, htx⟩ :=
    cf_transfer_shape sys f t lam S hsp hsp2 Rf Rt
  have hb := sp_sub S.stackSp 200 hsp
  rw [eq] at h
  obtain ⟨h0, _, rd, rp, hT⟩ := cf_invoke_ok h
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
      infos := [src, dst], seedsPtr := 0, seedsLen := 0, callerProgramId := s1.callerProgramId,
      txDataAllocated := s1.txDataAllocated }
  have hinv : decodeCpiInvocation s1.mem b (b + 72) 2 0 0 s1.callerProgramId
      s1.txDataAllocated = inv0 := by
    simp only [decodeCpiInvocation, decodeCpiInfos, f1, f2, f3, f9, f10, f11, f12,
      show (2 : UInt64).toNat = 2 from rfl, src, dst, inv0]
  rw [hinv, hc, hcpi] at h0 hT
  have hk : CfSysKey s1.mem (sys + 8) := cf_sysKey_of ag hsys (by omega) (by omega)
  have hop : memReadU32 s1.mem (b + 184) = 2 := by
    rw [cf_memReadU32_of _ _ _ _ _ _ f4 f5 f6 f7]; rfl
  have e72 : (f + 72).toNat = f.toNat + 72 := by simp only [UInt64.toNat_add]; cpi_disch
  have t72 : (t + 72).toNat = t.toNat + 72 := by simp only [UInt64.toNat_add]; cpi_disch
  obtain ⟨hws, hwd, hle, hpm, hnw, hcm⟩ :=
    cf_default_transfer (inv := inv0) (src := src) (dst := dst) (rest := []) hk rfl hop rfl
      (by simp only [src]; rw [e72]; omega) (by simp only [dst]; rw [t72]; omega)
      (by unfold SysModel.Apart; simp only [src, dst]; rw [e72, t72]; omega) h0
  simp only [inv0, f8] at hle hpm hnw hcm
  rw [hcm, hpm] at hT
  subst hT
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
  have hnw' : (S.readU64 (t + 72)).toNat + lam.toNat < 2 ^ 64 := by
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add] at hnw
    have := (S.readU64 (t + 72)).toNat_lt
    have := lam.toNat_lt
    rcases Nat.lt_or_ge ((S.readU64 (t + 72)).toNat + lam.toNat) (2 ^ 64) with hlt | hc2
    · exact hlt
    exfalso
    simp only [Nat.reducePow] at hnw hc2 ⊢
    omega
  have lenw : ∀ o : UInt64, o.toNat + 8 ≤ 200 →
      memReadU64 (cfTransferMem s1.mem src dst lam) (b + o) = memReadU64 s1.mem (b + o) := by
    intro o ho
    have eo : (b + o).toNat = b.toNat + o.toNat := by simp only [UInt64.toNat_add]; omega
    apply SysModel.memReadU64_congr _ _ _ (by omega)
    intro q h1 h2
    rw [pm_eq, if_neg (by omega), if_neg (by omega)]
  refine ⟨hsp1, ⟨by simp [hc, hcpi], r1, r2⟩, hws', hwd', hle, hnw', ?_, ?_, ?_, ?_⟩
  · intro x hx o1 o2
    simp only [OffStack, STACK_LO, STACK_HI] at hx
    show cfTransferMem s1.mem src dst lam x = _
    rw [pm_eq, if_neg (by omega), if_neg (by omega)]
    exact ag x (by omega)
  · apply readU64_of_bytes _ _ _ (by omega)
    intro q h1 h2
    rw [e72] at h1 h2
    show cfTransferMem s1.mem src dst lam q = _
    rw [pm_eq, if_neg (by omega), if_pos ⟨h1, h2⟩, e72]
  · apply readU64_of_bytes _ _ _ (by omega)
    intro q h1 h2
    rw [t72] at h1 h2
    show cfTransferMem s1.mem src dst lam q = _
    rw [pm_eq, if_pos ⟨h1, h2⟩, t72]
  · -- the data-growth counter: neither length word changes
    show s1.txDataAllocated + cpiTotalDataIncrease s1.mem (cfTransferMem s1.mem src dst lam) _
      [src, dst] = S.txDataAllocated
    rw [cpiTotalDataIncrease_zero, UInt64.add_zero, htx]
    intro info hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · show memReadU64 _ (b + 72 + 16) ≤ memReadU64 s1.mem (b + 72 + 16)
      rw [show b + 72 + 16 = b + 88 by rw [UInt64.add_assoc]; rfl, lenw 88 (by decide)]
      exact UInt64.le_refl _
    · show memReadU64 _ (b + 72 + 56 + 16) ≤ memReadU64 s1.mem (b + 72 + 56 + 16)
      rw [show b + 72 + 56 + 16 = b + 144 by rw [UInt64.add_assoc, UInt64.add_assoc]; rfl,
        lenw 144 (by decide)]
      exact UInt64.le_refl _

end HookVerif
