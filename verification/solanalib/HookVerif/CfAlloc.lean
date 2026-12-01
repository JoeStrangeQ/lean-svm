/-
  HookVerif.CfAlloc
  `systemAllocateWithSeeds` run against lean-svm's built-in callee: on success, off the stack
  only the account's data length (record + 80) and its first `space` data bytes change; the
  length becomes `space` and the data bytes become zero.
-/
import HookVerif.CfHelpers

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI

theorem cf_w_lam {pm : UInt64 → UInt8} {info : CpiAccountInfo} {a : UInt64}
    (hw : info.isWritable = true) (h : (decide (a - info.lamportsPtr < 8)) = true) :
    cpiAddrWritable pm [info] a = true := by
  simp only [cpiAddrWritable, List.any_cons, List.any_nil, Bool.or_false, cpiAccountWritable, hw]
  simp only [decide_eq_true_eq] at h; simp [h]

theorem cf_w_owner {pm : UInt64 → UInt8} {info : CpiAccountInfo} {a : UInt64}
    (hw : info.isWritable = true) (h : (decide (a - info.ownerPtr < 32)) = true) :
    cpiAddrWritable pm [info] a = true := by
  simp only [cpiAddrWritable, List.any_cons, List.any_nil, Bool.or_false, cpiAccountWritable, hw]
  simp only [decide_eq_true_eq] at h; simp [h]

theorem cf_w_len {pm : UInt64 → UInt8} {info : CpiAccountInfo} {a : UInt64}
    (hw : info.isWritable = true) (h : (decide (a - (info.lamportsPtr + 8) < 8)) = true) :
    cpiAddrWritable pm [info] a = true := by
  simp only [cpiAddrWritable, List.any_cons, List.any_nil, Bool.or_false, cpiAccountWritable, hw]
  simp only [decide_eq_true_eq] at h; simp [h]

theorem cf_w_data {pm : UInt64 → UInt8} {info : CpiAccountInfo} {a : UInt64}
    (hw : info.isWritable = true) (h1 : info.dataLen < memReadU64 pm (info.infoPtr + 16))
    (h2 : memReadU64 pm (info.infoPtr + 16) ≤ info.dataLen + 10240)
    (h : (decide (a - info.dataPtr < memReadU64 pm (info.infoPtr + 16))) = true) :
    cpiAddrWritable pm [info] a = true := by
  simp only [cpiAddrWritable, List.any_cons, List.any_nil, Bool.or_false, cpiAccountWritable, hw]
  simp only [decide_eq_true_eq] at h; simp [h1, h2, h]

/-- `memReadU64` after `memWriteU64` at the same place. -/
theorem cf_memReadU64_memWriteU64 (m : UInt64 → UInt8) (p v : UInt64) (hp : p.toNat + 8 ≤ 2 ^ 64) :
    memReadU64 (memWriteU64 m p v) p = v :=
  readU64_of_bytes ({ mem := memWriteU64 m p v } : SvmState) p v hp (fun q h1 h2 => by
    show memWriteU64 m p v q = _
    rw [cf_memWriteU64_gen _ _ _ _ hp, if_pos ⟨h1, h2⟩])

theorem cf_sameOutside_readU64 {lo hi : Nat} {s t : SvmState} {p : UInt64}
    (h : SameOutside lo hi s t) (hp : p.toNat + 8 ≤ 2 ^ 64) (hd : p.toNat + 8 ≤ lo ∨ hi ≤ p.toNat) :
    t.readU64 p = s.readU64 p :=
  readU64_congr hp (fun x h1 h2 => h x (by omega))

theorem cf_sysKey_of {lo hi : Nat} {s t : SvmState} {k : UInt64} (h : SameOutside lo hi s t)
    (hk : CfSysKey s.mem k) (hr : k.toNat + 32 ≤ 2 ^ 64) (hd : hi ≤ k.toNat) :
    CfSysKey t.mem k := by
  have e : ∀ j : UInt64, j.toNat ≤ 24 → (k + j).toNat = k.toNat + j.toNat := by
    intro j hj; simp only [UInt64.toNat_add]; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [memReadU64_eq, cf_sameOutside_readU64 h (by omega) (by omega)]; exact hk.1
  · rw [memReadU64_eq, cf_sameOutside_readU64 h (by rw [e 8 (by decide)]; simp; omega)
      (by rw [e 8 (by decide)]; simp; omega)]; exact hk.2.1
  · rw [memReadU64_eq, cf_sameOutside_readU64 h (by rw [e 16 (by decide)]; simp; omega)
      (by rw [e 16 (by decide)]; simp; omega)]; exact hk.2.2.1
  · rw [memReadU64_eq, cf_sameOutside_readU64 h (by rw [e 24 (by decide)]; simp; omega)
      (by rw [e 24 (by decide)]; simp; omega)]; exact hk.2.2.2

set_option maxHeartbeats 4000000 in
/-- **System `Allocate` with the built-in callee.** If `systemAllocateWithSeeds sys pda space`
succeeds (callee = `defaultCpiHandler`, `sys`'s key all zero), then: the account was writable
and had no data, `space ≤ 10240`; off the stack every byte outside `[pda + 80, pda + 88 + space)`
is unchanged; the data length at `pda + 80` is `space`; and the `space` data bytes are zero. -/
theorem cf_alloc_ok (sys pda : AccountView) (space sig : UInt64) (S T : SvmState)
    (hcpi : S.cpiHandler = defaultCpiHandler)
    (hsp : STACK_LO + 128 ≤ S.stackSp.toNat) (hsp2 : S.stackSp.toNat ≤ STACK_HI)
    (Rp : OffStackRange pda 96) (Rd : pda.toNat + 88 + space.toNat < 2 ^ 64)
    (Rs : OffStackRange (sys + 8) 32) (hsys : CfSysKey S.mem (sys + 8))
    (h : systemAllocateWithSeeds sys pda space sig S = .ok () T) :
    T.stackSp = S.stackSp - 128 ∧ SameEnv S T ∧ S.readU64 (pda + 80) = 0 ∧ space ≤ 10240 ∧
      S.mem (pda + 2) ≠ 0 ∧
      (∀ x : UInt64, OffStack x →
        (x.toNat < pda.toNat + 80 ∨ pda.toNat + 88 + space.toNat ≤ x.toNat) → T.mem x = S.mem x) ∧
      T.readU64 (pda + 80) = space ∧
      (∀ x : UInt64, pda.toNat + 88 ≤ x.toNat → x.toNat < pda.toNat + 88 + space.toNat →
        T.mem x = 0) := by
  obtain ⟨s1, ag, hc, hsp1, r1, r2, eq, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13⟩ :=
    cf_alloc_shape sys pda space sig S hsp hsp2 Rp
  have hb := sp_sub S.stackSp 128 hsp
  rw [eq] at h
  obtain ⟨h0, hT⟩ := cf_invoke_ok h
  generalize hB : S.stackSp - 128 = b at *
  simp only [STACK_LO, STACK_HI, OffStackRange] at hsp hsp2 Rp Rs
  simp only [UInt64.reduceToNat] at hb
  have e1 : (b + 56 + 16).toNat = b.toNat + 72 := by simp only [UInt64.toNat_add]; cpi_disch
  let info : CpiAccountInfo :=
    { infoPtr := b + 56, keyPtr := memReadU64 s1.mem (b + 56), lamportsPtr := pda + 72,
      dataLen := S.readU64 (pda + 80), dataPtr := pda + 88, ownerPtr := pda + 40,
      isSigner := s1.mem (b + 56 + 48) != 0, isWritable := S.mem (pda + 2) != 0 }
  let inv0 : CpiInvocation :=
    { progKeyPtr := sys + 8, metasPtr := memReadU64 s1.mem (b + 8),
      metasLen := memReadU64 s1.mem (b + 16), dataPtr := b + 112, dataLen := 12,
      infos := [info], seedsPtr := sig, seedsLen := 1 }
  have hinv : decodeCpiInvocation s1.mem b (b + 56) 1 sig 1 = inv0 := by
    simp only [decodeCpiInvocation, decodeCpiInfos, f1, f2, f3, f9, f10, f11, f12, f13,
      show (1 : UInt64).toNat = 1 from rfl, info, inv0]
  rw [hinv, hc, hcpi] at h0 hT
  have hk : CfSysKey s1.mem (sys + 8) := cf_sysKey_of ag hsys (by omega) (by omega)
  have hop : memReadU32 s1.mem (b + 112) = 8 := by
    rw [cf_memReadU32_of _ _ _ _ _ _ f4 f5 f6 f7]; rfl
  obtain ⟨hw, hdl0, hspace, hpm⟩ := cf_default_allocate (inv := inv0) (acc := info) (rest := []) hk rfl hop rfl h0
  simp only [inv0, f8] at hspace hpm
  rw [hpm] at hT
  subst hT
  have hw' : S.mem (pda + 2) ≠ 0 := by simpa [info] using hw
  have hdl' : S.readU64 (pda + 80) = 0 := hdl0
  have sp' : space.toNat ≤ 10240 := by rw [UInt64.le_iff_toNat_le] at hspace; simpa using hspace
  have e80 : (pda + 72 + 8).toNat = pda.toNat + 80 := by simp only [UInt64.toNat_add]; cpi_disch
  have e72 : (pda + 72).toNat = pda.toNat + 72 := by simp only [UInt64.toNat_add]; cpi_disch
  have e80' : (pda + 80).toNat = pda.toNat + 80 := by simp only [UInt64.toNat_add]; cpi_disch
  have e88 : (pda + 88).toNat = pda.toNat + 88 := by simp only [UInt64.toNat_add]; cpi_disch
  -- the proposal, byte by byte
  have pm_eq : ∀ x : UInt64, cfAllocateMem s1.mem info space x =
      if pda.toNat + 88 ≤ x.toNat ∧ x.toNat < pda.toNat + 88 + space.toNat then 0
      else if pda.toNat + 80 ≤ x.toNat ∧ x.toNat < pda.toNat + 88 then
        UInt8.ofNat (space.toNat / 256 ^ (x.toNat - (pda.toNat + 80)) % 256)
      else memWriteU64 s1.mem (b + 56 + 16) space x := by
    intro x
    simp only [cfAllocateMem, info]
    split
    · exact cf_memZeroBytes_in _ _ _ _ (by rw [e88]; omega) (by rw [e88]; omega)
    · rw [cf_memZeroBytes_off _ _ _ _ (by rw [e88]; omega) (by rw [e88]; omega),
        cf_memWriteU64_gen _ _ _ _ (by rw [e80]; omega), e80]
  refine ⟨hsp1, ⟨by simp [hc, hcpi], r1, r2⟩, hdl', hspace, hw', ?_, ?_, ?_⟩
  · -- frame
    intro x hx hout
    simp only [OffStack, STACK_LO, STACK_HI] at hx
    show cfCommit s1.mem _ _ x = _
    have hp : cfAllocateMem s1.mem info space x = s1.mem x := by
      rw [pm_eq, if_neg (by omega), if_neg (by omega),
        cf_memWriteU64_gen _ _ _ _ (by rw [e1]; omega), if_neg (by rw [e1]; omega)]
    have hs : s1.mem x = S.mem x := ag x (by omega)
    unfold cfCommit; split <;> rw [← hs] <;> first | exact hp | rfl
  · -- the new length
    apply readU64_of_bytes _ _ _ (by omega)
    intro q h1 h2
    show cfCommit s1.mem _ _ q = _
    unfold cfCommit
    rw [if_pos (cf_w_len (by simpa [info] using hw') (by
      simp only [info]; exact cf_sub_lt (by rw [e80]; omega) (by rw [e80]; simp; omega))),
      pm_eq, if_neg (by omega), if_pos ⟨by omega, by omega⟩, e80']
  · -- zeroed data
    intro x h1 h2
    show cfCommit s1.mem _ _ x = _
    have hnl : memReadU64 (cfAllocateMem s1.mem info space) (b + 56 + 16) = space := by
      apply readU64_of_bytes ({ mem := cfAllocateMem s1.mem info space } : SvmState) _ _
        (by rw [e1]; omega)
      intro q q1 q2
      show cfAllocateMem s1.mem info space q = _
      rw [e1] at q1 q2
      rw [pm_eq, if_neg (by omega), if_neg (by omega),
        cf_memWriteU64_gen _ _ _ _ (by rw [e1]; omega), if_pos (by rw [e1]; omega), e1]
    unfold cfCommit
    rw [if_pos (cf_w_data (info := info) (by simpa [info] using hw')
      (by simp only [info]; rw [hnl, hdl', UInt64.lt_iff_toNat_lt]; simp; omega)
      (by simp only [info]; rw [hnl, hdl']; simpa using hspace)
      (by simp only [info]; rw [hnl]; exact cf_sub_lt (by rw [e88]; omega) (by rw [e88]; omega))),
      pm_eq, if_pos ⟨h1, h2⟩]

end HookVerif
