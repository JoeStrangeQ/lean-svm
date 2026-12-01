/-
  HookVerif.FxulResize
  `memset` and `resizeAccount` at memory level: what they write and what they leave.
-/
import HookVerif.FxulPrefix
import HookVerif.WriterFrame

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI LeanSVM.TransferHook Examples.TransferHook

/-- The `memset` loop writes only inside `[dst, dst + len)`. -/
theorem fxul_memset_loop (dst val len : UInt64) (hd : dst.toNat + len.toNat ≤ 2 ^ 64)
    (x : UInt64) (hx : x.toNat < dst.toNat ∨ dst.toNat + len.toNat ≤ x.toNat) :
    ∀ (i : Nat) (st : SvmState), i ≤ len.toNat → (sysMemset.loop dst val len i st).mem x = st.mem x
  | 0, _, _ => rfl
  | n + 1, st, hi => by
    simp only [sysMemset.loop]
    rw [fxul_memset_loop dst val len hd x hx n _ (by omega), mem_writeU8_off]
    have ho : ((len.toNat - (n + 1)).toUInt64).toNat = len.toNat - (n + 1) := by
      simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']
      have := len.toNat_lt
      omega
    rw [UInt64.toNat_add, ho, Nat.mod_eq_of_lt (by omega)]
    omega

/-- **`memset` frame.** Off `[dst, dst + len)` (no wrap) nothing changes. -/
theorem fxul_memset_frame (dst val len : UInt64) (S T : SvmState)
    (h : memset dst val len S = .ok () T) (hd : dst.toNat + len.toNat ≤ 2 ^ 64) (x : UInt64)
    (hx : x.toNat < dst.toNat ∨ dst.toNat + len.toNat ≤ x.toNat) : T.mem x = S.mem x := by
  change sysMemset dst val len S = _ at h
  unfold sysMemset at h
  cases h
  exact fxul_memset_loop dst val len hd x hx _ _ (Nat.le_refl _)

/-- **`resizeAccount` to at most 121 bytes.** On success the data-length field is `newLen`,
and off-stack... in fact everywhere, only the length field and the data bytes
`[v + 88, v + 88 + newLen)` (the zero-filled growth) can change. -/
theorem fxul_resize (v newLen : UInt64) (S T : SvmState)
    (h : resizeAccount v newLen S = .ok () T) (hn : newLen.toNat ≤ 121)
    (hv : v.toNat + 88 + 121 ≤ 2 ^ 64) :
    T.readU64 (v + 80) = newLen ∧ T.stackSp = S.stackSp ∧ SameEnv S T ∧
      ∀ x : UInt64, (x.toNat < v.toNat + 80 ∨ v.toNat + 88 + newLen.toNat ≤ x.toNat) →
        T.mem x = S.mem x := by
  unfold resizeAccount at h
  loads at h
  obtain ⟨_, h⟩ := require_bind_ok h
  loads at h
  have e80 : (v + 80).toNat = v.toNat + 80 := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by simp; omega)]; rfl
  split at h
  · next hgt =>
    obtain ⟨_, S1, h1, h⟩ := bind_ok h
    rw [rawStoreU64_eq] at h
    cases h
    have hgt' : (S.readU64 (v + ABI.accDataLenOffset)).toNat < newLen.toNat :=
      UInt64.lt_iff_toNat_lt.mp hgt
    have hdp : (AccountView.dataPtr v + S.readU64 (v + ABI.accDataLenOffset)).toNat =
        v.toNat + 88 + (S.readU64 (v + ABI.accDataLenOffset)).toNat := by
      simp only [AccountView.dataPtr, ABI.accDataOffset]
      rw [UInt64.toNat_add, UInt64.toNat_add, Nat.mod_eq_of_lt (a := v.toNat + _) (by simp; omega)]
      simp only [UInt64.reduceToNat]
      rw [Nat.mod_eq_of_lt (by omega)]
    have hln : (newLen - S.readU64 (v + ABI.accDataLenOffset)).toNat =
        newLen.toNat - (S.readU64 (v + ABI.accDataLenOffset)).toNat :=
      toNat_sub_of_le' _ _ (by omega)
    have hs1 : S1.stackSp = S.stackSp ∧ SameEnv S S1 := by
      change sysMemset _ _ _ S = _ at h1
      unfold sysMemset at h1
      cases h1
      have : ∀ (i : Nat) (st : SvmState),
          (sysMemset.loop (AccountView.dataPtr v + S.readU64 (v + ABI.accDataLenOffset)) 0
            (newLen - S.readU64 (v + ABI.accDataLenOffset)) i st).stackSp = st.stackSp ∧
          SameEnv st (sysMemset.loop (AccountView.dataPtr v + S.readU64 (v + ABI.accDataLenOffset)) 0
            (newLen - S.readU64 (v + ABI.accDataLenOffset)) i st) := by
        intro i
        induction i with
        | zero => intro st; exact ⟨rfl, rfl, rfl, rfl⟩
        | succ n ih =>
          intro st
          simp only [sysMemset.loop]
          obtain ⟨a, b⟩ := ih (st.writeU8 _ _)
          exact ⟨a, b.1, b.2.1, b.2.2⟩
      exact this _ _
    refine ⟨readU64_writeU64_self _ _ _ (by rw [e80]; omega), hs1.1, ⟨hs1.2.1, hs1.2.2.1,
      hs1.2.2.2⟩, fun x hx => ?_⟩
    rw [mem_writeU64_off _ _ _ _ (by rw [e80]; omega) (by rw [e80]; omega)]
    by_cases hin : x.toNat < v.toNat + 88
    · exact fxul_memset_frame _ _ _ S S1 h1 (by rw [hdp, hln]; omega) x (by rw [hdp]; omega)
    · exact fxul_memset_frame _ _ _ S S1 h1 (by rw [hdp, hln]; omega) x
        (by rw [hdp, hln]; omega)
  · rw [rawStoreU64_eq] at h
    cases h
    refine ⟨readU64_writeU64_self _ _ _ (by rw [e80]; omega), rfl, ⟨rfl, rfl, rfl⟩,
      fun x hx => ?_⟩
    rw [mem_writeU64_off _ _ _ _ (by rw [e80]; omega) (by rw [e80]; omega)]

end HookVerif
