/-
  HookVerif.FxulFrame
  **`UpdateExtraAccountMetaList`, success frame (memory level, built-in CPI callee).**
-/
import HookVerif.FxulTail
import HookVerif.CfCreatePda

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI LeanSVM.TransferHook Examples.TransferHook

set_option maxHeartbeats 2000000 in
/-- **`UpdateExtraAccountMetaList` success frame.** Accounts as the handler walks them from
`a0` (validation `a0`, System program `sys` = account 3, config `c` = account 4, payer `y` =
account 5 or, when that slot is a duplicate, the authority). Callee: lean-svm's built-in
`defaultCpiHandler`. With the validation's fields `[a0, a0 + 209)`, the payer's and config's
first 96 bytes and the System key in place off the stack, and the payer's lamports and the
config's byte `c + 95` (data byte 7) outside the validation's written range and each other: if
the handler returns ok then, with `shape` the instruction's byte 8, `newLen = listSize shape`,
`rent` the live rent minimum for `newLen`, `cur`/`pl`/`oldLen` the validation's lamports, the
payer's lamports and the validation's data length at entry:
* `shape ≤ 1`;
* off the stack, only the validation's lamports, length field and data `[0, newLen)`, the
  payer's lamports and config data byte 7 can differ from entry;
* the length field is `newLen` and data `[0, newLen)` is `shapeBytes shape` (51 or 121 bytes);
* config data byte 7 is `shape`;
* the validation ends with `rent` after a shrink or a top-up, else with `cur`; the sum of the
  validation's and payer's lamports is unchanged. -/
theorem fxul_updateList_ok_frame (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr)
    (ixLen : UInt64) (s s' : SvmState) (h : handleUpdateList a0 n progId ixPtr ixLen s = .ok () s')
    (hsp : s.stackSp.toNat = STACK_HI) (hcpi : s.cpiHandler = defaultCpiHandler)
    (sys y c : AccountView) (esys : sys = nxt s (nxt s (nxt s a0)))
    (ec : c = nxt s (nxt s (nxt s (nxt s a0))))
    (ey : y = if s.mem (nxt s c) = ABI.nonDupMarker then nxt s c else nxt s (nxt s a0))
    (Rix : OffStackRange (ixPtr + 8) 1) (Rv : OffStackRange a0 209) (Ry : OffStackRange y 96)
    (Rc : OffStackRange c 96) (Rs : OffStackRange (sys + 8) 32)
    (hvy : y.toNat + 80 ≤ a0.toNat + 72 ∨ a0.toNat + 209 ≤ y.toNat + 72)
    (hvc : c.toNat + 95 < a0.toNat + 72 ∨ a0.toNat + 209 ≤ c.toNat + 95)
    (hyc : c.toNat + 95 < y.toNat + 72 ∨ y.toNat + 80 ≤ c.toNat + 95) :
    s.readU8 (ixPtr + 8) ≤ 1 ∧
    (∀ x : UInt64, OffStack x →
      (x.toNat < a0.toNat + 72 ∨
        a0.toNat + 88 + (listSize (s.readU8 (ixPtr + 8))).toNat ≤ x.toNat) →
      (x.toNat < y.toNat + 72 ∨ y.toNat + 80 ≤ x.toNat) → x.toNat ≠ c.toNat + 95 →
      s'.mem x = s.mem x) ∧
    s'.readU64 (a0 + 80) = listSize (s.readU8 (ixPtr + 8)) ∧
    s'.readBytes (a0 + 88) (listSize (s.readU8 (ixPtr + 8))).toNat =
      shapeBytes (s.readU8 (ixPtr + 8)) ∧
    s'.mem (c + 95) = s.readU8 (ixPtr + 8) ∧
    s'.readU64 (a0 + 72) =
      (let rent := rentExemptMinimumOf s.rentLamportsPerByte
          ((s.rentExemptionThreshold >>> 52) - 1023) (listSize (s.readU8 (ixPtr + 8)))
       if listSize (s.readU8 (ixPtr + 8)) < s.readU64 (a0 + 80) ∨ s.readU64 (a0 + 72) < rent
       then rent else s.readU64 (a0 + 72)) ∧
    (s'.readU64 (a0 + 72)).toNat + (s'.readU64 (y + 72)).toNat =
      (s.readU64 (a0 + 72)).toNat + (s.readU64 (y + 72)).toNat := by
  have req := updateList_ok_requires a0 n progId ixPtr ixLen s s' h
  simp only at req
  obtain ⟨_, _, _, _, _, _, _, _, k0, k1, k2, k3, _⟩ := req
  obtain ⟨S2, rent, hrent, hle, ag, env, sp2, ht⟩ :=
    fxul_prefix a0 n progId ixPtr ixLen s s' h hsp Rix (Rv.sub 72 16 (by decide))
  rw [← ec, ← ey, ← esys] at ht
  rw [← esys] at k0 k1 k2 k3
  have ksys : CfSysKey s.mem (sys + 8) := by
    refine ⟨?_, k1, k2, k3⟩
    rw [UInt64.add_zero] at k0; exact k0
  have ksys2 : CfSysKey S2.mem (sys + 8) := cf_sysKey_frame ksys Rs.2 (fun x h1 h2 =>
    ag x (Or.inr (by have := Rs.1; omega)))
  have Rv1 := Rv.2
  have Rv0 := Rv.1
  have Ry1 := Ry.2
  have Ry0 := Ry.1
  have e72 : (a0 + 72).toNat = a0.toNat + 72 := fxul_toNat_add a0 72 (by decide) (by omega)
  have e80 : (a0 + 80).toNat = a0.toNat + 80 := fxul_toNat_add a0 80 (by decide) (by omega)
  have y72 : (y + 72).toNat = y.toNat + 72 := fxul_toNat_add y 72 (by decide) (by omega)
  have rv : S2.readU64 (a0 + 72) = s.readU64 (a0 + 72) :=
    readU64_agree ag ⟨by omega, by omega⟩
  have rl : S2.readU64 (a0 + 80) = s.readU64 (a0 + 80) :=
    readU64_agree ag ⟨by omega, by omega⟩
  have ry : S2.readU64 (y + 72) = s.readU64 (y + 72) :=
    readU64_agree ag ⟨by omega, by omega⟩
  obtain ⟨F, L, B, C, V, Z⟩ := fxul_tail_ok a0 sys y c _ _ rent S2 s' ht hle
    (env.1.trans hcpi) (by rw [sp2]; decide) (by rw [sp2]; decide) Rv Ry Rc Rs ksys2 hvy hvc hyc
  refine ⟨hle, fun x hx h1 h2 h3 => (F x hx h1 h2 h3).trans (ag x hx), L, B, C, ?_, ?_⟩
  · rw [V, rv, hrent]
  · rw [Z, rv, ry]

end HookVerif
