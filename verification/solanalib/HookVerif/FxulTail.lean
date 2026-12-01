/-
  HookVerif.FxulTail
  Memory frame of the tail of `UpdateExtraAccountMetaList` (`fxul_tail`) with lean-svm's
  built-in CPI callee: top-up Transfer, resize, shrink refund, list write, list-shape byte.
-/
import HookVerif.FxulResize
import HookVerif.CfTransfer
import HookVerif.SetConfigFrame

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI LeanSVM.TransferHook Examples.TransferHook

theorem fxul_listSize_le {shape : UInt8} (hs : shape ≤ 1) :
    (shape = 0 ∨ shape = 1) ∧ (listSize shape).toNat ≤ 121 ∧ 51 ≤ (listSize shape).toNat := by
  have : shape = 0 ∨ shape = 1 := by
    have := UInt8.le_iff_toNat_le.mp hs
    rw [show (1 : UInt8).toNat = 1 from rfl] at this
    rcases Nat.lt_or_ge shape.toNat 1 with h | h
    · left; exact UInt8.toNat_inj.mp (by simp; omega)
    · right; exact UInt8.toNat_inj.mp (by simp; omega)
  rcases this with rfl | rfl
  · exact ⟨Or.inl rfl, by decide, by decide⟩
  · exact ⟨Or.inr rfl, by decide, by decide⟩

theorem fxul_toNat_add (p : UInt64) (k : Nat) (hk : k < 2 ^ 64) (h : p.toNat + k < 2 ^ 64) :
    (p + UInt64.ofNat k).toNat = p.toNat + k := by
  rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt h]

set_option maxHeartbeats 4000000 in
/-- **Tail of `UpdateExtraAccountMetaList`, success, built-in callee.** Validation `v`, payer
`y`, config `c`, shape `shape ≤ 1`, `newLen = listSize shape` (51 or 121), entry data length
`oldLen`, rent minimum `rent`, lamports at the start `cur` (validation) and `pl` (payer). Then:
* off the stack, the only bytes that can change are the validation's lamports, length field
  and data bytes `[0, newLen)`, the payer's lamports and the config's data byte 7 (list shape);
  in particular old list bytes past `newLen` are left as they were (and are past the length);
* the length field is `newLen` and the data `[0, newLen)` is exactly `shapeBytes shape`;
* config byte 7 is `shape`;
* the validation ends with `rent` on a shrink or a top-up, else with `cur`;
* the payer pays exactly what the validation gains (or receives what it loses): the sum of the
  two balances is unchanged (as natural numbers, no wrap). -/
theorem fxul_tail_ok (v sys y c : AccountView) (shape : UInt8) (oldLen rent : UInt64)
    (S T : SvmState) (h : fxul_tail v sys y c shape oldLen rent S = .ok () T) (hs : shape ≤ 1)
    (hcpi : S.cpiHandler = defaultCpiHandler)
    (hsp : STACK_LO + 200 ≤ S.stackSp.toNat) (hsp2 : S.stackSp.toNat ≤ STACK_HI)
    (Rv : OffStackRange v 209) (Ry : OffStackRange y 96) (Rc : OffStackRange c 96)
    (Rs : OffStackRange (sys + 8) 32) (hsys : CfSysKey S.mem (sys + 8))
    (hvy : y.toNat + 80 ≤ v.toNat + 72 ∨ v.toNat + 209 ≤ y.toNat + 72)
    (hvc : c.toNat + 95 < v.toNat + 72 ∨ v.toNat + 209 ≤ c.toNat + 95)
    (hyc : c.toNat + 95 < y.toNat + 72 ∨ y.toNat + 80 ≤ c.toNat + 95) :
    (∀ x : UInt64, OffStack x →
      (x.toNat < v.toNat + 72 ∨ v.toNat + 88 + (listSize shape).toNat ≤ x.toNat) →
      (x.toNat < y.toNat + 72 ∨ y.toNat + 80 ≤ x.toNat) → x.toNat ≠ c.toNat + 95 →
      T.mem x = S.mem x) ∧
    T.readU64 (v + 80) = listSize shape ∧
    T.readBytes (v + 88) (listSize shape).toNat = shapeBytes shape ∧
    T.mem (c + 95) = shape ∧
    T.readU64 (v + 72) =
      (if listSize shape < oldLen ∨ S.readU64 (v + 72) < rent then rent else S.readU64 (v + 72)) ∧
    (T.readU64 (v + 72)).toNat + (T.readU64 (y + 72)).toNat =
      (S.readU64 (v + 72)).toNat + (S.readU64 (y + 72)).toNat := by
  obtain ⟨hs01, hn121, hn51⟩ := fxul_listSize_le hs
  have Rv1 := Rv.2
  have Ry1 := Ry.2
  have Rc1 := Rc.2
  have Rv0 := Rv.1
  have Ry0 := Ry.1
  have e72 : (v + 72).toNat = v.toNat + 72 := fxul_toNat_add v 72 (by decide) (by omega)
  have e80 : (v + 80).toNat = v.toNat + 80 := fxul_toNat_add v 80 (by decide) (by omega)
  have e88 : (v + 88).toNat = v.toNat + 88 := fxul_toNat_add v 88 (by decide) (by omega)
  have y72 : (y + 72).toNat = y.toNat + 72 := fxul_toNat_add y 72 (by decide) (by omega)
  have c95 : (c + 95).toNat = c.toNat + 95 := fxul_toNat_add c 95 (by decide) (by omega)
  generalize hcur : S.readU64 (v + 72) = cur
  generalize hpl : S.readU64 (y + 72) = pl
  unfold fxul_tail at h
  loads at h
  rw [hcur] at h
  -- (1) top-up
  have H1 : ∀ R : SolanaM Unit,
      (if cur < rent then (systemTransfer sys y v (rent - cur) >>= fun _ => R) else R) S =
        .ok () T → ∃ S1, (cur < rent → systemTransfer sys y v (rent - cur) S = .ok () S1) ∧
          (¬ cur < rent → S1 = S) ∧ R S1 = .ok () T := by
    intro R hR
    split at hR
    · next hc =>
      obtain ⟨_, S1, h1, h2⟩ := bind_ok hR
      exact ⟨S1, fun _ => h1, fun hn => absurd hc hn, h2⟩
    · next hc => exact ⟨S, fun h => absurd h hc, fun _ => rfl, hR⟩
  obtain ⟨S1, h1a, h1b, h⟩ := H1 _ h
  have st1 : (∀ x : UInt64, OffStack x → (x.toNat < v.toNat + 72 ∨ v.toNat + 80 ≤ x.toNat) →
        (x.toNat < y.toNat + 72 ∨ y.toNat + 80 ≤ x.toNat) → S1.mem x = S.mem x) ∧
      S1.readU64 (v + 72) = (if cur < rent then rent else cur) ∧
      (S1.readU64 (v + 72)).toNat + (S1.readU64 (y + 72)).toNat = cur.toNat + pl.toNat := by
    by_cases hlt : cur < rent
    · have h1 := h1a hlt
      obtain ⟨_, _, _, _, hle, _, hfr, hy, hv⟩ := cf_transfer_ok sys y v (rent - cur) S S1 hcpi
        hsp hsp2 Ry (Rv.mono (by decide)) Rs hsys (by omega) h1
      have hlt' := UInt64.lt_iff_toNat_lt.mp hlt
      have hrc : (rent - cur).toNat = rent.toNat - cur.toNat := toNat_sub_of_le' _ _ (by omega)
      rw [hpl] at hle hy
      rw [hcur] at hv
      have hle' := UInt64.le_iff_toNat_le.mp hle
      have hvr : cur + (rent - cur) = rent := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_add, hrc, Nat.mod_eq_of_lt (by have := rent.toNat_lt; omega)]
        omega
      refine ⟨fun x hx h1 h2 => hfr x hx h2 h1, by rw [hv, hvr, if_pos hlt], ?_⟩
      rw [hv, hvr, hy, toNat_sub_of_le' _ _ (by omega), hrc]
      omega
    · cases h1b hlt
      exact ⟨fun _ _ _ _ => rfl, by rw [hcur, if_neg hlt], by rw [hcur, hpl]⟩
  obtain ⟨F1, V1, C1⟩ := st1
  -- (2) resize
  obtain ⟨_, S2, h2, h⟩ := bind_ok h
  obtain ⟨L2, _, _, F2⟩ := fxul_resize v (listSize shape) S1 S2 h2 hn121 (by omega)
  have V2 : S2.readU64 (v + 72) = S1.readU64 (v + 72) :=
    readU64_congr (by omega) (fun x h1 h2 => F2 x (by omega))
  have P2 : S2.readU64 (y + 72) = S1.readU64 (y + 72) :=
    readU64_congr (by omega) (fun x h1 h2 => F2 x (by omega))
  -- (3) shrink refund
  have H3 : ∀ R : SolanaM Unit,
      (if listSize shape < oldLen then (do
          let cur2 ← AccountView.lamports v
          let pl ← AccountView.lamports y
          AccountView.setLamports v rent
          let r ← checkedAdd64 pl (cur2 - rent)
          AccountView.setLamports y r
          R) else R) S2 = .ok () T →
      ∃ S3, (listSize shape < oldLen → (do
          let cur2 ← AccountView.lamports v
          let pl ← AccountView.lamports y
          AccountView.setLamports v rent
          let r ← checkedAdd64 pl (cur2 - rent)
          AccountView.setLamports y r) S2 = .ok () S3) ∧
        (¬ listSize shape < oldLen → S3 = S2) ∧ R S3 = .ok () T := by
    intro R hR
    split at hR
    · next hc =>
      loads at hR
      simp only [AccountView.setLamports, rawStoreU64_bind] at hR
      obtain ⟨r, S', hc', hR⟩ := bind_ok hR
      obtain ⟨rfl, _, rfl⟩ := checkedAdd64_ok hc'
      rw [rawStoreU64_bind] at hR
      refine ⟨_, fun _ => ?_, fun hn => absurd hc hn, hR⟩
      loads
      simp only [AccountView.setLamports, rawStoreU64_bind]
      rw [bind_eq_of_ok hc']
      rfl
    · next hc => exact ⟨S2, fun h => absurd h hc, fun _ => rfl, hR⟩
  obtain ⟨S3, h3a, h3b, h⟩ := H3 _ h
  have st3 : (∀ x : UInt64, (x.toNat < v.toNat + 72 ∨ v.toNat + 80 ≤ x.toNat) →
        (x.toNat < y.toNat + 72 ∨ y.toNat + 80 ≤ x.toNat) → S3.mem x = S2.mem x) ∧
      S3.readU64 (v + 72) = (if listSize shape < oldLen ∨ cur < rent then rent else cur) ∧
      (S3.readU64 (v + 72)).toNat + (S3.readU64 (y + 72)).toNat = cur.toNat + pl.toNat := by
    by_cases hsh : listSize shape < oldLen
    · have h3 := h3a hsh
      loads at h3
      simp only [AccountView.setLamports, rawStoreU64_bind] at h3
      obtain ⟨r, S', hc, h3⟩ := bind_ok h3
      obtain ⟨rfl, hno, rfl⟩ := checkedAdd64_ok hc
      rw [rawStoreU64_eq] at h3
      cases h3
      have hge : rent ≤ S2.readU64 (v + 72) := by
        rw [V2, V1]; split
        · exact UInt64.le_refl _
        · next hn => exact UInt64.not_lt.mp hn
      have hge' := UInt64.le_iff_toNat_le.mp hge
      have hm : ∀ x : UInt64, (x.toNat < v.toNat + 72 ∨ v.toNat + 80 ≤ x.toNat) →
          (x.toNat < y.toNat + 72 ∨ y.toNat + 80 ≤ x.toNat) →
          ((S2.writeU64 (v + ABI.accLamportsOffset) rent).writeU64 (y + ABI.accLamportsOffset)
            (S2.readU64 (y + 72) + (S2.readU64 (v + 72) - rent))).mem x = S2.mem x := by
        intro x h1 h2
        rw [mem_writeU64_off _ _ _ _ (by simp only [ABI.accLamportsOffset]; omega)
          (by simp only [ABI.accLamportsOffset]; omega),
          mem_writeU64_off _ _ _ _ (by simp only [ABI.accLamportsOffset]; omega)
          (by simp only [ABI.accLamportsOffset]; omega)]
      have rv : ((S2.writeU64 (v + ABI.accLamportsOffset) rent).writeU64 (y + ABI.accLamportsOffset)
            (S2.readU64 (y + 72) + (S2.readU64 (v + 72) - rent))).readU64 (v + 72) = rent := by
        simp only [ABI.accLamportsOffset]
        rw [readU64_after_w64 _ _ _ _ (by omega) (by omega) (by omega),
          readU64_writeU64_self _ _ _ (by omega)]
      have ry : ((S2.writeU64 (v + ABI.accLamportsOffset) rent).writeU64 (y + ABI.accLamportsOffset)
            (S2.readU64 (y + 72) + (S2.readU64 (v + 72) - rent))).readU64 (y + 72) =
            S2.readU64 (y + 72) + (S2.readU64 (v + 72) - rent) := by
        simp only [ABI.accLamportsOffset]
        rw [readU64_writeU64_self _ _ _ (by omega)]
      refine ⟨hm, by rw [rv, if_pos (Or.inl hsh)], ?_⟩
      rw [rv, ry, UInt64.toNat_add, toNat_sub_of_le' _ _ hge', Nat.mod_eq_of_lt (by
        rw [toNat_sub_of_le' _ _ hge'] at hno; omega)]
      rw [P2, V2] at *
      omega
    · cases h3b hsh
      refine ⟨fun _ _ _ => rfl, ?_, by rw [V2, P2]; exact C1⟩
      rw [V2, V1]
      by_cases hc : cur < rent
      · rw [if_pos hc, if_pos (Or.inr hc)]
      · rw [if_neg hc, if_neg (by simp [hsh, hc])]
  obtain ⟨F3, V3, C3⟩ := st3
  -- (4) list write
  obtain ⟨_, S4, h4, h⟩ := bind_ok h
  obtain ⟨t4, ht4, hb4, F4⟩ := writeValidationList_any_frame (AccountView.dataPtr v) shape hs01 S3
    (by simp only [AccountView.dataPtr, ABI.accDataOffset]; omega)
  rw [ht4] at h4
  have e4 : S4 = t4 := by cases h4; rfl
  subst e4
  simp only [AccountView.dataPtr, ABI.accDataOffset] at hb4 F4
  simp only [e88] at F4
  -- (5) list-shape byte
  simp only [AccountView.writeDataU8, ABI.accDataOffset] at h
  rw [rawStoreU8_eq] at h
  cases h
  have e95 : c + (88 + 7) = c + 95 := rfl
  rw [e95]
  have F5 : ∀ x : UInt64, x.toNat ≠ c.toNat + 95 → (S4.writeU8 (c + 95) shape).mem x = S4.mem x :=
    fun x hx => mem_writeU8_off _ _ _ _ (by rw [c95]; omega)
  have M : ∀ x : UInt64, (x.toNat < v.toNat + 72 ∨ v.toNat + 88 + (listSize shape).toNat ≤ x.toNat) →
      (x.toNat < y.toNat + 72 ∨ y.toNat + 80 ≤ x.toNat) → x.toNat ≠ c.toNat + 95 →
      (S4.writeU8 (c + 95) shape).mem x = S2.mem x := by
    intro x h1 h2 h3
    rw [F5 x h3, F4 x (by omega), F3 x (by omega) h2]
  refine ⟨fun x hx h1 h2 h3 => ?_, ?_, ?_, mem_writeU8_self _ _ _, ?_, ?_⟩
  · rw [M x h1 h2 h3, F2 x (by omega), F1 x hx (by omega) h2]
  · rw [readU64_congr (s := S2) (by omega) (fun x h1 h2 => by
      rw [F5 x (by omega), F4 x (by omega), F3 x (by omega) (by omega)])]
    exact L2
  · rw [readBytes_congr (by omega) (fun x h1 h2 => F5 x (by omega))]
    exact hb4
  · rw [readU64_congr (s := S3) (by omega) (fun x h1 h2 => by
      rw [F5 x (by omega), F4 x (by omega)])]
    exact V3
  · rw [readU64_congr (s := S3) (p := v + 72) (by omega) (fun x h1 h2 => by
      rw [F5 x (by omega), F4 x (by omega)]),
      readU64_congr (s := S3) (p := y + 72) (by omega) (fun x h1 h2 => by
      rw [F5 x (by omega), F4 x (by omega)])]
    exact C3

end HookVerif
