/-
  HookVerif.ReadBackAcct
  From a memory frame of the input region to accounts read back (`ReadBack`).

  `rb_InFrame p ts f s t W`: every input byte whose index is not in `W` is as at entry.
  With `Loaded s (serialize .v1 p ts f)` and `ReadBack p ts f t ts'`:
  * `rb_record`: for a full record `j` at offset `o`, if `W` misses the owner bytes
    `[o + 40, o + 72)` and the data-length bytes `[o + 80, o + 88)`, the account keeps its owner,
    and its data is the old data except at indices `k` with `W (o + 88 + k)` (`SameExcept`).
  * `rb_hookEffect`: if every full record gives a `HookAcctStep` under those two facts, the run
    is a `HookEffect`.
  * `rb_record_same`: a full record `W` misses entirely keeps owner and data.
-/
import HookVerif.InvariantLink

namespace HookVerif
open LeanSVM
open Solanalib.Runtime (Bytes slice u64le leNat records recordOffset serialize slotOf recordV1
  Frame TxState Profile Account Pubkey MM_INPUT_START pad8
  rentEpochField CryptoPrimitives)

/-- Every byte of the serialized input whose index is not in `W` is unchanged from `s` to `t`. -/
def rb_InFrame (p : Profile) (ts : TxState) (f : Frame) (s t : SvmState) (W : Nat → Prop) :
    Prop :=
  ∀ i, i < (serialize .v1 p ts f).length → ¬ W i → t.mem (inAt i) = s.mem (inAt i)

theorem rb_InFrame.mono {p : Profile} {ts : TxState} {f : Frame} {s t : SvmState}
    {W W' : Nat → Prop} (h : rb_InFrame p ts f s t W) (hw : ∀ i, W i → W' i) :
    rb_InFrame p ts f s t W' :=
  fun i hi hn => h i hi (fun hw' => hn (hw i hw'))

/-! ### Reading bytes of the input region -/

theorem rb_readBytes_get (s : SvmState) :
    ∀ (n o k : Nat), o + n < 2 ^ 63 → k < n →
      (s.readBytes (inAt o) n)[k]? = some (s.mem (inAt (o + k)))
  | 0, _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, o, 0, _, _ => by simp [SvmState.readBytes, SvmState.readU8]
  | n + 1, o, k + 1, ho, hk => by
    simp only [SvmState.readBytes, List.getElem?_cons_succ]
    rw [inAt_add 1 (by simp; omega)]
    simp only [UInt64.reduceToNat]
    rw [rb_readBytes_get s n (o + 1) k (by omega) (by omega)]
    congr 3; omega

theorem rb_readBytes_ext {t : SvmState} {n o : Nat} (ho : o + n < 2 ^ 63) {xs : Bytes}
    (hl : xs.length = n) (h : ∀ k, k < n → t.mem (inAt (o + k)) = xs.getD k 0) :
    t.readBytes (inAt o) n = xs := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k < n
  · rw [rb_readBytes_get t n o k ho hk, h k hk, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega)]
    rfl
  · rw [List.getElem?_eq_none (by rw [readBytes_length']; omega),
      List.getElem?_eq_none (by omega)]

/-- Bytes `[o, o + n)` of a loaded buffer read back as that slice. -/
theorem rb_loaded_readBytes {s : SvmState} {bs xs : Bytes} (hL : Loaded s bs) {o n : Nat}
    (hs : slice bs o n = xs) (hn : o + n ≤ bs.length) : s.readBytes (inAt o) n = xs := by
  have hroom := hL.room
  have hl : xs.length = n := by rw [← hs]; simp [slice]; omega
  exact rb_readBytes_ext (by omega) hl (fun k hk => hL.slice_byte hs hn hk)

theorem rb_inAt_of_range {o : Nat} (ho : o < 2 ^ 62) (x : UInt64) (h1 : (inAt o).toNat ≤ x.toNat)
    (h2 : x.toNat < (inAt o).toNat + 2 ^ 61) :
    x = inAt (o + (x.toNat - (inAt o).toNat)) := by
  have hc := inAt_toNat (o := o) (by omega)
  unfold MM_INPUT_START at hc
  rw [hc] at h1 h2 ⊢
  apply UInt64.toNat_inj.mp
  rw [inAt_toNat (by omega)]
  unfold MM_INPUT_START
  omega

theorem rb_readU64_frame {s t : SvmState} {o : Nat} (ho : o + 8 < 2 ^ 62)
    (h : ∀ k, k < 8 → t.mem (inAt (o + k)) = s.mem (inAt (o + k))) :
    t.readU64 (inAt o) = s.readU64 (inAt o) := by
  have ht := inAt_toNat (o := o) (by omega)
  apply readU64_congr (by rw [ht]; unfold MM_INPUT_START; omega)
  intro x h1 h2
  rw [rb_inAt_of_range (by omega) x h1 (by omega)]
  exact h _ (by omega)

theorem rb_readBytes_frame {s t : SvmState} {o n : Nat} (ho : o + n < 2 ^ 63)
    (h : ∀ k, k < n → t.mem (inAt (o + k)) = s.mem (inAt (o + k))) :
    t.readBytes (inAt o) n = s.readBytes (inAt o) n := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k < n
  · rw [rb_readBytes_get t n o k ho hk, rb_readBytes_get s n o k ho hk, h k hk]
  · rw [List.getElem?_eq_none (by rw [readBytes_length']; omega),
      List.getElem?_eq_none (by rw [readBytes_length']; omega)]

/-! ### Records -/

section
variable {s t : SvmState} {p : Profile} {ts ts' : TxState} {f : Frame}

/-- Length of a full record. -/
theorem rb_rec_len {j : Nat} (hj : j < f.accounts.length)
    (hacct : slotOf f j (f.accounts[j]) = .acct (f.accounts[j])) :
    ((records .v1 p ts f)[j]'(by rw [records_length']; exact hj)).length =
      96 + (ts.acct (f.accounts[j]).txIdx).data.length + Solanalib.Runtime.MAX_PERMITTED_DATA_INCREASE +
        pad8 (ts.acct (f.accounts[j]).txIdx).data.length := by
  rw [acct_record hj hacct]; exact Solanalib.Runtime.length_recordV1 _ _ _ _ _

/-- A full record lies in the buffer. -/
theorem rb_rec_end {j : Nat} (hj : j < f.accounts.length)
    (hacct : slotOf f j (f.accounts[j]) = .acct (f.accounts[j])) :
    recordOffset .v1 p ts f j + 96 + (ts.acct (f.accounts[j]).txIdx).data.length +
      Solanalib.Runtime.MAX_PERMITTED_DATA_INCREASE ≤ (serialize .v1 p ts f).length := by
  have hj' : j < (records .v1 p ts f).length := by rw [records_length']; exact hj
  have := record_end_le p ts f hj'
  rw [rb_rec_len hj hacct] at this
  omega

/-- Record offsets grow. -/
theorem rb_recordOffset_mono {j k : Nat} (hjk : j ≤ k) (hk : k ≤ f.accounts.length) :
    recordOffset .v1 p ts f j ≤ recordOffset .v1 p ts f k := by
  induction k with
  | zero => have : j = 0 := by omega
            subst this; exact Nat.le_refl _
  | succ k ih =>
    by_cases e : j = k + 1
    · subst e; exact Nat.le_refl _
    · have hk' : k < (records .v1 p ts f).length := by rw [records_length']; omega
      rw [recordOffset_succ p ts f hk']
      have := ih (by omega) (by omega)
      omega

/-- The record after a full record `j` starts after its data and realloc padding. -/
theorem rb_next_after {j : Nat} (hj : j < f.accounts.length)
    (hacct : slotOf f j (f.accounts[j]) = .acct (f.accounts[j])) :
    recordOffset .v1 p ts f j + 96 + (ts.acct (f.accounts[j]).txIdx).data.length +
      Solanalib.Runtime.MAX_PERMITTED_DATA_INCREASE ≤ recordOffset .v1 p ts f (j + 1) := by
  have hj' : j < (records .v1 p ts f).length := by rw [records_length']; exact hj
  rw [recordOffset_succ p ts f hj', rb_rec_len hj hacct]
  omega

/-- Record 0 is always a full record. -/
theorem rb_slot0 (h0 : 0 < f.accounts.length) :
    slotOf f 0 (f.accounts[0]) = .acct (f.accounts[0]) := by
  rcases slotOf_cases f 0 (f.accounts[0]) with ⟨k, hk, _⟩ | h
  · omega
  · exact h

/-- Every account the instruction names has a full record. -/
theorem rb_first_slot {i : Nat} (h : ∃ ia ∈ f.accounts, ia.txIdx = i) :
    ∃ j, ∃ hj : j < f.accounts.length, (f.accounts[j]).txIdx = i ∧
      slotOf f j (f.accounts[j]) = .acct (f.accounts[j]) := by
  obtain ⟨ia, hmem, hi⟩ := h
  have hany : f.accounts.any (fun a => a.txIdx == i) = true := by
    rw [List.any_eq_true]; exact ⟨ia, hmem, by simp [hi]⟩
  obtain ⟨j, hf⟩ : ∃ j, Solanalib.Runtime.Frame.firstIdx f i = some j := by
    unfold Solanalib.Runtime.Frame.firstIdx
    cases e : f.accounts.findIdx? (fun a => a.txIdx == i) with
    | none =>
      rw [List.findIdx?_eq_none_iff] at e
      exact absurd (e ia hmem) (by simp [hi])
    | some j => exact ⟨j, rfl⟩
  have hf' := hf
  unfold Solanalib.Runtime.Frame.firstIdx at hf'
  obtain ⟨hj, hp, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hf'
  have htx : (f.accounts[j]).txIdx = i := by simpa using hp
  refine ⟨j, hj, htx, ?_⟩
  unfold slotOf
  rw [htx, hf]
  simp

/-- **Read-back of one full record.** If the frame `W` misses the owner bytes and the
data-length bytes of full record `j`, the account read back keeps its owner, and its data
differs from the old data only at indices `k` with `W (o + 88 + k)`. -/
theorem rb_record (hL : Loaded s (serialize .v1 p ts f)) (hR : ReadBack p ts f t ts')
    {W : Nat → Prop} (hF : rb_InFrame p ts f s t W) {j : Nat} (hj : j < f.accounts.length)
    (hacct : slotOf f j (f.accounts[j]) = .acct (f.accounts[j]))
    (hown : ∀ k, k < 32 → ¬ W (recordOffset .v1 p ts f j + 40 + k))
    (hlen : ∀ k, k < 8 → ¬ W (recordOffset .v1 p ts f j + 80 + k)) :
    (ts'.acct (f.accounts[j]).txIdx).owner = (ts.acct (f.accounts[j]).txIdx).owner ∧
      SameExcept (ts.acct (f.accounts[j]).txIdx).data (ts'.acct (f.accounts[j]).txIdx).data
        (fun k => W (recordOffset .v1 p ts f j + 88 + k)) := by
  have hroom := hL.room
  have hend := rb_rec_end (p := p) (ts := ts) hj hacct
  unfold Solanalib.Runtime.MAX_PERMITTED_DATA_INCREASE at hend
  have hj' : j < (records .v1 p ts f).length := by rw [records_length']; exact hj
  have hrec := acct_record (p := p) (ts := ts) hj hacct
  have hfields := Solanalib.Runtime.recordV1_fields (f.accounts[j]).signer
    (f.accounts[j]).writable (ts.key (f.accounts[j]).txIdx) (ts.acct (f.accounts[j]).txIdx)
    (rentEpochField p (ts.acct (f.accounts[j]).txIdx))
  have hrl := rb_rec_len (p := p) (ts := ts) hj hacct
  generalize hA : ts.acct (f.accounts[j]).txIdx = A at *
  generalize hO : recordOffset .v1 p ts f j = o at *
  obtain ⟨ho, _, hd⟩ := hR.record j hj hacct
  rw [hO] at ho hd
  rw [inAt_add 40 (by simp; omega)] at ho
  rw [inAt_add 80 (by simp; omega), inAt_add 88 (by simp; omega)] at hd
  simp only [UInt64.reduceToNat] at ho hd
  -- old owner and data length at entry
  have sOwn : s.readBytes (inAt (o + 40)) 32 = A.owner.bytes := by
    apply rb_loaded_readBytes hL _ (by omega)
    rw [← hO, Solanalib.Runtime.slice_serialize_record hj' (by rw [hrl]; omega), hrec,
      hfields.2.2.1]
  have sLen : s.readU64 (inAt (o + 80)) = UInt64.ofNat A.data.length := by
    rw [← hO]
    apply hL.record_u64 hj' (by rw [hrec]; exact hfields.2.2.2.2.1) (by rw [hrl]; omega)
      (by omega)
  have tOwn : t.readBytes (inAt (o + 40)) 32 = s.readBytes (inAt (o + 40)) 32 :=
    rb_readBytes_frame (by omega) (fun k hk => hF _ (by omega) (hown k hk))
  have tLen : t.readU64 (inAt (o + 80)) = s.readU64 (inAt (o + 80)) :=
    rb_readU64_frame (by omega) (fun k hk => hF _ (by omega) (hlen k hk))
  rw [tLen, sLen, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hd
  refine ⟨?_, ?_, ?_⟩
  · have e : (ts'.acct (f.accounts[j]).txIdx).owner.bytes = A.owner.bytes := by
      rw [ho, tOwn, sOwn]
    exact pubkey_eq_of_bytes e
  · rw [hd, readBytes_length']
  · intro k hk
    rw [hd]
    by_cases hkl : k < A.data.length
    · rw [rb_readBytes_get t _ _ k (by omega) hkl, hF _ (by omega) (by simpa [Nat.add_assoc] using hk)]
      have := hL.data_byte (p := p) (ts := ts) hj hacct (i := k)
        (by rw [hA]; unfold Solanalib.Runtime.MAX_PERMITTED_DATA_INCREASE; omega)
      rw [hO, hA] at this
      rw [← Nat.add_assoc] at this
      rw [this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkl]
      rfl
    · rw [List.getElem?_eq_none (by rw [readBytes_length']; omega),
        List.getElem?_eq_none (by omega)]

theorem rb_sameExcept_none {a b : Bytes} {W : Nat → Prop} (h : SameExcept a b W)
    (hw : ∀ k, k < a.length → ¬ W k) : b = a := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k < a.length
  · exact h.2 k (hw k hk)
  · rw [List.getElem?_eq_none (by rw [h.1]; omega), List.getElem?_eq_none (by omega)]

/-- **A full record the frame misses entirely keeps owner and data.** -/
theorem rb_record_same (hL : Loaded s (serialize .v1 p ts f)) (hR : ReadBack p ts f t ts')
    {W : Nat → Prop} (hF : rb_InFrame p ts f s t W) {j : Nat} (hj : j < f.accounts.length)
    (hacct : slotOf f j (f.accounts[j]) = .acct (f.accounts[j]))
    (hmiss : ∀ i, recordOffset .v1 p ts f j + 40 ≤ i →
      i < recordOffset .v1 p ts f j + 88 + (ts.acct (f.accounts[j]).txIdx).data.length → ¬ W i) :
    (ts'.acct (f.accounts[j]).txIdx).owner = (ts.acct (f.accounts[j]).txIdx).owner ∧
      (ts'.acct (f.accounts[j]).txIdx).data = (ts.acct (f.accounts[j]).txIdx).data := by
  obtain ⟨ho, hd⟩ := rb_record hL hR hF hj hacct (fun k hk => hmiss _ (by omega) (by omega))
    (fun k hk => hmiss _ (by omega) (by omega))
  exact ⟨ho, rb_sameExcept_none hd (fun k hk => hmiss _ (by omega) (by omega))⟩

/-- **Read-back to `HookEffect`.** Accounts the instruction does not name are unchanged. For each
full record `j`, given that the account keeps its owner and changes data only inside the
frame (the conclusion of `rb_record`), the caller supplies a `HookAcctStep`. -/
theorem rb_hookEffect {C : CryptoPrimitives} {P : Pubkey}
    (hL : Loaded s (serialize .v1 p ts f)) (hR : ReadBack p ts f t ts')
    {W : Nat → Prop} (hF : rb_InFrame p ts f s t W)
    (hstep : ∀ j (hj : j < f.accounts.length),
      slotOf f j (f.accounts[j]) = .acct (f.accounts[j]) →
      (∀ k, k < 32 → ¬ W (recordOffset .v1 p ts f j + 40 + k)) ∧
      (∀ k, k < 8 → ¬ W (recordOffset .v1 p ts f j + 80 + k)) ∧
      ((ts'.acct (f.accounts[j]).txIdx).owner = (ts.acct (f.accounts[j]).txIdx).owner →
        SameExcept (ts.acct (f.accounts[j]).txIdx).data (ts'.acct (f.accounts[j]).txIdx).data
          (fun k => W (recordOffset .v1 p ts f j + 88 + k)) →
        HookAcctStep C P (ts.key (f.accounts[j]).txIdx) (ts.acct (f.accounts[j]).txIdx)
          (ts'.acct (f.accounts[j]).txIdx))) :
    HookEffect C P ts ts' := by
  refine ⟨hR.keys, fun i => ?_⟩
  by_cases hin : ∃ ia ∈ f.accounts, ia.txIdx = i
  · obtain ⟨j, hj, htx, hacct⟩ := rb_first_slot hin
    obtain ⟨h1, h2, h3⟩ := hstep j hj hacct
    obtain ⟨ho, hd⟩ := rb_record hL hR hF hj hacct h1 h2
    rw [← htx]; exact h3 ho hd
  · have := hR.untouched i (fun ia hm he => hin ⟨ia, hm, he⟩)
    rw [this]; exact .same rfl rfl

end

/-! ### Witness and control for the read-back lemmas -/

/-- **Control**: the owner/length side conditions of `rb_record` are needed. Any `SameExcept`
with a window that excludes index 0 forces byte 0 equal; dropping the window condition
(window "everything") lets data change arbitrarily, so the conclusion would carry nothing. -/
theorem rb_control_window : SameExcept [1] [2] (fun _ => True) ∧ ¬ SameExcept [1] [2] (fun _ => False) :=
  ⟨⟨rfl, fun _ h => absurd trivial h⟩, fun h => by have := h.2 0 (fun x => x); simp at this⟩

end HookVerif
