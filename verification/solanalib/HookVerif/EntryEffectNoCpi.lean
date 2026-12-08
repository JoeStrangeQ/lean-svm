/-
  HookVerif.EntryEffectNoCpi
  The two parts of `EntryEffect` whose handlers make no CPI, proven:
  * `setConfigEffect_holds`: a successful `SetConfig` run, read back, changes only the config
    account (instruction account 0), by a config update that keeps data bytes 0..4 and 16..48
    (it writes bytes 5, 8..11 and 48..96); every other account keeps owner and data.
  * `executeEffect_holds`: a successful `Execute` run changes at most the sender wallet entry
    (instruction account 6), only its data bytes 72..80, and only with 3 metas and the per-wallet
    limit on; the entry is then either not the program's, or an 88-byte tagged entry (entry
    update keeping bytes 0..4 and 8..72). Otherwise no account changes owner or data.
  `entryEffect_of_three` reduces `EntryEffect` to the three CPI-making parts.
-/
import HookVerif.EntryEffectParts
import HookVerif.ReadBackAcct
import HookVerif.ExecEntryChecks
import HookVerif.ExecFrameSol
import HookVerif.SetConfigFrame
import HookVerif.ChecksSol

namespace HookVerif
open LeanSVM LeanSVM.TransferHook Examples.TransferHook
open Solanalib.Runtime (Bytes leNat records recordOffset instrDataOffset serialize slotOf Frame
  TxState Profile Account Pubkey MM_INPUT_START CryptoPrimitives
  rentEpochField)

/-- A 4-byte tag read as a `u32`. -/
theorem rb_take4_of_du32 {d t : Bytes} (hd : 4 ≤ d.length) (ht : t.length = 4)
    (h : du32 d 0 = UInt32.ofNat (leNat t)) : d.take 4 = t := by
  match d, t, hd, ht with
  | a :: b :: c :: e :: rest, [x, y, z, w], _, _ =>
    have hq := congrArg UInt32.toNat h
    simp only [du32, List.getD_cons_succ, List.getD_cons_zero, UInt32.toNat_ofNat', leNat] at hq
    have := a.toNat_lt; have := b.toNat_lt; have := c.toNat_lt; have := e.toNat_lt
    have := x.toNat_lt; have := y.toNat_lt; have := z.toNat_lt; have := w.toNat_lt
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
    have hl : leNat [a, b, c, e] = leNat [x, y, z, w] := by simp only [leNat]; omega
    simpa using leNat_inj (a := [a, b, c, e]) (b := [x, y, z, w]) rfl hl

section
variable {s t : SvmState} {p : Profile} {ts ts' : TxState} {f : Frame}

/-- The data-length field of a full record at entry. -/
theorem rb_loaded_dataLen (hL : Loaded s (serialize .v1 p ts f)) {j : Nat}
    (hj : j < f.accounts.length) (hacct : slotOf f j (f.accounts[j]) = .acct (f.accounts[j])) :
    s.readU64 (inAt (recordOffset .v1 p ts f j + 80)) =
      UInt64.ofNat (ts.acct (f.accounts[j]).txIdx).data.length := by
  have hj' : j < (records .v1 p ts f).length := by rw [records_length']; exact hj
  have hrec := acct_record (p := p) (ts := ts) hj hacct
  have hfields := Solanalib.Runtime.recordV1_fields (f.accounts[j]).signer
    (f.accounts[j]).writable (ts.key (f.accounts[j]).txIdx) (ts.acct (f.accounts[j]).txIdx)
    (rentEpochField p (ts.acct (f.accounts[j]).txIdx))
  have hrl := rb_rec_len (p := p) (ts := ts) hj hacct
  have hend := rb_rec_end (p := p) (ts := ts) hj hacct
  have hroom := hL.room
  exact hL.record_u64 hj' (by rw [hrec]; exact hfields.2.2.2.2.1) (by rw [hrl]; omega) (by omega)

/-- A full record's data has length `n` when its length field reads `n`. -/
theorem rb_len_of_read (hL : Loaded s (serialize .v1 p ts f)) {j : Nat}
    (hj : j < f.accounts.length) (hacct : slotOf f j (f.accounts[j]) = .acct (f.accounts[j]))
    {n : UInt64} (h : s.readU64 (inAt (recordOffset .v1 p ts f j) + 80) = n) :
    (ts.acct (f.accounts[j]).txIdx).data.length = n.toNat := by
  have hend := rb_rec_end (p := p) (ts := ts) hj hacct
  have hroom := hL.room
  rw [inAt_add 80 (by simp; omega)] at h
  simp only [UInt64.reduceToNat] at h
  rw [rb_loaded_dataLen hL hj hacct] at h
  rw [← h, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

/-- A full record's tag when its first data word reads `m = leNat tag`. -/
theorem rb_tag_of_read (hL : Loaded s (serialize .v1 p ts f)) {j : Nat}
    (hj : j < f.accounts.length) (hacct : slotOf f j (f.accounts[j]) = .acct (f.accounts[j]))
    {tag : Bytes} (htag : tag.length = 4)
    (h4 : 4 ≤ (ts.acct (f.accounts[j]).txIdx).data.length)
    (h : s.readU32 (inAt (recordOffset .v1 p ts f j) + (88 + 0)) = UInt32.ofNat (leNat tag)) :
    (ts.acct (f.accounts[j]).txIdx).data.take 4 = tag := by
  have hr := record_room hL j
  rw [show (88 + 0 : UInt64) = 88 from rfl, inAt_add 88 (by simp; omega)] at h
  simp only [UInt64.reduceToNat] at h
  have e := hL.read_du32 hj hacct (i := 0) (by decide)
  rw [accOf_eq hj] at e
  rw [show recordOffset .v1 p ts f j + (88 + 0) = recordOffset .v1 p ts f j + 88 from rfl, h] at e
  exact rb_take4_of_du32 h4 htag e.symm

end

/-! ### SetConfig -/

/-- Input bytes `SetConfig` may write, with the config record at offset 8: data bytes 5,
8..11 and 48..96 of account 0 (input bytes 96 + those). -/
def rb_cfgW (i : Nat) : Prop := i = 101 ∨ (104 ≤ i ∧ i < 107) ∨ (144 ≤ i ∧ i < 192)

theorem rb_dispatch_setConfig (p : Profile) (ts : TxState) (f : Frame) :
    rb_dispatch p ts f SET_CONFIG_DISC =
      handleSetConfig (inAt (recordOffset .v1 p ts f 0)) (UInt64.ofNat f.accounts.length)
        (inAt (instrDataOffset .v1 p ts f + f.data.length)) (inAt (instrDataOffset .v1 p ts f))
        (UInt64.ofNat f.data.length) := by
  simp only [rb_dispatch, show (SET_CONFIG_DISC == EXECUTE_DISC) = false by decide,
    show (SET_CONFIG_DISC == SET_WALLET_DISC) = false by decide,
    show (SET_CONFIG_DISC == SET_CONFIG_DISC) = true by decide, Bool.false_eq_true, ite_false,
    ite_true]

theorem rb_dispatch_execute (p : Profile) (ts : TxState) (f : Frame) :
    rb_dispatch p ts f EXECUTE_DISC = execCall p ts f := by
  simp only [rb_dispatch, show (EXECUTE_DISC == EXECUTE_DISC) = true by decide, ite_true]; rfl

/-- **SetConfig, memory frame from the entrypoint, over the input region.** -/
theorem rb_setConfig_inFrame {s t : SvmState} {p : Profile} {ts : TxState} {f : Frame}
    (hL : Loaded s (serialize .v1 p ts f)) (h1 : 1 ≤ f.accounts.length)
    (h : handleSetConfig (inAt (recordOffset .v1 p ts f 0)) (UInt64.ofNat f.accounts.length)
        (inAt (instrDataOffset .v1 p ts f + f.data.length)) (inAt (instrDataOffset .v1 p ts f))
        (UInt64.ofNat f.data.length) s = .ok () t) :
    rb_InFrame p ts f s t rb_cfgW := by
  have hroom := hL.room
  have ht := serialize_tail_length p ts f
  have hz := recordOffset_zero p ts f
  have hall := recordOffset_all p ts f
  have hs0 := rb_slot0 (f := f) (by omega)
  have hnext := rb_next_after (p := p) (ts := ts) (by omega) hs0
  have hmono := rb_recordOffset_mono (p := p) (ts := ts) (f := f) (j := 1)
    (k := f.accounts.length) h1 (Nat.le_refl _)
  have hID : instrDataOffset .v1 p ts f + f.data.length < 2 ^ 62 := by omega
  rw [hz] at h hnext
  simp only [Nat.zero_add] at hnext
  unfold Solanalib.Runtime.MAX_PERMITTED_DATA_INCREASE at hnext
  have e96 : inAt 8 + 88 = inAt 96 := inAt_add 88 (by simp)
  have hd : (inAt 8 + 88).toNat + 96 ≤ 2 ^ 64 := by
    rw [e96, inAt_toNat (by omega)]; unfold MM_INPUT_START; omega
  have hi : (inAt (instrDataOffset .v1 p ts f)).toNat + 60 ≤ 2 ^ 64 := by
    rw [inAt_toNat (by omega)]; unfold MM_INPUT_START; omega
  have hdis : (inAt (instrDataOffset .v1 p ts f)).toNat + 60 ≤ (inAt 8 + 88).toNat ∨
      (inAt 8 + 88).toNat + 96 ≤ (inAt (instrDataOffset .v1 p ts f)).toNat := by
    right; rw [e96, inAt_toNat (by omega), inAt_toNat (by omega)]; omega
  have F := (setConfig_ok_frame _ _ _ _ _ s t h hd hi hdis).1
  intro i hi' hw
  apply F
  unfold rb_cfgW at hw
  rw [e96, inAt_toNat (by omega), inAt_toNat (by omega)]
  omega

/-- **`SetConfig` part of `EntryEffect`, proven.** -/
theorem setConfigEffect_holds (C : CryptoPrimitives) (P : Pubkey) : SetConfigEffect C P := by
  intro p ts f ts' hk ⟨⟨s, t, hL, _, hn, _, hr, hR⟩, h8, hd⟩
  rw [rb_entrypoint_dispatch hL hn h8, hd, rb_dispatch_setConfig] at hr
  obtain ⟨h2, _, _, _, hlen96⟩ := setConfig_ok_sol p ts f hn s t hL hr
  obtain ⟨_, _, _, _, ⟨_, _, hmag⟩, _⟩ := setConfig_ok_requires _ _ _ _ _ s t hr
  have hF := rb_setConfig_inFrame hL (by omega) hr
  have hroom := hL.room
  have h0 : 0 < f.accounts.length := by omega
  have hs0 := rb_slot0 (f := f) h0
  have hz := recordOffset_zero p ts f
  have hnext := rb_next_after (p := p) (ts := ts) h0 hs0
  rw [hz] at hnext
  simp only [Nat.zero_add] at hnext
  unfold Solanalib.Runtime.MAX_PERMITTED_DATA_INCREASE at hnext
  apply rb_hookEffect hL hR hF
  intro j hj hacct
  by_cases j0 : j = 0
  · subst j0
    rw [hz]
    refine ⟨fun k hk => by unfold rb_cfgW; omega, fun k hk => by unfold rb_cfgW; omega,
      fun ho hse => ?_⟩
    rw [accOf_eq h0] at hlen96
    have htag := rb_tag_of_read hL h0 hacct (tag := cfgTag) rfl (by omega)
      (by rw [hmag]; rfl)
    exact .cfgUpdate _ ⟨hlen96, htag⟩ ho hse (fun k hk => by unfold rb_cfgW; omega)
  · have hm := rb_recordOffset_mono (p := p) (ts := ts) (f := f) (j := 1) (k := j)
      (by omega) (by omega)
    refine ⟨fun k hk => by unfold rb_cfgW; omega, fun k hk => by unfold rb_cfgW; omega,
      fun ho hse => .same ho (rb_sameExcept_none hse (fun k _ => by unfold rb_cfgW; omega))⟩

/-! ### Execute -/

theorem rb_ofNat_le {k n : Nat} (hn : n ≤ 255) (hk : k ≤ 255)
    (h : UInt64.ofNat k ≤ UInt64.ofNat n) : k ≤ n := by
  have := UInt64.le_iff_toNat_le.mp h
  rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at this
  exact this

/-- **`Execute` part of `EntryEffect`, proven.** -/
theorem executeEffect_holds (C : CryptoPrimitives) (P : Pubkey) : ExecuteEffect C P := by
  intro p ts f ts' hk ⟨⟨s, t, hL, hsp, hn, _, hr0, hR⟩, h8, hd⟩
  have hr := hr0
  rw [entrypoint_is_execCall hL hn h8 hd] at hr
  have hroom := hL.room
  have h6 : 6 ≤ f.accounts.length := by
    unfold execCall handleExecute at hr
    obtain ⟨hn6, _⟩ := require_bind_ok hr
    exact rb_ofNat_le (k := 6) hn (by decide) (by simpa using hn6)
  have hRg := execRegions_sol hn hL h6
  obtain ⟨_, _, hAg⟩ := execute_ok_frame _ _ _ _ s t hr hsp hRg
  have hok := execute_ok_policy _ _ _ _ s t hr hsp hRg
  have W : ∀ j, j < f.accounts.length →
      nxt s (inAt (recordOffset .v1 p ts f j)) = inAt (recordOffset .v1 p ts f (j + 1)) :=
    fun j hj => nxt_record hL hn hj
  have hse : (execAccts s (inAt (recordOffset .v1 p ts f 0))).srcEntry =
      inAt (recordOffset .v1 p ts f 6) := by
    simp only [execAccts, W 0 (by omega), W 1 (by omega), W 2 (by omega), W 3 (by omega),
      W 4 (by omega), W 5 (by omega)]
  by_cases hc : listCount s (execAccts s (inAt (recordOffset .v1 p ts f 0))) = 3 ∧
      (execCfg s (execAccts s (inAt (recordOffset .v1 p ts f 0)))).limitOn = true
  · -- the running-total write: sender entry = full record 6, data bytes 72..80
    have hF0 := entrypoint_execute_ok_frame p ts f hn s t hL hsp h8 hd hr0
    let o6 := recordOffset .v1 p ts f 6
    have hF : rb_InFrame p ts f s t (fun i => o6 + 160 ≤ i ∧ i < o6 + 168) :=
      fun i hi hw => hF0 i hi (by omega)
    obtain ⟨h7, hmark⟩ : 7 ≤ f.accounts.length ∧
        s.mem (inAt (recordOffset .v1 p ts f 6)) = ABI.nonDupMarker := by
      rcases hok.shape with h1 | ⟨_, h8n, hm, _⟩
      · exact absurd (h1.symm.trans hc.1) (by decide)
      · exact ⟨by have := rb_ofNat_le (k := 8) hn (by decide) h8n; omega, hse ▸ hm⟩
    have hs6 := slot_of_marker hL hn (j := 6) (by omega) hmark
    have hn6 := rb_next_after (p := p) (ts := ts) (by omega) hs6
    simp only [Nat.reduceAdd] at hn6
    unfold Solanalib.Runtime.MAX_PERMITTED_DATA_INCREASE at hn6
    apply rb_hookEffect hL hR hF
    intro j hj hacct
    have hnj := rb_next_after (p := p) (ts := ts) hj hacct
    unfold Solanalib.Runtime.MAX_PERMITTED_DATA_INCREASE at hnj
    rcases Nat.lt_trichotomy j 6 with hlt | rfl | hgt
    · have hm := rb_recordOffset_mono (p := p) (ts := ts) (f := f) (j := j + 1) (k := 6)
        (by omega) (by omega)
      refine ⟨fun k hk => by omega, fun k hk => by omega,
        fun ho hse' => .same ho (rb_sameExcept_none hse' (fun k hk => by omega))⟩
    · refine ⟨fun k hk => by omega, fun k hk => by omega, fun ho hse' => ?_⟩
      by_cases hown : (ts.acct (f.accounts[6]).txIdx).owner = P
      · have hkey : keyEq s ((execAccts s (inAt (recordOffset .v1 p ts f 0))).srcEntry + 40)
            (inAt (instrDataOffset .v1 p ts f + f.data.length)) = true := by
          rw [hse]
          exact (hL.owner_eq_prog (j := 6) hj hacct).mpr (by rw [accOf_eq hj, hown, hk])
        obtain ⟨c1, c2⟩ := rb_execute_srcEntry_checks _ _ _ _ s t hr hsp hRg hc.1 hkey
        rw [hse] at c1 c2
        have hl88 := rb_len_of_read hL hj hacct c1
        have htag := rb_tag_of_read hL hj hacct (tag := entTag) rfl
          (by rw [hl88]; decide) (by rw [c2]; rfl)
        exact .entUpdate _ ⟨by rw [hl88]; rfl, htag⟩ ho hse' (fun k hk => by omega)
      · exact .notOwned (by rw [ho]; exact hown)
    · have hm := rb_recordOffset_mono (p := p) (ts := ts) (f := f) (j := 7) (k := j)
        (by omega) (by omega)
      refine ⟨fun k hk => by omega, fun k hk => by omega,
        fun ho hse' => .same ho (rb_sameExcept_none hse' (fun k hk => by omega))⟩
  · -- no write off the stack
    have ag := hAg hc
    have hF : rb_InFrame p ts f s t (fun _ => False) := fun i hi _ => ag _ (inAt_off hL hi)
    apply rb_hookEffect hL hR hF
    intro j hj hacct
    exact ⟨fun _ _ h => h, fun _ _ h => h,
      fun ho hse' => .same ho (rb_sameExcept_none hse' (fun _ _ h => h))⟩

/-- **`EntryEffect` reduces to the three CPI-making parts.** -/
theorem entryEffect_of_three {C : CryptoPrimitives} {P : Pubkey}
    (hi : InitializeEffect C P) (hw : SetWalletEffect C P) (hu : UpdateListEffect C P) :
    EntryEffect C P :=
  entryEffect_of_parts (executeEffect_holds C P) (setConfigEffect_holds C P) hi hw hu

end HookVerif
