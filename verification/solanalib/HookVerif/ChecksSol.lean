/-
  HookVerif.ChecksSol
  Item 2 against Solanalib: the signer / writable / ownership facts of `HookVerif.Checks`
  restated for the serialized input of a Solanalib instruction frame.
-/
import HookVerif.Checks
import HookVerif.BridgeExec

namespace HookVerif
open LeanSVM LeanSVM.TransferHook Examples.TransferHook
open Solanalib.Runtime (Bytes recordOffset serialize slotOf Frame TxState Profile Account Pubkey
  recordV1 rentEpochField instrDataOffset boolByte)

section
variable {s : SvmState} {p : Profile} {ts : TxState} {f : Frame}

/-- The signer flag the hook reads is Solanalib's instruction-account `signer` flag. -/
theorem Loaded.signer_iff (hL : Loaded s (serialize .v1 p ts f)) {j : Nat}
    (hj : j < f.accounts.length)
    (hacct : slotOf f j (f.accounts[j]) = .acct (f.accounts[j])) :
    s.readU8 (inAt (recordOffset .v1 p ts f j) + 1) ≠ 0 ↔ (f.accounts[j]).signer = true := by
  have hr := record_room hL j
  unfold SvmState.readU8
  rw [inAt_add 1 (by simp; omega)]
  simp only [UInt64.reduceToNat]
  rw [hL.header_byte hj hacct (by decide), recordV1_byte1]
  cases (f.accounts[j]).signer <;> decide

/-- The writable flag the hook reads is Solanalib's instruction-account `writable` flag. -/
theorem Loaded.writable_iff (hL : Loaded s (serialize .v1 p ts f)) {j : Nat}
    (hj : j < f.accounts.length)
    (hacct : slotOf f j (f.accounts[j]) = .acct (f.accounts[j])) :
    s.readU8 (inAt (recordOffset .v1 p ts f j) + 2) ≠ 0 ↔ (f.accounts[j]).writable = true := by
  have hr := record_room hL j
  unfold SvmState.readU8
  rw [inAt_add 2 (by simp; omega)]
  simp only [UInt64.reduceToNat]
  rw [hL.header_byte hj hacct (by decide), recordV1_byte2]
  cases (f.accounts[j]).writable <;> decide

/-- The owner check the hook performs is Solanalib `Pubkey` equality with the program id. -/
theorem Loaded.owner_eq_prog (hL : Loaded s (serialize .v1 p ts f)) {j : Nat}
    (hj : j < f.accounts.length)
    (hacct : slotOf f j (f.accounts[j]) = .acct (f.accounts[j])) :
    keyEq s (inAt (recordOffset .v1 p ts f j) + 40)
        (inAt (instrDataOffset .v1 p ts f + f.data.length)) = true ↔
      (accOf ts f j).owner = ts.key f.programIdx := by
  have hr := record_room hL j
  have ht := serialize_tail_length p ts f
  have hroom := hL.room
  rw [inAt_add 40 (by simp; omega)]
  simp only [UInt64.reduceToNat]
  rw [keyEq_inAt (by omega) (by omega) (accOf ts f j).owner (ts.key f.programIdx)
    (fun k hk => by
      rw [Nat.add_assoc, hL.header_byte hj hacct (by omega), recordV1_owner _ _ _ _ _ hk,
        accOf_eq hj])
    (fun k hk => hL.prog_byte hk)]
  simp

end

/-- **SetConfig against Solanalib.** For the serialized input of any frame, SetConfig returns
`ok` only if instruction account 1 is a SIGNER, account 0 is WRITABLE and is a full record
owned by the program, with 96 data bytes. -/
theorem setConfig_ok_sol (p : Profile) (ts : TxState) (f : Frame) (hn : f.accounts.length ≤ 255)
    (s s' : SvmState) (hL : Loaded s (serialize .v1 p ts f))
    (h : handleSetConfig (inAt (recordOffset .v1 p ts f 0)) (UInt64.ofNat f.accounts.length)
      (inAt (instrDataOffset .v1 p ts f + f.data.length)) (inAt (instrDataOffset .v1 p ts f))
      (UInt64.ofNat f.data.length) s = .ok () s') :
    2 ≤ f.accounts.length ∧ (f.accounts[1]!).signer = true ∧ (f.accounts[0]!).writable = true ∧
      (accOf ts f 0).owner = ts.key f.programIdx ∧ (accOf ts f 0).data.length = 96 := by
  obtain ⟨h2, hd0, hd1, hw, ⟨hown, hlen, _⟩, hsig, _⟩ := setConfig_ok_requires _ _ _ _ _ s s' h
  have h2' : 2 ≤ f.accounts.length := by
    have := UInt64.le_iff_toNat_le.mp h2
    simp only [UInt64.reduceToNat, UInt64.toNat_ofNat'] at this
    rw [Nat.mod_eq_of_lt (by omega)] at this; exact this
  have e1 := nxt_record hL hn (j := 0) (by omega)
  rw [e1] at hd1 hsig
  have s0 := slot_of_marker hL hn (j := 0) (by omega) hd0
  have s1 := slot_of_marker hL hn (j := 1) (by omega) hd1
  refine ⟨h2', ?_, ?_, (hL.owner_eq_prog (j := 0) (by omega) s0).mp hown, ?_⟩
  · rw [getElem!_pos f.accounts 1 (by omega)]; exact (hL.signer_iff (by omega) s1).mp hsig
  · rw [getElem!_pos f.accounts 0 (by omega)]; exact (hL.writable_iff (by omega) s0).mp hw
  · -- the data-length field
    have hr := record_room hL 0
    have hj : 0 < f.accounts.length := by omega
    have hacct := s0
    have hrec := acct_record (p := p) (ts := ts) hj hacct
    have hfields := Solanalib.Runtime.recordV1_fields (f.accounts[0]).signer
      (f.accounts[0]).writable (ts.key (f.accounts[0]).txIdx) (ts.acct (f.accounts[0]).txIdx)
      (rentEpochField p (ts.acct (f.accounts[0]).txIdx))
    have hlen' := Solanalib.Runtime.length_recordV1 (f.accounts[0]).signer (f.accounts[0]).writable
      (ts.key (f.accounts[0]).txIdx) (ts.acct (f.accounts[0]).txIdx)
      (rentEpochField p (ts.acct (f.accounts[0]).txIdx))
    have hj' : 0 < (Solanalib.Runtime.records .v1 p ts
        f).length := by rw [records_length']; exact hj
    have hu := hL.record_u64 hj' (k := 80) (v := (ts.acct (f.accounts[0]).txIdx).data.length)
      (by rw [hrec]; exact hfields.2.2.2.2.1) (by rw [hrec, hlen']; omega)
      (by have := hL.room; have := record_end_le p ts f hj'; rw [hrec, hlen'] at this; omega)
    rw [show inAt (recordOffset .v1 p ts f 0) + 80 = inAt (recordOffset .v1 p ts f 0 + 80) from
      inAt_add 80 (by simp; omega), hu] at hlen
    rw [accOf_eq hj]
    have := congrArg UInt64.toNat hlen
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by
      have := hL.room; have := record_end_le p ts f hj'; rw [hrec, hlen'] at this; omega)] at this
    exact this

end HookVerif

namespace HookVerif
open LeanSVM LeanSVM.TransferHook Examples.TransferHook
open Solanalib.Runtime (Bytes recordOffset serialize slotOf Frame TxState Profile Account Pubkey
  recordV1 rentEpochField instrDataOffset boolByte)

theorem ofNat_len_le {k n : Nat} (hn : n ≤ 255) (hk : k ≤ 255)
    (h : (UInt64.ofNat k) ≤ UInt64.ofNat n) : k ≤ n := by
  have := UInt64.le_iff_toNat_le.mp h
  simp only [UInt64.toNat_ofNat'] at this
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; exact this

/-- **Initialize against Solanalib.** Success only if the mint authority (instruction account
2) SIGNED; the validation (0) and config (4) accounts are WRITABLE; and the payer — account 5,
or account 2 when slot 5 duplicates it — SIGNED and is WRITABLE. -/
theorem initialize_ok_sol (p : Profile) (ts : TxState) (f : Frame) (hn : f.accounts.length ≤ 255)
    (s s' : SvmState) (hL : Loaded s (serialize .v1 p ts f))
    (h : handleInitialize (inAt (recordOffset .v1 p ts f 0)) (UInt64.ofNat f.accounts.length)
      (inAt (instrDataOffset .v1 p ts f + f.data.length)) (inAt (instrDataOffset .v1 p ts f))
      (UInt64.ofNat f.data.length) s = .ok () s') :
    6 ≤ f.accounts.length ∧ (f.accounts[2]!).signer = true ∧ (f.accounts[0]!).writable = true ∧
      (f.accounts[4]!).writable = true ∧
      (((f.accounts[5]!).signer = true ∧ (f.accounts[5]!).writable = true) ∨
        (slotOf f 5 (f.accounts[5]!) = .dup 2 ∧ (f.accounts[2]!).signer = true ∧
          (f.accounts[2]!).writable = true)) := by
  obtain ⟨h6, _, hd0, hd1, hd2, hd3, hd4, hd5, _, _, _, _, hps, hpw, hvw, hcw, _, _, hsig, _⟩ :=
    initialize_ok_requires _ _ _ _ _ s s' h
  have h6' : 6 ≤ f.accounts.length := ofNat_len_le hn (by decide) h6
  have e1 := nxt_record hL hn (j := 0) (by omega)
  have e2 := nxt_record hL hn (j := 1) (by omega)
  have e3 := nxt_record hL hn (j := 2) (by omega)
  have e4 := nxt_record hL hn (j := 3) (by omega)
  have e5 := nxt_record hL hn (j := 4) (by omega)
  simp only [e1, e2, e3, e4, e5] at hd1 hd2 hd3 hd4 hd5 hps hpw hcw hsig
  have s0 := slot_of_marker hL hn (j := 0) (by omega) hd0
  have s2 := slot_of_marker hL hn (j := 2) (by omega) hd2
  have s4 := slot_of_marker hL hn (j := 4) (by omega) hd4
  refine ⟨h6', ?_, ?_, ?_, ?_⟩
  · rw [getElem!_pos f.accounts 2 (by omega)]; exact (hL.signer_iff (by omega) s2).mp hsig
  · rw [getElem!_pos f.accounts 0 (by omega)]; exact (hL.writable_iff (by omega) s0).mp hvw
  · rw [getElem!_pos f.accounts 4 (by omega)]; exact (hL.writable_iff (by omega) s4).mp hcw
  · rw [getElem!_pos f.accounts 5 (by omega), getElem!_pos f.accounts 2 (by omega)]
    by_cases hm : s.mem (inAt (recordOffset .v1 p ts f 5)) = ABI.nonDupMarker
    · left
      have s5 := slot_of_marker hL hn (j := 5) (by omega) hm
      simp only [hm, ite_true] at hps hpw
      exact ⟨(hL.signer_iff (by omega) s5).mp hps, (hL.writable_iff (by omega) s5).mp hpw⟩
    · right
      simp only [hm, ite_false] at hps hpw
      rcases hd5 with h0 | h0
      · exact absurd h0 hm
      · exact ⟨dup_of_marker hL hn (j := 5) (by omega) h0 (by decide),
          (hL.signer_iff (by omega) s2).mp hps, (hL.writable_iff (by omega) s2).mp hpw⟩

end HookVerif
