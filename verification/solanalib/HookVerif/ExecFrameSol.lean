/-
  HookVerif.ExecFrameSol
  The `Execute` memory frame from the program entrypoint, over Solanalib's input layout
  (`serialize`, loaded at `0x400000000`).
-/
import HookVerif.ExecOkFrame

namespace HookVerif
open LeanSVM LeanSVM.TransferHook Examples.TransferHook
open Solanalib.Runtime (Bytes slice u64le leNat leBytes prefixLen records recordOffset serialize
  serializeBody slots slotOf slotRecord recordV1 headerV1 dupRecord Slot Frame TxState Profile
  Account Pubkey Abi MM_INPUT_START MAX_PERMITTED_DATA_INCREASE NON_DUP_MARKER boolByte pad8
  InstrAcct rentEpochField instrDataOffset)

/-- Every input byte is off the stack. -/
theorem inAt_off {s : SvmState} {p : Profile} {ts : TxState} {f : Frame} (hL : Loaded s (serialize .v1 p ts f)) {i : Nat}
    (hi : i < (serialize .v1 p ts f).length) : OffStack (inAt i) := by
  have := hL.room
  exact (inAt_offStack (n := 1) (by omega)).byte0 (by decide)

/-- **Entrypoint, `Execute` fails ⇒ the whole input region is as at entry**: every byte of
Solanalib's serialized input (every account's lamports, data, owner, flags) is unchanged. -/
theorem entrypoint_execute_err_keeps (p : Profile) (ts : TxState) (f : Frame)
    (hn : f.accounts.length ≤ 255) (s t : SvmState) (c : UInt64)
    (hL : Loaded s (serialize .v1 p ts f)) (hsp : s.stackSp.toNat = STACK_HI)
    (h8 : 8 ≤ f.data.length) (hdisc : du64 f.data 0 = EXECUTE_DISC)
    (h : entrypoint (inAt 0) s = .err c t) :
    Agree s t ∧ ∀ i, i < (serialize .v1 p ts f).length → t.mem (inAt i) = s.mem (inAt i) := by
  rw [entrypoint_is_execCall hL hn h8 hdisc] at h
  have ag := execute_err_keeps _ _ _ _ s t c h hsp
  exact ⟨ag, fun i hi => ag _ (inAt_off hL hi)⟩

/-- `ExecRegions` for the real input buffer (from `execute_ok_policy_sol`). -/
theorem execRegions_sol {p : Profile} {ts : TxState} {f : Frame}
    (hn : f.accounts.length ≤ 255) {s : SvmState} (hL : Loaded s (serialize .v1 p ts f))
    (h6 : 6 ≤ f.accounts.length) :
    ExecRegions s (inAt (recordOffset .v1 p ts f 0)) (UInt64.ofNat f.accounts.length)
      (inAt (instrDataOffset .v1 p ts f + f.data.length)) := by
  have hroom := hL.room
  have ht := serialize_tail_length p ts f
  have R : ∀ j, recordOffset .v1 p ts f j < 2 ^ 62 := record_room hL
  have W : ∀ j, j < f.accounts.length →
      nxt s (inAt (recordOffset .v1 p ts f j)) = inAt (recordOffset .v1 p ts f (j + 1)) :=
    fun j hj => nxt_record hL hn hj
  have hnU : ∀ k : Nat, k ≤ 255 → (k ≤ (UInt64.ofNat f.accounts.length).toNat ↔ k ≤
      f.accounts.length) := by
    intro k _; rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have e1 := W 0 (by omega); have e2 := W 1 (by omega); have e3 := W 2 (by omega)
  have e4 := W 3 (by omega); have e5 := W 4 (by omega); have e6 := W 5 (by omega)
  have OS : ∀ j n, n ≤ 200 → OffStackRange (inAt (recordOffset .v1 p ts f j)) n :=
    fun j n hn' => inAt_offStack (by have := R j; omega)
  refine ⟨OS 0 _ (by decide), ?_, ?_, ?_, inAt_offStack (by omega), ?_, ?_, ?_⟩
  · simp only [execAccts, e1, e2]; split
    · exact OS 2 _ (by decide)
    · exact OS 0 _ (by decide)
  · simp only [execAccts, e1]; exact OS 1 _ (by decide)
  · simp only [execAccts, e1, e2, e3, e4, e5]; exact OS 5 _ (by decide)
  · intro _; simp only [execAccts, e1, e2, e3, e4, e5, e6]; exact OS 6 _ (by decide)
  · intro h8
    have h8' : 8 ≤ f.accounts.length := (hnU 8 (by decide)).mp (UInt64.le_iff_toNat_le.mp h8)
    have e7 := W 6 (by omega)
    simp only [execAccts, e1, e2, e3, e4, e5, e6, e7]; split
    · exact OS 7 _ (by decide)
    · exact OS 6 _ (by decide)
  · intro h8
    have h8' : 8 ≤ f.accounts.length := (hnU 8 (by decide)).mp (UInt64.le_iff_toNat_le.mp h8)
    have e7 := W 6 (by omega)
    simp only [execAccts, e1, e2, e3, e4, e5, e6, e7]; exact OS 7 _ (by decide)

/-- **Entrypoint, `Execute` succeeds ⇒ only the sender entry's running total may change.**
Every byte of the serialized input is as at entry, except the 8 bytes at
`recordOffset 6 + 88 + 72` (account 6 = the sender wallet entry, data bytes 72..80). -/
theorem entrypoint_execute_ok_frame (p : Profile) (ts : TxState) (f : Frame)
    (hn : f.accounts.length ≤ 255) (s t : SvmState)
    (hL : Loaded s (serialize .v1 p ts f)) (hsp : s.stackSp.toNat = STACK_HI)
    (h8 : 8 ≤ f.data.length) (hdisc : du64 f.data 0 = EXECUTE_DISC)
    (h : entrypoint (inAt 0) s = .ok () t) :
    ∀ i, i < (serialize .v1 p ts f).length →
      (i < recordOffset .v1 p ts f 6 + 160 ∨ recordOffset .v1 p ts f 6 + 168 ≤ i) →
      t.mem (inAt i) = s.mem (inAt i) := by
  rw [entrypoint_is_execCall hL hn h8 hdisc] at h
  have hroom := hL.room
  have R6 := record_room hL 6
  have h6 : 6 ≤ f.accounts.length := by
    unfold execCall handleExecute at h
    obtain ⟨hn6, _⟩ := require_bind_ok h
    have := UInt64.le_iff_toNat_le.mp (by simpa using hn6)
    simp only [UInt64.toNat_ofNat', UInt64.reduceToNat] at this
    rw [Nat.mod_eq_of_lt (by omega)] at this; exact this
  have hR := execRegions_sol hn hL h6
  obtain ⟨F, _, _⟩ := execute_ok_frame _ _ _ _ s t h hsp hR
  intro i hi hout
  have W : ∀ j, j < f.accounts.length →
      nxt s (inAt (recordOffset .v1 p ts f j)) = inAt (recordOffset .v1 p ts f (j + 1)) :=
    fun j hj => nxt_record hL hn hj
  have hse : (execAccts s (inAt (recordOffset .v1 p ts f 0))).srcEntry =
      inAt (recordOffset .v1 p ts f 6) := by
    simp only [execAccts, W 0 (by omega), W 1 (by omega), W 2 (by omega), W 3 (by omega),
      W 4 (by omega), W 5 (by omega)]
  apply F _ (inAt_off hL hi)
  rw [hse, show ((88 : UInt64) + 72) = 160 from by decide,
    inAt_add 160 (by simp only [UInt64.reduceToNat]; omega)]
  simp only [UInt64.reduceToNat]
  rw [inAt_toNat (by omega), inAt_toNat (by omega)]
  omega

end HookVerif
