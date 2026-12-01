/-
  HookVerif.SetConfigFrame
  `SetConfig`, success side: the only bytes that change are the config account's data fields
  the instruction sets (paused, sender mode, receiver mode, limit flag, authority, max amount,
  wallet cap), each to exactly the value in the instruction data. (Failure side:
  `setConfig_err_keeps`.)
-/
import HookVerif.Checks
import HookVerif.RAW

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI LeanSVM.TransferHook Examples.TransferHook

theorem readU64_after_w64 (s : SvmState) (p q v : UInt64) (hp : p.toNat + 8 ≤ 2 ^ 64)
    (hq : q.toNat + 8 ≤ 2 ^ 64) (hd : p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat) :
    (s.writeU64 q v).readU64 p = s.readU64 p :=
  readU64_congr hp (fun x h1 h2 => mem_writeU64_off s q x v hq (by omega))

theorem readU64_after_w8 (s : SvmState) (p q : UInt64) (v : UInt8) (hp : p.toNat + 8 ≤ 2 ^ 64)
    (hd : p.toNat + 8 ≤ q.toNat ∨ q.toNat + 1 ≤ p.toNat) :
    (s.writeU8 q v).readU64 p = s.readU64 p :=
  readU64_congr hp (fun x h1 h2 => mem_writeU8_off s q x v (by omega))

theorem mem_writeU8_self (s : SvmState) (p : UInt64) (v : UInt8) : (s.writeU8 p v).mem p = v := by
  simp [SvmState.writeU8]

/-- Read through a chain of writes: drop writes that miss, then read the matching one. -/
macro "readthrough" : tactic =>
  `(tactic| repeat (first
    | rw [readU64_writeU64_self _ _ _ (by addr_bounds)]
    | rw [readU64_after_w64 _ _ _ _ (by addr_bounds) (by addr_bounds) (by addr_bounds)]
    | rw [readU64_after_w8 _ _ _ _ (by addr_bounds) (by addr_bounds)]
    | rw [mem_writeU8_self]
    | rw [mem_writeU64_off _ _ _ _ (by addr_bounds) (by addr_bounds)]
    | rw [mem_writeU8_off _ _ _ _ (by addr_bounds)]))

set_option maxHeartbeats 1000000 in
/-- **SetConfig, success: exactly the encoded new config, nothing else.** Let `d` be the config
account's data (`a0 + 88`) and `ix` the instruction data, with `[d, d + 96)` and
`[ix, ix + 60)` disjoint and not wrapping. If `handleSetConfig` returns ok then
* every byte outside the config fields it sets is as at entry (all other accounts, the config's
  magic, bumps, list shape, mint and the rest of memory), and
* paused / sender mode / receiver mode / limit flag (data bytes 5, 8, 9, 10) are instruction
  bytes 8..11, max amount (data 80..88) and wallet cap (88..96) are instruction words 12 and 20,
  and the authority (data 48..80) is instruction bytes 28..60. -/
theorem setConfig_ok_frame (a0 : AccountView) (n : UInt64) (progId ix : Ptr) (ixLen : UInt64)
    (s t : SvmState) (h : handleSetConfig a0 n progId ix ixLen s = .ok () t)
    (hd : (a0 + 88).toNat + 96 ≤ 2 ^ 64) (hi : ix.toNat + 60 ≤ 2 ^ 64)
    (hdis : ix.toNat + 60 ≤ (a0 + 88).toNat ∨ (a0 + 88).toNat + 96 ≤ ix.toNat) :
    let d := a0 + 88
    (∀ x : UInt64, (x.toNat < d.toNat ∨ d.toNat + 96 ≤ x.toNat ∨
        (d.toNat ≤ x.toNat ∧ x.toNat < d.toNat + 5) ∨ (d.toNat + 6 ≤ x.toNat ∧ x.toNat < d.toNat + 8) ∨
        (d.toNat + 11 ≤ x.toNat ∧ x.toNat < d.toNat + 48)) → t.mem x = s.mem x) ∧
    t.mem (d + 5) = s.mem (ix + 8) ∧ t.mem (d + 8) = s.mem (ix + 9) ∧
    t.mem (d + 9) = s.mem (ix + 10) ∧ t.mem (d + 10) = s.mem (ix + 11) ∧
    t.readU64 (d + 80) = s.readU64 (ix + 12) ∧ t.readU64 (d + 88) = s.readU64 (ix + 20) ∧
    t.readU64 (d + 48) = s.readU64 (ix + 28) ∧ t.readU64 (d + 48 + 8) = s.readU64 (ix + 28 + 8) ∧
    t.readU64 (d + 48 + 16) = s.readU64 (ix + 28 + 16) ∧
    t.readU64 (d + 48 + 24) = s.readU64 (ix + 28 + 24) := by
  intro d
  unfold handleSetConfig at h
  obtain ⟨_, h⟩ := require_bind_ok h
  obtain ⟨_, h⟩ := require_bind_ok h
  rw [nextCursor_bind] at h
  obtain ⟨_, h⟩ := requireNonDup_bind_ok h
  obtain ⟨_, h⟩ := requireNonDup_bind_ok h
  loads at h
  obtain ⟨_, h⟩ := require_bind_ok h
  obtain ⟨_, s1, h1, h2⟩ := bind_ok h
  obtain ⟨e1, _⟩ := checkConfigAuthority_ok h1
  subst e1
  clear h
  try dsimp only at h2
  loads at h2
  obtain ⟨_, h2⟩ := require_bind_ok h2
  loads at h2
  obtain ⟨_, h2⟩ := require_bind_ok h2
  have ht : t =
      (let s1' := (((s1.writeU8 (d + 5) (s1.readU8 (ix + 8))).writeU8 (d + 8) (s1.readU8 (ix + 9))).writeU8
        (d + 9) (s1.readU8 (ix + 10))).writeU8 (d + 10) (s1.readU8 (ix + 11))
       let s2 := s1'.writeU64 (d + 80) (s1'.readU64 (ix + 12))
       let s3 := s2.writeU64 (d + 88) (s2.readU64 (ix + 20))
       let s4 := s3.writeU64 (d + 48) (s3.readU64 (ix + 28))
       let s5 := s4.writeU64 (d + 48 + 8) (s4.readU64 (ix + 28 + 8))
       let s6 := s5.writeU64 (d + 48 + 16) (s5.readU64 (ix + 28 + 16))
       s6.writeU64 (d + 48 + 24) (s6.readU64 (ix + 28 + 24))) := by
    cases h2; rfl
  subst ht
  dsimp only
  simp only [d] at *
  generalize a0 + 88 = D at *
  refine ⟨fun x hx => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals readthrough
  all_goals rfl

end HookVerif
