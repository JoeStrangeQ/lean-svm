/-
  HookCore.ReadBack
  Reading memory back after word writes, without `bv_decide`: a byte of a `writeU64`, a `u64`
  rebuilt from its eight bytes, `readBytes` over unchanged memory, and `keyEq` as equality of
  the 32 bytes. Used to follow the seed buffers the hook builds on the stack.
-/
import HookCore.RAW
import HookCore.Steps
import HookCore.ByteArith

namespace HookVerif
open LeanSVM

/-- Byte `a` after a `writeU64` at `p` (no wrap): byte `a - p` of `v` inside, else unchanged. -/
theorem mem_writeU64_gen (s : SvmState) (p a v : UInt64) (hp : p.toNat + 8 ≤ 2 ^ 64) :
    (s.writeU64 p v).mem a =
      if p.toNat ≤ a.toNat ∧ a.toNat < p.toNat + 8 then
        UInt8.ofNat (v.toNat / 256 ^ (a.toNat - p.toNat) % 256)
      else s.mem a := by
  split
  · next hin =>
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := mem_writeU64_self s p v hp
    have ha : ∀ q : UInt64, q.toNat = a.toNat → a = q := fun q h => UInt64.toNat_inj.mp h.symm
    have hk : a.toNat - p.toNat < 8 := by omega
    have c : a.toNat - p.toNat = 0 ∨ a.toNat - p.toNat = 1 ∨ a.toNat - p.toNat = 2 ∨
        a.toNat - p.toNat = 3 ∨ a.toNat - p.toNat = 4 ∨ a.toNat - p.toNat = 5 ∨
        a.toNat - p.toNat = 6 ∨ a.toNat - p.toNat = 7 := by omega
    rcases c with e | e | e | e | e | e | e | e <;> rw [e]
    · rw [ha p (by omega)]; simpa using b0
    · rw [ha (p + 1) (by simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega)]; exact b1
    · rw [ha (p + 2) (by simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega)]; exact b2
    · rw [ha (p + 2 + 1) (by simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega)]; exact b3
    · rw [ha (p + 4) (by simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega)]; exact b4
    · rw [ha (p + 4 + 1) (by simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega)]; exact b5
    · rw [ha (p + 4 + 2) (by simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega)]; exact b6
    · rw [ha (p + 4 + 3) (by simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega)]; exact b7
  · next hout => exact mem_writeU64_off s p a v hp (by omega)

/-- Byte `a` after a `writeU8` at `p`. -/
theorem mem_writeU8_gen (s : SvmState) (p a : UInt64) (v : UInt8) :
    (s.writeU8 p v).mem a = if a.toNat = p.toNat then v else s.mem a := by
  unfold SvmState.writeU8
  by_cases h : a.toNat = p.toNat
  · have : a = p := UInt64.toNat_inj.mp h
    simp [this]
  · simp [h, ne_of_toNat_ne h]

/-- Little-endian value of a byte list (the same definition as Solanalib's `leNat`, kept here
so this file needs only lean-svm). -/
def leVal : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * leVal bs

/-- Little-endian `u64` load as `leVal` of the eight bytes. -/
theorem readU64_leVal (s : SvmState) (p : UInt64) :
    (s.readU64 p).toNat = leVal [s.mem p, s.mem (p + 1), s.mem (p + 2), s.mem (p + 2 + 1),
      s.mem (p + 4), s.mem (p + 4 + 1), s.mem (p + 4 + 2), s.mem (p + 4 + 3)] := by
  rw [readU64_toNat, readU32_toNat, readU32_toNat]
  simp only [leVal]
  have e3 : p + 3 = p + 2 + 1 := by rw [UInt64.add_assoc]; rfl
  rw [e3]
  omega

/-- A `u64` whose eight bytes are the little-endian bytes of `v` is `v`. -/
theorem readU64_of_bytes (s : SvmState) (p v : UInt64) (hp : p.toNat + 8 ≤ 2 ^ 64)
    (h : ∀ q : UInt64, p.toNat ≤ q.toNat → q.toNat < p.toNat + 8 →
      s.mem q = UInt8.ofNat (v.toNat / 256 ^ (q.toNat - p.toNat) % 256)) :
    s.readU64 p = v := by
  apply UInt64.toNat_inj.mp
  rw [readU64_leVal]
  have t : ∀ k : Nat, k < 8 → (p + UInt64.ofNat k).toNat = p.toNat + k := by
    intro k hk
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (a := k) (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have g : ∀ k : Nat, k < 8 → s.mem (p + UInt64.ofNat k) = UInt8.ofNat (v.toNat / 256 ^ k % 256) := by
    intro k hk
    rw [h _ (by rw [t k hk]; omega) (by rw [t k hk]; omega), t k hk, Nat.add_sub_cancel_left]
  have e3 : p + 2 + 1 = p + UInt64.ofNat 3 := by rw [UInt64.add_assoc]; rfl
  have e5 : p + 4 + 1 = p + UInt64.ofNat 5 := by rw [UInt64.add_assoc]; rfl
  have e6 : p + 4 + 2 = p + UInt64.ofNat 6 := by rw [UInt64.add_assoc]; rfl
  have e7 : p + 4 + 3 = p + UInt64.ofNat 7 := by rw [UInt64.add_assoc]; rfl
  have e0 : p = p + UInt64.ofNat 0 := by simp
  rw [e3, e5, e6, e7, show p + 1 = p + UInt64.ofNat 1 from rfl,
    show p + 2 = p + UInt64.ofNat 2 from rfl, show p + 4 = p + UInt64.ofNat 4 from rfl]
  conv => lhs; arg 1; arg 1; rw [e0]
  rw [g 0 (by decide), g 1 (by decide), g 2 (by decide), g 3 (by decide), g 4 (by decide),
    g 5 (by decide), g 6 (by decide), g 7 (by decide)]
  simp only [leVal, UInt8.toNat_ofNat']
  have := v.toNat_lt
  omega

/-- `readBytes` only looks at `[p, p + n)`. -/
theorem readBytes_congr {s t : SvmState} :
    ∀ {n : Nat} {p : UInt64}, p.toNat + n ≤ 2 ^ 64 →
      (∀ x : UInt64, p.toNat ≤ x.toNat → x.toNat < p.toNat + n → t.mem x = s.mem x) →
      t.readBytes p n = s.readBytes p n
  | 0, _, _, _ => rfl
  | 1, p, hp, h => by
    simp only [SvmState.readBytes, SvmState.readU8]
    rw [h p (Nat.le_refl _) (by omega)]
  | n + 2, p, hp, h => by
    simp only [SvmState.readBytes, SvmState.readU8]
    have hp1 : (p + 1).toNat = p.toNat + 1 := by
      rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; exact Nat.mod_eq_of_lt (by omega)
    have r := readBytes_congr (n := n + 1) (p := p + 1) (by rw [hp1]; omega)
      (fun x h1 h2 => h x (by omega) (by omega))
    simp only [SvmState.readBytes, SvmState.readU8] at r
    rw [h p (Nat.le_refl _) (by omega), r]

/-- Off-stack bytes are unchanged by stack-only writes. -/
theorem readBytes_agree {s t : SvmState} (h : Agree s t) {p : UInt64} {n : Nat}
    (hp : OffStackRange p n) : t.readBytes p n = s.readBytes p n :=
  readBytes_congr hp.2 (fun x h1 _ => h x (Or.inr (by unfold OffStackRange at hp; omega)))

/-- The eight bytes of a `u64` load, in `readBytes` order. -/
theorem readBytes8 (s : SvmState) (p : UInt64) :
    s.readBytes p 8 = [s.mem p, s.mem (p + 1), s.mem (p + 2), s.mem (p + 2 + 1), s.mem (p + 4),
      s.mem (p + 4 + 1), s.mem (p + 4 + 2), s.mem (p + 4 + 3)] := by
  simp only [SvmState.readBytes, SvmState.readU8, UInt64.add_assoc, UInt64.reduceAdd]

theorem readBytes_append (s : SvmState) :
    ∀ (p : UInt64) (m n : Nat), s.readBytes p (m + n) = s.readBytes p m ++
      s.readBytes (p + UInt64.ofNat m) n
  | p, 0, n => by simp [SvmState.readBytes]
  | p, m + 1, n => by
    rw [Nat.add_right_comm]
    simp only [SvmState.readBytes, List.cons_append]
    rw [readBytes_append s (p + 1) m n, UInt64.add_assoc]
    congr 3
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat]
    omega

/-- Equal `u64` loads mean equal bytes. -/
theorem readBytes8_eq_of_readU64 {s : SvmState} {p q : UInt64}
    (h : s.readU64 p = s.readU64 q) : s.readBytes p 8 = s.readBytes q 8 := by
  have hp := readU64_leVal s p
  have hq := readU64_leVal s q
  rw [h] at hp
  rw [readBytes8, readBytes8]
  exact BridgeExec_leNat_inj (by rfl) (hp.symm.trans hq)
where
  BridgeExec_leNat_inj : ∀ {a b : List UInt8}, a.length = b.length →
      leVal a = leVal b → a = b
    | [], [], _, _ => rfl
    | x :: xs, y :: ys, hl, he => by
      simp only [leVal] at he
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      have hx := x.toNat_lt; have hy := y.toNat_lt
      have h1 : x.toNat = y.toNat := by omega
      have h2 : leVal xs = leVal ys := by omega
      rw [UInt8.toNat_inj.mp h1, BridgeExec_leNat_inj hl h2]

/-- `keyEq` (four `u64` compares) is equality of the 32 bytes. -/
theorem keyEq_bytes {s : SvmState} {p q : UInt64} (h : keyEq s p q = true) :
    s.readBytes p 32 = s.readBytes q 32 := by
  unfold keyEq at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h0, h8⟩, h16⟩, h24⟩ := h
  rw [show (32 : Nat) = 8 + (8 + (8 + 8)) from rfl, readBytes_append, readBytes_append,
    readBytes_append, readBytes_append, readBytes_append, readBytes_append]
  simp only [UInt64.add_assoc, show UInt64.ofNat 8 = (8 : UInt64) from rfl, UInt64.reduceAdd]
  rw [readBytes8_eq_of_readU64 h0, readBytes8_eq_of_readU64 h8, readBytes8_eq_of_readU64 h16,
    readBytes8_eq_of_readU64 h24]

theorem readBytes_length' (s : SvmState) (a : UInt64) (n : Nat) : (s.readBytes a n).length = n := by
  induction n generalizing a with
  | zero => rfl
  | succ k ih => simp [SvmState.readBytes, ih]

end HookVerif
