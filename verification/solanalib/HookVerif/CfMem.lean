/-
  HookVerif.CfMem
  Byte-level facts about the raw memory updates the built-in CPI callee proposes
  (`memWriteU64`, `memZeroBytes`, `memCopyBytes`), without `bv_decide`.
-/
import HookVerif.CfDefaultCpi

namespace HookVerif
open LeanSVM

theorem cf_ofNat_add (p : UInt64) (k : Nat) (hk : k < 8) (hp : p.toNat + 8 ≤ 2 ^ 64) :
    (p + UInt64.ofNat k).toNat = p.toNat + k := by
  simp only [UInt64.toNat_add, UInt64.toNat_ofNat']
  rw [Nat.mod_eq_of_lt (a := k) (by omega)]; omega

theorem cf_toUInt8_shift (v : UInt64) (k : Nat) (hk : k < 8) :
    (v >>> UInt64.ofNat (8 * k)).toUInt8 = UInt8.ofNat (v.toNat / 256 ^ k % 256) := by
  apply UInt8.toNat_inj.mp
  have e : (UInt64.ofNat (8 * k)).toNat % 64 = 8 * k := by
    simp only [UInt64.toNat_ofNat']; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  simp only [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, e, UInt8.toNat_ofNat',
    Nat.shiftRight_eq_div_pow]
  rw [show 2 ^ (8 * k) = 256 ^ k by rw [Nat.pow_mul]]
  simp only [Nat.reducePow, Nat.mod_mod]

/-- Byte `a` after `memWriteU64 m p v` (no wrap): byte `a - p` of `v` inside, else unchanged. -/
theorem cf_memWriteU64_gen (m : UInt64 → UInt8) (p a v : UInt64) (hp : p.toNat + 8 ≤ 2 ^ 64) :
    memWriteU64 m p v a =
      if p.toNat ≤ a.toNat ∧ a.toNat < p.toNat + 8 then
        UInt8.ofNat (v.toNat / 256 ^ (a.toNat - p.toNat) % 256)
      else m a := by
  have bq : ∀ i j : Nat, i < 8 → j < 8 →
      (p + UInt64.ofNat i == p + UInt64.ofNat j) = decide (i = j) := by
    intro i j hi hj
    by_cases h : i = j
    · subst h; simp
    · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
      intro e
      have := congrArg UInt64.toNat e
      rw [cf_ofNat_add p i hi hp, cf_ofNat_add p j hj hp] at this; omega
  have bq0 : ∀ i : Nat, i < 8 → (p + UInt64.ofNat i == p) = decide (i = 0) := by
    intro i hi
    have := bq i 0 hi (by decide)
    rwa [show p + UInt64.ofNat 0 = p by simp] at this
  have e1 : p + 1 = p + UInt64.ofNat 1 := rfl
  have e2 : p + 2 = p + UInt64.ofNat 2 := rfl
  have e3 : p + 3 = p + UInt64.ofNat 3 := rfl
  have e4 : p + 4 = p + UInt64.ofNat 4 := rfl
  have e5 : p + 5 = p + UInt64.ofNat 5 := rfl
  have e6 : p + 6 = p + UInt64.ofNat 6 := rfl
  have e7 : p + 7 = p + UInt64.ofNat 7 := rfl
  have e0 : p = p + UInt64.ofNat 0 := by simp
  have s1 : v >>> 8 = v >>> UInt64.ofNat (8 * 1) := rfl
  have s2 : v >>> 16 = v >>> UInt64.ofNat (8 * 2) := rfl
  have s3 : v >>> 24 = v >>> UInt64.ofNat (8 * 3) := rfl
  have s4 : v >>> 32 = v >>> UInt64.ofNat (8 * 4) := rfl
  have s5 : v >>> 40 = v >>> UInt64.ofNat (8 * 5) := rfl
  have s6 : v >>> 48 = v >>> UInt64.ofNat (8 * 6) := rfl
  have s7 : v >>> 56 = v >>> UInt64.ofNat (8 * 7) := rfl
  have s0 : v.toUInt8 = UInt8.ofNat (v.toNat / 256 ^ 0 % 256) := by
    apply UInt8.toNat_inj.mp; simp [UInt64.toNat_toUInt8]
  by_cases hin : p.toNat ≤ a.toNat ∧ a.toNat < p.toNat + 8
  · rw [if_pos hin]
    have hk : a.toNat - p.toNat < 8 := by omega
    have ha : a = p + UInt64.ofNat (a.toNat - p.toNat) := by
      apply UInt64.toNat_inj.mp; rw [cf_ofNat_add p _ hk hp]; omega
    generalize hkk : a.toNat - p.toNat = k at ha hk ⊢
    subst ha
    unfold memWriteU64 memWriteU8
    simp only [s1, s2, s3, s4, s5, s6, s7, cf_toUInt8_shift _ _ (by decide : 1 < 8),
      cf_toUInt8_shift _ _ (by decide : 2 < 8), cf_toUInt8_shift _ _ (by decide : 3 < 8),
      cf_toUInt8_shift _ _ (by decide : 4 < 8), cf_toUInt8_shift _ _ (by decide : 5 < 8),
      cf_toUInt8_shift _ _ (by decide : 6 < 8), cf_toUInt8_shift _ _ (by decide : 7 < 8), s0]
    rw [e1, e2, e3, e4, e5, e6, e7]
    have c : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [bq, bq0, Nat.reduceEqDiff, decide_true, decide_false, ite_true,
        ite_false, Bool.false_eq_true]
  · rw [if_neg hin]
    have nk : ∀ k : Nat, k < 8 → a ≠ p + UInt64.ofNat k := fun k hk e => hin (by
      have := congrArg UInt64.toNat e; rw [cf_ofNat_add p k hk hp] at this; omega)
    unfold memWriteU64 memWriteU8
    rw [e1, e2, e3, e4, e5, e6, e7]
    have n0 : a ≠ p := fun e => nk 0 (by decide) (by rw [e]; simp)
    simp only [beq_iff_eq, n0, nk 1 (by decide), nk 2 (by decide), nk 3 (by decide),
      nk 4 (by decide), nk 5 (by decide), nk 6 (by decide), nk 7 (by decide), if_false]

/-- `memZeroBytes`: bytes outside `[d, d + n)` are unchanged. -/
theorem cf_memZeroBytes_off (m : UInt64 → UInt8) (d : UInt64) (n : Nat) (a : UInt64)
    (hd : d.toNat + n < 2 ^ 64) (ha : a.toNat < d.toNat ∨ d.toNat + n ≤ a.toNat) :
    memZeroBytes m d n a = m a := by
  induction n generalizing m d with
  | zero => rfl
  | succ k ih =>
    simp only [memZeroBytes]
    have h1 : (d + 1).toNat = d.toNat + 1 := by
      simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega
    rw [ih _ _ (by omega) (by omega)]
    simp only [memWriteU8, beq_iff_eq]
    rw [if_neg (fun e => by subst e; omega)]

/-- `memZeroBytes`: bytes inside `[d, d + n)` are zero. -/
theorem cf_memZeroBytes_in (m : UInt64 → UInt8) (d : UInt64) (n : Nat) (a : UInt64)
    (hd : d.toNat + n < 2 ^ 64) (ha : d.toNat ≤ a.toNat ∧ a.toNat < d.toNat + n) :
    memZeroBytes m d n a = 0 := by
  induction n generalizing m d with
  | zero => omega
  | succ k ih =>
    simp only [memZeroBytes]
    have h1 : (d + 1).toNat = d.toNat + 1 := by
      simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega
    by_cases e : a = d
    · subst e
      rw [cf_memZeroBytes_off _ _ _ _ (by omega) (by omega)]
      simp [memWriteU8]
    · exact ih _ _ (by omega) ⟨by
        have : a.toNat ≠ d.toNat := fun h => e (UInt64.toNat_inj.mp h)
        omega, by omega⟩

/-- `memCopyBytes`: bytes outside `[d, d + n)` are unchanged. -/
theorem cf_memCopyBytes_off (m : UInt64 → UInt8) (d s : UInt64) (n : Nat) (a : UInt64)
    (hd : d.toNat + n < 2 ^ 64) (ha : a.toNat < d.toNat ∨ d.toNat + n ≤ a.toNat) :
    memCopyBytes m d s n a = m a := by
  induction n generalizing m d s with
  | zero => rfl
  | succ k ih =>
    simp only [memCopyBytes]
    have h1 : (d + 1).toNat = d.toNat + 1 := by
      simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega
    rw [ih _ _ _ (by omega) (by omega)]
    simp only [memWriteU8, beq_iff_eq]
    rw [if_neg (fun e => by subst e; omega)]

/-- `memCopyBytes` from a source range disjoint from the destination: byte `d + i` is the
source byte `s + i`. -/
theorem cf_memCopyBytes_in (m : UInt64 → UInt8) (d s : UInt64) (n : Nat) (a : UInt64)
    (hd : d.toNat + n < 2 ^ 64) (hs : s.toNat + n < 2 ^ 64)
    (hdis : s.toNat + n ≤ d.toNat ∨ d.toNat + n ≤ s.toNat)
    (ha : d.toNat ≤ a.toNat ∧ a.toNat < d.toNat + n) :
    memCopyBytes m d s n a = m (s + (a - d)) := by
  induction n generalizing m d s with
  | zero => omega
  | succ k ih =>
    simp only [memCopyBytes]
    have h1 : (d + 1).toNat = d.toNat + 1 := by
      simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega
    have h2 : (s + 1).toNat = s.toNat + 1 := by
      simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega
    by_cases e : a = d
    · subst e
      rw [cf_memCopyBytes_off _ _ _ _ _ (by omega) (by omega)]
      simp [memWriteU8]
    · have hne : a.toNat ≠ d.toNat := fun h => e (UInt64.toNat_inj.mp h)
      rw [ih _ _ _ (by omega) (by omega) (by omega) ⟨by omega, by omega⟩]
      have ee : s + 1 + (a - (d + 1)) = s + (a - d) := by
        apply UInt64.toNat_inj.mp
        simp only [UInt64.toNat_add, UInt64.toNat_sub_of_le _ _ (show d + 1 ≤ a from by
          rw [UInt64.le_iff_toNat_le]; omega), UInt64.toNat_sub_of_le _ _ (show d ≤ a from by
          rw [UInt64.le_iff_toNat_le]; omega), h1, h2]
        omega
      rw [ee]
      simp only [memWriteU8, beq_iff_eq]
      rw [if_neg (fun e2 => by
        have := congrArg UInt64.toNat e2
        simp only [UInt64.toNat_add, UInt64.toNat_sub_of_le _ _ (show d ≤ a from by
          rw [UInt64.le_iff_toNat_le]; omega)] at this
        omega)]

/-- `a - p < w` as `UInt64` is membership in `[p, p + w)` when `p ≤ a`. -/
theorem cf_sub_lt {a p w : UInt64} (h1 : p.toNat ≤ a.toNat) (h2 : a.toNat < p.toNat + w.toNat) :
    (decide (a - p < w)) = true := by
  have e : (a - p).toNat = a.toNat - p.toNat :=
    UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega)
  have : a - p < w := by rw [UInt64.lt_iff_toNat_lt, e]; omega
  simpa using this

end HookVerif
