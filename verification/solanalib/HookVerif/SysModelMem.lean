/-
  HookVerif.SysModelMem
  Byte-level facts about the raw-memory helpers of lean-svm's built-in CPI callee
  (`memWriteU8`, `memWriteU64`, `memReadU64`, `memCopyBytes`, `memZeroBytes`), proven over
  `toNat`, with no bit-blasting tactic.
-/
import HookVerif.ReadBack
import HookVerif.CpiSymBase

namespace HookVerif.SysModel
open LeanSVM

theorem memWriteU8_apply (m : UInt64 → UInt8) (p q : UInt64) (v : UInt8) :
    memWriteU8 m p v q = if q.toNat = p.toNat then v else m q := by
  unfold memWriteU8
  by_cases h : q.toNat = p.toNat
  · have : q = p := UInt64.toNat_inj.mp h
    simp [this]
  · have : q ≠ p := fun e => h (by rw [e])
    simp [h, this]

theorem toNat_add_lit (p : UInt64) (k : Nat) (hk : k < 2 ^ 64) (hp : p.toNat + k < 2 ^ 64) :
    (p + UInt64.ofNat k).toNat = p.toNat + k := by
  rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hk]
  exact Nat.mod_eq_of_lt hp

theorem shift_byte (v : UInt64) (k : Nat) (hk : k < 8) :
    (v >>> UInt64.ofNat (8 * k)).toUInt8 = UInt8.ofNat (v.toNat / 256 ^ k % 256) := by
  apply UInt8.toNat_inj.mp
  rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt8.toNat_ofNat']
  have h1 : (UInt64.ofNat (8 * k)).toNat % 64 = 8 * k := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact Nat.mod_eq_of_lt (by omega)
  rw [h1, Nat.shiftRight_eq_div_pow, Nat.pow_mul]
  simp

/-- Byte `q` after `memWriteU64 m p v` (no wrap): byte `q - p` of `v` inside, else unchanged. -/
theorem memWriteU64_apply (m : UInt64 → UInt8) (p q v : UInt64) (hp : p.toNat + 8 ≤ 2 ^ 64) :
    memWriteU64 m p v q =
      if p.toNat ≤ q.toNat ∧ q.toNat < p.toNat + 8 then
        UInt8.ofNat (v.toNat / 256 ^ (q.toNat - p.toNat) % 256)
      else m q := by
  have t : ∀ k : Nat, k < 8 → (p + UInt64.ofNat k).toNat = p.toNat + k :=
    fun k hk => toNat_add_lit p k (by omega) (by omega)
  have e1 : p + 1 = p + UInt64.ofNat 1 := rfl
  have e2 : p + 2 = p + UInt64.ofNat 2 := rfl
  have e3 : p + 3 = p + UInt64.ofNat 3 := rfl
  have e4 : p + 4 = p + UInt64.ofNat 4 := rfl
  have e5 : p + 5 = p + UInt64.ofNat 5 := rfl
  have e6 : p + 6 = p + UInt64.ofNat 6 := rfl
  have e7 : p + 7 = p + UInt64.ofNat 7 := rfl
  have s1 : (v >>> 8).toUInt8 = UInt8.ofNat (v.toNat / 256 ^ 1 % 256) := shift_byte v 1 (by omega)
  have s2 : (v >>> 16).toUInt8 = UInt8.ofNat (v.toNat / 256 ^ 2 % 256) := shift_byte v 2 (by omega)
  have s3 : (v >>> 24).toUInt8 = UInt8.ofNat (v.toNat / 256 ^ 3 % 256) := shift_byte v 3 (by omega)
  have s4 : (v >>> 32).toUInt8 = UInt8.ofNat (v.toNat / 256 ^ 4 % 256) := shift_byte v 4 (by omega)
  have s5 : (v >>> 40).toUInt8 = UInt8.ofNat (v.toNat / 256 ^ 5 % 256) := shift_byte v 5 (by omega)
  have s6 : (v >>> 48).toUInt8 = UInt8.ofNat (v.toNat / 256 ^ 6 % 256) := shift_byte v 6 (by omega)
  have s7 : (v >>> 56).toUInt8 = UInt8.ofNat (v.toNat / 256 ^ 7 % 256) := shift_byte v 7 (by omega)
  have s0 : v.toUInt8 = UInt8.ofNat (v.toNat / 256 ^ 0 % 256) := by
    apply UInt8.toNat_inj.mp; simp [UInt64.toNat_toUInt8]
  unfold memWriteU64
  simp only [memWriteU8_apply, e1, e2, e3, e4, e5, e6, e7, t 1 (by omega), t 2 (by omega),
    t 3 (by omega), t 4 (by omega), t 5 (by omega), t 6 (by omega), t 7 (by omega), s1, s2, s3,
    s4, s5, s6, s7]
  by_cases hin : p.toNat ≤ q.toNat ∧ q.toNat < p.toNat + 8
  · rw [if_pos hin]
    have c : q.toNat = p.toNat + 0 ∨ q.toNat = p.toNat + 1 ∨ q.toNat = p.toNat + 2 ∨
        q.toNat = p.toNat + 3 ∨ q.toNat = p.toNat + 4 ∨ q.toNat = p.toNat + 5 ∨
        q.toNat = p.toNat + 6 ∨ q.toNat = p.toNat + 7 := by omega
    rcases c with e | e | e | e | e | e | e | e <;> rw [e] <;> simp [s0]
  · rw [if_neg hin]
    have : q.toNat ≠ p.toNat := by omega
    simp only [this, if_false]
    repeat (rw [if_neg (by omega)])

theorem memWriteU64_off (m : UInt64 → UInt8) (p q v : UInt64) (hp : p.toNat + 8 ≤ 2 ^ 64)
    (hq : q.toNat < p.toNat ∨ p.toNat + 8 ≤ q.toNat) : memWriteU64 m p v q = m q := by
  rw [memWriteU64_apply m p q v hp, if_neg (by omega)]

/-- The 8 bytes at `p`, as a little-endian number. -/
theorem memReadU64_toNat (m : UInt64 → UInt8) (p : UInt64) :
    (memReadU64 m p).toNat = (({ mem := m } : SvmState).readU64 p).toNat := rfl

theorem memReadU64_writeU64_self (m : UInt64 → UInt8) (p v : UInt64) (hp : p.toNat + 8 ≤ 2 ^ 64) :
    memReadU64 (memWriteU64 m p v) p = v := by
  show ({ mem := memWriteU64 m p v } : SvmState).readU64 p = v
  apply readU64_of_bytes _ p v hp
  intro q h1 h2
  show memWriteU64 m p v q = _
  rw [memWriteU64_apply m p q v hp, if_pos ⟨h1, h2⟩]

/-- `memReadU64` only looks at `[p, p + 8)`. -/
theorem memReadU64_congr (m m' : UInt64 → UInt8) (p : UInt64) (hp : p.toNat + 8 ≤ 2 ^ 64)
    (h : ∀ q : UInt64, p.toNat ≤ q.toNat → q.toNat < p.toNat + 8 → m' q = m q) :
    memReadU64 m' p = memReadU64 m p := by
  have t : ∀ k : Nat, k < 8 → (p + UInt64.ofNat k).toNat = p.toNat + k :=
    fun k hk => toNat_add_lit p k (by omega) (by omega)
  unfold memReadU64 memReadU32
  have e : ∀ k : Nat, k < 8 → m' (p + UInt64.ofNat k) = m (p + UInt64.ofNat k) :=
    fun k hk => h _ (by rw [t k hk]; omega) (by rw [t k hk]; omega)
  have e5 : p + 4 + 1 = p + UInt64.ofNat 5 := by rw [UInt64.add_assoc]; rfl
  have e6 : p + 4 + 2 = p + UInt64.ofNat 6 := by rw [UInt64.add_assoc]; rfl
  have e7 : p + 4 + 3 = p + UInt64.ofNat 7 := by rw [UInt64.add_assoc]; rfl
  have e0 : m' p = m p := by
    have := e 0 (by omega); simpa using this
  simp only []
  rw [e5, e6, e7, show p + 1 = p + UInt64.ofNat 1 from rfl,
    show p + 2 = p + UInt64.ofNat 2 from rfl, show p + 3 = p + UInt64.ofNat 3 from rfl,
    show p + 4 = p + UInt64.ofNat 4 from rfl, e0, e 1 (by omega), e 2 (by omega), e 3 (by omega), e 4 (by omega), e 5 (by omega),
    e 6 (by omega), e 7 (by omega)]

/-- `x + y` wraps in `UInt64` exactly when the sum reaches `2^64`. -/
theorem add_wraps_iff (x y : UInt64) : x + y < x ↔ 2 ^ 64 ≤ x.toNat + y.toNat := by
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add]
  have hx := x.toNat_lt; have hy := y.toNat_lt
  by_cases h : x.toNat + y.toNat < 2 ^ 64
  · rw [Nat.mod_eq_of_lt h]; omega
  · have : (x.toNat + y.toNat) % 2 ^ 64 = x.toNat + y.toNat - 2 ^ 64 := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [this]; omega

theorem memZeroBytes_apply (m : UInt64 → UInt8) :
    ∀ (n : Nat) (p q : UInt64), p.toNat + n < 2 ^ 64 →
      memZeroBytes m p n q = if p.toNat ≤ q.toNat ∧ q.toNat < p.toNat + n then 0 else m q
  | 0, p, q, _ => by simp [memZeroBytes]; omega
  | n + 1, p, q, hp => by
    unfold memZeroBytes
    have t : (p + 1).toNat = p.toNat + 1 := toNat_add_lit p 1 (by omega) (by omega)
    rw [memZeroBytes_apply (memWriteU8 m p 0) n (p + 1) q (by omega), t, memWriteU8_apply]
    by_cases h1 : p.toNat + 1 ≤ q.toNat ∧ q.toNat < p.toNat + 1 + n
    · rw [if_pos h1, if_pos (by omega)]
    · rw [if_neg h1]
      by_cases h2 : q.toNat = p.toNat
      · rw [if_pos h2, if_pos (by omega)]
      · rw [if_neg h2, if_neg (by omega)]

/-- `memCopyBytes` from a source that does not overlap the destination. -/
theorem memCopyBytes_apply (m : UInt64 → UInt8) :
    ∀ (n : Nat) (d s q : UInt64), d.toNat + n < 2 ^ 64 → s.toNat + n < 2 ^ 64 →
      (s.toNat + n ≤ d.toNat ∨ d.toNat + n ≤ s.toNat) →
      memCopyBytes m d s n q =
        if d.toNat ≤ q.toNat ∧ q.toNat < d.toNat + n then
          m (s + UInt64.ofNat (q.toNat - d.toNat))
        else m q
  | 0, d, s, q, _, _, _ => by simp [memCopyBytes]; omega
  | n + 1, d, s, q, hd, hs, hdis => by
    unfold memCopyBytes
    have td : (d + 1).toNat = d.toNat + 1 := toNat_add_lit d 1 (by omega) (by omega)
    have ts : (s + 1).toNat = s.toNat + 1 := toNat_add_lit s 1 (by omega) (by omega)
    rw [memCopyBytes_apply _ n (d + 1) (s + 1) q (by omega) (by omega) (by omega), td]
    by_cases h1 : d.toNat + 1 ≤ q.toNat ∧ q.toNat < d.toNat + 1 + n
    · rw [if_pos h1, if_pos (by omega)]
      have hsrc' : (s + UInt64.ofNat (q.toNat - d.toNat)).toNat = s.toNat + (q.toNat - d.toNat) :=
        toNat_add_lit _ _ (by omega) (by omega)
      have hsrc : (s + 1 + UInt64.ofNat (q.toNat - (d.toNat + 1))).toNat =
          s.toNat + 1 + (q.toNat - (d.toNat + 1)) := by
        rw [toNat_add_lit _ _ (by omega) (by rw [ts]; omega), ts]
      have heq : s + 1 + UInt64.ofNat (q.toNat - (d.toNat + 1)) =
          s + UInt64.ofNat (q.toNat - d.toNat) := by
        apply UInt64.toNat_inj.mp; rw [hsrc, hsrc']; omega
      rw [heq, memWriteU8_apply, hsrc', if_neg (by omega)]
    · rw [if_neg h1, memWriteU8_apply]
      by_cases h2 : q.toNat = d.toNat
      · rw [if_pos h2, if_pos (by omega), h2, Nat.sub_self]; simp
      · rw [if_neg h2, if_neg (by omega)]

end HookVerif.SysModel
