/-
  LeanSVM.Verify.TypedMath
  Zero-Overhead Checked, Saturating, Pro-Rata `mulDiv`/`bps`, Biased-Index (`K_ZERO = 2^62`),
  Clamped-Move, and Waterfall-Conservation Helpers + Pure `Nat` Refinement (`LeanSVM.Verify.TypedMath`):
    1. Checked & saturating `UInt64` operations with custom error codes (`checkedAdd64Err`,
       `checkedSub64Err`, `satSub64`, `satAdd64`, `minU64`, `maxU64`) and `require{Le,Lt,Ne,Pos}64`,
       with 1-line `PureM` / `MemStackOr` / `SvmMetaPres` / `SvmCpiPres` and `_ok_iff` specs.
    2. Proportional `mulDivFloor64`, `mulDivCeil64`, `bpsFloor64`, `bpsCeil64` wrappers
       building on `LeanSVM.Math` and `MathSpecs` with exact `Nat` floor/ceil refinement,
       `bpsFloor ≤ bpsCeil ≤ bpsFloor + 1`, monotonicity, and complementary conservation bounds.
    3. Biased signed index (`K_ZERO = 2^62`, `K_MAX = 2^63`) operations (`kAddClamped64`,
       `kSubClamped64`, `kUpdate64`, `biasedDelta64`) and clamped price movement (`clampMove64`)
       with exact `|newP - oldP| ≤ oldP * maxBps / 10000` bound.
    4. Pure `Nat` conservation lemmas for 2-bucket / 3-bucket / 5-bucket transfers and
       2-tier / 3-tier waterfall pay (`p1 + p2 + shortfall = debt`) + pure-kernel smoke test.

  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only).
  ZERO `sorry`, ZERO `axiom`, ZERO `bv_decide`, ZERO `native_decide`, ZERO heartbeat bumps.
-/
import LeanSVM.Verify.MonadPres
import LeanSVM.Verify.HandlerScaffolding
import LeanSVM.Verify.WaterfallAlgebra

namespace LeanSVM.Verify

open LeanSVM LeanSVM.Verify.MathSpecs

/-- Any `PureM` computation preserves memory outside stack-or-`W` for arbitrary footprint `W`. -/
theorem MemStackOr.of_pureM {α : Type} {m : SolanaM α} (hp : PureM m) (W : Ptr → Prop)
    {s s' : SvmState} {r : α} (h : m s = .ok r s') : MemStackOr s s' W := by
  rw [hp s r s' h]; exact MemStackOr.refl s W

private theorem u64_max_toNat : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := by decide
private theorem u64_bps_toNat : (10000 : UInt64).toNat = 10000 := by decide

/-! ### 1. Checked & Saturating `UInt64` Operations and `require*64` Guards -/

/-- Checked `UInt64` addition with configurable error code on wraparound. -/
@[inline] def checkedAdd64Err (a b : UInt64) (err : UInt64 := Err.arithmeticOverflow) : SolanaM UInt64 := do
  let sum := a + b; SolanaM.require (sum >= a) err; return sum
/-- Checked `UInt64` subtraction defaulting to `Err.insufficientFunds` on underflow. -/
@[inline] def checkedSub64Err (a b : UInt64) (err : UInt64 := Err.insufficientFunds) : SolanaM UInt64 :=
  checkedSub64 a b err
/-- Saturating `UInt64` subtraction `max 0 (a - b)`. -/
@[inline] def satSub64 (a b : UInt64) : UInt64 := if a >= b then a - b else 0
/-- Saturating `UInt64` addition `min (2^64 - 1) (a + b)`. -/
@[inline] def satAdd64 (a b : UInt64) : UInt64 :=
  let sum := a + b; if sum >= a then sum else 0xFFFFFFFFFFFFFFFF
/-- Minimum of two `UInt64` values. -/
@[inline] def minU64 (a b : UInt64) : UInt64 := if a <= b then a else b
/-- Maximum of two `UInt64` values. -/
@[inline] def maxU64 (a b : UInt64) : UInt64 := if a >= b then a else b
/-- Require `a ≤ b`, else fail with `err`. -/
@[inline] def requireLe64 (a b : UInt64) (err : UInt64 := Err.invalidArgument) : SolanaM Unit :=
  SolanaM.require (a <= b) err
/-- Require `a < b`, else fail with `err`. -/
@[inline] def requireLt64 (a b : UInt64) (err : UInt64 := Err.invalidArgument) : SolanaM Unit :=
  SolanaM.require (a < b) err
/-- Require `a ≠ b`, else fail with `err`. -/
@[inline] def requireNe64 (a b : UInt64) (err : UInt64 := Err.invalidArgument) : SolanaM Unit :=
  SolanaM.require (a != b) err
/-- Require `a ≠ 0` (`0 < a.toNat`), else fail with `err`. -/
@[inline] def requirePos64 (a : UInt64) (err : UInt64 := Err.invalidArgument) : SolanaM Unit :=
  SolanaM.require (a != 0) err

theorem checkedAdd64Err_pureM (a b : UInt64) (err : UInt64 := Err.arithmeticOverflow) :
    PureM (checkedAdd64Err a b err) := PureM.bind (PureM.require _ _) (fun _ => PureM.pure _)
theorem checkedAdd64Err_metaPres (a b : UInt64) (err : UInt64 := Err.arithmeticOverflow) :
    SvmMetaPres (checkedAdd64Err a b err) := SvmMetaPres.of_pureM (checkedAdd64Err_pureM a b err)
theorem checkedAdd64Err_cpiPres (a b : UInt64) (err : UInt64 := Err.arithmeticOverflow) :
    SvmCpiPres (checkedAdd64Err a b err) := SvmCpiPres.of_pureM (checkedAdd64Err_pureM a b err)
theorem checkedAdd64Err_memStackOr (a b err r : UInt64) (W : Ptr → Prop) {s s' : SvmState}
    (h : checkedAdd64Err a b err s = .ok r s') : MemStackOr s s' W :=
  MemStackOr.of_pureM (checkedAdd64Err_pureM a b err) W h

theorem checkedAdd64Err_ok_iff (a b err r : UInt64) (s s' : SvmState) :
    checkedAdd64Err a b err s = .ok r s' ↔
      a.toNat + b.toNat < 2 ^ 64 ∧ r = a + b ∧ r.toNat = a.toNat + b.toNat ∧ s' = s := by
  unfold checkedAdd64Err; rw [bind_ok_iff]
  simp only [require_ok_iff, decide_eq_true_eq, pure_ok_iff, u64_add_ge_self_iff]
  constructor
  · rintro ⟨_, _, ⟨hno, rfl⟩, rfl, rfl⟩; exact ⟨hno, rfl, u64_add_toNat_noWrap hno, rfl⟩
  · rintro ⟨hno, rfl, _, rfl⟩; exact ⟨(), s', ⟨hno, rfl⟩, rfl, rfl⟩

theorem checkedAdd64Err_err_iff (a b err e : UInt64) (s s' : SvmState) :
    checkedAdd64Err a b err s = .err e s' ↔ 2 ^ 64 ≤ a.toNat + b.toNat ∧ e = err ∧ s' = s := by
  unfold checkedAdd64Err
  by_cases h : a + b ≥ a
  · have hlt := (u64_add_ge_self_iff a b).mp h
    simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.require, SolanaM.pure, h, show ¬ 2 ^ 64 ≤ a.toNat + b.toNat by omega]
  · have hge : 2 ^ 64 ≤ a.toNat + b.toNat :=
      Classical.byContradiction fun hlt => h ((u64_add_ge_self_iff a b).mpr (by omega))
    simp only [Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.fail, h, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun hk => by cases hk; exact ⟨hge, rfl, rfl⟩, fun ⟨_, he, hs⟩ => by subst he; subst hs; rfl⟩

theorem checkedAdd64Err_succeeds (a b err : UInt64) (s : SvmState) (h : a.toNat + b.toNat < 2 ^ 64) :
    checkedAdd64Err a b err s = .ok (a + b) s :=
  (checkedAdd64Err_ok_iff a b err (a + b) s s).mpr ⟨h, rfl, u64_add_toNat_noWrap h, rfl⟩

theorem checkedSub64Err_pureM (a b : UInt64) (err : UInt64 := Err.insufficientFunds) :
    PureM (checkedSub64Err a b err) := PureM.checkedSub64 a b err
theorem checkedSub64Err_metaPres (a b : UInt64) (err : UInt64 := Err.insufficientFunds) :
    SvmMetaPres (checkedSub64Err a b err) := SvmMetaPres.csub a b err
theorem checkedSub64Err_cpiPres (a b : UInt64) (err : UInt64 := Err.insufficientFunds) :
    SvmCpiPres (checkedSub64Err a b err) := SvmCpiPres.csub a b err
theorem checkedSub64Err_memStackOr (a b err r : UInt64) (W : Ptr → Prop) {s s' : SvmState}
    (h : checkedSub64Err a b err s = .ok r s') : MemStackOr s s' W :=
  MemStackOr.of_pureM (checkedSub64Err_pureM a b err) W h
theorem checkedSub64Err_ok_iff (a b err r : UInt64) (s s' : SvmState) :
    checkedSub64Err a b err s = .ok r s' ↔
      b.toNat ≤ a.toNat ∧ r = a - b ∧ r.toNat = a.toNat - b.toNat ∧ s' = s := checkedSub64_ok_iff a b err r s s'
theorem checkedSub64Err_err_iff (a b err e : UInt64) (s s' : SvmState) :
    checkedSub64Err a b err s = .err e s' ↔ a.toNat < b.toNat ∧ e = err ∧ s' = s :=
  MathSpecs.checkedSub64_err_iff a b err e s s'
theorem checkedSub64Err_succeeds (a b err : UInt64) (s : SvmState) (h : b.toNat ≤ a.toNat) :
    checkedSub64Err a b err s = .ok (a - b) s := checkedSub64_succeeds a b err s h

theorem satSub64_toNat (a b : UInt64) : (satSub64 a b).toNat = a.toNat - b.toNat := by
  unfold satSub64
  by_cases h : a ≥ b
  · simp [h, u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mp h)]
  · have hn : ¬ b.toNat ≤ a.toNat := fun hle => h (UInt64.le_iff_toNat_le.mpr hle)
    have h0 : (0 : UInt64).toNat = 0 := rfl; simp [h, h0]; omega

theorem satSub64_add_min (a b : UInt64) : (satSub64 a b).toNat + min a.toNat b.toNat = a.toNat := by
  rw [satSub64_toNat]; omega
theorem satSub64_le_self (a b : UInt64) : (satSub64 a b).toNat ≤ a.toNat := by
  rw [satSub64_toNat]; exact Nat.sub_le _ _

theorem satAdd64_toNat (a b : UInt64) :
    (satAdd64 a b).toNat = min (2 ^ 64 - 1) (a.toNat + b.toNat) := by
  unfold satAdd64; dsimp only
  by_cases h : a + b ≥ a
  · have hlt := (u64_add_ge_self_iff a b).mp h; simp only [h, ↓reduceIte]; rw [u64_add_toNat_noWrap hlt]; omega
  · have hge : 2 ^ 64 ≤ a.toNat + b.toNat :=
      Classical.byContradiction fun hlt => h ((u64_add_ge_self_iff a b).mpr (by omega))
    simp only [h, ↓reduceIte]; rw [u64_max_toNat]; omega

theorem minU64_toNat (a b : UInt64) : (minU64 a b).toNat = min a.toNat b.toNat := by
  unfold minU64
  by_cases h : a ≤ b
  · simp [h, Nat.min_eq_left (UInt64.le_iff_toNat_le.mp h)]
  · have hn : ¬ a.toNat ≤ b.toNat := fun hle => h (UInt64.le_iff_toNat_le.mpr hle)
    simp [h, Nat.min_eq_right (by omega : b.toNat ≤ a.toNat)]

theorem maxU64_toNat (a b : UInt64) : (maxU64 a b).toNat = max a.toNat b.toNat := by
  unfold maxU64
  by_cases h : a ≥ b
  · simp [h, Nat.max_eq_left (UInt64.le_iff_toNat_le.mp h)]
  · have hn : ¬ b.toNat ≤ a.toNat := fun hle => h (UInt64.le_iff_toNat_le.mpr hle)
    simp [h, Nat.max_eq_right (by omega : a.toNat ≤ b.toNat)]

theorem minU64_le_left (a b : UInt64) : minU64 a b ≤ a := UInt64.le_iff_toNat_le.mpr (by rw [minU64_toNat]; exact Nat.min_le_left _ _)
theorem minU64_le_right (a b : UInt64) : minU64 a b ≤ b := UInt64.le_iff_toNat_le.mpr (by rw [minU64_toNat]; exact Nat.min_le_right _ _)
theorem maxU64_ge_left (a b : UInt64) : a ≤ maxU64 a b := UInt64.le_iff_toNat_le.mpr (by rw [maxU64_toNat]; exact Nat.le_max_left _ _)
theorem maxU64_ge_right (a b : UInt64) : b ≤ maxU64 a b := UInt64.le_iff_toNat_le.mpr (by rw [maxU64_toNat]; exact Nat.le_max_right _ _)

theorem requireLe64_pureM (a b : UInt64) (err : UInt64 := Err.invalidArgument) : PureM (requireLe64 a b err) := PureM.require _ _
theorem requireLt64_pureM (a b : UInt64) (err : UInt64 := Err.invalidArgument) : PureM (requireLt64 a b err) := PureM.require _ _
theorem requireNe64_pureM (a b : UInt64) (err : UInt64 := Err.invalidArgument) : PureM (requireNe64 a b err) := PureM.require _ _
theorem requirePos64_pureM (a : UInt64) (err : UInt64 := Err.invalidArgument) : PureM (requirePos64 a err) := PureM.require _ _
theorem requireLe64_metaPres (a b : UInt64) (err : UInt64 := Err.invalidArgument) : SvmMetaPres (requireLe64 a b err) := SvmMetaPres.require _ _
theorem requireLt64_metaPres (a b : UInt64) (err : UInt64 := Err.invalidArgument) : SvmMetaPres (requireLt64 a b err) := SvmMetaPres.require _ _
theorem requireNe64_metaPres (a b : UInt64) (err : UInt64 := Err.invalidArgument) : SvmMetaPres (requireNe64 a b err) := SvmMetaPres.require _ _
theorem requirePos64_metaPres (a : UInt64) (err : UInt64 := Err.invalidArgument) : SvmMetaPres (requirePos64 a err) := SvmMetaPres.require _ _
theorem requireLe64_cpiPres (a b : UInt64) (err : UInt64 := Err.invalidArgument) : SvmCpiPres (requireLe64 a b err) := SvmCpiPres.require _ _
theorem requireLt64_cpiPres (a b : UInt64) (err : UInt64 := Err.invalidArgument) : SvmCpiPres (requireLt64 a b err) := SvmCpiPres.require _ _
theorem requireNe64_cpiPres (a b : UInt64) (err : UInt64 := Err.invalidArgument) : SvmCpiPres (requireNe64 a b err) := SvmCpiPres.require _ _
theorem requirePos64_cpiPres (a : UInt64) (err : UInt64 := Err.invalidArgument) : SvmCpiPres (requirePos64 a err) := SvmCpiPres.require _ _
theorem requireLe64_memStackOr (a b err : UInt64) (W : Ptr → Prop) {u : Unit} {s s' : SvmState}
    (h : requireLe64 a b err s = .ok u s') : MemStackOr s s' W := MemStackOr.of_pureM (requireLe64_pureM a b err) W h
theorem requireLt64_memStackOr (a b err : UInt64) (W : Ptr → Prop) {u : Unit} {s s' : SvmState}
    (h : requireLt64 a b err s = .ok u s') : MemStackOr s s' W := MemStackOr.of_pureM (requireLt64_pureM a b err) W h
theorem requireNe64_memStackOr (a b err : UInt64) (W : Ptr → Prop) {u : Unit} {s s' : SvmState}
    (h : requireNe64 a b err s = .ok u s') : MemStackOr s s' W := MemStackOr.of_pureM (requireNe64_pureM a b err) W h
theorem requirePos64_memStackOr (a err : UInt64) (W : Ptr → Prop) {u : Unit} {s s' : SvmState}
    (h : requirePos64 a err s = .ok u s') : MemStackOr s s' W := MemStackOr.of_pureM (requirePos64_pureM a err) W h

theorem requireLe64_ok_iff (a b err : UInt64) (u : Unit) (s s' : SvmState) :
    requireLe64 a b err s = .ok u s' ↔ a.toNat ≤ b.toNat ∧ s' = s := by
  unfold requireLe64; rw [require_ok_iff, decide_eq_true_eq, UInt64.le_iff_toNat_le]
theorem requireLt64_ok_iff (a b err : UInt64) (u : Unit) (s s' : SvmState) :
    requireLt64 a b err s = .ok u s' ↔ a.toNat < b.toNat ∧ s' = s := by
  unfold requireLt64; rw [require_ok_iff, decide_eq_true_eq, UInt64.lt_iff_toNat_lt]
theorem requireNe64_ok_iff (a b err : UInt64) (u : Unit) (s s' : SvmState) :
    requireNe64 a b err s = .ok u s' ↔ a ≠ b ∧ s' = s := by
  unfold requireNe64; rw [require_ok_iff, bne_iff_ne]
theorem requirePos64_ok_iff (a err : UInt64) (u : Unit) (s s' : SvmState) :
    requirePos64 a err s = .ok u s' ↔ 0 < a.toNat ∧ s' = s := by
  unfold requirePos64; rw [require_ok_iff, bne_iff_ne]
  exact ⟨fun ⟨hne, rfl⟩ => ⟨by have h0 : a.toNat ≠ 0 := fun hz => hne (UInt64.toNat_inj.mp hz); omega, rfl⟩,
         fun ⟨hpos, rfl⟩ => ⟨fun hz => by subst hz; exact Nat.lt_irrefl 0 hpos, rfl⟩⟩

/-! ### 2. Proportional `mulDiv` Floor / Ceil / Basis-Point (`bps`) Wrappers -/

/-- Standard basis-point denominator (`10000 = 100%`). -/
abbrev BPS_SCALE : UInt64 := 10000
/-- Zero-overhead 128-bit floor `⌊(a * b) / d⌋` wrapper. -/
@[inline] def mulDivFloor64 (a b d : UInt64) : SolanaM UInt64 := Math.mulDiv64 a b d
/-- Zero-overhead 128-bit ceiling `⌈(a * b) / d⌉` wrapper. -/
@[inline] def mulDivCeil64 (a b d : UInt64) : SolanaM UInt64 := Math.mulDiv64Ceil a b d
/-- Zero-overhead basis-point floor `⌊(amt * bps) / 10000⌋`. -/
@[inline] def bpsFloor64 (amt bps : UInt64) : SolanaM UInt64 := Math.mulDiv64 amt bps BPS_SCALE
/-- Zero-overhead basis-point ceiling `⌈(amt * bps) / 10000⌉`. -/
@[inline] def bpsCeil64 (amt bps : UInt64) : SolanaM UInt64 := Math.mulDiv64Ceil amt bps BPS_SCALE

theorem mulDivFloor64_metaPres (a b d : UInt64) : SvmMetaPres (mulDivFloor64 a b d) := SvmMetaPres.md a b d
theorem mulDivFloor64_cpiPres (a b d : UInt64) : SvmCpiPres (mulDivFloor64 a b d) := SvmCpiPres.md a b d
theorem mulDivFloor64_memStackOr (a b d q : UInt64) (W : Ptr → Prop) {s s' : SvmState}
    (hSp : StackRoom s 8) (h : mulDivFloor64 a b d s = .ok q s') : MemStackOr s s' W :=
  MemStackOr.of_stack_writes W (mulDiv64_full_spec a b d q s s' hSp h).2.2.2.2.2.1
theorem mulDivCeil64_metaPres (a b d : UInt64) : SvmMetaPres (mulDivCeil64 a b d) := SvmMetaPres.mdc a b d
theorem mulDivCeil64_cpiPres (a b d : UInt64) : SvmCpiPres (mulDivCeil64 a b d) := SvmCpiPres.mdc a b d
theorem mulDivCeil64_memStackOr (a b d q : UInt64) (W : Ptr → Prop) {s s' : SvmState}
    (hSp : StackRoom s 8) (h : mulDivCeil64 a b d s = .ok q s') : MemStackOr s s' W :=
  MemStackOr.of_stack_writes W (mulDiv64Ceil_full_spec a b d q s s' hSp h).2.2.2.2.2.2.1
theorem bpsFloor64_metaPres (amt bps : UInt64) : SvmMetaPres (bpsFloor64 amt bps) := SvmMetaPres.md amt bps BPS_SCALE
theorem bpsFloor64_cpiPres (amt bps : UInt64) : SvmCpiPres (bpsFloor64 amt bps) := SvmCpiPres.md amt bps BPS_SCALE
theorem bpsFloor64_memStackOr (amt bps q : UInt64) (W : Ptr → Prop) {s s' : SvmState}
    (hSp : StackRoom s 8) (h : bpsFloor64 amt bps s = .ok q s') : MemStackOr s s' W :=
  mulDivFloor64_memStackOr amt bps BPS_SCALE q W hSp h
theorem bpsCeil64_metaPres (amt bps : UInt64) : SvmMetaPres (bpsCeil64 amt bps) := SvmMetaPres.mdc amt bps BPS_SCALE
theorem bpsCeil64_cpiPres (amt bps : UInt64) : SvmCpiPres (bpsCeil64 amt bps) := SvmCpiPres.mdc amt bps BPS_SCALE
theorem bpsCeil64_memStackOr (amt bps q : UInt64) (W : Ptr → Prop) {s s' : SvmState}
    (hSp : StackRoom s 8) (h : bpsCeil64 amt bps s = .ok q s') : MemStackOr s s' W :=
  mulDivCeil64_memStackOr amt bps BPS_SCALE q W hSp h

theorem mulDivFloor64_ok_spec (a b d q : UInt64) (s s' : SvmState)
    (hSp : StackRoom s 8) (h : mulDivFloor64 a b d s = .ok q s') :
    0 < d.toNat ∧ q.toNat = a.toNat * b.toNat / d.toNat ∧ StackStep s s' 8 ∧
    memEqOutside s'.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) :=
  let hs := mulDiv64_full_spec a b d q s s' hSp h; ⟨hs.1, hs.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1⟩
theorem mulDivCeil64_ok_spec (a b d q : UInt64) (s s' : SvmState)
    (hSp : StackRoom s 8) (h : mulDivCeil64 a b d s = .ok q s') :
    0 < d.toNat ∧ q.toNat = (a.toNat * b.toNat + d.toNat - 1) / d.toNat ∧ StackStep s s' 8 ∧
    memEqOutside s'.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) :=
  let hs := mulDiv64Ceil_full_spec a b d q s s' hSp h; ⟨hs.1, hs.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1⟩
theorem mulDivFloor64_exists_ok_iff (a b d q : UInt64) (s : SvmState) (hSp : 8 ≤ s.stackSp.toNat) :
    (∃ s', mulDivFloor64 a b d s = .ok q s') ↔
      d ≠ 0 ∧ a.toNat * b.toNat / d.toNat < 2 ^ 64 ∧ q.toNat = a.toNat * b.toNat / d.toNat :=
  mulDiv64_exists_ok_iff a b d q s hSp
theorem mulDivCeil64_exists_ok_iff (a b d q : UInt64) (s : SvmState) (hSp : 8 ≤ s.stackSp.toNat) :
    (∃ s', mulDivCeil64 a b d s = .ok q s') ↔
      d ≠ 0 ∧ (a.toNat * b.toNat + d.toNat - 1) / d.toNat < 2 ^ 64 ∧
      q.toNat = (a.toNat * b.toNat + d.toNat - 1) / d.toNat := mulDiv64Ceil_exists_ok_iff a b d q s hSp
theorem mulDivFloor64_succeeds (a b d : UInt64) (s : SvmState)
    (hd : d ≠ 0) (hNoOv : a.toNat * b.toNat / d.toNat < 2 ^ 64) (hSp : StackRoom s 8) :
    ∃ q s', mulDivFloor64 a b d s = .ok q s' ∧ q.toNat = a.toNat * b.toNat / d.toNat :=
  let ⟨q, s', hOk, hEq, _⟩ := mulDiv64_succeeds_full a b d s hd hNoOv hSp; ⟨q, s', hOk, hEq⟩
theorem mulDivCeil64_succeeds (a b d : UInt64) (s : SvmState)
    (hd : d ≠ 0) (hNoOv : (a.toNat * b.toNat + d.toNat - 1) / d.toNat < 2 ^ 64) (hSp : StackRoom s 8) :
    ∃ q s', mulDivCeil64 a b d s = .ok q s' ∧ q.toNat = (a.toNat * b.toNat + d.toNat - 1) / d.toNat :=
  let ⟨q, s', hOk, hEq, _⟩ := mulDiv64Ceil_succeeds_full a b d s hd hNoOv hSp; ⟨q, s', hOk, hEq⟩

theorem bpsFloor64_ok_spec (amt bps q : UInt64) (s s' : SvmState)
    (hSp : StackRoom s 8) (h : bpsFloor64 amt bps s = .ok q s') :
    q.toNat = amt.toNat * bps.toNat / 10000 ∧ StackStep s s' 8 ∧
    memEqOutside s'.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) := by
  have hs := mulDivFloor64_ok_spec amt bps BPS_SCALE q s s' hSp h; rw [u64_bps_toNat] at hs; exact ⟨hs.2.1, hs.2.2.1, hs.2.2.2⟩
theorem bpsCeil64_ok_spec (amt bps q : UInt64) (s s' : SvmState)
    (hSp : StackRoom s 8) (h : bpsCeil64 amt bps s = .ok q s') :
    q.toNat = (amt.toNat * bps.toNat + 9999) / 10000 ∧ StackStep s s' 8 ∧
    memEqOutside s'.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) := by
  have hs := mulDivCeil64_ok_spec amt bps BPS_SCALE q s s' hSp h; rw [u64_bps_toNat] at hs
  exact ⟨by simpa using hs.2.1, hs.2.2.1, hs.2.2.2⟩

theorem bpsFloor64_succeeds_of_le_bps (amt bps : UInt64) (s : SvmState)
    (hBps : bps.toNat ≤ 10000) (hSp : StackRoom s 8) :
    ∃ q s', bpsFloor64 amt bps s = .ok q s' ∧ q.toNat = amt.toNat * bps.toNat / 10000 := by
  have hLe : amt.toNat * bps.toNat / BPS_SCALE.toNat ≤ amt.toNat := by
    rw [u64_bps_toNat]; exact floorMulDiv_le_left amt.toNat bps.toNat 10000 hBps
  have ⟨q, s', hOk, hEq⟩ := mulDivFloor64_succeeds amt bps BPS_SCALE s (by decide) (Nat.lt_of_le_of_lt hLe amt.toNat_lt) hSp
  rw [u64_bps_toNat] at hEq; exact ⟨q, s', hOk, hEq⟩

theorem bpsCeil64_succeeds_of_le_bps (amt bps : UInt64) (s : SvmState)
    (hBps : bps.toNat ≤ 10000) (hSp : StackRoom s 8) :
    ∃ q s', bpsCeil64 amt bps s = .ok q s' ∧ q.toNat = (amt.toNat * bps.toNat + 9999) / 10000 := by
  have hNum : amt.toNat * bps.toNat + 10000 - 1 < (amt.toNat + 1) * 10000 := by
    have hMul := Nat.mul_le_mul_left amt.toNat hBps; rw [Nat.add_mul, Nat.one_mul]; omega
  have hLe : (amt.toNat * bps.toNat + 10000 - 1) / 10000 ≤ amt.toNat := by
    have hLt := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm 10000]; exact hNum); omega
  have hNoOv : (amt.toNat * bps.toNat + BPS_SCALE.toNat - 1) / BPS_SCALE.toNat < 2 ^ 64 := by
    rw [u64_bps_toNat]; exact Nat.lt_of_le_of_lt hLe amt.toNat_lt
  have ⟨q, s', hOk, hEq⟩ := mulDivCeil64_succeeds amt bps BPS_SCALE s (by decide) hNoOv hSp
  rw [u64_bps_toNat] at hEq; exact ⟨q, s', hOk, by simpa using hEq⟩

theorem mulDivFloor64_le_mulDivCeil64 (a b d qF qC : UInt64) (s s1 s2 : SvmState) (hSp : 8 ≤ s.stackSp.toNat)
    (hF : mulDivFloor64 a b d s = .ok qF s1) (hC : mulDivCeil64 a b d s = .ok qC s2) :
    qF.toNat ≤ qC.toNat ∧ qC.toNat ≤ qF.toNat + 1 := mulDiv64_le_mulDiv64Ceil a b d qF qC s s1 s2 hSp hF hC
theorem bpsFloor64_le_bpsCeil64 (amt bps qF qC : UInt64) (s s1 s2 : SvmState) (hSp : 8 ≤ s.stackSp.toNat)
    (hF : bpsFloor64 amt bps s = .ok qF s1) (hC : bpsCeil64 amt bps s = .ok qC s2) :
    qF.toNat ≤ qC.toNat ∧ qC.toNat ≤ qF.toNat + 1 :=
  mulDivFloor64_le_mulDivCeil64 amt bps BPS_SCALE qF qC s s1 s2 hSp hF hC
theorem bpsFloor_le_bpsCeil_le_succ (amt bps : Nat) :
    amt * bps / 10000 ≤ (amt * bps + 9999) / 10000 ∧ (amt * bps + 9999) / 10000 ≤ amt * bps / 10000 + 1 := by
  simpa [floorMulDiv, ceilMulDiv, ceilDiv] using ceilMulDiv_sub_floorMulDiv_le_one amt bps 10000 (by decide)
theorem bpsFloor_mono {a1 a2 b1 b2 : Nat} (ha : a1 ≤ a2) (hb : b1 ≤ b2) :
    a1 * b1 / 10000 ≤ a2 * b2 / 10000 := Nat.div_le_div_right (Nat.mul_le_mul ha hb)
theorem bpsCeil_mono {a1 a2 b1 b2 : Nat} (ha : a1 ≤ a2) (hb : b1 ≤ b2) :
    (a1 * b1 + 9999) / 10000 ≤ (a2 * b2 + 9999) / 10000 :=
  Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul ha hb) 9999)
theorem bps_conservation_bounds (amt bps : Nat) (hBps : bps ≤ 10000) :
    amt * bps / 10000 + amt * (10000 - bps) / 10000 ≤ amt ∧
    amt ≤ (amt * bps + 9999) / 10000 + (amt * (10000 - bps) + 9999) / 10000 := by
  refine ⟨WaterfallAlgebra.bps_floor_complementary_bound amt bps hBps, ?_⟩
  have h1 := WaterfallAlgebra.bps_ceil_plus_floor_ge amt bps hBps
  have h2 := (bpsFloor_le_bpsCeil_le_succ amt (10000 - bps)).1; omega
theorem bpsFloor64_le_amt (amt bps q : UInt64) (s s' : SvmState)
    (hBps : bps.toNat ≤ 10000) (hSp : StackRoom s 8) (h : bpsFloor64 amt bps s = .ok q s') :
    q.toNat ≤ amt.toNat := by
  rw [(bpsFloor64_ok_spec amt bps q s s' hSp h).1]; exact floorMulDiv_le_left amt.toNat bps.toNat 10000 hBps

/-! ### 3. Biased Signed Index (`K_ZERO = 2^62`) & Clamped-Move Algebra -/

/-- Biased zero origin `K_ZERO = 2^62` for unsigned cumulative funding/ADL indices. -/
abbrev K_ZERO : UInt64 := 0x4000000000000000
/-- Canonical upper bound `K_MAX = 2^63` for biased indices `[0, 2^63]`. -/
abbrev K_MAX : UInt64 := 0x8000000000000000
theorem K_ZERO_toNat : K_ZERO.toNat = 2 ^ 62 := by decide
theorem K_MAX_toNat : K_MAX.toNat = 2 ^ 63 := by decide

/-- Overflow-safe clamped addition `min kMax (k + delta)` for biased indices. -/
@[inline] def kAddClamped64 (k delta : UInt64) (kMax : UInt64 := K_MAX) : UInt64 :=
  if k >= kMax then kMax else if delta >= kMax - k then kMax else k + delta
/-- Saturating subtraction `max 0 (k - delta)` for biased indices. -/
@[inline] def kSubClamped64 (k delta : UInt64) : UInt64 := satSub64 k delta
/-- Signed biased-index update `(isPos, delta) ↦ k ± delta` clamped to `[0, kMax]`. -/
@[inline] def kUpdate64 (k : UInt64) (isPos : Bool) (delta : UInt64) (kMax : UInt64 := K_MAX) :
    UInt64 := if isPos then kAddClamped64 k delta kMax else kSubClamped64 k delta
/-- Exact signed difference `(k ≥ entryK, |k - entryK|)` between two biased `UInt64` indices. -/
@[inline] def biasedDelta64 (k entryK : UInt64) : Bool × UInt64 :=
  if k >= entryK then (true, k - entryK) else (false, entryK - k)
/-- Pure `Nat` clamped price movement around `oldP` within `± ⌊oldP * maxBps / 10000⌋`. -/
def clampMoveNat (oldP newP maxBps : Nat) : Nat :=
  let maxDelta := (oldP * maxBps) / 10000; min (oldP + maxDelta) (max (oldP - maxDelta) newP)
/-- Zero-overhead 128-bit clamped price movement (`SolanaM UInt64`, 8 stack bytes max). -/
@[inline] def clampMove64 (oldP newP maxBps : UInt64) : SolanaM UInt64 := do
  let maxDelta ← Math.mulDiv64 oldP maxBps BPS_SCALE
  return minU64 (satAdd64 oldP maxDelta) (maxU64 (satSub64 oldP maxDelta) newP)

theorem kAddClamped64_toNat (k delta kMax : UInt64) :
    (kAddClamped64 k delta kMax).toNat = min kMax.toNat (k.toNat + delta.toNat) := by
  unfold kAddClamped64
  by_cases h1 : k ≥ kMax
  · have hle := UInt64.le_iff_toNat_le.mp h1; simp [h1]; omega
  · have hlt : k.toNat < kMax.toNat := by
      have hn : ¬ kMax.toNat ≤ k.toNat := fun hle => h1 (UInt64.le_iff_toNat_le.mpr hle); omega
    have hSub : (kMax - k).toNat = kMax.toNat - k.toNat := u64_sub_toNat_noWrap (Nat.le_of_lt hlt)
    by_cases h2 : delta ≥ kMax - k
    · have hle := UInt64.le_iff_toNat_le.mp h2; rw [hSub] at hle; simp [h1, h2]; omega
    · have hdLt : delta.toNat < kMax.toNat - k.toNat := by
        have hn : ¬ (kMax - k).toNat ≤ delta.toNat := fun hle => h2 (UInt64.le_iff_toNat_le.mpr hle); omega
      simp only [h1, h2, ↓reduceIte]; rw [u64_add_toNat_noWrap (Nat.lt_trans (by omega) kMax.toNat_lt)]; omega

theorem kAddClamped64_le_max (k delta kMax : UInt64) : (kAddClamped64 k delta kMax).toNat ≤ kMax.toNat := by
  rw [kAddClamped64_toNat]; exact Nat.min_le_left _ _
theorem kAddClamped64_exact_of_le (k delta kMax : UInt64) (h : k.toNat + delta.toNat ≤ kMax.toNat) :
    (kAddClamped64 k delta kMax).toNat = k.toNat + delta.toNat := by rw [kAddClamped64_toNat]; exact Nat.min_eq_right h
theorem kSubClamped64_toNat (k delta : UInt64) : (kSubClamped64 k delta).toNat = k.toNat - delta.toNat :=
  satSub64_toNat k delta
theorem kUpdate64_in_bounds (k : UInt64) (isPos : Bool) (delta kMax : UInt64)
    (hk : k.toNat ≤ kMax.toNat) : (kUpdate64 k isPos delta kMax).toNat ≤ kMax.toNat := by
  unfold kUpdate64; cases isPos
  · simp [kSubClamped64_toNat]; omega
  · simp [kAddClamped64_le_max]
theorem kUpdate64_noSat_add_sub_cancel (k delta kMax : UInt64) (h : k.toNat + delta.toNat ≤ kMax.toNat) :
    kSubClamped64 (kAddClamped64 k delta kMax) delta = k :=
  UInt64.toNat_inj.mp (by rw [kSubClamped64_toNat, kAddClamped64_exact_of_le k delta kMax h]; omega)
theorem kUpdate64_noSat_sub_add_cancel (k delta kMax : UInt64) (hk : k.toNat ≤ kMax.toNat) (hd : delta.toNat ≤ k.toNat) :
    kAddClamped64 (kSubClamped64 k delta) delta kMax = k :=
  UInt64.toNat_inj.mp (by rw [kAddClamped64_toNat, kSubClamped64_toNat]; omega)

theorem biasedDelta64_spec (k entryK : UInt64) :
    let res := biasedDelta64 k entryK
    res.2.toNat = natAbsDiff k.toNat entryK.toNat ∧ (res.1 = true ↔ entryK.toNat ≤ k.toNat) ∧
    (res.1 = true → k.toNat = entryK.toNat + res.2.toNat) ∧ (res.1 = false → entryK.toNat = k.toNat + res.2.toNat) := by
  unfold biasedDelta64 natAbsDiff
  by_cases h : k ≥ entryK
  · have hle := UInt64.le_iff_toNat_le.mp h; simp [h, hle, u64_sub_toNat_noWrap hle]
  · have hlt : k.toNat < entryK.toNat := by
      have hn : ¬ entryK.toNat ≤ k.toNat := fun hle => h (UInt64.le_iff_toNat_le.mpr hle); omega
    have hnGe : ¬ k.toNat ≥ entryK.toNat := by omega
    simp [h, hnGe, u64_sub_toNat_noWrap (Nat.le_of_lt hlt)]; omega

theorem biasedDelta64_kZero_add_sub (delta : UInt64) (hd : delta.toNat ≤ 2 ^ 62) :
    biasedDelta64 (kAddClamped64 K_ZERO delta K_MAX) K_ZERO = (true, delta) ∧
    biasedDelta64 K_ZERO (kSubClamped64 K_ZERO delta) = (true, delta) := by
  have h1 : (kAddClamped64 K_ZERO delta K_MAX).toNat = K_ZERO.toNat + delta.toNat :=
    kAddClamped64_exact_of_le K_ZERO delta K_MAX (by rw [K_ZERO_toNat, K_MAX_toNat]; omega)
  have h2 : (kSubClamped64 K_ZERO delta).toNat = K_ZERO.toNat - delta.toNat := kSubClamped64_toNat K_ZERO delta
  have hs1 := biasedDelta64_spec (kAddClamped64 K_ZERO delta K_MAX) K_ZERO
  have hs2 := biasedDelta64_spec K_ZERO (kSubClamped64 K_ZERO delta)
  rw [h1] at hs1; rw [h2] at hs2
  have hb1 : (biasedDelta64 (kAddClamped64 K_ZERO delta K_MAX) K_ZERO).1 = true := hs1.2.1.mpr (by omega)
  have hb2 : (biasedDelta64 K_ZERO (kSubClamped64 K_ZERO delta)).1 = true := hs2.2.1.mpr (by omega)
  have hm1 := hs1.2.2.1 hb1; have hm2 := hs2.2.2.1 hb2; have hk0 := K_ZERO_toNat
  exact ⟨Prod.ext hb1 (UInt64.toNat_inj.mp (by dsimp only; omega)),
         Prod.ext hb2 (UInt64.toNat_inj.mp (by dsimp only; omega))⟩

theorem clampMoveNat_absDiff_le (oldP newP maxBps : Nat) :
    natAbsDiff (clampMoveNat oldP newP maxBps) oldP ≤ oldP * maxBps / 10000 := by
  unfold clampMoveNat natAbsDiff; dsimp only; split <;> omega

theorem clampMove64_metaPres (oldP newP maxBps : UInt64) : SvmMetaPres (clampMove64 oldP newP maxBps) :=
  SvmMetaPres.bind (SvmMetaPres.md oldP maxBps BPS_SCALE) (fun _ => SvmMetaPres.pure _)
theorem clampMove64_cpiPres (oldP newP maxBps : UInt64) : SvmCpiPres (clampMove64 oldP newP maxBps) :=
  (clampMove64_metaPres oldP newP maxBps).to_cpiPres
theorem clampMove64_memStackOr (oldP newP maxBps q : UInt64) (W : Ptr → Prop) {s s' : SvmState}
    (hSp : StackRoom s 8) (h : clampMove64 oldP newP maxBps s = .ok q s') : MemStackOr s s' W := by
  unfold clampMove64 at h; rcases (bind_ok_iff ..).mp h with ⟨d, s1, hmd, hret⟩
  rcases (pure_ok_iff ..).mp hret with ⟨_, rfl⟩
  exact MemStackOr.of_stack_writes W (mulDiv64_full_spec oldP maxBps BPS_SCALE d s s' hSp hmd).2.2.2.2.2.1

theorem clampMove64_ok_spec (oldP newP maxBps q : UInt64) (s s' : SvmState)
    (hSp : StackRoom s 8) (h : clampMove64 oldP newP maxBps s = .ok q s') :
    let maxD := oldP.toNat * maxBps.toNat / 10000
    natAbsDiff q.toNat oldP.toNat ≤ maxD ∧ oldP.toNat - maxD ≤ q.toNat ∧ q.toNat ≤ oldP.toNat + maxD ∧
    (oldP.toNat + maxD < 2 ^ 64 → q.toNat = clampMoveNat oldP.toNat newP.toNat maxBps.toNat) ∧
    StackStep s s' 8 ∧ memEqOutside s'.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) := by
  unfold clampMove64 at h; rcases (bind_ok_iff ..).mp h with ⟨d, s1, hmd, hret⟩
  rcases (pure_ok_iff ..).mp hret with ⟨rfl, rfl⟩
  have hSpec := mulDiv64_full_spec oldP maxBps BPS_SCALE d s s' hSp hmd
  have hd : d.toNat = oldP.toNat * maxBps.toNat / 10000 := by
    have hEq := hSpec.2.1; unfold floorMulDiv at hEq; rwa [u64_bps_toNat] at hEq
  have hqNat : (minU64 (satAdd64 oldP d) (maxU64 (satSub64 oldP d) newP)).toNat =
      min (min (2 ^ 64 - 1) (oldP.toNat + d.toNat)) (max (oldP.toNat - d.toNat) newP.toNat) := by
    rw [minU64_toNat, satAdd64_toNat, maxU64_toNat, satSub64_toNat]
  have hOldLt : oldP.toNat ≤ 2 ^ 64 - 1 := Nat.le_pred_of_lt oldP.toNat_lt
  have hLo : oldP.toNat - d.toNat ≤ (minU64 (satAdd64 oldP d) (maxU64 (satSub64 oldP d) newP)).toNat := by rw [hqNat]; omega
  have hHi : (minU64 (satAdd64 oldP d) (maxU64 (satSub64 oldP d) newP)).toNat ≤ oldP.toNat + d.toNat := by rw [hqNat]; omega
  refine ⟨?_, by rw [← hd]; exact hLo, by rw [← hd]; exact hHi, ?_, hSpec.2.2.2.2.1, hSpec.2.2.2.2.2.1⟩
  · unfold natAbsDiff; rw [← hd]; split <;> omega
  · intro hNoSat; rw [hqNat, hd]; unfold clampMoveNat; dsimp only; omega

theorem clampMove64_succeeds_of_le_bps (oldP newP maxBps : UInt64) (s : SvmState)
    (hBps : maxBps.toNat ≤ 10000) (hSp : StackRoom s 8) :
    ∃ q s', clampMove64 oldP newP maxBps s = .ok q s' ∧
      natAbsDiff q.toNat oldP.toNat ≤ oldP.toNat * maxBps.toNat / 10000 := by
  have ⟨d, s1, hmd, _⟩ := bpsFloor64_succeeds_of_le_bps oldP maxBps s hBps hSp
  let q := minU64 (satAdd64 oldP d) (maxU64 (satSub64 oldP d) newP)
  have hOk : clampMove64 oldP newP maxBps s = .ok q s1 := (bind_ok_iff ..).mpr ⟨d, s1, hmd, rfl⟩
  exact ⟨q, s1, hOk, (clampMove64_ok_spec oldP newP maxBps q s s1 hSp hOk).1⟩

/-! ### 4. Waterfall & Multi-Bucket Conservation Step Helpers -/

/-- Exact 2-bucket transfer conservation: `(a - d) + (b + d) = a + b` when `d ≤ a`. -/
theorem two_bucket_transfer (a b d : Nat) (h : d ≤ a) : (a - d) + (b + d) = a + b := by omega
/-- Exact 3-bucket transfer conservation. -/
theorem three_bucket_transfer (a b c d1 d2 : Nat) (h1 : d1 ≤ a) (h2 : d2 ≤ b) :
    (a - d1) + (b - d2) + (c + d1 + d2) = a + b + c := by omega
/-- Exact 5-bucket single-transfer conservation. -/
theorem five_bucket_transfer (a b c d e x : Nat) (hx : x ≤ a) :
    (a - x) + (b + x) + c + d + e = a + b + c + d + e := by omega

/-- Two-tier waterfall pay (`p1 = min debt b1`, `p2 = min (debt - p1) b2`, `shortfall = debt - p1 - p2`):
    proves `p1 + p2 + shortfall = debt`, bucket bounds, conservation, and cascade order. -/
theorem waterfall_two_tier_pay (debt b1 b2 : Nat) :
    let p1 := min debt b1; let p2 := min (debt - p1) b2; let shortfall := debt - p1 - p2
    p1 + p2 + shortfall = debt ∧ p1 ≤ b1 ∧ p2 ≤ b2 ∧
    (b1 - p1) + (b2 - p2) + p1 + p2 = b1 + b2 ∧
    (0 < p2 → p1 = b1) ∧ (0 < shortfall → p1 = b1 ∧ p2 = b2) := by
  dsimp only
  have hp1 := Nat.min_le_left debt b1; have hb1 := Nat.min_le_right debt b1
  have hp2 := Nat.min_le_left (debt - min debt b1) b2; have hb2 := Nat.min_le_right (debt - min debt b1) b2
  refine ⟨by omega, hb1, hb2, by omega, ?_, ?_⟩
  · intro hp2Pos; by_cases hdb : debt ≤ b1
    · have : min debt b1 = debt := Nat.min_eq_left hdb; omega
    · exact Nat.min_eq_right (by omega)
  · intro hsfPos
    have h1 : b1 < debt := Classical.byContradiction fun hle => by have : min debt b1 = debt := Nat.min_eq_left (by omega); omega
    have h2 : b2 < debt - min debt b1 := Classical.byContradiction fun hle => by
      have : min (debt - min debt b1) b2 = debt - min debt b1 := Nat.min_eq_left (by omega); omega
    exact ⟨Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)⟩

/-- Three-tier waterfall pay conservation and strict cascade exclusivity. -/
theorem waterfall_three_tier_pay (debt b1 b2 b3 : Nat) :
    let p1 := min debt b1; let p2 := min (debt - p1) b2; let p3 := min (debt - p1 - p2) b3
    let shortfall := debt - p1 - p2 - p3
    p1 + p2 + p3 + shortfall = debt ∧ p1 ≤ b1 ∧ p2 ≤ b2 ∧ p3 ≤ b3 ∧
    (b1 - p1) + (b2 - p2) + (b3 - p3) + p1 + p2 + p3 = b1 + b2 + b3 ∧
    (0 < p2 → p1 = b1) ∧ (0 < p3 → p1 = b1 ∧ p2 = b2) ∧ (0 < shortfall → p1 = b1 ∧ p2 = b2 ∧ p3 = b3) := by
  dsimp only; have w12 := waterfall_two_tier_pay debt b1 b2; have w23 := waterfall_two_tier_pay (debt - min debt b1) b2 b3; omega

/-- Lift a 2-bucket internal transfer into `BucketConserved`. -/
theorem BucketConserved.two_bucket_rebalance {a b d V T : Nat} {rest : List Nat}
    (hPre : BucketConserved (a :: b :: rest) V T) (hd : d ≤ a) :
    BucketConserved ((a - d) :: (b + d) :: rest) V T := by
  apply BucketConserved.preserved_of_rebalance hPre _ rfl (Nat.le_refl T); simp only [listSum]; omega

/-! ### 5. Pure-Kernel Smoke Test -/

section SmokeTest
private def smokeState : SvmState := { mem := fun _ => 0 }
private theorem smoke_stackRoom : StackRoom smokeState 8 := by unfold StackRoom smokeState; decide

private theorem smoke_all :
    checkedAdd64Err 10 25 (Err.custom 7) smokeState = .ok 35 smokeState ∧
    checkedSub64Err 25 10 (Err.custom 8) smokeState = .ok 15 smokeState ∧
    requireLe64 10 25 (Err.custom 9) smokeState = .ok () smokeState ∧
    satSub64 10 25 = 0 ∧ minU64 10 25 = 10 ∧ maxU64 10 25 = 25 ∧
    (∃ q s', bpsFloor64 100000 250 smokeState = .ok q s' ∧ q.toNat = 2500) ∧
    (∃ q s', bpsCeil64 100001 250 smokeState = .ok q s' ∧ q.toNat = 2501) ∧
    (∃ q s', clampMove64 10000 12000 500 smokeState = .ok q s' ∧ natAbsDiff q.toNat 10000 ≤ 500) ∧
    biasedDelta64 (kAddClamped64 K_ZERO 123 K_MAX) K_ZERO = (true, 123) ∧
    (let p1 := min 100 40; let p2 := min (100 - p1) 35; let sf := 100 - p1 - p2
     p1 + p2 + sf = 100 ∧ p1 = 40 ∧ p2 = 35 ∧ sf = 25) :=
  ⟨checkedAdd64Err_succeeds 10 25 (Err.custom 7) smokeState (by decide),
   checkedSub64Err_succeeds 25 10 (Err.custom 8) smokeState (by decide),
   (requireLe64_ok_iff 10 25 (Err.custom 9) () smokeState smokeState).mpr ⟨by decide, rfl⟩,
   rfl, rfl, rfl,
   bpsFloor64_succeeds_of_le_bps 100000 250 smokeState (by decide) smoke_stackRoom,
   by simpa using bpsCeil64_succeeds_of_le_bps 100001 250 smokeState (by decide) smoke_stackRoom,
   clampMove64_succeeds_of_le_bps 10000 12000 500 smokeState (by decide) smoke_stackRoom,
   (biasedDelta64_kZero_add_sub 123 (by decide)).1, by decide⟩
end SmokeTest

end LeanSVM.Verify
