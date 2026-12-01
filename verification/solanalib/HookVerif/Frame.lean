/-
  HookVerif.Frame
  Monad and memory-frame lemmas for lean-svm's `SolanaM` / `SvmState`.

  * `NoWrite m`   : every outcome of `m` (ok or err) leaves the state unchanged.
  * `StackW n m`  : on `ok`, `m` lowers `stackSp` by exactly `n` and writes only inside the
                    stack window `[STACK_LO, STACK_HI)` (when entered with enough stack).
  * `Agree s t`   : `s` and `t` have the same bytes at every address outside the stack window.

  No `bv_decide`, no `native_decide`: every lemma here is kernel-checked from `propext`,
  `Classical.choice` and `Quot.sound` only (see `HookVerif/Audit.lean`).
-/
import LeanSVM

namespace HookVerif

open LeanSVM

/-! ### The stack window -/

/-- Bottom of the sBPF stack region (`MM_STACK_START = 0x200000000`). -/
abbrev STACK_LO : Nat := 0x200000000
/-- `SvmState.stackSp` at program entry (one 4 KiB frame). -/
abbrev STACK_HI : Nat := 0x200001000

/-- Outside the stack window. -/
def OffStack (a : UInt64) : Prop := a.toNat < STACK_LO ∨ STACK_HI ≤ a.toNat

/-- `omega` after unfolding the stack-window constants. -/
macro "somega" : tactic =>
  `(tactic| ((try simp only [STACK_LO, STACK_HI, OffStack, UInt64.reduceToNat] at *) <;> omega))

/-- `t` agrees with `s` on every byte outside the stack window. -/
def Agree (s t : SvmState) : Prop := ∀ a, OffStack a → t.mem a = s.mem a

theorem Agree.refl (s : SvmState) : Agree s s := fun _ _ => rfl

theorem Agree.trans {s t u : SvmState} (h1 : Agree s t) (h2 : Agree t u) : Agree s u :=
  fun a ha => (h2 a ha).trans (h1 a ha)

/-! ### `UInt64` arithmetic in `Nat` -/

theorem toNat_add_of_lt (a b : UInt64) (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]

theorem toNat_sub_of_le' (a b : UInt64) (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat :=
  UInt64.toNat_sub_of_le a b (UInt64.le_iff_toNat_le.mpr h)

theorem toNat_ofNat_lit (n : Nat) (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n := by
  simp [Nat.mod_eq_of_lt h]

/-- `a ≠ b` from different `toNat`s. -/
theorem ne_of_toNat_ne {a b : UInt64} (h : a.toNat ≠ b.toNat) : a ≠ b :=
  fun e => h (congrArg UInt64.toNat e)

/-! ### Single writes -/

theorem mem_writeU8_ne (s : SvmState) (p a : UInt64) (v : UInt8) (h : a ≠ p) :
    (s.writeU8 p v).mem a = s.mem a := by
  simp [SvmState.writeU8, h]

/-- Discharge `a ≠ p + c₁ + c₂ …` from `Nat` bounds (no wrap-around). -/
macro "addr_ne" : tactic =>
  `(tactic| (apply ne_of_toNat_ne
             (try simp only [UInt64.toNat_add, UInt64.reduceToNat, Nat.reducePow]) <;> omega))

theorem mem_writeU64_off (s : SvmState) (p a v : UInt64)
    (hp : p.toNat + 8 ≤ 2 ^ 64) (ha : a.toNat < p.toNat ∨ p.toNat + 8 ≤ a.toNat) :
    (s.writeU64 p v).mem a = s.mem a := by
  have e0 : a ≠ p := by addr_ne
  have e1 : a ≠ p + 1 := by addr_ne
  have e2 : a ≠ p + 2 := by addr_ne
  have e3 : a ≠ p + 2 + 1 := by addr_ne
  have e4 : a ≠ p + 4 := by addr_ne
  have e5 : a ≠ p + 4 + 1 := by addr_ne
  have e6 : a ≠ p + 4 + 2 := by addr_ne
  have e7 : a ≠ p + 4 + 2 + 1 := by addr_ne
  unfold SvmState.writeU64 SvmState.writeU32 SvmState.writeU16 SvmState.writeU8
  simp [e0, e1, e2, e3, e4, e5, e6, e7]

theorem mem_writeU32_off (s : SvmState) (p a : UInt64) (v : UInt32)
    (hp : p.toNat + 8 ≤ 2 ^ 64) (ha : a.toNat < p.toNat ∨ p.toNat + 4 ≤ a.toNat) :
    (s.writeU32 p v).mem a = s.mem a := by
  have e0 : a ≠ p := by addr_ne
  have e1 : a ≠ p + 1 := by addr_ne
  have e2 : a ≠ p + 2 := by addr_ne
  have e3 : a ≠ p + 2 + 1 := by addr_ne
  unfold SvmState.writeU32 SvmState.writeU16 SvmState.writeU8
  simp [e0, e1, e2, e3]

theorem mem_writeU16_off (s : SvmState) (p a : UInt64) (v : UInt16)
    (hp : p.toNat + 8 ≤ 2 ^ 64) (ha : a.toNat < p.toNat ∨ p.toNat + 2 ≤ a.toNat) :
    (s.writeU16 p v).mem a = s.mem a := by
  have e0 : a ≠ p := by addr_ne
  have e1 : a ≠ p + 1 := by addr_ne
  unfold SvmState.writeU16 SvmState.writeU8
  simp [e0, e1]

theorem mem_writeU8_off (s : SvmState) (p a : UInt64) (v : UInt8)
    (ha : a.toNat < p.toNat ∨ p.toNat + 1 ≤ a.toNat) :
    (s.writeU8 p v).mem a = s.mem a :=
  mem_writeU8_ne s p a v (ne_of_toNat_ne (by omega))

/-- A write of `w ≤ 8` bytes at `p` that lies inside the stack window agrees off-stack. -/
theorem agree_of_write {s t : SvmState} (p : UInt64) (w : Nat)
    (hin : STACK_LO ≤ p.toNat ∧ p.toNat + w ≤ STACK_HI)
    (hmem : ∀ a, (a.toNat < p.toNat ∨ p.toNat + w ≤ a.toNat) → t.mem a = s.mem a) :
    Agree s t := by
  intro a ha
  apply hmem
  somega

theorem agree_writeU64 (s : SvmState) (p v : UInt64)
    (hin : STACK_LO ≤ p.toNat ∧ p.toNat + 8 ≤ STACK_HI) : Agree s (s.writeU64 p v) :=
  agree_of_write p 8 hin (fun a ha => mem_writeU64_off s p a v (by somega) ha)

theorem agree_writeU32 (s : SvmState) (p : UInt64) (v : UInt32)
    (hin : STACK_LO ≤ p.toNat ∧ p.toNat + 8 ≤ STACK_HI) : Agree s (s.writeU32 p v) :=
  agree_of_write p 4 ⟨hin.1, by somega⟩ (fun a ha => mem_writeU32_off s p a v (by somega) ha)

theorem agree_writeU16 (s : SvmState) (p : UInt64) (v : UInt16)
    (hin : STACK_LO ≤ p.toNat ∧ p.toNat + 8 ≤ STACK_HI) : Agree s (s.writeU16 p v) :=
  agree_of_write p 2 ⟨hin.1, by somega⟩ (fun a ha => mem_writeU16_off s p a v (by somega) ha)

theorem agree_writeU8 (s : SvmState) (p : UInt64) (v : UInt8)
    (hin : STACK_LO ≤ p.toNat ∧ p.toNat + 1 ≤ STACK_HI) : Agree s (s.writeU8 p v) :=
  agree_of_write p 1 hin (fun a ha => mem_writeU8_off s p a v ha)

theorem agree_writeBytes (s : SvmState) (p : UInt64) (bs : List UInt8)
    (hin : STACK_LO ≤ p.toNat ∧ p.toNat + bs.length ≤ STACK_HI) : Agree s (s.writeBytes p bs) :=
  agree_of_write p bs.length hin
    (fun a ha => SvmState.writeBytes_mem_outside s p bs a (by somega) ha)

/-! ### Monad steps -/

theorem bind_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s s' : SvmState} {b : β}
    (h : (m >>= f) s = .ok b s') : ∃ a s1, m s = .ok a s1 ∧ f a s1 = .ok b s' := by
  cases hm : m s with
  | err c st => simp [Bind.bind, SolanaM.bind, hm] at h
  | ok a s0 => exact ⟨a, s0, rfl, by simpa [Bind.bind, SolanaM.bind, hm] using h⟩

theorem bind_eq_of_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s s1 : SvmState} {a : α}
    (h : m s = .ok a s1) : (m >>= f) s = f a s1 := by
  simp [Bind.bind, SolanaM.bind, h]

theorem bind_eq_of_err {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s s1 : SvmState}
    {c : UInt64} (h : m s = .err c s1) : (m >>= f) s = .err c s1 := by
  simp [Bind.bind, SolanaM.bind, h]

theorem require_ok {c : Bool} {e : UInt64} {s s' : SvmState} {u : Unit}
    (h : SolanaM.require c e s = .ok u s') : c = true ∧ s' = s := by
  unfold SolanaM.require at h
  cases c
  · simp [SolanaM.fail] at h
  · simp [SolanaM.pure] at h
    exact ⟨rfl, h.symm⟩

theorem require_true (e : UInt64) (s : SvmState) :
    SolanaM.require true e s = .ok () s := rfl

theorem require_false (e : UInt64) (s : SvmState) :
    SolanaM.require false e s = .err e s := rfl

/-- Peel a `require` off the front of a successful computation. -/
theorem require_bind_ok {β : Type} {c : Bool} {e : UInt64} {f : Unit → SolanaM β}
    {s s' : SvmState} {b : β} (h : (SolanaM.require c e >>= f) s = .ok b s') :
    c = true ∧ f () s = .ok b s' := by
  obtain ⟨u, s1, h1, h2⟩ := bind_ok h
  obtain ⟨hc, rfl⟩ := require_ok h1
  exact ⟨hc, h2⟩

/-- A failed `require` short-circuits with its code and the current state. -/
theorem require_bind_false {β : Type} {e : UInt64} (f : Unit → SolanaM β) (s : SvmState) :
    (SolanaM.require false e >>= f) s = .err e s := rfl

/-! ### `NoWrite`: computations that never change the state -/

/-- Every outcome of `m` returns the input state unchanged. (A structure, so that `intro`
does not unfold it.) -/
structure NoWrite {α : Type} (m : SolanaM α) : Prop where
  prop : ∀ s, (∃ a, m s = .ok a s) ∨ (∃ c, m s = .err c s)

theorem NoWrite.ok {α : Type} {m : SolanaM α} (hm : NoWrite m) {s t : SvmState} {a : α}
    (h : m s = .ok a t) : t = s := by
  rcases hm.prop s with ⟨a', h'⟩ | ⟨c, h'⟩ <;> rw [h'] at h <;> cases h; rfl

theorem NoWrite.err {α : Type} {m : SolanaM α} (hm : NoWrite m) {s t : SvmState} {c : UInt64}
    (h : m s = .err c t) : t = s := by
  rcases hm.prop s with ⟨a', h'⟩ | ⟨c', h'⟩ <;> rw [h'] at h <;> cases h; rfl

theorem NoWrite.pure {α : Type} (a : α) : NoWrite (Pure.pure a : SolanaM α) :=
  ⟨fun _ => Or.inl ⟨a, rfl⟩⟩

theorem NoWrite.bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : NoWrite m) (hf : ∀ a, NoWrite (f a)) : NoWrite (m >>= f) := by
  constructor
  intro s
  rcases hm.prop s with ⟨a, h⟩ | ⟨c, h⟩
  · rw [bind_eq_of_ok h]; exact (hf a).prop s
  · rw [bind_eq_of_err h]; exact Or.inr ⟨c, rfl⟩

theorem NoWrite.ite {α : Type} {c : Prop} [Decidable c] {m1 m2 : SolanaM α}
    (h1 : NoWrite m1) (h2 : NoWrite m2) : NoWrite (if c then m1 else m2) := by
  split <;> assumption

theorem NoWrite.dite {α : Type} {c : Prop} [Decidable c] {m1 : c → SolanaM α}
    {m2 : ¬ c → SolanaM α} (h1 : ∀ h, NoWrite (m1 h)) (h2 : ∀ h, NoWrite (m2 h)) :
    NoWrite (if h : c then m1 h else m2 h) := by
  split
  · exact h1 _
  · exact h2 _

theorem NoWrite.require (c : Bool) (e : UInt64) : NoWrite (SolanaM.require c e) := by
  constructor; intro s; cases c
  · exact Or.inr ⟨e, rfl⟩
  · exact Or.inl ⟨(), rfl⟩

theorem NoWrite.fail {α : Type} (e : UInt64) : NoWrite (SolanaM.fail e : SolanaM α) :=
  ⟨fun _ => Or.inr ⟨e, rfl⟩⟩

theorem NoWrite.loadU8 (p : Ptr) (o : UInt64) : NoWrite (loadU8 p o) := ⟨fun _ => Or.inl ⟨_, rfl⟩⟩
theorem NoWrite.loadU16 (p : Ptr) (o : UInt64) : NoWrite (loadU16 p o) :=
  ⟨fun _ => Or.inl ⟨_, rfl⟩⟩
theorem NoWrite.loadU32 (p : Ptr) (o : UInt64) : NoWrite (loadU32 p o) :=
  ⟨fun _ => Or.inl ⟨_, rfl⟩⟩
theorem NoWrite.loadU64 (p : Ptr) (o : UInt64) : NoWrite (loadU64 p o) :=
  ⟨fun _ => Or.inl ⟨_, rfl⟩⟩
theorem NoWrite.rawLoadU8 (p : Ptr) : NoWrite (rawLoadU8 p) := ⟨fun _ => Or.inl ⟨_, rfl⟩⟩
theorem NoWrite.rawLoadU16 (p : Ptr) : NoWrite (rawLoadU16 p) := ⟨fun _ => Or.inl ⟨_, rfl⟩⟩
theorem NoWrite.rawLoadU32 (p : Ptr) : NoWrite (rawLoadU32 p) := ⟨fun _ => Or.inl ⟨_, rfl⟩⟩
theorem NoWrite.rawLoadU64 (p : Ptr) : NoWrite (rawLoadU64 p) := ⟨fun _ => Or.inl ⟨_, rfl⟩⟩

/-! ### Reads agree when memory agrees -/

theorem readU8_congr {s t : SvmState} {a : UInt64} (h : t.mem a = s.mem a) :
    t.readU8 a = s.readU8 a := h

/-- Every byte of `[p, p + n)` is off-stack, without wrap-around. -/
def OffStackRange (p : UInt64) (n : Nat) : Prop :=
  STACK_HI ≤ p.toNat ∧ p.toNat + n ≤ 2 ^ 64

theorem OffStackRange.byte {p : UInt64} {n : Nat} (h : OffStackRange p n) (k : UInt64)
    (hk : k.toNat < n) : OffStack (p + k) := by
  right
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by unfold OffStackRange at h; omega)]
  unfold OffStackRange at h
  omega

theorem OffStackRange.byte0 {p : UInt64} {n : Nat} (h : OffStackRange p n) (_hn : 0 < n) :
    OffStack p := by
  right; exact h.1

theorem OffStackRange.mono {p : UInt64} {n m : Nat} (h : OffStackRange p n) (hm : m ≤ n) :
    OffStackRange p m := ⟨h.1, by have := h.2; omega⟩

/-- Sub-range `[p + o, p + o + m)` of an off-stack range `[p, p + n)`. -/
theorem OffStackRange.sub {p : UInt64} {n : Nat} (h : OffStackRange p n) (o : UInt64) (m : Nat)
    (hom : o.toNat + m ≤ n) (hm : 0 < m := by decide) : OffStackRange (p + o) m := by
  unfold OffStackRange at *
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  omega

theorem readU8_agree {s t : SvmState} (h : Agree s t) {p : UInt64} (hp : OffStackRange p 1) :
    t.readU8 p = s.readU8 p := h p (hp.byte0 (by decide))

theorem readU16_agree {s t : SvmState} (h : Agree s t) {p : UInt64} (hp : OffStackRange p 2) :
    t.readU16 p = s.readU16 p := by
  unfold SvmState.readU16
  rw [h p (hp.byte0 (by decide)), h _ (hp.byte 1 (by decide))]

theorem readU32_agree {s t : SvmState} (h : Agree s t) {p : UInt64} (hp : OffStackRange p 4) :
    t.readU32 p = s.readU32 p := by
  unfold SvmState.readU32
  rw [h p (hp.byte0 (by decide)), h _ (hp.byte 1 (by decide)), h _ (hp.byte 2 (by decide)),
    h _ (hp.byte 3 (by decide))]

theorem readU64_agree {s t : SvmState} (h : Agree s t) {p : UInt64} (hp : OffStackRange p 8) :
    t.readU64 p = s.readU64 p := by
  unfold SvmState.readU64
  rw [readU32_agree h (hp.mono (by decide)), readU32_agree h (hp.sub 4 4 (by decide))]

end HookVerif

namespace HookVerif

open LeanSVM

/-! ### `WritesIn lo hi m`: on `ok`, only bytes in `[lo, hi)` change and `stackSp` is kept -/

/-- Memory of `t` equals memory of `s` outside `[lo, hi)`. -/
def SameOutside (lo hi : Nat) (s t : SvmState) : Prop :=
  ∀ x : UInt64, (x.toNat < lo ∨ hi ≤ x.toNat) → t.mem x = s.mem x

theorem SameOutside.refl (lo hi : Nat) (s : SvmState) : SameOutside lo hi s s := fun _ _ => rfl

theorem SameOutside.trans {lo hi : Nat} {s t u : SvmState} (h1 : SameOutside lo hi s t)
    (h2 : SameOutside lo hi t u) : SameOutside lo hi s u :=
  fun x hx => (h2 x hx).trans (h1 x hx)

structure WritesIn {α : Type} (lo hi : Nat) (m : SolanaM α) : Prop where
  prop : ∀ s a t, m s = .ok a t → SameOutside lo hi s t ∧ t.stackSp = s.stackSp

theorem WritesIn.of_noWrite {α : Type} {lo hi : Nat} {m : SolanaM α} (h : NoWrite m) :
    WritesIn lo hi m :=
  ⟨fun _ _ _ hm => by cases h.ok hm; exact ⟨SameOutside.refl _ _ _, rfl⟩⟩

theorem WritesIn.bind {α β : Type} {lo hi : Nat} {m : SolanaM α} {f : α → SolanaM β}
    (hm : WritesIn lo hi m) (hf : ∀ a, WritesIn lo hi (f a)) : WritesIn lo hi (m >>= f) := by
  constructor
  intro s b t h
  obtain ⟨a, s1, h1, h2⟩ := bind_ok h
  obtain ⟨e1, p1⟩ := hm.prop _ _ _ h1
  obtain ⟨e2, p2⟩ := (hf a).prop _ _ _ h2
  exact ⟨e1.trans e2, p2.trans p1⟩

theorem WritesIn.ite {α : Type} {lo hi : Nat} {c : Prop} [Decidable c] {m1 m2 : SolanaM α}
    (h1 : WritesIn lo hi m1) (h2 : WritesIn lo hi m2) : WritesIn lo hi (if c then m1 else m2) := by
  split <;> assumption

theorem WritesIn.pure {α : Type} {lo hi : Nat} (a : α) : WritesIn lo hi (Pure.pure a : SolanaM α) :=
  .of_noWrite (NoWrite.pure a)

theorem WritesIn.require {lo hi : Nat} (c : Bool) (e : UInt64) :
    WritesIn lo hi (SolanaM.require c e) := .of_noWrite (NoWrite.require c e)

theorem WritesIn.loadU8 {lo hi : Nat} (p : Ptr) (o : UInt64) : WritesIn lo hi (loadU8 p o) :=
  .of_noWrite (NoWrite.loadU8 p o)
theorem WritesIn.loadU64 {lo hi : Nat} (p : Ptr) (o : UInt64) : WritesIn lo hi (loadU64 p o) :=
  .of_noWrite (NoWrite.loadU64 p o)

theorem WritesIn.storeU64 {lo hi : Nat} (p o v : UInt64)
    (h : lo ≤ (p + o).toNat ∧ (p + o).toNat + 8 ≤ hi) (hhi : hi ≤ 2 ^ 64) :
    WritesIn lo hi (storeU64 p o v) := by
  constructor
  intro s a t hm
  cases hm
  refine ⟨fun x hx => mem_writeU64_off s (p + o) x v (by omega) (by omega), rfl⟩

theorem WritesIn.storeU32 {lo hi : Nat} (p o : UInt64) (v : UInt32)
    (h : lo ≤ (p + o).toNat ∧ (p + o).toNat + 8 ≤ hi) (hhi : hi ≤ 2 ^ 64) :
    WritesIn lo hi (storeU32 p o v) := by
  constructor
  intro s a t hm
  cases hm
  refine ⟨fun x hx => mem_writeU32_off s (p + o) x v (by omega) (by omega), rfl⟩

theorem WritesIn.storeU16 {lo hi : Nat} (p o : UInt64) (v : UInt16)
    (h : lo ≤ (p + o).toNat ∧ (p + o).toNat + 8 ≤ hi) (hhi : hi ≤ 2 ^ 64) :
    WritesIn lo hi (storeU16 p o v) := by
  constructor
  intro s a t hm
  cases hm
  refine ⟨fun x hx => mem_writeU16_off s (p + o) x v (by omega) (by omega), rfl⟩

theorem WritesIn.storeU8 {lo hi : Nat} (p o : UInt64) (v : UInt8)
    (h : lo ≤ (p + o).toNat ∧ (p + o).toNat + 1 ≤ hi) :
    WritesIn lo hi (storeU8 p o v) := by
  constructor
  intro s a t hm
  cases hm
  refine ⟨fun x hx => mem_writeU8_off s (p + o) x v (by omega), rfl⟩

theorem WritesIn.sha256 {lo hi : Nat} (v l out : UInt64)
    (h : lo ≤ out.toNat ∧ out.toNat + 32 ≤ hi) (hhi : hi ≤ 2 ^ 64) :
    WritesIn lo hi (LeanSVM.sha256 v l out) := by
  constructor
  intro s a t hm
  unfold LeanSVM.sha256 sysSha256 at hm
  split at hm
  · cases hm; exact ⟨SameOutside.refl _ _ _, rfl⟩
  · cases hm
    refine ⟨fun x hx => SvmState.writeBytes_mem_outside s out _ x ?_ ?_, rfl⟩
    · rw [Sha256.hash_length]; omega
    · rw [Sha256.hash_length]; omega

theorem WritesIn.mono {α : Type} {lo hi lo' hi' : Nat} {m : SolanaM α} (h : WritesIn lo hi m)
    (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : WritesIn lo' hi' m :=
  ⟨fun s a t hm => by
    obtain ⟨e, p⟩ := h.prop s a t hm
    exact ⟨fun x hx => e x (by omega), p⟩⟩

/-- `stackAlloc n >>= body`: when `body buf` writes only inside its fresh buffer
`[buf, buf + n')` (`n' ≤` the 8-aligned size), the whole step writes only inside
`[sp - aligned, sp)` and lowers `stackSp` by `aligned`. -/
theorem stackAlloc_bind_ok {β : Type} (n : UInt64) (f : Ptr → SolanaM β) (s t : SvmState) (b : β)
    (h : (stackAlloc n >>= f) s = .ok b t) :
    f (s.stackSp - ((n + 7) &&& 0xFFFFFFFFFFFFFFF8))
      { s with stackSp := s.stackSp - ((n + 7) &&& 0xFFFFFFFFFFFFFFF8) } = .ok b t := by
  simpa [Bind.bind, SolanaM.bind, stackAlloc, rawStackAlloc] using h

end HookVerif
