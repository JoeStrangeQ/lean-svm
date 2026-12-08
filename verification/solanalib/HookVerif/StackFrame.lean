/-
  HookVerif.StackFrame
  Frame combinators that cover BOTH outcomes of a step (ok and err).
  * `StackOnly k m`: entered with `k` bytes of free stack, every outcome of `m` agrees with the
    entry state off the stack window; on `ok` the stack pointer went down by at most `k`.
  * `ErrStack k m`: the same, for the `err` outcome only (the `ok` side may write anywhere).
  Used for the memory-level failure frame of `Execute` (`HookVerif.ExecFrame`).
-/
import HookVerif.ErrFrame

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI LeanSVM.TransferHook Examples.TransferHook

/-- `k` bytes of stack are free below `stackSp`, and `stackSp` is in the window. -/
def StkIn (k : Nat) (s : SvmState) : Prop :=
  STACK_LO + k ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_HI

structure StackOnly {α : Type} (k : Nat) (m : SolanaM α) : Prop where
  ok : ∀ s a t, StkIn k s → m s = .ok a t →
    Agree s t ∧ s.stackSp.toNat - k ≤ t.stackSp.toNat ∧ t.stackSp.toNat ≤ s.stackSp.toNat
  err : ∀ s c t, StkIn k s → m s = .err c t → Agree s t

structure ErrStack {α : Type} (k : Nat) (m : SolanaM α) : Prop where
  err : ∀ s c t, StkIn k s → m s = .err c t → Agree s t

theorem StackOnly.of_noWrite {α : Type} {k : Nat} {m : SolanaM α} (h : NoWrite m) :
    StackOnly k m :=
  ⟨fun _ _ _ _ e => by cases h.ok e; exact ⟨Agree.refl _, by omega, Nat.le_refl _⟩,
   fun _ _ _ _ e => by cases h.err e; exact Agree.refl _⟩

theorem StackOnly.mono {α : Type} {k k' : Nat} {m : SolanaM α} (h : StackOnly k m)
    (hk : k ≤ k') : StackOnly k' m :=
  ⟨fun s a t hs e => by
    have := h.ok s a t ⟨by have := hs.1; omega, hs.2⟩ e; exact ⟨this.1, by omega, this.2.2⟩,
   fun s c t hs e => h.err s c t ⟨by have := hs.1; omega, hs.2⟩ e⟩

theorem StackOnly.bind {α β : Type} {k1 k2 : Nat} {m : SolanaM α} {f : α → SolanaM β}
    (hm : StackOnly k1 m) (hf : ∀ a, StackOnly k2 (f a)) : StackOnly (k1 + k2) (m >>= f) := by
  constructor
  · intro s b t hs h
    obtain ⟨a, s1, h1, h2⟩ := bind_ok h
    obtain ⟨g1, p1, q1⟩ := hm.ok s a s1 ⟨by have := hs.1; omega, hs.2⟩ h1
    obtain ⟨g2, p2, q2⟩ := (hf a).ok s1 b t ⟨by have := hs.1; omega, by have := hs.2; omega⟩ h2
    exact ⟨g1.trans g2, by omega, by omega⟩
  · intro s c t hs h
    cases h1 : m s with
    | ok a s1 =>
      rw [bind_eq_of_ok h1] at h
      obtain ⟨g1, p1, q1⟩ := hm.ok s a s1 ⟨by have := hs.1; omega, hs.2⟩ h1
      exact g1.trans ((hf a).err s1 c t ⟨by have := hs.1; omega, by have := hs.2; omega⟩ h)
    | err c1 s1 =>
      rw [bind_eq_of_err h1] at h; cases h
      exact hm.err s _ _ ⟨by have := hs.1; omega, hs.2⟩ h1

theorem StackOnly.bind0 {α β : Type} {k : Nat} {m : SolanaM α} {f : α → SolanaM β}
    (hm : StackOnly 0 m) (hf : ∀ a, StackOnly k (f a)) : StackOnly k (m >>= f) :=
  (StackOnly.bind hm hf).mono (by omega)

theorem StackOnly.bindK {α β : Type} {k1 k2 k : Nat} {m : SolanaM α} {f : α → SolanaM β}
    (hm : StackOnly k1 m) (hf : ∀ a, StackOnly k2 (f a)) (hk : k1 + k2 ≤ k) :
    StackOnly k (m >>= f) :=
  (StackOnly.bind hm hf).mono hk

theorem StackOnly.ite {α : Type} {k : Nat} {c : Prop} [Decidable c] {m1 m2 : SolanaM α}
    (h1 : StackOnly k m1) (h2 : StackOnly k m2) : StackOnly k (if c then m1 else m2) := by
  split <;> assumption

/-- A step that writes only inside the stack window and keeps `stackSp` on `ok`, and leaves the
state unchanged on `err`. -/
theorem StackOnly.of_writesIn {α : Type} {k : Nat} {m : SolanaM α}
    (hw : WritesIn STACK_LO STACK_HI m) (he : ErrKeeps m) : StackOnly k m :=
  ⟨fun s a t _ e => by
    obtain ⟨g, p⟩ := hw.prop s a t e
    rw [p]; exact ⟨fun x hx => g x hx, by omega, by omega⟩,
   fun s c t _ e => by cases he.prop s c t e; exact Agree.refl _⟩

theorem StackOnly.storeU64 {k : Nat} (p o v : UInt64)
    (h : STACK_LO ≤ (p + o).toNat ∧ (p + o).toNat + 8 ≤ STACK_HI) :
    StackOnly k (storeU64 p o v) :=
  .of_writesIn (WritesIn.storeU64 p o v h (by decide)) (.of_noFail (NoFail.storeU64 p o v))

theorem StackOnly.storeU8 {k : Nat} (p o : UInt64) (v : UInt8)
    (h : STACK_LO ≤ (p + o).toNat ∧ (p + o).toNat + 1 ≤ STACK_HI) :
    StackOnly k (storeU8 p o v) :=
  .of_writesIn (WritesIn.storeU8 p o v h) (.of_noFail (NoFail.storeU8 p o v))

/-- Upstream `sysSha256` aborts on bad arguments (it used to return `1`), so it is not `NoFail`;
an abort leaves the state unchanged. -/
theorem ErrKeeps.sha256 (v l out : UInt64) : ErrKeeps (LeanSVM.sha256 v l out) :=
  ⟨fun s c t h => by
    unfold LeanSVM.sha256 sysSha256 at h
    split at h
    · cases h; rfl
    · cases h⟩

theorem NoFail.tryFind (arr n prog out bump : UInt64) :
    NoFail (tryFindProgramAddress arr n prog out bump) :=
  ⟨fun s => by
    unfold tryFindProgramAddress sysTryFindProgramAddress
    split
    · exact ⟨_, _, rfl⟩
    · generalize decodeSignerSeedGroup s.mem arr n.toNat = d
      cases d with
      | none => exact ⟨_, _, rfl⟩
      | some sb =>
        simp only [tryFindPdaDecoded]
        generalize tryFindPda sb (s.readBytes prog 32) = r
        cases r with
        | none => exact ⟨_, _, rfl⟩
        | some p => obtain ⟨_, _⟩ := p; exact ⟨_, _, rfl⟩⟩

theorem StackOnly.sha256 {k : Nat} (v l out : UInt64)
    (h : STACK_LO ≤ out.toNat ∧ out.toNat + 32 ≤ STACK_HI) :
    StackOnly k (LeanSVM.sha256 v l out) :=
  .of_writesIn (WritesIn.sha256 v l out h (by decide)) (ErrKeeps.sha256 v l out)

theorem StackOnly.tryFind {k : Nat} (arr n prog out bump : UInt64)
    (h : STACK_LO ≤ out.toNat ∧ out.toNat + 32 ≤ STACK_HI)
    (hb : STACK_LO ≤ bump.toNat ∧ bump.toNat + 1 ≤ STACK_HI) :
    StackOnly k (tryFindProgramAddress arr n prog out bump) :=
  .of_writesIn (WritesIn.tryFind arr n prog out bump h hb (by decide))
    (.of_noFail (NoFail.tryFind arr n prog out bump))

/-- `stackAlloc n >>= f`: `f` gets a buffer `p` of `al` bytes inside the window, with `k` more
free bytes below it. -/
theorem StackOnly.alloc {β : Type} {k : Nat} (n : UInt64) (al : Nat) {f : Ptr → SolanaM β}
    (hal : ((n + 7) &&& 0xFFFFFFFFFFFFFFF8).toNat = al)
    (hf : ∀ p : UInt64, STACK_LO + k ≤ p.toNat → p.toNat + al ≤ STACK_HI → StackOnly k (f p)) :
    StackOnly (al + k) (stackAlloc n >>= f) := by
  have key : ∀ s : SvmState, (stackAlloc n >>= f) s =
      f (s.stackSp - ((n + 7) &&& 0xFFFFFFFFFFFFFFF8))
        { s with stackSp := s.stackSp - ((n + 7) &&& 0xFFFFFFFFFFFFFFF8) } := fun _ => rfl
  have hp : ∀ s : SvmState, StkIn (al + k) s →
      (s.stackSp - ((n + 7) &&& 0xFFFFFFFFFFFFFFF8)).toNat = s.stackSp.toNat - al := by
    intro s hs
    rw [toNat_sub_of_le' _ _ (by rw [hal]; have := hs.1; simp only [STACK_LO] at this; omega), hal]
  constructor
  · intro s b t hs h
    rw [key] at h
    have e := hp s hs
    obtain ⟨g, p1, p2⟩ := (hf _ (by rw [e]; have := hs.1; omega) (by rw [e]; have := hs.1; have := hs.2; omega)).ok
      _ b t ⟨by show _ ≤ (s.stackSp - _).toNat; rw [e]; have := hs.1; omega,
        by show (s.stackSp - _).toNat ≤ _; rw [e]; have := hs.2; omega⟩ h
    refine ⟨fun x hx => g x hx, ?_, ?_⟩
    · have : (s.stackSp - ((n + 7) &&& 0xFFFFFFFFFFFFFFF8)).toNat - k ≤ t.stackSp.toNat := p1
      omega
    · have : t.stackSp.toNat ≤ (s.stackSp - ((n + 7) &&& 0xFFFFFFFFFFFFFFF8)).toNat := p2
      omega
  · intro s c t hs h
    rw [key] at h
    have e := hp s hs
    exact fun x hx => (hf _ (by rw [e]; have := hs.1; omega) (by rw [e]; have := hs.1; have := hs.2; omega)).err
      _ c t ⟨by show _ ≤ (s.stackSp - _).toNat; rw [e]; have := hs.1; omega,
        by show (s.stackSp - _).toNat ≤ _; rw [e]; have := hs.2; omega⟩ h x hx

/-! ### `ErrStack` -/

theorem ErrStack.of_stackOnly {α : Type} {k : Nat} {m : SolanaM α} (h : StackOnly k m) :
    ErrStack k m := ⟨h.err⟩

theorem ErrStack.of_errKeeps {α : Type} {k : Nat} {m : SolanaM α} (h : ErrKeeps m) :
    ErrStack k m := ⟨fun s c t _ e => by cases h.prop s c t e; exact Agree.refl _⟩

theorem ErrStack.mono {α : Type} {k k' : Nat} {m : SolanaM α} (h : ErrStack k m)
    (hk : k ≤ k') : ErrStack k' m :=
  ⟨fun s c t hs e => h.err s c t ⟨by have := hs.1; omega, hs.2⟩ e⟩

theorem ErrStack.bindK {α β : Type} {k1 k2 k : Nat} {m : SolanaM α} {f : α → SolanaM β}
    (hm : StackOnly k1 m) (hf : ∀ a, ErrStack k2 (f a)) (hk : k1 + k2 ≤ k) :
    ErrStack k (m >>= f) := by
  constructor
  intro s c t hs h
  cases h1 : m s with
  | ok a s1 =>
    rw [bind_eq_of_ok h1] at h
    obtain ⟨g1, p1, q1⟩ := hm.ok s a s1 ⟨by have := hs.1; omega, hs.2⟩ h1
    exact g1.trans ((hf a).err s1 c t ⟨by have := hs.1; omega, by have := hs.2; omega⟩ h)
  | err c1 s1 =>
    rw [bind_eq_of_err h1] at h; cases h
    exact hm.err s _ _ ⟨by have := hs.1; omega, hs.2⟩ h1

theorem ErrStack.bindNW {α β : Type} {k : Nat} {m : SolanaM α} {f : α → SolanaM β}
    (hm : NoWrite m) (hf : ∀ a, ErrStack k (f a)) : ErrStack k (m >>= f) :=
  ErrStack.bindK (k1 := 0) (.of_noWrite hm) hf (by omega)

theorem ErrStack.ite {α : Type} {k : Nat} {c : Prop} [Decidable c] {m1 m2 : SolanaM α}
    (h1 : ErrStack k m1) (h2 : ErrStack k m2) : ErrStack k (if c then m1 else m2) := by
  split <;> assumption

theorem ErrStack.alloc {β : Type} {k K : Nat} (n : UInt64) (al : Nat) {f : Ptr → SolanaM β}
    (hal : ((n + 7) &&& 0xFFFFFFFFFFFFFFF8).toNat = al) (hk : al + k ≤ K)
    (hf : ∀ p : UInt64, STACK_LO + k ≤ p.toNat → p.toNat + al ≤ STACK_HI → ErrStack k (f p)) :
    ErrStack K (stackAlloc n >>= f) := by
  constructor
  intro s c t hs h
  have key : (stackAlloc n >>= f) s =
      f (s.stackSp - ((n + 7) &&& 0xFFFFFFFFFFFFFFF8))
        { s with stackSp := s.stackSp - ((n + 7) &&& 0xFFFFFFFFFFFFFFF8) } := rfl
  rw [key] at h
  have e : (s.stackSp - ((n + 7) &&& 0xFFFFFFFFFFFFFFF8)).toNat = s.stackSp.toNat - al := by
    rw [toNat_sub_of_le' _ _ (by rw [hal]; have := hs.1; simp only [STACK_LO] at this; omega), hal]
  exact fun x hx => (hf _ (by rw [e]; have := hs.1; omega) (by rw [e]; have := hs.1; have := hs.2; omega)).err
    _ c t ⟨by show _ ≤ (s.stackSp - _).toNat; rw [e]; have := hs.1; omega,
      by show (s.stackSp - _).toNat ≤ _; rw [e]; have := hs.2; omega⟩ h x hx

/-- Decompose a block of loads, checks and in-window stores into `StackOnly` leaves. -/
macro "stackonly" : tactic =>
  `(tactic| repeat' (first
    | intro _
    | with_reducible apply StackOnly.bind0
    | with_reducible apply StackOnly.ite
    | exact StackOnly.of_noWrite (NoWrite.require _ _)
    | exact StackOnly.of_noWrite (NoWrite.pure _)
    | exact StackOnly.of_noWrite (nw_pubkeyEq _ _)
    | exact StackOnly.of_noWrite (NoWrite.loadU8 _ _)
    | exact StackOnly.of_noWrite (NoWrite.loadU64 _ _)
    | with_reducible apply StackOnly.storeU64
    | with_reducible apply StackOnly.storeU8
    | with_reducible apply StackOnly.sha256
    | with_reducible apply StackOnly.tryFind))

end HookVerif
