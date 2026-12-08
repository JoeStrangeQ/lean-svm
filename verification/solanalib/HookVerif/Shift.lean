/-
  HookVerif.Shift
  The validation-list writer at ANY address. `writeValidationList_shape*_exact` (in the hook
  source) prove the bytes at one fixed base. Memory is a function of a 64-bit address, so
  moving every address by `δ` (mod 2^64) commutes with every store: the writer at `d` is the
  writer at the fixed base, shifted by `d - specBase`. No alignment or wrap condition is needed.
-/
import HookVerif.Interface
import HookVerif.ChecksPda

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI LeanSVM.TransferHook Examples.TransferHook
open Solanalib.Specs.Core.Token.Hook (decodeValidation)

/-- The state `S` seen through addresses moved by `δ`. -/
def shiftS (δ : UInt64) (S : SvmState) : SvmState := { S with mem := fun x => S.mem (x - δ) }

theorem writeU8_shift (δ : UInt64) (S : SvmState) (a : UInt64) (v : UInt8) :
    (shiftS δ S).writeU8 a v = shiftS δ (S.writeU8 (a - δ) v) := by
  unfold shiftS SvmState.writeU8
  congr 1
  funext x
  by_cases h : x = a
  · subst h; simp
  · have h' : x - δ ≠ a - δ := by intro e; apply h; have := congrArg (· + δ) e; simpa using this
    simp [h, h']

theorem shift_shift (δ : UInt64) (S : SvmState) : shiftS δ (shiftS (0 - δ) S) = S := by
  unfold shiftS
  cases S
  simp

theorem readBytes_shift (δ : UInt64) (S : SvmState) :
    ∀ (a : UInt64) (n : Nat), (shiftS δ S).readBytes (a + δ) n = S.readBytes a n
  | _, 0 => rfl
  | a, n + 1 => by
    simp only [SvmState.readBytes, SvmState.readU8]
    rw [show a + δ + 1 = (a + 1) + δ by rw [UInt64.add_assoc, UInt64.add_comm δ 1,
      ← UInt64.add_assoc], readBytes_shift δ S (a + 1) n]
    simp [shiftS]

theorem add_add_sub (p δ c : UInt64) : p + (δ + c) - δ = p + c := by
  rw [UInt64.add_comm δ c, ← UInt64.add_assoc, UInt64.add_sub_cancel]

theorem add_sub' (p δ : UInt64) : p + δ - δ = p := UInt64.add_sub_cancel p δ

theorem rawStoreU8_eq (p : UInt64) (v : UInt8) (S : SvmState) :
    rawStoreU8 p v S = .ok () (S.writeU8 p v) := rfl
theorem rawStoreU16_eq (p : UInt64) (v : UInt16) (S : SvmState) :
    rawStoreU16 p v S = .ok () (S.writeU16 p v) := rfl
theorem rawStoreU32_eq (p : UInt64) (v : UInt32) (S : SvmState) :
    rawStoreU32 p v S = .ok () (S.writeU32 p v) := rfl
theorem rawStoreU64_eq (p : UInt64) (v : UInt64) (S : SvmState) :
    rawStoreU64 p v S = .ok () (S.writeU64 p v) := rfl

theorem rawStoreU8_bind {β : Type} (p : UInt64) (v : UInt8) (f : Unit → SolanaM β) (S : SvmState) :
    (rawStoreU8 p v >>= f) S = f () (S.writeU8 p v) := rfl
theorem rawStoreU16_bind {β : Type} (p : UInt64) (v : UInt16) (f : Unit → SolanaM β)
    (S : SvmState) : (rawStoreU16 p v >>= f) S = f () (S.writeU16 p v) := rfl
theorem rawStoreU32_bind {β : Type} (p : UInt64) (v : UInt32) (f : Unit → SolanaM β)
    (S : SvmState) : (rawStoreU32 p v >>= f) S = f () (S.writeU32 p v) := rfl
theorem rawStoreU64_bind {β : Type} (p : UInt64) (v : UInt64) (f : Unit → SolanaM β)
    (S : SvmState) : (rawStoreU64 p v >>= f) S = f () (S.writeU64 p v) := rfl

/-- Map the state of a step. -/
def mapSt {α : Type} (g : SvmState → SvmState) : SvmStep α → SvmStep α
  | .ok a s => .ok a (g s)
  | .err e s => .err e (g s)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- **The writer commutes with shifting**: writing at `p + δ` into a shifted state is the
shifted result of writing at `p`. -/
theorem writeValidationList_shift (p δ : UInt64) (shape : UInt8) (S : SvmState) :
    writeValidationList (p + δ) shape (shiftS δ S) =
      mapSt (shiftS δ) (writeValidationList p shape S) := by
  unfold writeValidationList writeMetaListHeader writeMetaSeeded seedLiteralHeader seedAccountKey
    seedAccountData metaEntry storeU8 storeU16 storeU32 storeU64
  by_cases hs : shape = 0
  · subst hs
    simp only [bind_assoc', rawStoreU8_bind, rawStoreU16_bind, rawStoreU32_bind,
      rawStoreU64_bind, rawStoreU8_eq, rawStoreU16_eq, rawStoreU32_eq, rawStoreU64_eq,
      SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, writeU8_shift, UInt64.add_assoc,
      UInt64.reduceAdd, UInt64.reduceMul, add_add_sub, add_sub', mapSt, bne_self_eq_false,
      Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true, Pure.pure, SolanaM.pure]
  · have hs' : (shape != 0) = true := by simpa using hs
    have hs'' : (shape == 0) = false := by simpa using hs
    simp only [bind_assoc', rawStoreU8_bind, rawStoreU16_bind, rawStoreU32_bind,
      rawStoreU64_bind, rawStoreU8_eq, rawStoreU16_eq, rawStoreU32_eq, rawStoreU64_eq,
      SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, writeU8_shift, UInt64.add_assoc,
      UInt64.reduceAdd, UInt64.reduceMul, add_add_sub, add_sub', mapSt, hs', hs'',
      Bool.false_eq_true, ite_false, ite_true, Pure.pure, SolanaM.pure]

/-- The fixed-base results in run form. -/
theorem writer_base (shape : UInt8) (hs : shape = 0 ∨ shape = 1) (s : SvmState) :
    ∃ t, writeValidationList specBase shape s = .ok () t ∧
      t.readBytes specBase (listSize shape).toNat = shapeBytes shape := by
  rcases hs with rfl | rfl
  · obtain ⟨h1, h2⟩ := writeValidationList_shape0_exact s
    unfold succeeds at h1
    unfold stateAfter at h2
    revert h1 h2
    cases writeValidationList specBase 0 s with
    | ok a t => intro _ h2; exact ⟨t, rfl, h2⟩
    | err e t => intro h1; cases h1
  · obtain ⟨h1, h2⟩ := writeValidationList_shape1_exact s
    unfold succeeds at h1
    unfold stateAfter at h2
    revert h1 h2
    cases writeValidationList specBase 1 s with
    | ok a t => intro _ h2; exact ⟨t, rfl, h2⟩
    | err e t => intro h1; cases h1

/-- **The validation-list writer at ANY address.** For every base `d`, every shape the program
uses and every (dirty) memory, `writeValidationList d shape` succeeds and leaves exactly the
interface bytes `shapeBytes shape` (51 or 121 bytes) at `d`. -/
theorem writeValidationList_any (d : UInt64) (shape : UInt8) (hs : shape = 0 ∨ shape = 1)
    (s : SvmState) :
    ∃ t, writeValidationList d shape s = .ok () t ∧
      t.readBytes d (listSize shape).toNat = shapeBytes shape := by
  obtain ⟨t0, h0, r0⟩ := writer_base shape hs (shiftS (0 - (d - specBase)) s)
  have hd : specBase + (d - specBase) = d := by
    rw [UInt64.add_comm]; exact UInt64.sub_add_cancel d specBase
  refine ⟨shiftS (d - specBase) t0, ?_, ?_⟩
  · have := writeValidationList_shift specBase (d - specBase) shape
      (shiftS (0 - (d - specBase)) s)
    rw [shift_shift, hd, h0] at this
    exact this
  · have e := readBytes_shift (d - specBase) t0 specBase (listSize shape).toNat
    rw [hd] at e
    rw [e, r0]

/-- The same, read by Solanalib: the bytes at `d` decode (spl-tlv-account-resolution admission,
Execute lookup) to the config meta, or to config + writable sender entry + receiver entry. -/
theorem writeValidationList_any_decodes (d : UInt64) (s : SvmState) :
    (∃ t, writeValidationList d 0 s = .ok () t ∧
      decodeValidation (t.readBytes d 51) = .ok [cfgMeta]) ∧
    (∃ t, writeValidationList d 1 s = .ok () t ∧
      decodeValidation (t.readBytes d 121) = .ok [cfgMeta, walletMeta 0 true, walletMeta 2 false]) := by
  obtain ⟨t0, h0, r0⟩ := writeValidationList_any d 0 (Or.inl rfl) s
  obtain ⟨t1, h1, r1⟩ := writeValidationList_any d 1 (Or.inr rfl) s
  exact ⟨⟨t0, h0, by rw [show (51 : Nat) = (listSize 0).toNat from rfl, r0]; exact shape0_decodes⟩,
    ⟨t1, h1, by rw [show (121 : Nat) = (listSize 1).toNat from rfl, r1]; exact shape1_decodes⟩⟩

end HookVerif
