/-
  Examples.NonScalarRegalloc  — guard-nonscalar branch

  A value like `Option`, `Except`, a struct or a tuple does not live in one
  register: it is a tag plus payload fields. Lowering (`LeanSVM/Compiler/Lower.lean`)
  used to give such a value only ONE register when it crossed a register boundary
  (a join point, an outlined `@[noinline]` helper, or `valToReg`). The extra slots
  were never written and read back as 0 — silent wrong code.

  This branch does NOT reallocate registers for wide values. It adds the minimal
  SOUND guard: at each boundary that assumes a value fits in one register, lowering
  now DETECTS a non-scalar value / type and raises a compile error naming the
  offending value, instead of emitting code that silently drops the payload.

  Two drivers:

  * `destructEntrypoint` (LIVE, must compile + lower): ordinary destructuring code.
    LCNF flattens the values to scalars before they reach a register boundary, so
    the guard does NOT fire and the program lowers to real `add`/`store`s.

  * `rejectEntrypoint` (MUST FAIL TO COMPILE): an `Option` value is passed to a
    `@[noinline]` helper (`useOpt`), so a non-scalar value crosses the outlined-call
    boundary. On the unfixed compiler the call passed only the Option's tag and the
    payload register was never set — `useOpt` read it back as 0 (silent wrong
    result). With the guard it now fails lowering with:

        compile error (...rejectEntrypoint): non-scalar value cannot be lowered to
        one register: constructor tag 1 carries a payload that would be lost: ...

    `rejectEntrypoint` is kept out of the `Examples.lean`/build wiring on purpose
    (the Lean module still type-checks; only `lake exe lean-svm build` on that decl
    errors). Demonstrate with:

        lake exe lean-svm build Examples.NonScalarRegalloc \
          Examples.NonScalarRegalloc.rejectEntrypoint  -o /tmp/x.so   # EXIT 1, error
        lake exe lean-svm build Examples.NonScalarRegalloc \
          Examples.NonScalarRegalloc.destructEntrypoint -o /tmp/ok.so # EXIT 0, lowers
-/
import LeanSVM

open LeanSVM

namespace Examples.NonScalarRegalloc

/-- `@[noinline]` keeps this a real outlined call, so its `Option` param genuinely
    crosses a register boundary (this is what the guard protects). -/
@[noinline] def useOpt (o : Option UInt64) : UInt64 :=
  match o with
  | none   => 77
  | some d => d + 100

/-- Ordinary code: value consumed in place, LCNF flattens to scalars. MUST lower. -/
@[inline] def destructSum (cond : Bool) (a b c d : UInt64) : UInt64 :=
  let (x, y) := if cond then (a, b) else (c, d)
  x + y

/-- Non-scalar `Option` into an outlined helper -> MUST be rejected by the guard. -/
def optIntoHelper (a b : UInt64) : UInt64 :=
  useOpt (if a != 0 then some b else none)

-- Reference results (Lean's evaluator). The compiled destructuring program agrees.
#guard destructSum true  10 20 30 40 == 30
#guard destructSum false 10 20 30 40 == 70
#guard optIntoHelper 1 5 == 105   -- `some 5` -> 5 + 100; was read as 0 (-> 100) unfixed
#guard optIntoHelper 0 5 == 77    -- `none`

/-- LIVE entrypoint: destructuring form only. Lowers to real stores. -/
def destructEntrypoint (input : Ptr) : SolanaM Unit := do
  let (outAcc, ix, progId) ← Input.parse1 input
  let writable ← AccountView.isWritable outAcc
  SolanaM.require writable Err.invalidAccountData
  let owned ← pubkeyEq (AccountView.ownerPtr outAcc) progId
  SolanaM.require owned Err.illegalOwner
  let dlen ← AccountView.dataLen outAcc
  SolanaM.require (dlen >= 8) Err.invalidAccountData
  SolanaM.require (ix.len >= 33) Err.invalidInstructionData
  let condB ← loadU8 ix.ptr 0
  let cond := condB != 0
  let a ← loadU64 ix.ptr 1
  let b ← loadU64 ix.ptr 9
  let c ← loadU64 ix.ptr 17
  let d ← loadU64 ix.ptr 25
  AccountView.writeDataU64 outAcc 0 (destructSum cond a b c d)

/-- MUST-NOT-COMPILE entrypoint: drives a non-scalar `Option` across an outlined call. -/
def rejectEntrypoint (input : Ptr) : SolanaM Unit := do
  let (outAcc, ix, progId) ← Input.parse1 input
  let owned ← pubkeyEq (AccountView.ownerPtr outAcc) progId
  SolanaM.require owned Err.illegalOwner
  SolanaM.require (ix.len >= 17) Err.invalidInstructionData
  let a ← loadU64 ix.ptr 1
  let b ← loadU64 ix.ptr 9
  AccountView.writeDataU64 outAcc 0 (optIntoHelper a b)

end Examples.NonScalarRegalloc
