/-
  LeanSVM.Verify.HygieneCheck
  **SDK-Level Build-Enforced Statement-Hygiene, Axiom, & Witness-Linkage Audit (`W9`)**:

  1. Audits EVERY theorem under `LeanSVM.Verify.` (including `HandlerFootprint`,
     `ProgramTrace`, `CryptoPda`, `CommitLift`, `InputCpiSpecs`, `MessageLayer`,
     `ProgramDataExec`, `ChainExt`, `World`, `Cpi`, `Layout`, `Footprint`, `Specs`,
     `Memory`, `Pure`, `ProRata`, `UpgradeAuth`, `DoStep`, `MathSpecs`, `SharePool`,
     `SplTokenSpecs`, `ChainLiveness`), failing the build if ANY theorem has an
     unused/unconstrained existential binder or uses any axiom outside
     `[propext, Classical.choice, Quot.sound]`.
  2. Self-tests `auditRecordLinkage`, `auditRecordLinkageMulti`, and
     `auditWitnessStructures` on both complete and intentionally-missing-field
     witness structures to prove zero false positives and guaranteed detection.
-/
import LeanSVM.Verify
import LeanSVM.Verify.Hygiene

namespace LeanSVM.Verify.HygieneCheck

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.")

end LeanSVM.Verify.HygieneCheck

namespace LeanSVM.Verify.HygieneSelfTest

private structure SampleSettleRecord where
  rawB      : Nat
  entryK    : Nat
  kSide     : Nat
  loss      : Nat
  shortfall : Nat

private def SampleSettleRecord.validComplete (r : SampleSettleRecord) : Prop :=
  r.loss = r.rawB * (r.kSide - r.entryK) ∧ r.shortfall ≤ r.loss

private def SampleSettleRecord.validMissingEntryK (r : SampleSettleRecord) : Prop :=
  r.loss = r.rawB * r.kSide ∧ r.shortfall ≤ r.loss

private def SampleSettleRecord.linkPartA (r : SampleSettleRecord) : Prop :=
  r.loss = r.rawB * r.kSide

private def SampleSettleRecord.linkPartB (r : SampleSettleRecord) : Prop :=
  r.shortfall ≤ r.entryK

private def SampleSettleRecord.validDestructured (r : SampleSettleRecord) : Prop :=
  let ⟨rawB, _entryK, kSide, loss, shortfall⟩ := r
  loss = rawB * kSide ∧ shortfall ≤ loss

private theorem sample_complete_witness (n : Nat) :
    ∃ r : SampleSettleRecord, r.validComplete ∧ r.rawB = n :=
  ⟨⟨n, 0, 0, 0, 0⟩, by simp [SampleSettleRecord.validComplete], rfl⟩

private theorem sample_list_witness (n : Nat) :
    ∃ rs : List SampleSettleRecord, (∀ r ∈ rs, r.validComplete) ∧ rs.length = n :=
  ⟨List.replicate n ⟨0, 0, 0, 0, 0⟩, fun r hr => by
    have := List.eq_of_mem_replicate hr; subst this; simp [SampleSettleRecord.validComplete],
    List.length_replicate⟩

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  -- 1. Complete validator passes
  LeanSVM.Verify.Hygiene.auditRecordLinkage
    ``SampleSettleRecord ``SampleSettleRecord.validComplete
  -- 2. Missing `entryK` (projection style) is caught with exact field name
  let missing ← LeanSVM.Verify.Hygiene.checkRecordLinkage
    ``SampleSettleRecord ``SampleSettleRecord.validMissingEntryK
  if missing != [`entryK] then
    throwError s!"Expected missing [`entryK], got {missing}"
  -- 3. Missing `entryK` (pattern-destructuring style) is also caught
  let missingDestr ← LeanSVM.Verify.Hygiene.checkRecordLinkage
    ``SampleSettleRecord ``SampleSettleRecord.validDestructured
  if missingDestr != [`entryK] then
    throwError s!"Expected missing [`entryK] in destructured validator, got {missingDestr}"
  -- 4. Explicitly exempting `entryK` passes
  LeanSVM.Verify.Hygiene.auditRecordLinkage
    ``SampleSettleRecord ``SampleSettleRecord.validMissingEntryK [`entryK]
  -- 5. Multi-validator union covers all fields
  LeanSVM.Verify.Hygiene.auditRecordLinkageMulti
    ``SampleSettleRecord [``SampleSettleRecord.linkPartA, ``SampleSettleRecord.linkPartB]
  -- 6. Namespace witness-structure audit passes for both single and `List` existentials
  LeanSVM.Verify.Hygiene.auditWitnessStructures
    "LeanSVM.Verify.HygieneSelfTest." [``SampleSettleRecord]

namespace Neg

private theorem sample_missing_field_witness (n : Nat) :
    ∃ r : SampleSettleRecord, r.validMissingEntryK ∧ r.rawB = n :=
  ⟨⟨n, 0, 0, 0, 0⟩, by simp [SampleSettleRecord.validMissingEntryK], rfl⟩

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  let caught ←
    try
      LeanSVM.Verify.Hygiene.auditWitnessStructures
        "LeanSVM.Verify.HygieneSelfTest.Neg." [``SampleSettleRecord]
      pure false
    catch _ =>
      pure true
  if !caught then
    throwError "Expected auditWitnessStructures to reject missing `entryK` field!"

end Neg

namespace NegExist

private theorem priv_unused_binder : ∃ _x : Nat, True := ⟨0, trivial⟩
private theorem priv_le_bound (b : Nat) : ∃ x : Nat, x ≤ b := ⟨0, Nat.zero_le b⟩
private def nonzero (x : Nat) : Prop := x ≠ 0
private def hiddenExistential : Prop := ∃ x : Nat, nonzero x

private theorem priv_ne_zero : ∃ x : Nat, x ≠ 0 := ⟨1, by decide⟩
private theorem priv_ne_zero_iff : ∃ x : Nat, (x ≠ 0) ↔ True :=
  ⟨1, ⟨fun _ => trivial, fun _ => by decide⟩⟩
private theorem priv_hidden_iff : True ↔ hiddenExistential :=
  ⟨fun _ => ⟨1, by change (1 : Nat) ≠ 0; decide⟩, fun _ => trivial⟩
private theorem priv_under_not : ¬ (∃ x : Nat, x ≠ x) := fun ⟨_, hx⟩ => hx rfl

theorem pub_self_eq : ∃ x : Nat, x = x := ⟨0, rfl⟩

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  let msg ←
    try
      LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.HygieneSelfTest.NegExist."
      throwError "Expected auditNamespace to reject unused/unconstrained existentials (pub + private)!"
    catch e =>
      e.toMessageData.toString
  for expected in ["priv_unused_binder", "priv_le_bound", "priv_ne_zero",
      "priv_ne_zero_iff", "priv_hidden_iff", "priv_under_not", "pub_self_eq"] do
    if !((msg.splitOn s!"{expected}: ").length > 1) then
      throwError s!"Expected auditNamespace failure message to mention `{expected}`, got:\n{msg}"
  IO.println "[Existential Hygiene Self-Test PASSED] Rejected unused, non-binding, and hidden witnesses."

end NegExist

end LeanSVM.Verify.HygieneSelfTest
