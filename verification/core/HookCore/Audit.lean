/-
  HookCore.Audit
  Axiom audit: every theorem and definition in the `HookVerif` namespace that `HookCore`
  provides may depend only on `propext`, `Classical.choice` and `Quot.sound`. Building this
  module FAILS otherwise (this covers `sorryAx`, `Lean.ofReduceBool` from `native_decide` /
  `bv_decide`, and any user axiom).
-/
import HookCore

open Lean Elab Command

elab "#audit_hookcore" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  let mut bad : Array (Name × List Name) := #[]
  for (n, ci) in env.constants.toList do
    if (`HookVerif).isPrefixOf n && !n.isInternal then
      match ci with
      | .thmInfo _ | .defnInfo _ =>
        let axs ← liftCoreM <| Lean.collectAxioms n
        checked := checked + 1
        let extra := axs.toList.filter (fun a => !allowed.contains a)
        if !extra.isEmpty then bad := bad.push (n, extra)
      | _ => pure ()
  if bad.isEmpty then
    logInfo m!"axiom audit: {checked} HookVerif declarations (HookCore), only {allowed}"
  else
    throwError m!"axiom audit FAILED: {bad.toList}"

#audit_hookcore
