/-
  LeanSVM.Verify.Hygiene
  Generic Lean 4 `MetaM` Statement-Hygiene, Axiom, & Witness-Structure Linkage Checker:
    1. `auditNamespace`: scans every theorem in a target namespace prefix and flags any
       existential binder `∃ x : T, body` where `x` is unused or lacks a binding constraint,
       AND verifies strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
    2. `checkRecordLinkage` / `auditRecordLinkage` / `auditRecordLinkageMulti`:
       inspects a witness-record structure `S` and one or more validator predicates/theorems,
       verifying that EVERY non-exempt field of `S` is actually projected/referenced
       (directly via `.proj`, via `S.field` constants, via `casesOn`/`rec` destructuring, or
       inside helper predicates mentioning `S`) — catching unlinked witness fields at build time!
    3. `auditWitnessStructures`: scans every theorem in a namespace prefix whose conclusion
       existentially quantifies a witness record `S` (or `List S` / `Option S`) and verifies
       that every non-exempt field of `S` is projected/constrained in the existential body.

  Zero extra axioms (`Lean.MetaM` metaprogramming utility only; never used in proofs).
-/
import Lean

namespace LeanSVM.Verify.Hygiene

open Lean Meta

/-! ### 1. Existential Binding & Axiom Audit (`auditNamespace`) -/

/-- Check whether free variable `fv` appears inside expression `e`. -/
private def containsFVar (fv : FVarId) (e : Expr) : Bool :=
  (e.find? (fun sub => match sub with | .fvar id => id == fv | _ => false)).isSome

/-- Unfold one transparent predicate at a time. The path-local set prevents recursion
    through the same definition, and the fuel also bounds chains of distinct definitions. -/
private def unfoldProp? (e : Expr) (fuel : Nat) (seen : Std.HashSet Name) :
    MetaM (Option (Expr × Std.HashSet Name)) := do
  let .const name _ := e.getAppFn | return none
  if fuel == 0 || seen.contains name then return none
  let some (.defnInfo _) := (← getEnv).find? name | return none
  if !(← isProp e) then return none
  let some body ← withOptions (smartUnfolding.set · false)
      (withTransparency .default (unfoldDefinition? e)) | return none
  return some (body, seen.insert name)

private def relates (fv : FVarId) (lhs rhs : Expr) : Bool :=
  lhs != rhs && (containsFVar fv lhs || containsFVar fv rhs)

/-- A positive relation must constrain the witness on every disjunctive path. -/
private partial def hasBindingConstraint (fv : FVarId) (e : Expr)
    (fuel : Nat) (seen : Std.HashSet Name) : MetaM Bool := do
  match e with
  | .app (.app (.const ``And _) p) q =>
    if ← hasBindingConstraint fv p fuel seen then return true
    hasBindingConstraint fv q fuel seen
  | .app (.app (.const ``Or _) p) q =>
    if !(← hasBindingConstraint fv p fuel seen) then return false
    hasBindingConstraint fv q fuel seen
  | .app (.app (.app (.const ``Eq _) _) lhs) rhs =>
    return relates fv lhs rhs
  | .app (.app (.app (.app (.app (.const ``Membership.mem _) _) _) _) collection) member =>
    return relates fv collection member
  | .app (.app (.const ``Iff _) lhs) rhs =>
    -- A proposition witness can itself be defined by an equivalence.
    return lhs != rhs && (lhs == .fvar fv || rhs == .fvar fv)
  | .app (.app (.app (.app (.const ``LE.le _) _) _) lhs) rhs
  | .app (.app (.app (.app (.const ``LT.lt _) _) _) lhs) rhs
  | .app (.app (.app (.app (.const ``GE.ge _) _) _) lhs) rhs
  | .app (.app (.app (.app (.const ``GT.gt _) _) _) lhs) rhs =>
    return relates fv lhs rhs &&
      (if containsFVar fv lhs then !lhs.isFVar || containsFVar fv rhs else !rhs.isFVar)
  | .app (.const ``Not _) _ | .app (.app (.app (.const ``Ne _) _) _) _ => return false
  | .forallE n dom body bi =>
    -- A bounded universal can constrain a collection by imposing a property on its members.
    if dom.isAppOfArity ``Membership.mem 5 then
      let args := dom.getAppArgs
      if containsFVar fv args[3]! && (body.find? (· == args[4]!)).isSome then
        return true
    withLocalDecl n bi dom fun x => hasBindingConstraint fv (body.instantiate1 x) fuel seen
  | .app (.app (.const ``Exists _) dom) p =>
    withLocalDeclD `witness dom fun x =>
      hasBindingConstraint fv (p.beta #[x]) fuel seen
  | .letE _ _ val body _ => hasBindingConstraint fv (body.instantiate1 val) fuel seen
  | .mdata _ body => hasBindingConstraint fv body fuel seen
  | _ =>
    if let some (body, seen) ← unfoldProp? e fuel seen then
      return ← hasBindingConstraint fv body (fuel - 1) seen
    if !e.getAppArgs.any (containsFVar fv) then return false
    match e.getAppFn with
    | .fvar _ => isProp e
    | .const name _ =>
      let some (.inductInfo _) := (← getEnv).find? name | return false
      isProp e
    | _ => return false

/-- Walk a proposition under binders and collect warnings for suspicious existentials. -/
private partial def scanExpr (thmName : Name) (e : Expr) (fuel : Nat := 8)
    (seen : Std.HashSet Name := {}) : MetaM (Array String) := do
  match e with
  | .mdata _ body => scanExpr thmName body fuel seen
  | .letE _ _ val body _ => scanExpr thmName (body.instantiate1 val) fuel seen
  | .forallE n dom body bi =>
    withLocalDecl n bi dom fun fvar =>
      scanExpr thmName (body.instantiate1 fvar) fuel seen
  | .app (.app (.const ``And _) p) q
  | .app (.app (.const ``Or _) p) q
  | .app (.app (.const ``Iff _) p) q =>
    return (← scanExpr thmName p fuel seen) ++ (← scanExpr thmName q fuel seen)
  | .app (.const ``Not _) p => scanExpr thmName p fuel seen
  | .app (.app (.const ``Exists _) dom) pred =>
    let (n, bi) := match pred with
      | .lam n _ _ bi => (n, bi)
      | _ => (`witness, BinderInfo.default)
    withLocalDecl n bi dom fun fvar => do
      let instBody := pred.beta #[fvar]
      let fv := fvar.fvarId!
      let mut warns : Array String := #[]
      if !containsFVar fv instBody then
        warns := warns.push s!"{thmName}: UNUSED existential binder `{n}`"
      else if !(← hasBindingConstraint fv instBody 8 {}) then
        warns := warns.push s!"{thmName}: UNCONSTRAINED existential binder `{n}` (no binding relation)"
      return warns ++ (← scanExpr thmName instBody fuel seen)
  | _ =>
    if let some (body, seen) ← unfoldProp? e fuel seen then
      scanExpr thmName body (fuel - 1) seen
    else
      return #[]

/-- Audit every `thmInfo` constant (public AND private) whose user name starts with `nsPrefix`
    for vacuous/unused existentials AND non-standard axioms (outside `[propext, Classical.choice, Quot.sound]`).
    Throws an error if any violation is found. -/
def auditNamespace (nsPrefix : String) : MetaM Unit := do
  let env ← getEnv
  let allowed : Std.HashSet Name := Std.HashSet.ofList [`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  let mut issues : Array String := #[]
  for (n, info) in env.constants.fold (init := #[]) (fun acc n info => acc.push (n, info)) do
    let userName := (Lean.privateToUserName? n).getD n
    if userName.toString.startsWith nsPrefix then
      if let .thmInfo val := info then
        checked := checked + 1
        let extra := (← collectAxioms n).toList.filter (!allowed.contains ·)
        if !extra.isEmpty then
          issues := issues.push s!"{n}: DISALLOWED AXIOMS {extra}"
        let w ← scanExpr userName val.type
        issues := issues ++ w
  if !issues.isEmpty then
    throwError ("Statement hygiene / axiom audit FAILED:\n" ++ String.intercalate "\n" issues.toList)
  IO.println s!"[Hygiene & Axiom Audit PASSED] {checked} theorems under `{nsPrefix}`: 0 unconstrained existentials, strictly [propext, Classical.choice, Quot.sound]."

/-! ### 2. Witness-Structure Field-Linkage Audit (`auditRecordLinkage` & `auditWitnessStructures`) -/

/-- Check whether constant `target` appears anywhere in expression `e`. -/
private def mentionsConst (target : Name) (e : Expr) : Bool :=
  (e.find? (fun sub => match sub with
    | .const c _ => c == target
    | .proj s _ _ => s == target
    | _ => false)).isSome

/-- Retrieve all field names of a Lean structure `structName`, throwing if not a structure. -/
private def getStructFields (structName : Name) : MetaM (Array Name) := do
  let env ← getEnv
  if !Lean.isStructure env structName then
    throwError s!"[Witness Audit] `{structName}` is not a structure in the current environment."
  return Lean.getStructureFieldsFlattened env structName (includeSubobjectFields := false)

/-- Strip up to `n` leading lambda binders and return `(numStripped, body)`. -/
private def stripLambdas : Nat → Expr → Nat × Expr
  | 0, e => (0, e)
  | n + 1, .lam _ _ body _ =>
    let (k, b) := stripLambdas n body
    (k + 1, b)
  | _, e => (0, e)

/-- Names of auto-generated structure eliminators/recursors that must NOT be unfolded
    when collecting referenced fields (since `casesOn` projects every field in its own body). -/
private def isStructEliminator (structName cName : Name) : Bool :=
  cName == structName ++ `casesOn ||
  cName == structName ++ `rec ||
  cName == structName ++ `recOn ||
  cName == structName ++ `below ||
  cName == structName ++ `brecOn ||
  cName == structName ++ `noConfusion ||
  cName == structName ++ `noConfusionType ||
  cName == structName ++ `ctorIdx

/-- Collect all fields of `structName` that are projected or referenced in `e`
    (via `.proj structName idx _`, projection constant `structName ++ field`,
     `casesOn`/`rec`/`recOn` destructuring binders that are actually used in the branch body,
     or transitively inside helper definitions whose type/value mentions `structName`). -/
private partial def collectReferencedFields
    (env : Environment) (structName : Name) (fields : Array Name)
    (e : Expr) (fuel : Nat) (visited : Std.HashSet Name)
    (acc : Std.HashSet Name) : Std.HashSet Name :=
  let rec go (e : Expr) (fuel : Nat) (visited : Std.HashSet Name)
      (acc : Std.HashSet Name) : Std.HashSet Name :=
    match e with
    | .proj sName idx inner =>
      let acc := if sName == structName then
          if h : idx < fields.size then acc.insert (fields[idx]'h) else acc
        else acc
      go inner fuel visited acc
    | .const cName _ => Id.run do
      let mut acc := acc
      let mut isProjConst := false
      for f in fields do
        if cName == structName ++ f then
          acc := acc.insert f
          isProjConst := true
      if !isProjConst && !isStructEliminator structName cName && !Lean.Meta.isMatcherCore env cName &&
          fuel > 0 && !visited.contains cName then
        if let some (.defnInfo dval) := env.find? cName then
          if mentionsConst structName dval.type || mentionsConst structName dval.value then
            acc := go dval.value (fuel - 1) (visited.insert cName) acc
      return acc
    | .app _ _ => Id.run do
      let fn := e.getAppFn
      let args := e.getAppArgs
      let mut acc := acc
      -- Check `structName.casesOn` / `structName.rec` / `structName.recOn` destructuring
      if let .const cName _ := fn then
        if cName == structName ++ `casesOn || cName == structName ++ `rec || cName == structName ++ `recOn then
          for arg in args do
            let (k, body) := stripLambdas fields.size arg
            if k == fields.size then
              for i in [:fields.size] do
                if h : i < fields.size then
                  if body.hasLooseBVar (fields.size - 1 - i) then
                    acc := acc.insert (fields[i]'h)
        -- Check single-structure `match` / `let ⟨...⟩ := r` auxiliary matcher
        else if let some (.defnInfo dval) := env.find? cName then
          if Lean.Meta.isMatcherCore env cName && mentionsConst structName dval.type then
            for arg in args do
              let (k, body) := stripLambdas fields.size arg
              if k == fields.size then
                for i in [:fields.size] do
                  if h : i < fields.size then
                    if body.hasLooseBVar (fields.size - 1 - i) then
                      acc := acc.insert (fields[i]'h)
      acc := go fn fuel visited acc
      for arg in args do
        acc := go arg fuel visited acc
      return acc
    | .lam _ dom body _ =>
      let acc := go dom fuel visited acc
      go body fuel visited acc
    | .forallE _ dom body _ =>
      let acc := go dom fuel visited acc
      go body fuel visited acc
    | .letE _ ty val body _ =>
      let acc := go ty fuel visited acc
      let acc := go val fuel visited acc
      go body fuel visited acc
    | .mdata _ inner => go inner fuel visited acc
    | _ => acc
  go e fuel visited acc

/-- Extract the expression to inspect for a validator constant (`defnInfo` → value, `thmInfo` → type). -/
private def getValidatorExpr (validatorName : Name) : MetaM Expr := do
  let env ← getEnv
  match env.find? validatorName with
  | some (.defnInfo d) => return d.value
  | some (.thmInfo t)  => return t.type
  | some (.opaqueInfo o) => return o.value
  | some _ =>
    throwError s!"[Record Linkage Audit] `{validatorName}` is neither a definition nor a theorem."
  | none =>
    throwError s!"[Record Linkage Audit] Constant `{validatorName}` not found in environment."

/-- Return the list of non-exempt fields of structure `structName` that are NEVER
    projected or referenced in `validatorName`. -/
def checkRecordLinkage (structName : Name) (validatorName : Name)
    (exemptFields : List Name := []) : MetaM (List Name) := do
  let env ← getEnv
  let fields ← getStructFields structName
  let expr ← getValidatorExpr validatorName
  let used := collectReferencedFields env structName fields expr 8
    (Std.HashSet.ofList [validatorName]) {}
  let exempt : Std.HashSet Name := Std.HashSet.ofList exemptFields
  let mut missing : Array Name := #[]
  for f in fields do
    if !exempt.contains f && !used.contains f then
      missing := missing.push f
  return missing.toList

/-- **Single-Validator Record Linkage Audit (`auditRecordLinkage`)**:
    Verifies that EVERY non-exempt field of witness structure `structName` is actually
    projected/referenced in `validatorName` (e.g. `SettleRecord.linkedToChain` or
    `SettleRecord.valid`). Fails the build immediately if any field is forgotten! -/
def auditRecordLinkage (structName : Name) (validatorName : Name)
    (exemptFields : List Name := []) : MetaM Unit := do
  let missing ← checkRecordLinkage structName validatorName exemptFields
  if !missing.isEmpty then
    throwError s!"[Record Linkage Audit FAILED] `{validatorName}` never references field(s) {missing} of `{structName}`!"
  IO.println s!"[Record Linkage Audit PASSED] `{validatorName}` references all non-exempt fields of `{structName}`."

/-- **Multi-Validator Record Linkage Audit (`auditRecordLinkageMulti`)**:
    Verifies that across a list of validator predicates/theorems `validatorNames`
    (e.g. `[``SettleRecord.valid, ``SettleRecord.linkedToChain]`), EVERY non-exempt field
    of `structName` is projected/referenced by at least one validator. -/
def auditRecordLinkageMulti (structName : Name) (validatorNames : List Name)
    (exemptFields : List Name := []) : MetaM Unit := do
  let env ← getEnv
  let fields ← getStructFields structName
  let mut used : Std.HashSet Name := {}
  for vName in validatorNames do
    let expr ← getValidatorExpr vName
    used := collectReferencedFields env structName fields expr 8
      (Std.HashSet.ofList [vName]) used
  let exempt : Std.HashSet Name := Std.HashSet.ofList exemptFields
  let mut missing : Array Name := #[]
  for f in fields do
    if !exempt.contains f && !used.contains f then
      missing := missing.push f
  if !missing.isEmpty then
    throwError s!"[Record Linkage Audit FAILED] Validators {validatorNames} never reference field(s) {missing} of `{structName}`!"
  IO.println s!"[Record Linkage Audit PASSED] Validators {validatorNames} cover all non-exempt fields of `{structName}`."

/-- Check whether binder domain type `dom` is `S`, `List S`, or `Option S` for some `S ∈ structNames`. -/
private def matchWitnessDomain (structNames : List Name) (dom : Expr) : Option Name :=
  let fn := dom.getAppFn
  let args := dom.getAppArgs
  match fn with
  | .const c _ =>
    if structNames.contains c then some c
    else if (c == ``List || c == ``Option || c == ``Array) && args.size == 1 then
      match args[0]!.getAppFn with
      | .const inner _ => if structNames.contains inner then some inner else none
      | _ => none
    else none
  | _ => none

/-- Walk theorem type `e` under binders; whenever an existential `∃ x : S` (or `List S` /
    `Option S` / `Array S`) is encountered for `S ∈ structNames`, verify that every non-exempt
    field of `S` is projected/referenced inside the existential body. -/
private partial def scanWitnessExpr (env : Environment) (thmName : Name)
    (structFields : Std.HashMap Name (Array Name))
    (exemptMap : Std.HashMap Name (Std.HashSet Name))
    (structNames : List Name) (e : Expr) : MetaM (Array String) := do
  match e with
  | .forallE n dom body bi =>
    withLocalDecl n bi dom fun fvar =>
      scanWitnessExpr env thmName structFields exemptMap structNames (body.instantiate1 fvar)
  | .app (.app (.const ``And _) p) q =>
    return (← scanWitnessExpr env thmName structFields exemptMap structNames p) ++
           (← scanWitnessExpr env thmName structFields exemptMap structNames q)
  | .app (.app (.const ``Or _) p) q =>
    return (← scanWitnessExpr env thmName structFields exemptMap structNames p) ++
           (← scanWitnessExpr env thmName structFields exemptMap structNames q)
  | .app (.app (.const ``Exists _) dom) pred =>
    let (n, bi) := match pred with
      | .lam n _ _ bi => (n, bi)
      | _ => (`witness, BinderInfo.default)
    withLocalDecl n bi dom fun fvar => do
      let instBody := pred.beta #[fvar]
      let mut issues : Array String := #[]
      if let some sName := matchWitnessDomain structNames dom then
        let fields := structFields.getD sName #[]
        let exempt := exemptMap.getD sName {}
        let used := collectReferencedFields env sName fields instBody 8 {} {}
        let mut missing : Array Name := #[]
        for f in fields do
          if !exempt.contains f && !used.contains f then
            missing := missing.push f
        if !missing.isEmpty then
          issues := issues.push
            s!"{thmName}: existential `{n}` of witness `{sName}` never references field(s) {missing.toList}"
      let sub ← scanWitnessExpr env thmName structFields exemptMap structNames instBody
      return issues ++ sub
  | _ => return #[]

/-- **Namespace Witness-Structure Audit (`auditWitnessStructures`)**:
    Scans every theorem in `nsPrefix` whose type existentially quantifies a witness structure
    `S ∈ structNames` (or `List S` / `Option S` / `Array S`), and fails the build if ANY
    non-exempt field of `S` is never projected/referenced in the existential body (transitively
    through any called validator/helper predicates mentioning `S`). -/
def auditWitnessStructures (nsPrefix : String) (structNames : List Name)
    (exemptFields : List (Name × List Name) := []) : MetaM Unit := do
  let env ← getEnv
  let mut structFields : Std.HashMap Name (Array Name) := {}
  for sName in structNames do
    let fs ← getStructFields sName
    structFields := structFields.insert sName fs
  let mut exemptMap : Std.HashMap Name (Std.HashSet Name) := {}
  for (sName, ex) in exemptFields do
    exemptMap := exemptMap.insert sName (Std.HashSet.ofList ex)
  let mut checked : Nat := 0
  let mut issues : Array String := #[]
  for (n, info) in env.constants.fold (init := #[]) (fun acc n info => acc.push (n, info)) do
    let userName := (Lean.privateToUserName? n).getD n
    if userName.toString.startsWith nsPrefix then
      if let .thmInfo val := info then
        checked := checked + 1
        let w ← scanWitnessExpr env userName structFields exemptMap structNames val.type
        issues := issues ++ w
  if !issues.isEmpty then
    throwError ("Witness-structure field-linkage audit FAILED:\n" ++ String.intercalate "\n" issues.toList)
  IO.println s!"[Witness-Structure Audit PASSED] {checked} theorems under `{nsPrefix}` checked against {structNames}: 0 unlinked witness fields."

end LeanSVM.Verify.Hygiene
