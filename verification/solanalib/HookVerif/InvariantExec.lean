/-
  HookVerif.InvariantExec
  Every step of Solanalib's execution relation that is not an instruction of the hook
  program `P` keeps the invariant `InvTs C P`. A program other than `P` can change the data
  of an account only through `canDataBeChanged` (it must own the account, so the owner is
  not `P`), and can give an account away only with zeroed data (`setOwner`), which is never
  a config, entry or list. The hook's own instructions are the hypothesis
  `HookRunsPreserve`.
-/
import HookVerif.InvariantDefs

namespace HookVerif
open Solanalib.Runtime

/-! ## Steps that keep the keys and the invariant -/

/-- A step from `ts` to `ts'` keeps the keys and the invariant. -/
def Pres (C : CryptoPrimitives) (P : Pubkey) (ts ts' : TxState) : Prop :=
  ts'.keys = ts.keys ∧ (InvTs C P ts → InvTs C P ts')

namespace Pres
variable {C : CryptoPrimitives} {P : Pubkey}

theorem refl (ts : TxState) : Pres C P ts ts := ⟨rfl, id⟩

theorem trans {a b c : TxState} (h1 : Pres C P a b) (h2 : Pres C P b c) : Pres C P a c :=
  ⟨h2.1.trans h1.1, fun h => h2.2 (h1.2 h)⟩

theorem of_eq {ts ts' : TxState} (hk : ts'.keys = ts.keys) (ha : ts'.accts = ts.accts) :
    Pres C P ts ts' := ⟨hk, invTs_of_eq hk ha⟩

/-- Replacing account `j` by `a`, where `a` satisfies `OwnedOk` whenever the old one did. -/
theorem upd {ts ts' : TxState} (j : Nat) (a : Account) (hk : ts'.keys = ts.keys)
    (ha : ts'.accts = ts.accts.set j a)
    (hok : OwnedOk C P (ts.key j) (ts.acct j) → OwnedOk C P (ts.key j) a) : Pres C P ts ts' :=
  ⟨hk, fun hinv => invTs_of_eq (ts := ts.setAcct j a) hk ha
    (invTs_setAcct j a hinv (hok (hinv j)))⟩

end Pres

theorem key_eq {ts ts' : TxState} (h : ts'.keys = ts.keys) (i : Nat) : ts'.key i = ts.key i := by
  simp only [TxState.key, h]

theorem owner_ne_of_owned {ts : TxState} {sc : SetterCtx} {P : Pubkey} (hp : sc.program ≠ P)
    (h : sc.owned ts = true) : (ts.acct sc.txIdx).owner ≠ P := by
  have : (ts.acct sc.txIdx).owner = sc.program := by simpa [SetterCtx.owned] using h
  rw [this]; exact hp

theorem owner_setAcct_self (ts : TxState) (t : Nat) (a : Account)
    (h : a.owner = (ts.acct t).owner) : ((ts.setAcct t a).acct t).owner = (ts.acct t).owner := by
  by_cases hb : t < ts.accts.length
  · rw [TxState.acct_setAcct_self _ _ _ hb]; exact h
  · simp only [TxState.setAcct, List.set_eq_of_length_le (Nat.le_of_not_lt hb)]; rfl

/-! ## The setters of `BorrowedAccount` -/

section Setters
variable {C : CryptoPrimitives} {P : Pubkey} {ts ts' : TxState} {sc : SetterCtx}

theorem pres_setLamports {v : Nat} (h : setLamports ts sc v = .ok ts') : Pres C P ts ts' := by
  unfold setLamports at h
  (repeat' split at h) <;> cases h
  · exact Pres.refl _
  · exact Pres.upd _ _ rfl rfl fun h => ownedOk_of_same rfl rfl h

theorem pres_checkedAddLamports {n : Nat} (h : checkedAddLamports ts sc n = .ok ts') :
    Pres C P ts ts' := by
  unfold checkedAddLamports at h
  split at h
  · cases h
  · exact pres_setLamports h

theorem pres_checkedSubLamports {n : Nat} (h : checkedSubLamports ts sc n = .ok ts') :
    Pres C P ts ts' := by
  unfold checkedSubLamports at h
  split at h
  · cases h
  · exact pres_setLamports h

theorem pres_setDataFromSlice {d : Bytes} (hp : sc.program ≠ P)
    (h : setDataFromSlice ts sc d = .ok ts') : Pres C P ts ts' := by
  unfold setDataFromSlice at h
  split at h
  · split at h
    · cases h
    · rename_i hr
      cases h
      have ho := owner_ne_of_owned hp (canDataBeChanged_owned (canDataBeResized_changed hr))
      exact Pres.upd _ _ rfl rfl fun _ => ownedOk_of_owner_ne ho
  · cases h

theorem pres_setDataLength {n : Nat} (hp : sc.program ≠ P)
    (h : setDataLength ts sc n = .ok ts') : Pres C P ts ts' := by
  unfold setDataLength at h
  split at h
  · split at h
    · cases h
    · rename_i hr
      have ho := owner_ne_of_owned hp (canDataBeChanged_owned (canDataBeResized_changed hr))
      split at h
      · cases h; exact Pres.refl _
      · cases h
        exact Pres.upd _ _ rfl rfl fun _ => ownedOk_of_owner_ne ho
  · cases h

/-- `set_owner` needs zeroed data, so the new account is never tagged. No condition on the
program is needed. -/
theorem pres_setOwner {o : Pubkey} (h : setOwner ts sc o = .ok ts') : Pres C P ts ts' := by
  unfold setOwner at h
  split at h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · rename_i hz
          have hz : isZeroed (ts.acct sc.txIdx).data = true := by simpa using hz
          split at h
          · cases h; exact Pres.refl _
          · cases h
            exact Pres.upd _ _ rfl rfl fun _ => ownedOk_of_zeroed hz
  · cases h

theorem pres_setExecutable {r : RentParams} {b : Bool} (h : setExecutable ts r sc b = .ok ts') :
    Pres C P ts ts' := by
  unfold setExecutable at h
  (repeat' split at h) <;> cases h
  · exact Pres.refl _
  · exact Pres.upd _ _ rfl rfl fun h => ownedOk_of_same rfl rfl h

theorem pres_applySetter {r : RentParams} {op : SetterOp} (hp : sc.program ≠ P)
    (h : applySetter r op ts sc = .ok ts') : Pres C P ts ts' := by
  cases op with
  | lamports v => exact pres_setLamports h
  | dataFromSlice d => exact pres_setDataFromSlice hp h
  | dataLength n => exact pres_setDataLength hp h
  | owner o => exact pres_setOwner h
  | executable b => exact pres_setExecutable h

theorem pres_lamportStep {v : Nat} (h : lamportStep ts sc v = .ok ts') : Pres C P ts ts' := by
  unfold lamportStep at h
  split at h
  · cases h; exact Pres.refl _
  · exact pres_setLamports h

theorem pres_ownerStep {o : Pubkey} (h : ownerStep ts sc o = .ok ts') : Pres C P ts ts' := by
  unfold ownerStep at h
  split at h
  · cases h; exact Pres.refl _
  · exact pres_setOwner h

theorem pres_dataStep {cfg : MemConfig} {d : Bytes} {n : Nat} (hp : sc.program ≠ P)
    (h : dataStep cfg ts sc d n = .ok ts') : Pres C P ts ts' := by
  cases cfg with
  | L =>
    simp only [dataStep, dataStepL] at h
    cases hr : canDataBeResized ts sc n with
    | ok u =>
      simp only [hr] at h
      exact pres_setDataFromSlice hp h
    | error e =>
      simp only [hr] at h
      split at h
      · cases h; exact Pres.refl _
      · cases h
  | S =>
    simp only [dataStep, dataStepS] at h
    cases hc : canDataBeChanged ts sc with
    | ok u =>
      simp only [hc] at h
      exact pres_setDataFromSlice hp h
    | error e =>
      simp only [hc] at h
      split at h
      · cases h; exact Pres.refl _
      · exact pres_setDataLength hp h
  | D =>
    simp only [dataStep, dataStepD] at h
    split at h
    · cases h; exact Pres.refl _
    · exact pres_setDataLength hp h

theorem pres_readBackAcct {abi : Abi} {cfg : MemConfig} {v : BufVals} {n : Nat}
    (hp : sc.program ≠ P) (h : readBackAcct abi cfg ts sc v n = .ok ts') : Pres C P ts ts' := by
  unfold readBackAcct at h
  split at h
  · cases h
  · rename_i ts1 h1
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i ts2 h2
        have c1 : Pres C P ts ts1 := pres_lamportStep h1
        have c2 : Pres C P ts1 ts2 := pres_dataStep hp h2
        cases abi with
        | v1 => exact c1.trans (c2.trans (pres_ownerStep h))
        | v0 => cases h; exact c1.trans c2

end Setters

/-- Read-back by a program whose key is not `P`. -/
theorem pres_readBack {C : CryptoPrimitives} {P : Pubkey} {abi : Abi} {cfg : MemConfig}
    {pidx : Nat} {buf : Bytes} {release : Release} :
    ∀ {lay : List SerAcct} {ts ts' : TxState}, ts.key pidx ≠ P →
      readBack abi cfg pidx buf ts lay release = .ok ts' → Pres C P ts ts'
  | [], ts, ts', _, h => by cases h; exact Pres.refl _
  | s :: rest, ts, ts', hp, h => by
    unfold readBack at h
    split at h
    · exact pres_readBack hp h
    · split at h
      · cases h
      · rename_i ts1 h1
        have c1 : Pres C P ts ts1 := pres_readBackAcct hp h1
        exact c1.trans (pres_readBack (by rw [key_eq c1.1]; exact hp) h)

/-! ## Push, pop, return data, loader-v3 effect -/

section Admin
variable {C : CryptoPrimitives} {P : Pubkey}

/-- The Instructions-sysvar index write targets an account owned by `Ids.sysvarOwner`. -/
theorem pres_writeIxSysvarIndex (hsys : P ≠ Ids.sysvarOwner) {ts ts' : TxState}
    (h : writeIxSysvarIndex ts = .ok ts') : Pres C P ts ts' := by
  unfold writeIxSysvarIndex at h
  split at h
  · cases h; exact Pres.refl _
  · rename_i j _
    dsimp only at h
    split at h
    · cases h
    · rename_i ho
      split at h
      · cases h
      · cases h
        have ho : (ts.acct j).owner = Ids.sysvarOwner := by simpa using ho
        exact Pres.upd _ _ rfl rfl fun _ => ownedOk_of_owner_ne (by
          show (ts.acct j).owner ≠ P
          rw [ho]; exact Ne.symm hsys)

theorem pres_push (hsys : P ≠ Ids.sysvarOwner) {p : Profile} {ts ts' : TxState} {f : Frame}
    (h : push p ts f = .ok ts') : Pres C P ts ts' := by
  unfold push at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · rename_i ts1 hw
            cases h
            have c := pres_writeIxSysvarIndex (C := C) hsys hw
            exact c.trans (Pres.of_eq rfl rfl)

theorem pres_pop {ts ts' : TxState} (h : pop ts = .ok ts') : Pres C P ts ts' :=
  Pres.of_eq (pop_spec h).1 (pop_spec h).2.1

theorem pres_resetReturnData (ts : TxState) : Pres C P ts (resetReturnData ts) :=
  Pres.of_eq rfl rfl

theorem pres_setNativeReturnData (ts : TxState) (k : Pubkey) (d : Bytes) :
    Pres C P ts (setNativeReturnData ts k d) := Pres.of_eq rfl rfl

theorem pres_applyLoaderV3Effect (slot : Nat) (before : TxState) (f : Frame) (after : TxState) :
    Pres C P after (applyLoaderV3Effect slot before f after) :=
  Pres.of_eq (applyLoaderV3Effect_keys _ _ _ _) (applyLoaderV3Effect_accts _ _ _ _)

end Admin

/-! ## The System program -/

section System
variable {C : CryptoPrimitives} {P : Pubkey}

theorem sc_program (c : SysCtx) (ts : TxState) (j : Nat) :
    (c.sc ts j).program = ts.key c.f.programIdx := rfl

theorem pres_sysAllocate {c : SysCtx} {ts ts' : TxState} {j : Nat} {a : Pubkey × Option Pubkey}
    {space : Nat} (hp : ts.key c.f.programIdx ≠ P) (h : sysAllocate c ts j a space = .ok ts') :
    Pres C P ts ts' := by
  unfold sysAllocate at h
  dsimp only at h
  (repeat' split at h) <;> first | cases h | exact pres_setDataLength hp h

theorem pres_sysAssign {c : SysCtx} {ts ts' : TxState} {j : Nat} {a : Pubkey × Option Pubkey}
    {o : Pubkey} (h : sysAssign c ts j a o = .ok ts') : Pres C P ts ts' := by
  unfold sysAssign at h
  split at h
  · cases h; exact Pres.refl _
  · split at h
    · cases h
    · exact pres_setOwner h

theorem pres_sysAllocateAndAssign {c : SysCtx} {ts ts' : TxState} {j : Nat}
    {a : Pubkey × Option Pubkey} {space : Nat} {o : Pubkey} (hp : ts.key c.f.programIdx ≠ P)
    (h : sysAllocateAndAssign c ts j a space o = .ok ts') : Pres C P ts ts' := by
  unfold sysAllocateAndAssign at h
  split at h
  · cases h
  · rename_i ts1 h1
    exact (pres_sysAllocate hp h1).trans (pres_sysAssign h)

theorem pres_sysTransferVerified {c : SysCtx} {ts ts' : TxState} {s d n : Nat}
    (h : sysTransferVerified c ts s d n = .ok ts') : Pres C P ts ts' := by
  unfold sysTransferVerified at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · rename_i ts1 h1
        exact (pres_checkedSubLamports h1).trans (pres_checkedAddLamports h)

theorem pres_sysTransfer {c : SysCtx} {ts ts' : TxState} {s d n : Nat}
    (h : sysTransfer c ts s d n = .ok ts') : Pres C P ts ts' := by
  unfold sysTransfer at h
  split at h
  · cases h
  · exact pres_sysTransferVerified h

theorem pres_sysCreateAccount {c : SysCtx} {ts ts' : TxState} {a : Pubkey × Option Pubkey}
    {l s : Nat} {o : Pubkey} (hp : ts.key c.f.programIdx ≠ P)
    (h : sysCreateAccount c ts a l s o = .ok ts') : Pres C P ts ts' := by
  unfold sysCreateAccount at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i ts1 h1
      exact (pres_sysAllocateAndAssign hp h1).trans (pres_sysTransfer h)

/-- Every interpreted System instruction run by a program whose key is not `P`. -/
theorem pres_systemProcess {p : Profile} {Pr : Prims} {ts ts' : TxState} {f : Frame}
    (hp : ts.key f.programIdx ≠ P) (h : systemProcess p Pr ts f = some (.ok ts')) :
    Pres C P ts ts' := by
  unfold systemProcess at h
  split at h
  · cases h
  · split at h <;> (try cases h) <;> (simp only [Option.some.injEq] at h) <;>
      (repeat' split at h) <;> (try cases h) <;>
      first
        | exact Pres.refl _
        | exact pres_sysCreateAccount (c := ⟨ts, f, p.release⟩) hp h
        | exact pres_sysAssign (c := ⟨ts, f, p.release⟩) h
        | exact pres_sysTransfer (c := ⟨ts, f, p.release⟩) h
        | exact pres_sysTransferVerified (c := ⟨ts, f, p.release⟩) h
        | exact pres_sysAllocate (c := ⟨ts, f, p.release⟩) hp h
        | exact pres_sysAllocateAndAssign (c := ⟨ts, f, p.release⟩) hp h
        | (rename_i h1 _
           have c1 : Pres C P ts _ := pres_sysAllocateAndAssign (c := ⟨ts, f, p.release⟩) hp h1
           exact c1.trans (pres_sysTransfer (c := ⟨ts, f, p.release⟩) h))
        | (rename_i h1
           have c1 : Pres C P ts _ := pres_sysAllocateAndAssign (c := ⟨ts, f, p.release⟩) hp h1
           exact c1.trans (pres_sysTransfer (c := ⟨ts, f, p.release⟩) h))
        | exact pres_sysAllocateAndAssign (c := ⟨ts, f, p.release⟩) hp (by assumption)

end System

/-! ## Direct-mapping stores and CPI synchronization -/

section Invoke
variable {C : CryptoPrimitives} {P : Pubkey}

theorem pres_handlerGrow {ts : TxState} {t r : Nat} (ho : (ts.acct t).owner ≠ P) :
    Pres C P ts (handlerGrow ts t r) :=
  Pres.upd _ _ rfl rfl fun _ => ownedOk_of_owner_ne ho

theorem owner_handlerGrow (ts : TxState) (t r : Nat) :
    ((handlerGrow ts t r).acct t).owner = (ts.acct t).owner :=
  owner_setAcct_self ts t _ rfl

theorem pres_writeAcctData {ts : TxState} {t off : Nat} {bs : Bytes}
    (ho : (ts.acct t).owner ≠ P) : Pres C P ts (writeAcctData ts t off bs) :=
  Pres.upd _ _ rfl rfl fun _ => ownedOk_of_owner_ne ho

/-- A store into account data (configurations S and D) passes `canDataBeChanged` for the
current program, so the account is not owned by `P`. -/
theorem pres_storeRegion {c : InvCtx} {st st' : InvState} {addr : Nat} {bs : Bytes}
    (hp : st.ts.key c.frame.programIdx ≠ P) (h : storeRegion c st addr bs = .ok st') :
    Pres C P st.ts st'.ts := by
  unfold storeRegion at h
  split at h
  · cases h; exact Pres.refl _
  · split at h
    · cases h
    · unfold storeAt at h
      split at h
      · cases h; exact Pres.refl _
      · split at h
        · split at h
          · cases h
          · cases h; exact Pres.refl _
        · rename_i s _
          split at h
          · cases h
          · rename_i ia _
            unfold storeData at h
            split at h
            · cases h
            · cases hc : canDataBeChanged st.ts (c.setterCtx st.ts ia) with
              | error e => simp [hc] at h
              | ok u =>
                have hc' : canDataBeChanged st.ts (c.setterCtx st.ts ia) = .ok () := hc
                have ho : (st.ts.acct ia.txIdx).owner ≠ P :=
                  owner_ne_of_owned (sc := c.setterCtx st.ts ia) hp (canDataBeChanged_owned hc')
                simp only [hc'] at h
                have hg : Pres C P st.ts (growIfNeeded c st.ts (addr - MM_INPUT_START) bs s ia) ∧
                    ((growIfNeeded c st.ts (addr - MM_INPUT_START) bs s ia).acct ia.txIdx).owner
                      ≠ P := by
                  unfold growIfNeeded
                  split
                  · exact ⟨pres_handlerGrow ho, by rw [owner_handlerGrow]; exact ho⟩
                  · exact ⟨Pres.refl _, ho⟩
                unfold storeGrown at h
                split at h
                · cases h
                · split at h
                  · cases h
                    exact hg.1.trans (pres_writeAcctData hg.2)
                  · cases h; exact hg.1

theorem pres_updateCalleeOne {p : Profile} {c : InvCtx} {st st' : InvState} {x : Translated}
    (hp : st.ts.key c.frame.programIdx ≠ P) (h : updateCalleeOne p c st x = .ok st') :
    Pres C P st.ts st'.ts := by
  unfold updateCalleeOne at h
  simp only at h
  split at h
  · cases h
  · rename_i balance balanceStep
    have first : Pres C P st.ts balance := pres_lamportStep balanceStep
    split at h
    · cases h
    · rename_i data dataStep
      have second : Pres C P balance data.ts := by
        split at dataStep
        · split at dataStep
          · cases dataStep
          · rename_i dataState copied
            cases dataStep
            exact pres_dataStep (cfg := .L) hp (by simpa only [Solanalib.Runtime.dataStep]
              using copied)
        · split at dataStep
          · cases dataStep
          · split at dataStep
            · cases dataStep
            · rename_i resized resizedStep
              have resizedEq : Pres C P balance resized := by
                split at resizedStep
                · cases resizedStep; exact Pres.refl _
                · exact pres_setDataLength hp resizedStep
              split at dataStep
              · split at dataStep
                · split at dataStep
                  · cases dataStep
                  · rename_i copied copiedStep
                    cases dataStep
                    exact resizedEq.trans (pres_setDataFromSlice hp copiedStep)
                · cases dataStep; exact resizedEq
              · cases dataStep; exact resizedEq
      split at h
      · cases h
      · rename_i result ownerStep
        cases h
        exact first.trans (second.trans (pres_ownerStep ownerStep))

theorem pres_updateCallee {p : Profile} {c : InvCtx} :
    ∀ {tr : List Translated} {st st' : InvState}, st.ts.key c.frame.programIdx ≠ P →
      updateCallee p c st tr = .ok st' → Pres C P st.ts st'.ts
  | [], st, st', _, h => by cases h; exact Pres.refl _
  | x :: rest, st, st', hp, h => by
    unfold updateCallee at h
    split at h
    · cases h
    · rename_i mid h1
      have c1 : Pres C P st.ts mid.ts := pres_updateCalleeOne hp h1
      exact c1.trans (pres_updateCallee (by rw [key_eq c1.1]; exact hp) h)

theorem pres_sysStep {p : Profile} {Pr : Prims} {sv : Sysvars} {es : Option Pubkey → Nat}
    {c : InvCtx} {st st' : InvState} {req : SysReq} {ans : SysAns}
    (h : sysStep p Pr sv es c st req = .ok (ans, st')) : Pres C P st.ts st'.ts :=
  Pres.of_eq (sysStep_accts h).2.1 (sysStep_accts h).1

end Invoke

/-! ## The induction over the execution relation -/

/-- The hypothesis on the hook's own instructions: a run of a program whose key is `P`
keeps the invariant. Discharged separately from the hook's semantics. -/
def HookRunsPreserve (W : World) (C : CryptoPrimitives) (P : Pubkey) : Prop :=
  ∀ ts f ts', ts.key f.programIdx = P → Exec W (.runProgram ts f (.ok ts')) →
    InvTs C P ts → InvTs C P ts'

/-- The invariant property of each judgment. Programs, open builtins and runs whose
program key is `P` are excluded; `HookRunsPreserve` covers them at `procInstr`. -/
def InvProp (C : CryptoPrimitives) (P : Pubkey) : Judgment → Prop
  | .procInstr ts _ r => InvTs C P ts → ∀ ts', r = .ok ts' → InvTs C P ts'
  | .runProgram ts f r => ts.key f.programIdx ≠ P → InvTs C P ts → ∀ ts', r = .ok ts' →
      InvTs C P ts'
  | .havoc ts f r => ts.key f.programIdx ≠ P → InvTs C P ts → ∀ ts', r = .ok ts' →
      InvTs C P ts'
  | .invoke c st _ _ r => st.ts.key c.frame.programIdx ≠ P → InvTs C P st.ts →
      ∀ ts', r = .ok ts' → InvTs C P ts'

/-- **Every execution preserves the invariant**, given that the hook's own runs do. -/
theorem Exec.inv {W : World} {C : CryptoPrimitives} {P : Pubkey} (hsys : P ≠ Ids.sysvarOwner)
    (H : HookRunsPreserve W C P) {j : Judgment} (h : Exec W j) : InvProp C P j := by
  induction h with
  | pushFail _ => intro _ ts' hr; cases hr
  | @run ts ts1 f r hpush hrun ih =>
    intro hinv ts' hr
    obtain ⟨ts2, hr2, hpop⟩ := afterProgram_ok hr
    have c1 : Pres C P ts (resetReturnData ts1) :=
      (pres_push hsys hpush).trans (pres_resetReturnData ts1)
    have h2 : InvTs C P ts2 := by
      by_cases hk : (resetReturnData ts1).key f.programIdx = P
      · subst hr2; exact H _ _ _ hk hrun (c1.2 hinv)
      · exact ih hk (c1.2 hinv) ts2 hr2
    exact (pres_pop hpop).2 h2
  | compute _ => intro _ _ ts' hr; cases hr
  | unsupported _ => intro _ _ ts' hr; cases hr
  | serializationFailed _ _ => intro _ _ ts' hr; cases hr
  | system _ hs =>
    intro hp hinv ts' hr
    subst hr
    exact (pres_systemProcess hp hs).2 hinv
  | systemNonce _ _ _ ih => exact ih
  | computeBudget _ => intro _ hinv ts' hr; cases hr; exact hinv
  | unmodelled _ _ _ ih => exact ih
  | loaderV3 _ _ finished _ ih =>
    intro hp hinv ts' hr
    obtain ⟨returned, returnedOk, rfl⟩ := finishLoaderV3_ok (finished.trans hr)
    exact (pres_applyLoaderV3Effect _ _ _ _).2 (ih hp hinv returned returnedOk)
  | sbf _ _ _ _ ih =>
    intro hp hinv ts' hr
    exact ih hp hinv ts' hr
  | havocDone => intro _ hinv ts' hr; cases hr; exact hinv
  | havocFail => intro _ _ ts' hr; cases hr
  | @havocReturnData ts f r programId data _ ih =>
    intro hp hinv ts' hr
    exact ih hp ((pres_setNativeReturnData ts programId data).2 hinv) ts' hr
  | @havocSetter ts ts₁ f r op ia _ hset _ ih =>
    intro hp hinv ts' hr
    have c1 : Pres C P ts ts₁ := pres_applySetter hp hset
    exact ih (by rw [key_eq c1.1]; exact hp) (c1.2 hinv) ts' hr
  | @havocInvoke ts ts₁ f g r ix seeds pdas _ _ hproc _ ihp ihr =>
    intro hp hinv ts' hr
    have hk : ts₁.keys = ts.keys := (Exec.frame hproc ts₁ rfl).keys
    exact ihr (by rw [key_eq hk]; exact hp) (ihp hinv ts₁ rfl) ts' hr
  | @exit0 c st r hrb =>
    intro hp hinv ts' hr
    subst hr
    exact (pres_readBack hp hrb).2 hinv
  | exitErr _ => intro _ _ ts' hr; cases hr
  | fault => intro _ _ ts' hr; cases hr
  | invCompute _ => intro _ _ ts' hr; cases hr
  | load _ _ ih => exact ih
  | loadFail _ => intro _ _ ts' hr; cases hr
  | @store c st st' a bs rest fin r hs _ ih =>
    intro hp hinv ts' hr
    have c1 : Pres C P st.ts st'.ts := pres_storeRegion hp hs
    exact ih (by rw [key_eq c1.1]; exact hp) (c1.2 hinv) ts' hr
  | storeFail _ => intro _ _ ts' hr; cases hr
  | unregistered _ => intro _ _ ts' hr; cases hr
  | @sys c st st' req ans rest fin r _ hs _ ih =>
    intro hp hinv ts' hr
    have c1 : Pres C P st.ts st'.ts := pres_sysStep hs
    exact ih (by rw [key_eq c1.1]; exact hp) (c1.2 hinv) ts' hr
  | sysFail _ _ _ _ => intro _ _ ts' hr; cases hr
  | remainingComputeUnits _ _ ih => exact ih
  | @cpi c st st1 st2 req prep ts2 lens rest fin r _ hcallee hproc hcaller _ ihp ihr =>
    intro hp hinv ts' hr
    have c1 : Pres C P st.ts st1.ts := pres_updateCallee hp hcallee
    have i2 : InvTs C P ts2 := ihp (c1.2 hinv) ts2 rfl
    have hk2 : ts2.keys = st1.ts.keys := (Exec.frame hproc ts2 rfl).keys
    have hts : st2.ts = ts2 := updateCaller_ts hcaller
    refine ihr ?_ (hts ▸ i2) ts' hr
    rw [hts, key_eq hk2, key_eq c1.1]; exact hp
  | cpiPrepareFail _ => intro _ _ ts' hr; cases hr
  | cpiCalleeSyncFail _ _ => intro _ _ ts' hr; cases hr
  | cpiCalleeFail _ _ _ _ => intro _ _ ts' hr; cases hr
  | cpiCallerSyncFail _ _ _ _ _ => intro _ _ ts' hr; cases hr

/-- **A successful instruction keeps the invariant**, whatever program it runs. -/
theorem ProcInstr.inv {W : World} {C : CryptoPrimitives} {P : Pubkey}
    (hsys : P ≠ Ids.sysvarOwner) (H : HookRunsPreserve W C P) {ts ts' : TxState} {f : Frame}
    (h : ProcInstr W ts f (.ok ts')) (hinv : InvTs C P ts) : InvTs C P ts' :=
  Exec.inv hsys H h hinv ts' rfl

theorem processPrecompile_inv {W : World} {C : CryptoPrimitives} {P : Pubkey}
    (hsys : P ≠ Ids.sysvarOwner) {ts ts' : TxState} {f : Frame} {d : List Bytes}
    (h : processPrecompile W ts f d = .ok ts') (hinv : InvTs C P ts) : InvTs C P ts' := by
  unfold processPrecompile at h
  split at h
  · cases h
  · rename_i ts1 hpush
    split at h
    · cases h
    · exact (pres_pop h).2 ((pres_push hsys hpush).2 hinv)

/-- **A successful message keeps the invariant**, precompiles included. -/
theorem ProcMessage.inv {W : World} {C : CryptoPrimitives} {P : Pubkey}
    (hsys : P ≠ Ids.sysvarOwner) (H : HookRunsPreserve W C P) {d : List Bytes} :
    ∀ {ts : TxState} {fs : List Frame} {k : Nat} {ts' : TxState},
      ProcMessage W d ts fs k (.ok ts') → InvTs C P ts → InvTs C P ts' := by
  intro ts fs k ts' h hinv
  generalize hr : (Except.ok ts' : Except TxError TxState) = r at h
  induction h with
  | nil => cases hr; exact hinv
  | precompile _ hpre _ ih => exact ih (processPrecompile_inv hsys hpre hinv) hr
  | precompileFail _ _ => cases hr
  | instr _ hproc _ ih => exact ih (ProcInstr.inv hsys H hproc hinv) hr
  | instrFail _ _ => cases hr

end HookVerif
