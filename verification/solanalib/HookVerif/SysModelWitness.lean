/-
  HookVerif.SysModelWitness
  Concrete, kernel-checked inputs for the System callee simulation:
  - witnesses: every hypothesis of `transfer_sim`, `allocate_sim`, `assign_sim` holds and both
    models accept (the theorems are not vacuous);
  - rejections: inputs that change one checked field; old lean-svm accepted them, upstream
    lean-svm and Solanalib both reject;
  - the read-only no-op Assign both accept, and Solanalib's CPI privilege check.
-/
import HookVerif.SysModelSim

namespace HookVerif.SysModel
open Solanalib.Runtime

/-! ## lean-svm side: concrete memories and requests

Each request carries a `SolAccountMeta` table at `0x1000` (16 bytes per entry: pubkey pointer
`0`, then the writable and signer bytes) that marks account 0 writable and signer and account 1
writable. All key pointers are `0`, so every meta matches its account info. -/

/-- The meta table: entry 0 writable + signer, entry 1 writable. -/
def metas (a : UInt64) : UInt8 :=
  if a = 0x1008 then 1 else if a = 0x1009 then 1 else if a = 0x1018 then 1 else 0

/-- Transfer of 5 from lamports word `0x300` (100) to `0x400` (0); data at `0x200`. -/
def tMem : UInt64 → UInt8 := fun a =>
  if a = 0x200 then 2 else if a = 0x204 then 5 else if a = 0x300 then 100 else metas a

def info (i l d o : UInt64) (w : Bool) : LeanSVM.CpiAccountInfo :=
  { infoPtr := i, keyPtr := 0, lamportsPtr := l, dataLen := 0, dataPtr := d, ownerPtr := o,
    isSigner := true, isWritable := w }

def tSrc : LeanSVM.CpiAccountInfo := info 0x500 0x300 0x600 0x700 true
def tDst : LeanSVM.CpiAccountInfo := info 0x800 0x400 0x900 0xA00 true

def tInvOf (src dst : LeanSVM.CpiAccountInfo) : LeanSVM.CpiInvocation :=
  { progKeyPtr := 0x100, metasPtr := 0x1000, metasLen := 2, dataPtr := 0x200, dataLen := 12,
    infos := [src, dst], seedsPtr := 0, seedsLen := 0 }

abbrev tInv : LeanSVM.CpiInvocation := tInvOf tSrc tDst

theorem tInv_accepts : (LeanSVM.defaultCpiHandler tMem tInv).1 = 0 := by decide

/-- Allocate 16 bytes for an empty account; length words at `0x510` and `0x308`. -/
def aMem : UInt64 → UInt8 := fun a =>
  if a = 0x200 then 8 else if a = 0x204 then 16 else metas a
def aAcc : LeanSVM.CpiAccountInfo := info 0x500 0x300 0x2000 0x700 true
def aInvOf (acc : LeanSVM.CpiAccountInfo) (alloc : UInt64 := 0) : LeanSVM.CpiInvocation :=
  { progKeyPtr := 0x100, metasPtr := 0x1000, metasLen := 1, dataPtr := 0x200, dataLen := 12,
    infos := [acc], seedsPtr := 0, seedsLen := 0, txDataAllocated := alloc }
abbrev aInv : LeanSVM.CpiInvocation := aInvOf aAcc

theorem aInv_accepts : (LeanSVM.defaultCpiHandler aMem aInv).1 = 0 := by decide

/-- Assign to the owner whose bytes are all `7`, read at `0x204`. -/
def sMem : UInt64 → UInt8 := fun a =>
  if a = 0x200 then 1 else if 0x204 ≤ a ∧ a < 0x224 then 7 else metas a
def sAcc : LeanSVM.CpiAccountInfo := info 0x500 0x300 0x2000 0x700 true
def sInvOf (acc : LeanSVM.CpiAccountInfo) : LeanSVM.CpiInvocation :=
  { progKeyPtr := 0x100, metasPtr := 0x1000, metasLen := 1, dataPtr := 0x200, dataLen := 36,
    infos := [acc], seedsPtr := 0, seedsLen := 0 }
abbrev sInv : LeanSVM.CpiInvocation := sInvOf sAcc

theorem sInv_accepts : (LeanSVM.defaultCpiHandler sMem sInv).1 = 0 := by decide

/-! ## Solanalib side: concrete transaction states -/

def kA : Pubkey := Pubkey.ofNat 0xA
def kB : Pubkey := Pubkey.ofNat 0xB
def kO : Pubkey := ⟨List.replicate 32 7, by decide⟩

def acct (lam : Nat) (data : Bytes) (owner : Pubkey) : Account :=
  { lamports := lam, data := data, owner := owner, executable := false, rentEpoch := 0 }

def mkTs (a b : Account) (resize : Int := 0) : TxState :=
  { keys := [kA, kB, Ids.systemProgram], accts := [a, b, acct 1 [] Ids.nativeLoader],
    lamportsDelta := 0, resizeDelta := resize, stack := [], trace := [],
    returnData := (Ids.systemProgram, []), topIndex := 0 }

def ia0 : InstrAcct := ⟨0, true, true⟩
def ia1 : InstrAcct := ⟨1, false, true⟩

abbrev tFrame : Bytes := amtData 2 5
abbrev rel : Release := .agave_4_3_2

/-! ## Witnesses: every hypothesis holds, both accept, same result -/

def tTs : TxState := mkTs (acct 100 [] Ids.systemProgram) (acct 0 [] Ids.systemProgram)

theorem transfer_witness :
    (LeanSVM.defaultCpiHandler tMem tInv).1 = 0 ∧
    ∃ ts', sysTransfer (sctx tTs 2 [ia0, ia1] tFrame rel) tTs 0 1 5 = .ok ts' ∧
      (ts'.acct 0).lamports = 95 ∧ (ts'.acct 1).lamports = 5 ∧
      (LeanSVM.memReadU64 (LeanSVM.defaultCpiHandler tMem tInv).2 0x300).toNat = 95 ∧
      (LeanSVM.memReadU64 (LeanSVM.defaultCpiHandler tMem tInv).2 0x400).toNat = 5 := by
  have sim := transfer_sim tMem tInv tSrc tDst [] 5 rfl ⟨by decide, by decide, by decide, by decide⟩
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by unfold Apart; decide : Apart 0x300 8 0x400 8)
    tTs 2 ia0 ia1 tFrame rel rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    ⟨by decide, by decide, by decide, rfl, by decide⟩ (by decide)
  obtain ⟨hiff, heff⟩ := sim
  obtain ⟨ts', h⟩ := hiff.mp tInv_accepts
  obtain ⟨e0, e1, _, _⟩ := heff ts' h
  obtain ⟨f0, f1, _⟩ := sol_transfer_effect tTs ts' 2 ia0 ia1 tFrame rel 5 (by decide) h
  refine ⟨tInv_accepts, ts', h, ?_, ?_, ?_, ?_⟩
  · show (ts'.acct ia0.txIdx).lamports = 95; rw [f0]; rfl
  · show (ts'.acct ia1.txIdx).lamports = 5; rw [f1]; rfl
  · show (LeanSVM.memReadU64 _ tSrc.lamportsPtr).toNat = 95; rw [e0, f0]; rfl
  · show (LeanSVM.memReadU64 _ tDst.lamportsPtr).toNat = 5; rw [e1, f1]; rfl

def aTs : TxState := mkTs (acct 100 [] Ids.systemProgram) (acct 0 [] Ids.systemProgram)

theorem allocate_witness :
    (LeanSVM.defaultCpiHandler aMem aInv).1 = 0 ∧
    ∃ ts', sysAllocate (sctx aTs 2 [ia0] (amtData 8 16) rel) aTs 0 (aTs.key 0, none) 16 = .ok ts' ∧
      (ts'.acct 0).data = List.replicate 16 0 := by
  have sim := allocate_sim aMem aInv aAcc [] 16 rfl ⟨by decide, by decide, by decide, by decide⟩
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by unfold Apart; decide : Apart 0x510 8 0x308 8) (by unfold Apart; decide : Apart 0x510 8 0x2000 10240)
    (by unfold Apart; decide : Apart 0x308 8 0x2000 10240) aTs 2 ia0 (amtData 8 16) rel rfl (by decide)
    ⟨by decide, by decide, rfl, by decide⟩ (by decide) (by decide) (by unfold AllocatePre; decide)
  obtain ⟨hiff, heff⟩ := sim
  obtain ⟨ts', h⟩ := hiff.mp aInv_accepts
  exact ⟨aInv_accepts, ts', h, (heff ts' h).1⟩

def sTs : TxState := mkTs (acct 100 [0, 0] Ids.systemProgram) (acct 0 [] Ids.systemProgram)

theorem assign_witness :
    (LeanSVM.defaultCpiHandler sMem sInv).1 = 0 ∧
    ∃ ts', sysAssign (sctx sTs 2 [ia0] (u32le 1 ++ kO.bytes) rel) sTs 0 (sTs.key 0, none) kO =
      .ok ts' ∧ (ts'.acct 0).owner = kO := by
  have sim := assign_sim sMem sInv sAcc [] rfl ⟨by decide, by decide, by decide, by decide⟩
    (by decide) (by decide) (by decide) (by decide) (by unfold Apart; decide : Apart 0x700 32 0x204 32)
    (by decide) sTs 2 ia0 (u32le 1 ++ kO.bytes) rel kO rfl (by decide)
    (fun i hi => by
      have : ∀ j, j < 32 → sMem (0x200 + 4 + UInt64.ofNat j) = 7 := by decide
      show sMem (512 + 4 + UInt64.ofNat i) = _
      rw [this i hi]
      show (7 : UInt8) = (List.replicate 32 7).getD i 0
      have h7 : ∀ j, j < 32 → (List.replicate 32 (7 : UInt8)).getD j 0 = 7 := by decide
      exact (h7 i hi).symm)
    ⟨by decide, by decide, by decide, by decide⟩ (by decide)
  obtain ⟨hiff, heff⟩ := sim
  obtain ⟨ts', h⟩ := hiff.mp sInv_accepts
  exact ⟨sInv_accepts, ts', h, (heff ts' h).1⟩

/-! ## Agreement on rejection

Old lean-svm's callee skipped these checks, so each of these inputs was a divergence (lean-svm
accepted, Solanalib rejected). Upstream lean-svm makes the checks itself: when the lean-svm
request carries the same field change as the Solanalib state, both reject. -/

/-- `from` holds data: Agave `Transfer` fails with `InvalidArgument`; lean-svm rejects too. -/
theorem rej_transfer_from_has_data :
    (LeanSVM.defaultCpiHandler tMem (tInvOf { tSrc with dataLen := 1 } tDst)).1 ≠ 0 ∧
    sysTransfer (sctx (mkTs (acct 100 [1] Ids.systemProgram) (acct 0 [] Ids.systemProgram)) 2
      [ia0, ia1] tFrame rel) (mkTs (acct 100 [1] Ids.systemProgram) (acct 0 [] Ids.systemProgram))
      0 1 5 = .error .InvalidArgument :=
  ⟨by decide, rfl⟩

/-- `from` is not owned by the System program: Agave fails with
`ExternalAccountLamportSpend`; lean-svm rejects a non-zero owner too. -/
theorem rej_transfer_from_not_system :
    (LeanSVM.defaultCpiHandler tMem (tInvOf { tSrc with ownerPtr := 0x204 } tDst)).1 ≠ 0 ∧
    sysTransfer (sctx (mkTs (acct 100 [] kO) (acct 0 [] Ids.systemProgram)) 2 [ia0, ia1] tFrame
      rel) (mkTs (acct 100 [] kO) (acct 0 [] Ids.systemProgram)) 0 1 5 =
      .error .ExternalAccountLamportSpend :=
  ⟨by decide, rfl⟩

/-- `from` does not sign: Agave fails with `MissingRequiredSignature`; lean-svm rejects a
caller non-signer without PDA seeds too. -/
theorem rej_transfer_no_signer :
    (LeanSVM.defaultCpiHandler tMem (tInvOf { tSrc with isSigner := false } tDst)).1 ≠ 0 ∧
    sysTransfer (sctx tTs 2 [⟨0, false, true⟩, ia1] tFrame rel) tTs 0 1 5 =
      .error .MissingRequiredSignature :=
  ⟨by decide, rfl⟩

/-- The account to allocate is not owned by the System program: Agave fails with
`SystemError::AccountAlreadyInUse` (`Custom 0`); lean-svm rejects too. -/
theorem rej_allocate_not_system :
    (LeanSVM.defaultCpiHandler aMem (aInvOf { aAcc with ownerPtr := 0x204 })).1 ≠ 0 ∧
    sysAllocate (sctx (mkTs (acct 100 [] kO) (acct 0 [] Ids.systemProgram)) 2 [ia0] (amtData 8 16)
      rel) (mkTs (acct 100 [] kO) (acct 0 [] Ids.systemProgram)) 0 (kA, none) 16 =
      .error (.Custom 0) :=
  ⟨by decide, rfl⟩

/-- The transaction's data-growth budget (20 MiB) is used up by earlier instructions: Agave
fails with `MaxAccountsDataAllocationsExceeded`; lean-svm rejects with its own budget
(`txDataAllocated`) used up too. -/
theorem rej_allocate_budget :
    (LeanSVM.defaultCpiHandler aMem (aInvOf aAcc 20971520)).1 ≠ 0 ∧
    sysAllocate (sctx (mkTs (acct 100 [] Ids.systemProgram) (acct 0 [] Ids.systemProgram)
      (2 * 10 * 1024 * 1024)) 2 [ia0] (amtData 8 16) rel)
      (mkTs (acct 100 [] Ids.systemProgram) (acct 0 [] Ids.systemProgram) (2 * 10 * 1024 * 1024))
      0 (kA, none) 16 = .error .MaxAccountsDataAllocationsExceeded :=
  ⟨by decide, rfl⟩

/-- The account to assign has non-zero data: Agave fails with `ModifiedProgramId`; lean-svm
rejects too. -/
theorem rej_assign_nonzero_data :
    (LeanSVM.defaultCpiHandler sMem (sInvOf { sAcc with dataLen := 1, dataPtr := 0x204 })).1 ≠ 0 ∧
    sysAssign (sctx (mkTs (acct 100 [1] Ids.systemProgram) (acct 0 [] Ids.systemProgram)) 2 [ia0]
      (u32le 1 ++ kO.bytes) rel) (mkTs (acct 100 [1] Ids.systemProgram)
      (acct 0 [] Ids.systemProgram)) 0 (kA, none) kO = .error .ModifiedProgramId :=
  ⟨by decide, rfl⟩

/-- The account to assign is owned by another program: Agave fails with
`ModifiedProgramId`; lean-svm rejects too. -/
theorem rej_assign_not_system :
    (LeanSVM.defaultCpiHandler sMem (sInvOf { sAcc with ownerPtr := 0x200 })).1 ≠ 0 ∧
    sysAssign (sctx (mkTs (acct 100 [] (Pubkey.ofNat 0xC)) (acct 0 [] Ids.systemProgram)) 2 [ia0]
      (u32le 1 ++ kO.bytes) rel) (mkTs (acct 100 [] (Pubkey.ofNat 0xC))
      (acct 0 [] Ids.systemProgram)) 0 (kA, none) kO = .error .ModifiedProgramId :=
  ⟨by decide, rfl⟩

/-- `Assign` to the current owner of a read-only account: both take Agave's no-op path and
accept (old lean-svm rejected it). -/
theorem agree_assign_noop_readonly :
    (LeanSVM.defaultCpiHandler sMem
      (sInvOf { sAcc with isWritable := false, ownerPtr := 0x204 })).1 = 0 ∧
    sysAssign (sctx (mkTs (acct 100 [] kO) (acct 0 [] Ids.systemProgram)) 2 [⟨0, false, false⟩]
      (u32le 1 ++ kO.bytes) rel) (mkTs (acct 100 [] kO) (acct 0 [] Ids.systemProgram)) 0
      (kA, none) kO = .ok (mkTs (acct 100 [] kO) (acct 0 [] Ids.systemProgram)) :=
  ⟨by decide, rfl⟩

/-! ## The CPI privilege check

Upstream lean-svm checks privileges itself (`cpiPrivilegesValid`). Agave's
`prepare_next_cpi_instruction` (Solanalib `checkPrivileges`) requires every callee signer to
be a caller signer or a PDA of the seeds under the caller's program id. -/

/-- A caller frame with account 0 writable and not a signer. -/
def callerNoSig : Frame := { programIdx := 2, accounts := [⟨0, false, true⟩], data := [] }

/-- A callee signer that is neither a caller signer nor among the PDA signers fails with
`PrivilegeEscalation`; the same account listed as a PDA signer passes. -/
theorem div_privilege :
    checkPrivileges tTs callerNoSig [] ⟨0, true, true⟩ = .error .PrivilegeEscalation ∧
    checkPrivileges tTs callerNoSig [kA] ⟨0, true, true⟩ = .ok () :=
  ⟨rfl, rfl⟩

/-- The privilege check, in closed form, for a callee account the caller has. -/
theorem checkPrivileges_ok_iff (ts : TxState) (caller : Frame) (pdas : List Pubkey)
    (ia : InstrAcct) (hm : caller.hasTx ia.txIdx = true) :
    checkPrivileges ts caller pdas ia = .ok () ↔
      (ia.writable = true → caller.writableTx ia.txIdx = true) ∧
      (ia.signer = true → caller.signerTx ia.txIdx = true ∨ ts.key ia.txIdx ∈ pdas) := by
  unfold checkPrivileges
  simp only [hm, Bool.not_true, Bool.false_eq_true, if_false]
  cases hw : ia.writable <;> cases hcw : caller.writableTx ia.txIdx <;>
    cases hs : ia.signer <;> cases hcs : caller.signerTx ia.txIdx <;>
    by_cases hp : ts.key ia.txIdx ∈ pdas <;> simp_all

end HookVerif.SysModel
