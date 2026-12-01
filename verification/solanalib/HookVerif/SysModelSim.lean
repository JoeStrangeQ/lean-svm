/-
  HookVerif.SysModelSim
  Simulation between lean-svm's built-in System callee (`defaultCpiHandler`) and Solanalib's
  System program (`systemProcess`) on the three requests the hook sends. Each theorem says:
  when the account fields agree, and under the stated extra precondition, both accept the
  same requests and leave the same lamports / data / owner. The precondition lists exactly
  the checks Solanalib (Agave) makes and lean-svm's callee skips.
-/
import HookVerif.SysModelSol
import HookVerif.SysModelLean

namespace HookVerif.SysModel
open LeanSVM
open Solanalib.Runtime

/-! ## Transfer -/

/-- The checks Agave's `Transfer` makes that lean-svm's callee does not: `from` signs, holds no
data and is owned by the System program. -/
def TransferPre (ts : TxState) (a0 : InstrAcct) : Prop :=
  a0.signer = true ∧ (ts.acct a0.txIdx).data = [] ∧
    (ts.acct a0.txIdx).owner = Ids.systemProgram

/-- **Transfer simulation.** Under `TransferPre`, lean-svm's callee accepts exactly the
`Transfer` requests Solanalib's System program accepts, and the two leave the same lamports
in `from` and `to`. -/
theorem transfer_sim (mem : UInt64 → UInt8) (inv : LeanSVM.CpiInvocation) (src dst : LeanSVM.CpiAccountInfo)
    (rest : List LeanSVM.CpiAccountInfo) (amt : UInt64)
    (hinfos : inv.infos = src :: dst :: rest) (hkey : SysKey mem inv.progKeyPtr)
    (hlen : 12 ≤ inv.dataLen.toNat) (hop : memReadU32 mem inv.dataPtr = 2)
    (hamt : memReadU64 mem (inv.dataPtr + 4) = amt)
    (hs : src.lamportsPtr.toNat + 8 < 2 ^ 64) (hd : dst.lamportsPtr.toNat + 8 < 2 ^ 64)
    (hdis : Apart src.lamportsPtr 8 dst.lamportsPtr 8)
    (ts : TxState) (k : Nat) (a0 a1 : InstrAcct) (d : Bytes) (rel : Release)
    (hk : ts.key k = Ids.systemProgram) (hne : a0.txIdx ≠ a1.txIdx)
    (hi : a0.txIdx < ts.accts.length) (hj : a1.txIdx < ts.accts.length)
    (cS : (ts.acct a0.txIdx).lamports = (memReadU64 mem src.lamportsPtr).toNat)
    (cD : (ts.acct a1.txIdx).lamports = (memReadU64 mem dst.lamportsPtr).toNat)
    (cw0 : a0.writable = src.isWritable) (cw1 : a1.writable = dst.isWritable)
    (hn : 0 < amt.toNat) (pre : TransferPre ts a0) :
    let r := defaultCpiHandler mem inv
    (r.1 = 0 ↔ ∃ ts', sysTransfer (sctx ts k [a0, a1] d rel) ts 0 1 amt.toNat = .ok ts') ∧
    ∀ ts', sysTransfer (sctx ts k [a0, a1] d rel) ts 0 1 amt.toNat = .ok ts' →
      (memReadU64 r.2 src.lamportsPtr).toNat = (ts'.acct a0.txIdx).lamports ∧
      (memReadU64 r.2 dst.lamportsPtr).toNat = (ts'.acct a1.txIdx).lamports ∧
      (∀ q, Apart q 1 src.lamportsPtr 8 → Apart q 1 dst.lamportsPtr 8 → r.2 q = mem q) ∧
      (∀ j, j ≠ a0.txIdx → j ≠ a1.txIdx → ts'.acct j = ts.acct j) := by
  intro r
  obtain ⟨liff, _, lacc⟩ := lean_transfer mem inv src dst rest amt hinfos hkey hlen hop hamt hs hd
    hdis
  have siff := sol_transfer_ok_iff ts k a0 a1 d rel amt.toNat hk hne hi hj hn
  obtain ⟨p1, p2, p3⟩ := pre
  have hiff : r.1 = 0 ↔ ∃ ts', sysTransfer (sctx ts k [a0, a1] d rel) ts 0 1 amt.toNat = .ok ts' := by
    rw [siff, liff]
    unfold SolTransferOk
    rw [cw0, cw1, cS, cD]
    constructor
    · intro ⟨w0, w1, l, o⟩; exact ⟨p1, p2, l, p3, w0, w1, o⟩
    · intro ⟨_, _, l, _, w0, w1, o⟩; exact ⟨w0, w1, l, o⟩
  refine ⟨hiff, fun ts' h => ?_⟩
  obtain ⟨e0, e1, fr⟩ := sol_transfer_effect ts ts' k a0 a1 d rel amt.toNat hne h
  obtain ⟨m0, m1, t0, t1, mf⟩ := lacc (hiff.mpr ⟨ts', h⟩)
  refine ⟨?_, ?_, mf, fr⟩
  · rw [m0, t0, e0, cS]
  · rw [m1, t1, e1, cD]

/-! ## Allocate -/

/-- The checks Agave's `Allocate` (with the CPI caller-sync growth bound for an empty account)
makes that lean-svm's callee does not: the account signs, is owned by the System program, and
the transaction's data-growth budget is not exhausted. -/
def AllocatePre (ts : TxState) (a0 : InstrAcct) (s : Nat) : Prop :=
  a0.signer = true ∧ (ts.acct a0.txIdx).owner = Ids.systemProgram ∧
    ts.resizeDelta + (s : Int) ≤ (MAX_ACCOUNT_DATA_GROWTH_PER_TRANSACTION : Int)

/-- **Allocate simulation.** Under `AllocatePre` and for `space ≤ 10240` (the bound both sides
enforce: lean-svm's callee directly, Agave at caller sync, `updateCallerOne_growth`), the two
accept exactly the same `Allocate` requests, and both leave `space` zero bytes. -/
theorem allocate_sim (mem : UInt64 → UInt8) (inv : LeanSVM.CpiInvocation) (acc : LeanSVM.CpiAccountInfo)
    (rest : List LeanSVM.CpiAccountInfo) (space : UInt64)
    (hinfos : inv.infos = acc :: rest) (hkey : SysKey mem inv.progKeyPtr)
    (hlen : 12 ≤ inv.dataLen.toNat) (hop : memReadU32 mem inv.dataPtr = 8)
    (hsp : memReadU64 mem (inv.dataPtr + 4) = space)
    (hi : (acc.infoPtr + 16).toNat + 8 < 2 ^ 64) (hl : (acc.lamportsPtr + 8).toNat + 8 < 2 ^ 64)
    (hdp : acc.dataPtr.toNat + 10240 < 2 ^ 64)
    (d1 : Apart (acc.infoPtr + 16) 8 (acc.lamportsPtr + 8) 8)
    (d2 : Apart (acc.infoPtr + 16) 8 acc.dataPtr 10240)
    (d3 : Apart (acc.lamportsPtr + 8) 8 acc.dataPtr 10240)
    (ts : TxState) (k : Nat) (a0 : InstrAcct) (d : Bytes) (rel : Release)
    (hk : ts.key k = Ids.systemProgram) (hx : a0.txIdx < ts.accts.length)
    (cL : (ts.acct a0.txIdx).data.length = acc.dataLen.toNat)
    (cw : a0.writable = acc.isWritable)
    (hsmall : space.toNat ≤ 10240) (pre : AllocatePre ts a0 space.toNat) :
    let r := defaultCpiHandler mem inv
    (r.1 = 0 ↔ ∃ ts', sysAllocate (sctx ts k [a0] d rel) ts 0 (ts.key a0.txIdx, none)
      space.toNat = .ok ts') ∧
    ∀ ts', sysAllocate (sctx ts k [a0] d rel) ts 0 (ts.key a0.txIdx, none) space.toNat = .ok ts' →
      (ts'.acct a0.txIdx).data = List.replicate space.toNat 0 ∧
      memReadU64 r.2 (acc.lamportsPtr + 8) = space ∧
      (∀ q, acc.dataPtr.toNat ≤ q.toNat → q.toNat < acc.dataPtr.toNat + space.toNat → r.2 q = 0) := by
  intro r
  obtain ⟨liff, _, lacc⟩ := lean_allocate mem inv acc rest space hinfos hkey hlen hop hsp hi hl
    hdp d1 d2 d3
  have siff := sol_allocate_ok_iff ts k a0 d rel space.toNat hk hx
  obtain ⟨p1, p2, p3⟩ := pre
  have hiff : r.1 = 0 ↔ ∃ ts', sysAllocate (sctx ts k [a0] d rel) ts 0 (ts.key a0.txIdx, none)
      space.toNat = .ok ts' := by
    rw [siff, liff]
    unfold SolAllocateOk
    rw [cw]
    have e : acc.dataLen = 0 ↔ (ts.acct a0.txIdx).data = [] := by
      rw [← List.length_eq_zero_iff, cL]
      constructor
      · intro h; rw [h]; rfl
      · intro h; exact UInt64.toNat_inj.mp (by rw [h]; rfl)
    rw [e]
    constructor
    · intro ⟨w, z, _⟩
      exact ⟨p1, z, p2, Nat.le_trans hsmall (by decide), p3, w⟩
    · intro ⟨_, z, _, _, _, w⟩; exact ⟨w, z, hsmall⟩
  refine ⟨hiff, fun ts' h => ?_⟩
  obtain ⟨e0, _⟩ := sol_allocate_effect ts ts' k a0 d rel space.toNat hk hx h
  obtain ⟨_, m1, mz, _⟩ := lacc (hiff.mpr ⟨ts', h⟩)
  exact ⟨by rw [e0], m1, mz⟩

/-! ## Assign -/

/-- The checks Agave's `Assign` makes that lean-svm's callee does not: the account signs, is
owned by the System program and has all-zero data; and the new owner is not the System
program (Agave accepts a no-op `Assign` to the current owner without a writable flag). -/
def AssignPre (ts : TxState) (a0 : InstrAcct) (w : Pubkey) : Prop :=
  a0.signer = true ∧ (ts.acct a0.txIdx).owner = Ids.systemProgram ∧
    isZeroed (ts.acct a0.txIdx).data = true ∧ w ≠ Ids.systemProgram

/-- **Assign simulation.** Under `AssignPre`, the two accept exactly the same `Assign`
requests, and both leave the owner equal to the 32 request bytes. -/
theorem assign_sim (mem : UInt64 → UInt8) (inv : LeanSVM.CpiInvocation) (acc : LeanSVM.CpiAccountInfo)
    (rest : List LeanSVM.CpiAccountInfo)
    (hinfos : inv.infos = acc :: rest) (hkey : SysKey mem inv.progKeyPtr)
    (hlen : 36 ≤ inv.dataLen.toNat) (hop : memReadU32 mem inv.dataPtr = 1)
    (ho : acc.ownerPtr.toNat + 32 < 2 ^ 64) (hw : (inv.dataPtr + 4).toNat + 32 < 2 ^ 64)
    (dd : Apart acc.ownerPtr 32 (inv.dataPtr + 4) 32)
    (ts : TxState) (k : Nat) (a0 : InstrAcct) (d : Bytes) (rel : Release) (w : Pubkey)
    (hk : ts.key k = Ids.systemProgram) (hx : a0.txIdx < ts.accts.length)
    (cO : ∀ i, i < 32 → mem (inv.dataPtr + 4 + UInt64.ofNat i) = w.bytes.getD i 0)
    (cw : a0.writable = acc.isWritable) (pre : AssignPre ts a0 w) :
    let r := defaultCpiHandler mem inv
    (r.1 = 0 ↔ ∃ ts', sysAssign (sctx ts k [a0] d rel) ts 0 (ts.key a0.txIdx, none) w = .ok ts') ∧
    ∀ ts', sysAssign (sctx ts k [a0] d rel) ts 0 (ts.key a0.txIdx, none) w = .ok ts' →
      (ts'.acct a0.txIdx).owner = w ∧
      ∀ i, i < 32 → r.2 (acc.ownerPtr + UInt64.ofNat i) = (ts'.acct a0.txIdx).owner.bytes.getD i 0 := by
  intro r
  obtain ⟨liff, _, lacc⟩ := lean_assign mem inv acc rest hinfos hkey hlen hop ho hw dd
  have siff := sol_assign_ok_iff ts k a0 d rel w hk hx
  obtain ⟨p1, p2, p3, p4⟩ := pre
  have hiff : r.1 = 0 ↔
      ∃ ts', sysAssign (sctx ts k [a0] d rel) ts 0 (ts.key a0.txIdx, none) w = .ok ts' := by
    rw [siff, liff]
    unfold SolAssignOk
    rw [cw]
    constructor
    · intro hw'; exact Or.inr ⟨p1, p2, hw', p3⟩
    · rintro (h | ⟨_, _, hw', _⟩)
      · exact absurd (h.symm.trans p2) p4
      · exact hw'
  refine ⟨hiff, fun ts' h => ?_⟩
  obtain ⟨e0, _⟩ := sol_assign_effect ts ts' k a0 d rel w hk hx h
  obtain ⟨mo, _⟩ := lacc (hiff.mpr ⟨ts', h⟩)
  have eo : (ts'.acct a0.txIdx).owner = w := by rw [e0]
  refine ⟨eo, fun i hi => ?_⟩
  rw [mo i hi, cO i hi, eo]

/-! ## Agave's caller-sync growth bound -/

/-- `update_caller_account` rejects an account that grew past its serialized length plus the
caller's growth bound. For an account serialized empty that is `space > 10240`, which is the
bound lean-svm's callee checks itself. -/
theorem updateCallerOne_growth (p : Profile) (c : InvCtx) (st : InvState) (x : Translated)
    (hgrow : x.ser.entryLen + callerMaxIncrease p c < (st.ts.acct x.t).data.length)
    (hchg : x.info.dataLen ≠ (st.ts.acct x.t).data.length) :
    updateCallerOne p c st x = .error .InvalidRealloc := by
  unfold updateCallerOne
  simp only []
  rw [if_pos (by simp [hgrow, hchg])]

end HookVerif.SysModel
