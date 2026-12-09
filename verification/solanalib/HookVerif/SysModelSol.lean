/-
  HookVerif.SysModelSol
  Solanalib's System program on the three requests the hook sends (Transfer, Allocate,
  Assign), in closed form: exactly when each succeeds and what it changes. Also the CPI
  privilege step (`checkPrivileges`) and the caller-sync growth bound (`updateCallerOne`)
  for these requests.
-/
import HookVerif.CpiSymSystem

namespace HookVerif.SysModel
open Solanalib.Runtime

/-- Solanalib's System request data: `u32le tag ‖ u64le amount`. -/
abbrev amtData := Solanalib.Specs.Core.Instruction.systemAmountData

/-! ## Decoding the request data -/

theorem slice_u32_u64_lo (a b : Nat) : slice (u32le a ++ u64le b) 0 4 = u32le a := by
  rw [slice_append_left (by simp [u32le])]
  exact slice_zero_of_length (by simp [u32le])

theorem slice_u32_u64_hi (a b : Nat) : slice (u32le a ++ u64le b) 4 8 = u64le b := by
  rw [slice_append_right (by simp [u32le])]
  simp only [u32le, length_leBytes, Nat.sub_self]
  exact slice_zero_of_length (by simp [u64le])

theorem decode_amount (P : Prims) (tag n : Nat) (hn : n < 2 ^ 64) :
    readLE 4 (u32le tag ++ u64le n) 0 = some (tag % 2 ^ 32, 4) ∧
    readLE 8 (u32le tag ++ u64le n) 4 = some (n, 12) := by
  have hl : (u32le tag ++ u64le n).length = 12 := by simp [u32le, u64le]
  refine ⟨?_, ?_⟩
  · simp only [readLE]; rw [hl, slice_u32_u64_lo]
    simp [u32le, leNat_leBytes]
  · simp only [readLE]; rw [hl, slice_u32_u64_hi]
    simp only [u64le]
    rw [leNat_leBytes_of_lt (by simpa using hn)]
    rfl

theorem decode_transfer (P : Prims) (n : Nat) (hn : n < 2 ^ 64) :
    decodeSystemIx P (amtData 2 n) = some (.transfer n) := by
  obtain ⟨h1, h2⟩ := decode_amount P 2 n hn
  show decodeSystemIx P (u32le 2 ++ u64le n) = _
  unfold decodeSystemIx
  rw [h1]; simp only [bind, Option.bind]; rw [h2]; rfl

theorem decode_allocate (P : Prims) (n : Nat) (hn : n < 2 ^ 64) :
    decodeSystemIx P (amtData 8 n) = some (.allocate n) := by
  obtain ⟨h1, h2⟩ := decode_amount P 8 n hn
  show decodeSystemIx P (u32le 8 ++ u64le n) = _
  unfold decodeSystemIx
  rw [h1]; simp only [bind, Option.bind]; rw [h2]; rfl

theorem decode_assign (P : Prims) (w : Pubkey) :
    decodeSystemIx P (u32le 1 ++ w.bytes) = some (.assign w) := by
  have hl : (u32le 1 ++ w.bytes).length = 36 := by simp [u32le, w.length_eq]
  have h0 : slice (u32le 1 ++ w.bytes) 0 4 = u32le 1 := by
    rw [slice_append_left (by simp [u32le])]
    exact slice_zero_of_length (by simp [u32le])
  have h1 : slice (u32le 1 ++ w.bytes) 4 32 = w.bytes := by
    rw [slice_append_right (by simp [u32le])]
    simp only [u32le, length_leBytes, Nat.sub_self]
    exact slice_zero_of_length w.length_eq
  have r1 : readLE 4 (u32le 1 ++ w.bytes) 0 = some (1, 4) := by
    simp only [readLE]; rw [hl, h0]; simp [u32le, leNat_leBytes]
  have r2 : readPubkey (u32le 1 ++ w.bytes) 4 = some (w, 36) := by
    simp only [readPubkey]; rw [hl, h1, Pubkey.ofBytes_bytes]; rfl
  unfold decodeSystemIx
  rw [r1]; simp only [bind, Option.bind]; rw [r2]; rfl

/-! ## The System program on a frame carrying one of these requests -/

/-- The callee frame of a System request with accounts `accs` and data `d`. -/
def sysFrame (k : Nat) (accs : List InstrAcct) (d : Bytes) : Frame :=
  { programIdx := k, accounts := accs, data := d }

theorem systemProcess_transfer (p : Profile) (P : Prims) (ts : TxState) (k : Nat)
    (a0 a1 : InstrAcct) (n : Nat) (hn : n < 2 ^ 64) :
    systemProcess p P ts (sysFrame k [a0, a1] (amtData 2 n)) =
      some (sysTransfer ⟨ts, sysFrame k [a0, a1] (amtData 2 n), p.release⟩ ts 0 1 n) := by
  simp only [systemProcess, sysFrame, decode_transfer P n hn, needAccounts]
  rfl

theorem systemProcess_allocate (p : Profile) (P : Prims) (ts : TxState) (k : Nat)
    (a0 : InstrAcct) (n : Nat) (hn : n < 2 ^ 64) :
    systemProcess p P ts (sysFrame k [a0] (amtData 8 n)) =
      some (sysAllocate ⟨ts, sysFrame k [a0] (amtData 8 n), p.release⟩ ts 0
        (ts.key a0.txIdx, none) n) := by
  simp only [systemProcess, sysFrame, decode_allocate P n hn, needAccounts]
  rfl

theorem systemProcess_assign (p : Profile) (P : Prims) (ts : TxState) (k : Nat)
    (a0 : InstrAcct) (w : Pubkey) :
    systemProcess p P ts (sysFrame k [a0] (u32le 1 ++ w.bytes)) =
      some (sysAssign ⟨ts, sysFrame k [a0] (u32le 1 ++ w.bytes), p.release⟩ ts 0
        (ts.key a0.txIdx, none) w) := by
  simp only [systemProcess, sysFrame, decode_assign P w, needAccounts]
  rfl

/-! ## Closed forms -/

/-- The System context of a callee frame. -/
abbrev sctx (ts : TxState) (k : Nat) (accs : List InstrAcct) (d : Bytes) (r : Release) : SysCtx :=
  ⟨ts, sysFrame k accs d, r⟩

@[simp] theorem acct_delta (ts : TxState) (d : Int) (i : Nat) :
    ({ ts with lamportsDelta := d } : TxState).acct i = ts.acct i := rfl
@[simp] theorem accts_delta (ts : TxState) (d : Int) :
    ({ ts with lamportsDelta := d } : TxState).accts = ts.accts := rfl
@[simp] theorem acct_resize (ts : TxState) (d : Int) (i : Nat) :
    ({ ts with resizeDelta := d } : TxState).acct i = ts.acct i := rfl
@[simp] theorem accts_resize (ts : TxState) (d : Int) :
    ({ ts with resizeDelta := d } : TxState).accts = ts.accts := rfl

/-- When Solanalib's System `Transfer` of `n > 0` lamports from callee account 0 to callee
account 1 (distinct, in range, the program being the System program) succeeds. -/
def SolTransferOk (ts : TxState) (a0 a1 : InstrAcct) (n : Nat) : Prop :=
  a0.signer = true ∧ (ts.acct a0.txIdx).data = [] ∧ n ≤ (ts.acct a0.txIdx).lamports ∧
  (ts.acct a0.txIdx).owner = Ids.systemProgram ∧ a0.writable = true ∧ a1.writable = true ∧
  (ts.acct a1.txIdx).lamports + n < 2 ^ 64

/-- What a successful `setLamports` changes. -/
theorem setLamports_eff {ts ts' : TxState} {sc : SetterCtx} {v : Nat}
    (h : setLamports ts sc v = .ok ts') :
    ts'.acct sc.txIdx = { ts.acct sc.txIdx with lamports := v } ∧
    (∀ q, q ≠ sc.txIdx → ts'.acct q = ts.acct q) ∧ ts'.keys = ts.keys ∧
    ts'.accts.length = ts.accts.length := by
  unfold setLamports at h
  split at h
  · rename_i hi
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · rename_i hv
          cases h
          exact ⟨by rw [hv], fun _ _ => rfl, rfl, rfl⟩
        · cases h
          exact ⟨TxState.acct_setAcct_self _ _ _ hi,
            fun q hq => TxState.acct_setAcct_ne _ _ _ _ (Ne.symm hq), rfl,
            TxState.length_setAcct _ _ _⟩
  · cases h

theorem setLamports_ok_iff (ts : TxState) (sc : SetterCtx) (v : Nat) :
    (∃ ts', setLamports ts sc v = .ok ts') ↔
      sc.txIdx < ts.accts.length ∧ ¬ (sc.owned ts = false ∧ v < (ts.acct sc.txIdx).lamports) ∧
      sc.writable = true := by
  unfold setLamports
  by_cases hi : sc.txIdx < ts.accts.length <;> simp only [hi, if_true, if_false]
  · by_cases ho : sc.owned ts = false ∧ v < (ts.acct sc.txIdx).lamports
    · simp [ho]
    · simp only [ho, if_false]
      by_cases hw : sc.writable <;> simp [hw]
      split <;> simp
  · simp

theorem sol_transfer_ok_iff (ts : TxState) (k : Nat) (a0 a1 : InstrAcct) (d : Bytes) (r : Release)
    (n : Nat) (hk : ts.key k = Ids.systemProgram) (hne : a0.txIdx ≠ a1.txIdx)
    (hi : a0.txIdx < ts.accts.length) (hj : a1.txIdx < ts.accts.length) (hn : 0 < n) :
    (∃ ts', sysTransfer (sctx ts k [a0, a1] d r) ts 0 1 n = .ok ts') ↔ SolTransferOk ts a0 a1 n := by
  unfold sysTransfer sysTransferVerified checkedSubLamports checkedAddLamports SolTransferOk
  simp only [SysCtx.acctAt, SysCtx.sc, setterCtxOf, sysFrame, List.getD_cons_zero,
    List.getD_cons_succ, U64_LIMIT]
  by_cases s0 : a0.signer <;> simp only [s0, Bool.not_true, Bool.not_false, if_true, if_false]
  · by_cases e0 : (ts.acct a0.txIdx).data = []
    · simp only [e0, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, if_false]
      by_cases l0 : (ts.acct a0.txIdx).lamports < n
      · simp [l0]; omega
      · simp only [l0, if_false]
        have hv : (ts.acct a0.txIdx).lamports - n < (ts.acct a0.txIdx).lamports := by omega
        cases h1 : setLamports ts ⟨ts.key k, a0.txIdx, a0.writable, r⟩
            ((ts.acct a0.txIdx).lamports - n) with
        | error e =>
          simp only [reduceCtorEq, exists_false, false_iff]
          intro ⟨_, _, _, o0, w0, _, _⟩
          have := (setLamports_ok_iff ts ⟨ts.key k, a0.txIdx, a0.writable, r⟩
            ((ts.acct a0.txIdx).lamports - n)).mpr
              ⟨hi, by simp [SetterCtx.owned, hk, o0], w0⟩
          rw [h1] at this; simp at this
        | ok ts1 =>
          obtain ⟨_, f1, k1, n1⟩ := setLamports_eff h1
          obtain ⟨_, o1, w1⟩ := (setLamports_ok_iff _ _ _).mp ⟨ts1, h1⟩
          have o0 : (ts.acct a0.txIdx).owner = Ids.systemProgram := by
            refine Classical.byContradiction fun hc => o1 ⟨?_, hv⟩
            simp [SetterCtx.owned, hk, hc]
          have b1 : ts1.acct a1.txIdx = ts.acct a1.txIdx := f1 _ (Ne.symm hne)
          have kk : ts1.key k = ts.key k := by simp [TxState.key, k1]
          simp only [b1, kk, true_and, e0, o0, Nat.not_lt.mp l0, w1]
          by_cases ov : 18446744073709551616 ≤ (ts.acct a1.txIdx).lamports + n
          · simp [ov]
          · simp only [ov, if_false]
            rw [setLamports_ok_iff]
            simp only [SetterCtx.owned, b1, n1, hj, true_and]
            constructor
            · intro ⟨_, hw⟩; exact ⟨w1, hw, by omega⟩
            · intro ⟨_, hw, _⟩; exact ⟨fun hc => absurd hc.2 (by omega), hw⟩
    · have : (ts.acct a0.txIdx).data.isEmpty = false := by
        cases h : (ts.acct a0.txIdx).data <;> simp_all
      simp [this, e0]
  · simp

theorem checkedSub_eff {ts ts' : TxState} {sc : SetterCtx} {n : Nat}
    (h : checkedSubLamports ts sc n = .ok ts') :
    setLamports ts sc ((ts.acct sc.txIdx).lamports - n) = .ok ts' := by
  unfold checkedSubLamports at h; split at h
  · cases h
  · exact h

theorem checkedAdd_eff {ts ts' : TxState} {sc : SetterCtx} {n : Nat}
    (h : checkedAddLamports ts sc n = .ok ts') :
    setLamports ts sc ((ts.acct sc.txIdx).lamports + n) = .ok ts' := by
  unfold checkedAddLamports at h; split at h
  · cases h
  · exact h

theorem sol_transfer_effect (ts ts' : TxState) (k : Nat) (a0 a1 : InstrAcct) (d : Bytes)
    (r : Release) (n : Nat) (hne : a0.txIdx ≠ a1.txIdx)
    (h : sysTransfer (sctx ts k [a0, a1] d r) ts 0 1 n = .ok ts') :
    ts'.acct a0.txIdx = { ts.acct a0.txIdx with lamports := (ts.acct a0.txIdx).lamports - n } ∧
    ts'.acct a1.txIdx = { ts.acct a1.txIdx with lamports := (ts.acct a1.txIdx).lamports + n } ∧
    ∀ q, q ≠ a0.txIdx → q ≠ a1.txIdx → ts'.acct q = ts.acct q := by
  unfold sysTransfer sysTransferVerified at h
  simp only [SysCtx.acctAt, SysCtx.sc, setterCtxOf, sysFrame, List.getD_cons_zero,
    List.getD_cons_succ] at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h
  · cases h
  · rename_i ts1 h1
    obtain ⟨e1, f1, _, _⟩ := setLamports_eff (checkedSub_eff h1)
    obtain ⟨e2, f2, _, _⟩ := setLamports_eff (checkedAdd_eff h)
    have b1 : ts1.acct a1.txIdx = ts.acct a1.txIdx := f1 _ (Ne.symm hne)
    simp only [b1] at e2
    refine ⟨?_, e2, ?_⟩
    · rw [f2 _ hne]; exact e1
    · intro q h0 h1'
      rw [f2 _ h1', f1 _ h0]

/-- When Solanalib's System `Allocate` of `s` bytes for callee account 0 succeeds. -/
def SolAllocateOk (ts : TxState) (a0 : InstrAcct) (s : Nat) : Prop :=
  a0.signer = true ∧ (ts.acct a0.txIdx).data = [] ∧
  (ts.acct a0.txIdx).owner = Ids.systemProgram ∧ s ≤ MAX_ACCOUNT_DATA_LEN ∧
  ts.resizeDelta + (s : Int) ≤ (MAX_ACCOUNT_DATA_GROWTH_PER_TRANSACTION : Int) ∧
  a0.writable = true

theorem setDataLength_ok_iff (ts : TxState) (sc : SetterCtx) (n : Nat) :
    (∃ ts', setDataLength ts sc n = .ok ts') ↔
      sc.txIdx < ts.accts.length ∧ canDataBeResized ts sc n = .ok () := by
  unfold setDataLength
  by_cases hi : sc.txIdx < ts.accts.length
  · simp only [hi, if_true, true_and]
    cases hc : canDataBeResized ts sc n with
    | error e => simp
    | ok u => cases u; simp only [exists_const]; split <;> simp
  · simp [hi]

theorem setDataLength_eff {ts ts' : TxState} {sc : SetterCtx} {n : Nat}
    (h : setDataLength ts sc n = .ok ts') :
    ts'.acct sc.txIdx = { ts.acct sc.txIdx with data := resizeZero (ts.acct sc.txIdx).data n } ∧
    ∀ q, q ≠ sc.txIdx → ts'.acct q = ts.acct q := by
  unfold setDataLength at h
  split at h
  · rename_i hi
    split at h
    · cases h
    · split at h
      · rename_i hl
        cases h
        refine ⟨?_, fun _ _ => rfl⟩
        have : resizeZero (ts.acct sc.txIdx).data n = (ts.acct sc.txIdx).data := by
          rw [← hl]; simp [resizeZero]
        rw [this]
      · cases h
        exact ⟨TxState.acct_setAcct_self _ _ _ hi,
          fun q hq => TxState.acct_setAcct_ne _ _ _ _ (Ne.symm hq)⟩
  · cases h

/-- `can_data_be_resized` for an account the setter's program owns. -/
theorem canDataBeResized_owned (ts : TxState) (sc : SetterCtx) (n : Nat)
    (ho : sc.owned ts = true) :
    canDataBeResized ts sc n = .ok () ↔
      n ≤ MAX_ACCOUNT_DATA_LEN ∧
      ts.resizeDelta + ((n : Int) - (ts.acct sc.txIdx).data.length) ≤
        (MAX_ACCOUNT_DATA_GROWTH_PER_TRANSACTION : Int) ∧ sc.writable = true := by
  unfold canDataBeResized txCanDataBeResized canDataBeChanged
  simp only [ho, Bool.true_eq_false, and_false, if_false]
  by_cases m : MAX_ACCOUNT_DATA_LEN < n
  · simp only [m, if_true]; simp; omega
  · simp only [m, if_false]
    by_cases g : (MAX_ACCOUNT_DATA_GROWTH_PER_TRANSACTION : Int) <
        ts.resizeDelta + ((n : Int) - (ts.acct sc.txIdx).data.length)
    · simp only [g, if_true]; simp; omega
    · simp only [g, if_false]
      by_cases w : sc.writable <;> simp [w] <;> omega

theorem addrSigned_one (ts : TxState) (k : Nat) (a0 : InstrAcct) (d : Bytes) (r : Release) :
    addrSigned (sctx ts k [a0] d r) (ts.key a0.txIdx, none) = a0.signer := by
  simp [addrSigned, SysCtx.isSigner, sysFrame]

theorem sol_allocate_ok_iff (ts : TxState) (k : Nat) (a0 : InstrAcct) (d : Bytes) (r : Release)
    (s : Nat) (hk : ts.key k = Ids.systemProgram) (hi : a0.txIdx < ts.accts.length) :
    (∃ ts', sysAllocate (sctx ts k [a0] d r) ts 0 (ts.key a0.txIdx, none) s = .ok ts') ↔
      SolAllocateOk ts a0 s := by
  unfold sysAllocate SolAllocateOk
  rw [addrSigned_one]
  simp only [SysCtx.acctAt, SysCtx.sc, sysFrame, List.getD_cons_zero]
  by_cases s0 : a0.signer
  · simp only [s0, Bool.not_true, Bool.false_eq_true, if_false, true_and]
    by_cases e0 : (ts.acct a0.txIdx).data = []
    · by_cases o0 : (ts.acct a0.txIdx).owner = Ids.systemProgram
      · simp only [e0, o0, List.isEmpty_nil, Bool.not_true, ne_eq, not_true_eq_false,
          decide_false, Bool.or_self, Bool.false_eq_true, if_false, true_and]
        by_cases m0 : MAX_ACCOUNT_DATA_LEN < s
        · have : ¬ s ≤ MAX_ACCOUNT_DATA_LEN := by omega
          simp [m0, this]
        · simp only [m0, if_false]
          rw [setDataLength_ok_iff, canDataBeResized_owned _ _ _
            (by simp [SetterCtx.owned, setterCtxOf, hk, o0])]
          simp only [setterCtxOf, e0, List.length_nil, hi, true_and]
          constructor
          · intro ⟨_, g, w⟩; exact ⟨by omega, by omega, w⟩
          · intro ⟨_, g, w⟩; exact ⟨by omega, by omega, w⟩
      · simp [o0]
    · have : (ts.acct a0.txIdx).data.isEmpty = false := by
        cases h : (ts.acct a0.txIdx).data <;> simp_all
      simp [this, e0]
  · simp [s0]

theorem sol_allocate_effect (ts ts' : TxState) (k : Nat) (a0 : InstrAcct) (d : Bytes) (r : Release)
    (s : Nat) (hk : ts.key k = Ids.systemProgram) (hi : a0.txIdx < ts.accts.length)
    (h : sysAllocate (sctx ts k [a0] d r) ts 0 (ts.key a0.txIdx, none) s = .ok ts') :
    ts'.acct a0.txIdx = { ts.acct a0.txIdx with data := List.replicate s 0 } ∧
    ∀ q, q ≠ a0.txIdx → ts'.acct q = ts.acct q := by
  obtain ⟨s0, e0, o0, m0, _, _⟩ := (sol_allocate_ok_iff ts k a0 d r s hk hi).mp ⟨ts', h⟩
  have m0' : ¬ MAX_ACCOUNT_DATA_LEN < s := by omega
  unfold sysAllocate at h
  rw [addrSigned_one] at h
  simp only [SysCtx.acctAt, sysFrame, List.getD_cons_zero, s0, e0, o0, List.isEmpty_nil,
    Bool.not_true, ne_eq, not_true_eq_false, decide_false, Bool.or_self, Bool.false_eq_true,
    if_false, m0'] at h
  obtain ⟨e1, f1⟩ := setDataLength_eff h
  refine ⟨?_, f1⟩
  rw [show a0.txIdx = (SysCtx.sc (sctx ts k [a0] d r) ts 0).txIdx from rfl, e1]
  simp [SysCtx.sc, SysCtx.acctAt, setterCtxOf, sysFrame, e0, resizeZero]

/-- When Solanalib's System `Assign` of callee account 0 to `w` succeeds. -/
def SolAssignOk (ts : TxState) (a0 : InstrAcct) (w : Pubkey) : Prop :=
  (ts.acct a0.txIdx).owner = w ∨
  (a0.signer = true ∧ (ts.acct a0.txIdx).owner = Ids.systemProgram ∧ a0.writable = true ∧
    isZeroed (ts.acct a0.txIdx).data = true)

theorem sol_assign_ok_iff (ts : TxState) (k : Nat) (a0 : InstrAcct) (d : Bytes) (r : Release)
    (w : Pubkey) (hk : ts.key k = Ids.systemProgram) (hi : a0.txIdx < ts.accts.length) :
    (∃ ts', sysAssign (sctx ts k [a0] d r) ts 0 (ts.key a0.txIdx, none) w = .ok ts') ↔
      SolAssignOk ts a0 w := by
  unfold sysAssign addrSigned SysCtx.isSigner setOwner SolAssignOk
  simp only [SysCtx.acctAt, SysCtx.sc, setterCtxOf, SetterCtx.owned, sysFrame, hk,
    List.getD_cons_zero, List.any_cons, List.any_nil, beq_self_eq_true, Bool.and_true,
    Bool.or_false]
  by_cases ow : (ts.acct a0.txIdx).owner = w
  · simp [ow]
  · simp only [ow, if_false, false_or]
    by_cases s0 : a0.signer <;> simp only [s0, Bool.not_true, Bool.not_false] <;> simp [hi]
    by_cases o0 : (ts.acct a0.txIdx).owner = Ids.systemProgram <;> simp [o0]
    by_cases w0 : a0.writable <;> simp [w0]
    by_cases z0 : isZeroed (ts.acct a0.txIdx).data <;> simp [z0, ow]

theorem sol_assign_effect (ts ts' : TxState) (k : Nat) (a0 : InstrAcct) (d : Bytes) (r : Release)
    (w : Pubkey) (hk : ts.key k = Ids.systemProgram) (hi : a0.txIdx < ts.accts.length)
    (h : sysAssign (sctx ts k [a0] d r) ts 0 (ts.key a0.txIdx, none) w = .ok ts') :
    ts'.acct a0.txIdx = { ts.acct a0.txIdx with owner := w } ∧
    ∀ q, q ≠ a0.txIdx → ts'.acct q = ts.acct q := by
  unfold sysAssign addrSigned SysCtx.isSigner setOwner at h
  simp only [SysCtx.acctAt, SysCtx.sc, setterCtxOf, SetterCtx.owned, sysFrame, hk,
    List.getD_cons_zero, List.any_cons, List.any_nil, beq_self_eq_true, Bool.and_true,
    Bool.or_false, hi, if_true] at h
  by_cases ow : (ts.acct a0.txIdx).owner = w
  · simp only [ow, if_true] at h
    cases h
    refine ⟨?_, fun _ _ => rfl⟩
    rw [← ow]
  · simp only [ow, if_false] at h
    repeat' (split at h)
    all_goals first
      | (cases h
         exact ⟨TxState.acct_setAcct_self _ _ _ hi,
           fun q hq => TxState.acct_setAcct_ne _ _ _ _ (Ne.symm hq)⟩)
      | cases h

end HookVerif.SysModel
