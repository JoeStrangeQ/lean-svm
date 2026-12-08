/-
  HookVerif.BrSysWords
  From the request bytes (`systemTransfer_req` etc.) to the words the System simulations read
  (`transfer_sim` etc.): the op word and the amount, or the owner bytes, at the data pointer.
-/
import HookVerif.CpiSymSystem
import HookVerif.SysModelSim
import HookVerif.ReadBack
import HookVerif.ByteArith

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI
open Solanalib.Runtime (Bytes Pubkey CpiInstruction CpiMeta leBytes leNat)
open Solanalib.Specs.Core (Instruction.systemTransfer Instruction.systemAllocate
  Instruction.systemAssign Instruction.systemProgramId)

/-! ## Bytes to words -/

/-- Byte `i` of `readBytes p n` is the memory byte at `p + i`. -/
theorem br_readBytes_getD (s : SvmState) :
    ∀ (p : UInt64) (n i : Nat), i < n → (s.readBytes p n).getD i 0 = s.mem (p + UInt64.ofNat i)
  | _, 0, _, h => absurd h (Nat.not_lt_zero _)
  | p, n + 1, 0, _ => by simp [SvmState.readBytes, SvmState.readU8]
  | p, n + 1, i + 1, h => by
    simp only [SvmState.readBytes, List.getD_cons_succ]
    rw [br_readBytes_getD s (p + 1) n i (by omega)]
    congr 1
    rw [UInt64.add_assoc]; congr 1
    rw [UInt64.ofNat_add, UInt64.add_comm]; rfl

/-- Four bytes `u32le v` at `p` read as the word `v`. -/
theorem br_readU32_of_bytes (s : SvmState) (p : UInt64) (v : Nat) (hv : v < 2 ^ 32)
    (h : s.readBytes p 4 = Solanalib.Runtime.u32le v) : memReadU32 s.mem p = UInt32.ofNat v := by
  have e : memReadU32 s.mem p = s.readU32 p := rfl
  rw [e]
  apply UInt32.toNat_inj.mp
  rw [readU32_toNat]
  simp only [SvmState.readBytes, SvmState.readU8, Solanalib.Runtime.u32le, leBytes,
    List.cons.injEq, and_true, UInt64.add_assoc, UInt64.reduceAdd] at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  rw [h0, h1, h2, h3]
  simp only [UInt8.toNat_ofNat', UInt32.toNat_ofNat']
  omega

/-- Eight bytes `u64le v` at `p` read as the word `v`. -/
theorem br_readU64_of_bytes (s : SvmState) (p : UInt64) (v : Nat) (hv : v < 2 ^ 64)
    (h : s.readBytes p 8 = Solanalib.Runtime.u64le v) : memReadU64 s.mem p = UInt64.ofNat v := by
  rw [memReadU64_eq]
  apply UInt64.toNat_inj.mp
  have l := leBytes_readU64 s p
  rw [h] at l
  have := congrArg leNat l
  rw [Solanalib.Runtime.leNat_leBytes_of_lt (by have := (s.readU64 p).toNat_lt; simpa using this),
    show Solanalib.Runtime.u64le v = leBytes 8 v from rfl,
    Solanalib.Runtime.leNat_leBytes_of_lt (by simpa using hv)] at this
  rw [this, UInt64.toNat_ofNat']
  omega

/-- A `u32` tag then `rest` at `p`: the length, the tag word, and `rest` at `p + 4`. -/
theorem br_tag_split (s : SvmState) (p : UInt64) (n tag : Nat) (rest : Bytes) (ht : tag < 2 ^ 32)
    (h : s.readBytes p n = Solanalib.Runtime.u32le tag ++ rest) :
    n = 4 + rest.length ∧ memReadU32 s.mem p = UInt32.ofNat tag ∧
      s.readBytes (p + 4) rest.length = rest := by
  have hn : n = 4 + rest.length := by
    have := congrArg List.length h
    rw [readBytes_length', List.length_append] at this
    simpa [Solanalib.Runtime.u32le] using this
  subst hn
  rw [readBytes_append] at h
  obtain ⟨e1, e2⟩ := List.append_inj h (by rw [readBytes_length']; simp [Solanalib.Runtime.u32le])
  exact ⟨rfl, br_readU32_of_bytes s p tag ht e1, e2⟩

/-- `systemAmountData tag amt` at `p`: 12 bytes, the tag word at `p`, the amount at `p + 4`. -/
theorem br_amountData_words (s : SvmState) (p : UInt64) (n tag amt : Nat) (ht : tag < 2 ^ 32)
    (ha : amt < 2 ^ 64) (h : s.readBytes p n = Solanalib.Specs.Core.Instruction.systemAmountData tag amt) :
    n = 12 ∧ memReadU32 s.mem p = UInt32.ofNat tag ∧ memReadU64 s.mem (p + 4) = UInt64.ofNat amt := by
  obtain ⟨hn, h1, h2⟩ := br_tag_split s p n tag _ ht h
  have l8 : (Solanalib.Runtime.u64le amt).length = 8 := by simp [Solanalib.Runtime.u64le]
  rw [l8] at h2 hn
  exact ⟨hn, h1, br_readU64_of_bytes s (p + 4) amt ha h2⟩

/-- Assign data (`u32le 1 ++ owner`) at `p`: 36 bytes, the tag word, and the owner bytes. -/
theorem br_assignData_words (s : SvmState) (p : UInt64) (n : Nat) (w : Pubkey)
    (h : s.readBytes p n = Solanalib.Runtime.u32le 1 ++ w.bytes) :
    n = 36 ∧ memReadU32 s.mem p = 1 ∧
      ∀ i, i < 32 → s.mem (p + 4 + UInt64.ofNat i) = w.bytes.getD i 0 := by
  obtain ⟨hn, h1, h2⟩ := br_tag_split s p n 1 _ (by decide) h
  rw [w.length_eq] at h2 hn
  refine ⟨hn, h1, fun i hi => ?_⟩
  rw [← h2, br_readBytes_getD s _ 32 i hi]

/-! ## The hook's requests -/

/-- The words `transfer_sim` reads, from the request `systemTransfer_req` proves.
`inv.dataPtr` / `inv.dataLen` are the `SolInstruction` fields at `ix` (as in
`decodeCpiInvocation`). -/
theorem br_transfer_words (s s1 : SvmState) (ix : UInt64) (f t sys : UInt64) (lam : UInt64)
    (inv : LeanSVM.CpiInvocation)
    (hreq : reqOf s1 ix = { Instruction.systemTransfer (keyOf s f) (keyOf s t) lam.toNat with
      programId := keyOf s sys })
    (hdp : inv.dataPtr = s1.readU64 (ix + 24)) (hdl : inv.dataLen = s1.readU64 (ix + 32)) :
    12 ≤ inv.dataLen.toNat ∧ memReadU32 s1.mem inv.dataPtr = 2 ∧
      memReadU64 s1.mem (inv.dataPtr + 4) = lam := by
  have hd := congrArg CpiInstruction.data hreq
  simp only [reqOf, Instruction.systemTransfer] at hd
  rw [← hdp, ← hdl] at hd
  obtain ⟨n, o, a⟩ := br_amountData_words s1 _ _ 2 lam.toNat (by decide) lam.toNat_lt hd
  exact ⟨by omega, o, by rw [a, UInt64.ofNat_toNat]⟩

/-- The words `allocate_sim` reads, from the request `systemAllocate_req` proves. -/
theorem br_allocate_words (s s1 : SvmState) (ix : UInt64) (pda sys : UInt64) (space : UInt64)
    (inv : LeanSVM.CpiInvocation)
    (hreq : reqOf s1 ix = { Instruction.systemAllocate (keyOf s pda) space.toNat with
      programId := keyOf s sys })
    (hdp : inv.dataPtr = s1.readU64 (ix + 24)) (hdl : inv.dataLen = s1.readU64 (ix + 32)) :
    12 ≤ inv.dataLen.toNat ∧ memReadU32 s1.mem inv.dataPtr = 8 ∧
      memReadU64 s1.mem (inv.dataPtr + 4) = space := by
  have hd := congrArg CpiInstruction.data hreq
  simp only [reqOf, Instruction.systemAllocate] at hd
  rw [← hdp, ← hdl] at hd
  obtain ⟨n, o, a⟩ := br_amountData_words s1 _ _ 8 space.toNat (by decide) space.toNat_lt hd
  exact ⟨by omega, o, by rw [a, UInt64.ofNat_toNat]⟩

/-- The words `assign_sim` reads, from the request `systemAssign_req` proves: the op word and
the new owner's bytes `keyOf s owner` at `dataPtr + 4`. -/
theorem br_assign_words (s s1 : SvmState) (ix : UInt64) (pda owner sys : UInt64)
    (inv : LeanSVM.CpiInvocation)
    (hreq : reqOf s1 ix = { Instruction.systemAssign (keyOf s pda) (keyOf s owner) with
      programId := keyOf s sys })
    (hdp : inv.dataPtr = s1.readU64 (ix + 24)) (hdl : inv.dataLen = s1.readU64 (ix + 32)) :
    36 ≤ inv.dataLen.toNat ∧ memReadU32 s1.mem inv.dataPtr = 1 ∧
      ∀ i, i < 32 → s1.mem (inv.dataPtr + 4 + UInt64.ofNat i) = (keyOf s owner).bytes.getD i 0 := by
  have hd := congrArg CpiInstruction.data hreq
  simp only [reqOf, Instruction.systemAssign] at hd
  rw [← hdp, ← hdl] at hd
  obtain ⟨n, o, a⟩ := br_assignData_words s1 _ _ _ hd
  exact ⟨by omega, o, a⟩

/-- `decodeCpiInvocation` meets the field hypotheses above by definition. -/
theorem br_decode_fields (mem : UInt64 → UInt8) (ix a b c d : UInt64) :
    (decodeCpiInvocation mem ix a b c d).dataPtr = memReadU64 mem (ix + 24) ∧
      (decodeCpiInvocation mem ix a b c d).dataLen = memReadU64 mem (ix + 32) := ⟨rfl, rfl⟩

/-- **Every hook `Transfer` CPI.** For every input, the request `systemTransfer` hands
`sol_invoke_signed_c` decodes (`decodeCpiInvocation`) to the words `transfer_sim` needs. -/
theorem br_systemTransfer_words (sys f t : AccountView) (lam : UInt64) (s : SvmState)
    (hsp : STACK_LO + 200 ≤ s.stackSp.toNat) (hsp2 : s.stackSp.toNat ≤ STACK_HI)
    (Rs : OffStackRange (sys + 8) 32) (Rf : OffStackRange (f + 8) 32)
    (Rt : OffStackRange (t + 8) 32) :
    ∃ s1 : SvmState, s1.stackSp = s.stackSp - 200 ∧
      systemTransfer sys f t lam s =
        (do let rc ← sysInvokeSignedC (s.stackSp - 200) (s.stackSp - 200 + 72) 2 0 0
            SolanaM.require (rc == 0) rc) s1 ∧
      ∀ a b c d, let inv := decodeCpiInvocation s1.mem (s.stackSp - 200) a b c d
        12 ≤ inv.dataLen.toNat ∧ memReadU32 s1.mem inv.dataPtr = 2 ∧
          memReadU64 s1.mem (inv.dataPtr + 4) = lam := by
  obtain ⟨s1, -, -, e1, e2, e3⟩ := systemTransfer_req sys f t lam s hsp hsp2 Rs Rf Rt
  exact ⟨s1, e1, e2, fun a b c d => br_transfer_words s s1 _ _ _ _ lam _ e3 rfl rfl⟩

end HookVerif

namespace HookVerif.SysModel
open LeanSVM
open Solanalib.Runtime
open HookVerif (reqOf keyOf br_transfer_words br_allocate_words br_assign_words)

/-- **Transfer simulation on the hook's request.** `transfer_sim` with the op word and amount
discharged from the request bytes (`systemTransfer_req`). -/
theorem br_transfer_sim_req (s s1 : LeanSVM.SvmState) (ix f t sys lam : UInt64)
    (inv : LeanSVM.CpiInvocation) (src dst : LeanSVM.CpiAccountInfo)
    (rest : List LeanSVM.CpiAccountInfo)
    (hreq : reqOf s1 ix = { Solanalib.Specs.Core.Instruction.systemTransfer (keyOf s f)
      (keyOf s t) lam.toNat with programId := keyOf s sys })
    (hdp : inv.dataPtr = s1.readU64 (ix + 24)) (hdl : inv.dataLen = s1.readU64 (ix + 32))
    (hinfos : inv.infos = src :: dst :: rest) (hkey : SysKey s1.mem inv.progKeyPtr)
    (hs : src.lamportsPtr.toNat + 8 < 2 ^ 64) (hd : dst.lamportsPtr.toNat + 8 < 2 ^ 64)
    (hdis : Apart src.lamportsPtr 8 dst.lamportsPtr 8)
    (ts : TxState) (k : Nat) (a0 a1 : InstrAcct) (d : Bytes) (rel : Release)
    (hk : ts.key k = Ids.systemProgram) (hne : a0.txIdx ≠ a1.txIdx)
    (hi : a0.txIdx < ts.accts.length) (hj : a1.txIdx < ts.accts.length)
    (cS : (ts.acct a0.txIdx).lamports = (memReadU64 s1.mem src.lamportsPtr).toNat)
    (cD : (ts.acct a1.txIdx).lamports = (memReadU64 s1.mem dst.lamportsPtr).toNat)
    (cf : TransferFields s1.mem inv src dst ts a0 a1) (hn : 0 < lam.toNat) :
    let r := defaultCpiHandler s1.mem inv
    (r.1 = 0 ↔ ∃ ts', sysTransfer (sctx ts k [a0, a1] d rel) ts 0 1 lam.toNat = .ok ts') ∧
    ∀ ts', sysTransfer (sctx ts k [a0, a1] d rel) ts 0 1 lam.toNat = .ok ts' →
      (memReadU64 r.2 src.lamportsPtr).toNat = (ts'.acct a0.txIdx).lamports ∧
      (memReadU64 r.2 dst.lamportsPtr).toNat = (ts'.acct a1.txIdx).lamports ∧
      (∀ q, Apart q 1 src.lamportsPtr 8 → Apart q 1 dst.lamportsPtr 8 → r.2 q = s1.mem q) ∧
      (∀ j, j ≠ a0.txIdx → j ≠ a1.txIdx → ts'.acct j = ts.acct j) := by
  obtain ⟨hlen, hop, hamt⟩ := br_transfer_words s s1 ix f t sys lam inv hreq hdp hdl
  exact transfer_sim s1.mem inv src dst rest lam hinfos hkey hlen hop hamt hs hd hdis ts k a0 a1 d
    rel hk hne hi hj cS cD cf hn

/-- **Allocate simulation on the hook's request** (`systemAllocate_req`). -/
theorem br_allocate_sim_req (s s1 : LeanSVM.SvmState) (ix pda sys space : UInt64)
    (inv : LeanSVM.CpiInvocation) (acc : LeanSVM.CpiAccountInfo)
    (rest : List LeanSVM.CpiAccountInfo)
    (hreq : reqOf s1 ix = { Solanalib.Specs.Core.Instruction.systemAllocate (keyOf s pda)
      space.toNat with programId := keyOf s sys })
    (hdp : inv.dataPtr = s1.readU64 (ix + 24)) (hdl : inv.dataLen = s1.readU64 (ix + 32))
    (hinfos : inv.infos = acc :: rest) (hkey : SysKey s1.mem inv.progKeyPtr)
    (hi : (acc.infoPtr + 16).toNat + 8 < 2 ^ 64) (hl : (acc.lamportsPtr + 8).toNat + 8 < 2 ^ 64)
    (hdp' : acc.dataPtr.toNat + space.toNat < 2 ^ 64)
    (d1 : Apart (acc.infoPtr + 16) 8 (acc.lamportsPtr + 8) 8)
    (d2 : Apart (acc.infoPtr + 16) 8 acc.dataPtr space.toNat)
    (d3 : Apart (acc.lamportsPtr + 8) 8 acc.dataPtr space.toNat)
    (ts : TxState) (k : Nat) (a0 : InstrAcct) (d : Bytes) (rel : Release)
    (hk : ts.key k = Ids.systemProgram) (hx : a0.txIdx < ts.accts.length)
    (cf : AllocFields s1.mem inv acc ts a0)
    (hsmall : space.toNat ≤ 10240) (hbud : inv.txDataAllocated.toNat + space.toNat ≤ 20971520)
    (pre : AllocatePre ts space.toNat) :
    let r := defaultCpiHandler s1.mem inv
    (r.1 = 0 ↔ ∃ ts', sysAllocate (sctx ts k [a0] d rel) ts 0 (ts.key a0.txIdx, none)
      space.toNat = .ok ts') ∧
    ∀ ts', sysAllocate (sctx ts k [a0] d rel) ts 0 (ts.key a0.txIdx, none) space.toNat = .ok ts' →
      (ts'.acct a0.txIdx).data = List.replicate space.toNat 0 ∧
      memReadU64 r.2 (acc.lamportsPtr + 8) = space ∧
      (∀ q, acc.dataPtr.toNat ≤ q.toNat → q.toNat < acc.dataPtr.toNat + space.toNat → r.2 q = 0) := by
  obtain ⟨hlen, hop, hsp⟩ := br_allocate_words s s1 ix pda sys space inv hreq hdp hdl
  exact allocate_sim s1.mem inv acc rest space hinfos hkey hlen hop hsp hi hl hdp' d1 d2 d3 ts k a0
    d rel hk hx cf hsmall hbud pre

/-- **Assign simulation on the hook's request** (`systemAssign_req`): the new owner is
`keyOf s owner`. -/
theorem br_assign_sim_req (s s1 : LeanSVM.SvmState) (ix pda owner sys : UInt64)
    (inv : LeanSVM.CpiInvocation) (acc : LeanSVM.CpiAccountInfo)
    (rest : List LeanSVM.CpiAccountInfo)
    (hreq : reqOf s1 ix = { Solanalib.Specs.Core.Instruction.systemAssign (keyOf s pda)
      (keyOf s owner) with programId := keyOf s sys })
    (hdp : inv.dataPtr = s1.readU64 (ix + 24)) (hdl : inv.dataLen = s1.readU64 (ix + 32))
    (hinfos : inv.infos = acc :: rest) (hkey : SysKey s1.mem inv.progKeyPtr)
    (ho : acc.ownerPtr.toNat + 32 < 2 ^ 64) (hw : (inv.dataPtr + 4).toNat + 32 < 2 ^ 64)
    (dd : Apart acc.ownerPtr 32 (inv.dataPtr + 4) 32)
    (hne : memEq32 s1.mem acc.ownerPtr (inv.dataPtr + 4) = false)
    (ts : TxState) (k : Nat) (a0 : InstrAcct) (d : Bytes) (rel : Release)
    (hk : ts.key k = Ids.systemProgram) (hx : a0.txIdx < ts.accts.length)
    (cf : AssignFields s1.mem inv acc ts a0) (hown : (ts.acct a0.txIdx).owner ≠ keyOf s owner) :
    let r := defaultCpiHandler s1.mem inv
    (r.1 = 0 ↔ ∃ ts', sysAssign (sctx ts k [a0] d rel) ts 0 (ts.key a0.txIdx, none)
      (keyOf s owner) = .ok ts') ∧
    ∀ ts', sysAssign (sctx ts k [a0] d rel) ts 0 (ts.key a0.txIdx, none) (keyOf s owner) = .ok ts' →
      (ts'.acct a0.txIdx).owner = keyOf s owner ∧
      ∀ i, i < 32 → r.2 (acc.ownerPtr + UInt64.ofNat i) = (ts'.acct a0.txIdx).owner.bytes.getD i 0 := by
  obtain ⟨hlen, hop, cO⟩ := br_assign_words s s1 ix pda owner sys inv hreq hdp hdl
  exact assign_sim s1.mem inv acc rest hinfos hkey hlen hop ho hw dd hne ts k a0 d rel
    (keyOf s owner) hk hx cO cf hown

end HookVerif.SysModel
