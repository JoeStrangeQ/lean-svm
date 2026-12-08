/-
  HookVerif.CpiSymToken
  The Token-2022 `TransferChecked` CPI of `tokenTransferCheckedWithExtras`, for every amount,
  decimals and account set (4 base accounts + up to 8 forwarded extras): the request is
  Solanalib's `transferCheckedInstruction` followed by one meta per extra account, carrying that
  account's own signer / writable bytes.
-/
import HookVerif.CpiSymSystem
import Solanalib.Specs.Core.TokenInstructionConstructors
import Solanalib.Specs.Core.Token

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.TransferHook
open Solanalib.Runtime (Bytes Pubkey CpiInstruction CpiMeta leBytes)
open Solanalib.Specs.Core.Token (token2022ProgramId)
open Solanalib.Specs.Core.Token.Instruction (transferCheckedInstruction TransferCheckedArgs)

/-- The `i`-th account pointer of the `AccountView` array at `accs`. -/
def accAt (s : SvmState) (accs : UInt64) (i : Nat) : UInt64 := s.readU64 (accs + UInt64.ofNat (8 * i))

/-- The metas of the `k` forwarded accounts `i, i+1, …`: key, the account's own `is_signer`
byte (input offset 1) and `is_writable` byte (offset 2). -/
def extraMetas (s : SvmState) (accs : UInt64) (i : Nat) : Nat → List CpiMeta
  | 0 => []
  | k + 1 =>
    ⟨keyOf s (accAt s accs i + 8), (s.mem (accAt s accs i + 1)).toNat,
      (s.mem (accAt s accs i + 2)).toNat⟩ :: extraMetas s accs (i + 1) k

/-- `s` equals `s0` outside the helper buffer `[b, b + 920)`. -/
def Out (b : UInt64) (s0 s : SvmState) : Prop :=
  ∀ x : UInt64, (x.toNat < b.toNat ∨ b.toNat + 920 ≤ x.toNat) → s.mem x = s0.mem x

/-- What the forwarded accounts must satisfy: a full (non-duplicate) entry whose 88-byte header
lies above the stack. -/
def ExtraOk (s0 : SvmState) (accs : UInt64) (j : Nat) : Prop :=
  OffStackRange (accAt s0 accs j) 88 ∧ s0.mem (accAt s0 accs j) = 0xFF

/-- Every key pointer of the `n` metas at `p` points above the stack. -/
def KeysOff (s : SvmState) (p : UInt64) (n : Nat) : Prop :=
  ∀ j, j < n → OffStackRange (s.readU64 (p + UInt64.ofNat (16 * j))) 32

/-- Goal-only address side conditions (hypotheses already in `toNat` form). -/
macro "tk_disch" : tactic =>
  `(tactic| ((try simp only [UInt64.toNat_add, UInt64.reduceToNat, ABI.accKeyOffset,
    ABI.accLamportsOffset, ABI.accDataLenOffset, ABI.accDataOffset, ABI.accOwnerOffset,
    ABI.accIsSignerOffset, ABI.accIsWritableOffset, ABI.accIsExecutableOffset, STACK_HI,
    STACK_LO] at *); omega))

theorem readU64_out {b : UInt64} {s0 s : SvmState} (h : Out b s0 s) (q : UInt64)
    (hq : q.toNat + 8 ≤ 2 ^ 64) (hd : q.toNat + 8 ≤ b.toNat ∨ b.toNat + 920 ≤ q.toNat) :
    s.readU64 q = s0.readU64 q :=
  readU64_congr hq (fun x _ _ => h x (by omega))

theorem readBytes_out {b : UInt64} {s0 s : SvmState} (h : Out b s0 s) (q : UInt64) (n : Nat)
    (hq : q.toNat + n ≤ 2 ^ 64) (hd : q.toNat + n ≤ b.toNat ∨ b.toNat + 920 ≤ q.toNat) :
    s.readBytes q n = s0.readBytes q n :=
  readBytes_congr hq (fun x _ _ => h x (by omega))

theorem toNat_small_add (p : UInt64) (k : Nat) (h : p.toNat + k < 2 ^ 64) :
    (p + UInt64.ofNat k).toNat = p.toNat + k := by
  simp only [UInt64.toNat_add, UInt64.toNat_ofNat']
  rw [Nat.mod_eq_of_lt (a := k) (by omega)]; omega

set_option maxHeartbeats 8000000 in
/-- **The forwarded-account loop.** For every `i ≤ n ≤ 12` and every state equal to `s0`
outside the helper's buffer, `writeCpiAccounts` succeeds, writes only the meta / info slots
`i..` (`[b + 40 + 16 i, b + 904)`), and the metas it leaves at slots `i..n` are `extraMetas`. -/
theorem writeCpiAccounts_spec (s0 : SvmState) (accs b n : UInt64)
    (hn : n.toNat ≤ 12) (hb : STACK_LO ≤ b.toNat ∧ b.toNat + 920 ≤ STACK_HI)
    (ha : b.toNat + 920 ≤ accs.toNat ∧ accs.toNat + 96 ≤ 2 ^ 64)
    (hx : ∀ j, j < n.toNat → ExtraOk s0 accs j) :
    ∀ (k : Nat) (i : UInt64) (s : SvmState), n.toNat - i.toNat = k → i ≤ n → Out b s0 s →
      ∃ t, writeCpiAccounts accs (b + 40) (b + 232) i n s = .ok () t ∧ Out b s0 t ∧
        SameOutside (b.toNat + 40 + 16 * i.toNat) (b.toNat + 904) s t ∧
        t.stackSp = s.stackSp ∧ t.cpiHandler = s.cpiHandler ∧
        metaList t (b + 40 + i * 16) k = extraMetas s0 accs i.toNat k ∧
        KeysOff t (b + 40 + i * 16) k := by
  simp only [STACK_LO, STACK_HI] at hb
  intro k
  induction k with
  | zero =>
    intro i s hk hin hs
    have hi : i = n := by
      have := UInt64.le_iff_toNat_le.mp hin
      exact UInt64.toNat_inj.mp (by omega)
    subst hi
    refine ⟨s, ?_, hs, SameOutside.refl _ _ _, rfl, rfl, rfl, fun j hj => absurd hj (by omega)⟩
    rw [writeCpiAccounts]
    simp [Pure.pure, SolanaM.pure]
  | succ k ih =>
    intro i s hk hin hs
    have hlt : i.toNat < n.toNat := by omega
    have hi1 : (i + 1).toNat = i.toNat + 1 := by
      simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega
    have hi8 : (i * 8).toNat = 8 * i.toNat := by
      simp only [UInt64.toNat_mul, UInt64.reduceToNat]; omega
    have hi16 : (i * 16).toNat = 16 * i.toNat := by
      simp only [UInt64.toNat_mul, UInt64.reduceToNat]; omega
    have hi56 : (i * 56).toNat = 56 * i.toNat := by
      simp only [UInt64.toNat_mul, UInt64.reduceToNat]; omega
    obtain ⟨⟨hA1, hA2⟩, hnd⟩ := hx i.toNat hlt
    simp only [STACK_HI] at hA1
    -- the account pointer read now is the one in s0
    have hacc : s.readU64 (accs + i * 8) = accAt s0 accs i.toNat := by
      unfold accAt
      have e : accs + i * 8 = accs + UInt64.ofNat (8 * i.toNat) := by
        apply UInt64.toNat_inj.mp
        rw [toNat_small_add _ _ (by omega)]
        simp only [UInt64.toNat_add, hi8]
        omega
      rw [e]
      exact readU64_out hs _ (by rw [toNat_small_add _ _ (by omega)]; omega)
        (Or.inr (by rw [toNat_small_add _ _ (by omega)]; omega))
    generalize hA : accAt s0 accs i.toNat = A at hacc hA1 hA2 hnd
    have hmA : ∀ o : Nat, o < 88 → s.mem (A + UInt64.ofNat o) = s0.mem (A + UInt64.ofNat o) :=
      fun o ho => hs _ (Or.inr (by rw [toNat_small_add _ _ (by omega)]; omega))
    have hP16 : b + 40 + i * 16 + 16 = b + 40 + (i + 1) * 16 := by
      apply UInt64.toNat_inj.mp
      simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat] at hi16 ⊢
      omega
    have hPn : (b + 40 + i * 16).toNat = b.toNat + 40 + 16 * i.toNat := by
      simp only [UInt64.toNat_add, UInt64.reduceToNat, hi16]; omega
    -- continuing from any state that wrote slot `i` correctly
    have key : ∀ S2 : SvmState, Out b s0 S2 →
        SameOutside (b.toNat + 40 + 16 * i.toNat) (b.toNat + 904) s S2 →
        S2.stackSp = s.stackSp → S2.cpiHandler = s.cpiHandler →
        S2.readU64 (b + 40 + i * 16) = A + 8 → S2.mem (b + 40 + i * 16 + 8) = s0.mem (A + 2) →
        S2.mem (b + 40 + i * 16 + 9) = s0.mem (A + 1) →
        ∃ t, writeCpiAccounts accs (b + 40) (b + 232) (i + 1) n S2 = .ok () t ∧ Out b s0 t ∧
          SameOutside (b.toNat + 40 + 16 * i.toNat) (b.toNat + 904) s t ∧
          t.stackSp = s.stackSp ∧ t.cpiHandler = s.cpiHandler ∧
          metaList t (b + 40 + i * 16) (k + 1) = extraMetas s0 accs i.toNat (k + 1) ∧
          KeysOff t (b + 40 + i * 16) (k + 1) := by
      intro S2 hO hF hsp hh r0 r8 r9
      have hin' : i + 1 ≤ n := UInt64.le_iff_toNat_le.mpr (by omega)
      obtain ⟨t, ht, hOt, hFt, hspt, hht, hmt, hkt⟩ := ih (i + 1) S2 (by omega) hin' hO
      have hslot : ∀ x : UInt64, (b + 40 + i * 16).toNat ≤ x.toNat →
          x.toNat < (b + 40 + i * 16).toNat + 16 → t.mem x = S2.mem x :=
        fun x h1 h2 => hFt x (Or.inl (by omega))
      have r0' : t.readU64 (b + 40 + i * 16) = A + 8 :=
        (readU64_congr (s := S2) (by omega) (fun x h1 h2 => hslot x h1 (by omega))).trans r0
      refine ⟨t, ht, hOt, fun x hx => (hFt x (by omega)).trans (hF x hx), hspt.trans hsp,
        hht.trans hh, ?_, ?_⟩
      rotate_left
      · intro j hj
        rcases j with _ | j
        · simp only [Nat.mul_zero, show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero, r0']
          simp only [OffStackRange, STACK_HI, UInt64.toNat_add, UInt64.reduceToNat]
          omega
        · have := hkt j (by omega)
          rwa [show b + 40 + i * 16 + UInt64.ofNat (16 * (j + 1)) =
              b + 40 + (i + 1) * 16 + UInt64.ofNat (16 * j) by
            rw [← hP16]
            apply UInt64.toNat_inj.mp
            simp only [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat] at hPn ⊢
            omega]
      simp only [metaList, extraMetas]
      rw [hP16, hmt, hi1]
      have e8 : (b + 40 + i * 16 + 8).toNat = (b + 40 + i * 16).toNat + 8 := by
        simp only [UInt64.toNat_add, UInt64.reduceToNat] at hPn ⊢; omega
      have e9 : (b + 40 + i * 16 + 9).toNat = (b + 40 + i * 16).toNat + 9 := by
        simp only [UInt64.toNat_add, UInt64.reduceToNat] at hPn ⊢; omega
      rw [readU8_eq_mem, readU8_eq_mem, hslot _ (by omega) (by omega),
        hslot _ (by omega) (by omega), r8, r9,
        readU64_congr (s := S2) (by omega) (fun x h1 h2 => hslot x h1 (by omega)), r0]
      simp only [keyOf]
      rw [readBytes_out hOt _ _ (by simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega)
        (Or.inr (by simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega))]
      rw [hA]
    rw [writeCpiAccounts]
    have hge : ¬ (i ≥ n) := by
      intro h; have := UInt64.le_iff_toNat_le.mp h; omega
    simp only [hge, dite_false]
    have hnd' : s.mem A = 0xFF := by
      have := hmA 0 (by omega); simp only [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at this
      rw [this, hnd]
    simp only [Bind.bind, SolanaM.bind, loadU64, rawLoadU64, hacc, AccountView.requireNonDup,
      rawLoadU8, SolanaM.require, ABI.nonDupMarker, readU8_eq_mem, hnd', beq_self_eq_true,
      ite_true, writeMeta, storeU64, rawStoreU64, storeU8,
      rawStoreU8, writeAccountInfo, AccountView.dataLen, AccountView.keyPtr, AccountView.dataPtr,
      AccountView.ownerPtr, Pure.pure, SolanaM.pure, UInt64.add_zero]
    have m1 : s.mem (A + 1) = s0.mem (A + 1) := hmA 1 (by omega)
    have m2 : s.mem (A + 2) = s0.mem (A + 2) := hmA 2 (by omega)
    have hQn : (b + 232 + i * 56).toNat = b.toNat + 232 + 16 * 0 + 56 * i.toNat := by
      simp only [UInt64.toNat_add, UInt64.reduceToNat, hi56]; omega
    generalize b + 40 + i * 16 = P at key hPn ⊢
    generalize b + 232 + i * 56 = Q at hQn ⊢
    have hP1 : b.toNat + 40 ≤ P.toNat ∧ P.toNat + 16 ≤ b.toNat + 232 := by omega
    have hQ1 : b.toNat + 232 ≤ Q.toNat ∧ Q.toNat + 56 ≤ b.toNat + 904 := by omega
    clear ih hx hacc hmA hP16 hk hin hge hQn hi1 hi8 hi16 hi56 hlt hn ha
    apply key
    · intro x hx
      rw [← hs x hx]
      simp (disch := tk_disch) only [mem_writeU8_off, mem_writeU64_off]
    · intro x hx
      simp (disch := tk_disch) only [mem_writeU8_off, mem_writeU64_off]
    · rfl
    · rfl
    · simp (disch := tk_disch) only [readU64_writeU64_ne, readU64_writeU8_ne, readU64_writeU64_self,
        ABI.accKeyOffset]
    · simp (disch := tk_disch) only [mem_writeU8_off, mem_writeU64_off, mem_writeU8_self,
        ABI.accIsWritableOffset, m2]
    · simp (disch := tk_disch) only [mem_writeU8_off, mem_writeU64_off, mem_writeU8_self,
        ABI.accIsSignerOffset, m1]

theorem metaList_add (s : SvmState) : ∀ (p : UInt64) (m k : Nat),
    metaList s p (m + k) = metaList s p m ++ metaList s (p + UInt64.ofNat (16 * m)) k
  | p, 0, k => by simp [metaList]
  | p, m + 1, k => by
    rw [show m + 1 + k = (m + k) + 1 by omega]
    simp only [metaList, List.cons_append, metaList_add s (p + 16) m k]
    congr 2
    rw [UInt64.add_assoc]
    congr 1
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat]
    omega

/-- `metaList` only reads its slots and the (off-stack) keys they point to. -/
theorem metaList_congr {s t : SvmState} : ∀ (p : UInt64) (n : Nat), p.toNat + 16 * n < 2 ^ 64 →
    (∀ x : UInt64, p.toNat ≤ x.toNat → x.toNat < p.toNat + 16 * n → t.mem x = s.mem x) →
    (∀ x : UInt64, STACK_HI ≤ x.toNat → t.mem x = s.mem x) → KeysOff s p n →
    metaList t p n = metaList s p n
  | _, 0, _, _, _, _ => rfl
  | p, n + 1, hp, h, ho, hk => by
    have h16 : (p + 16).toNat = p.toNat + 16 := by
      simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega
    have h8 : (p + 8).toNat = p.toNat + 8 := by
      simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega
    have h9 : (p + 9).toNat = p.toNat + 9 := by
      simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega
    have hk0 := hk 0 (by omega)
    simp only [Nat.mul_zero, show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at hk0
    have hr : t.readU64 p = s.readU64 p :=
      readU64_congr (by omega) (fun x h1 h2 => h x h1 (by omega))
    simp only [metaList, keyOf, readU8_eq_mem]
    rw [hr, h _ (by omega) (by omega), h _ (by omega) (by omega),
      readBytes_congr hk0.2 (fun x h1 _ => ho x (by unfold OffStackRange at hk0; omega)),
      metaList_congr (p + 16) n (by omega) (fun x h1 h2 => h x (by omega) (by omega)) ho
        (fun j hj => by
          have := hk (j + 1) (by omega)
          rwa [show p + UInt64.ofNat (16 * (j + 1)) = p + 16 + UInt64.ofNat (16 * j) by
            apply UInt64.toNat_inj.mp
            simp only [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat]
            omega] at this)]

/-- `TransferChecked` data: tag byte, u64 amount, decimals byte. -/
theorem readBytes_tc (s : SvmState) (p a : UInt64) (d : UInt8) (hp : p.toNat + 16 ≤ 2 ^ 64) :
    (((s.writeU8 p 12).writeU64 (p + 1) a).writeU8 (p + 9) d).readBytes p 10 =
      12 :: (leBytes 8 a.toNat ++ [d]) := by
  have h1 : (p + 1).toNat = p.toNat + 1 := by
    simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega
  have h9 : (p + 9).toNat = p.toNat + 9 := by
    simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega
  rw [show (10 : Nat) = 1 + 8 + 1 from rfl, readBytes_append, readBytes_append]
  rw [show p + UInt64.ofNat 1 = p + 1 from rfl, show p + UInt64.ofNat (1 + 8) = p + 9 from rfl]
  simp (disch := omega) only [readBytes_writeU8_ne, readBytes_writeU64_ne, readBytes_writeU8_self,
    readBytes_writeU64_self]
  rfl

theorem tc_stores {β : Type} (d a : UInt64) (dec : UInt8) (f : Unit → SolanaM β) (s : SvmState) :
    (storeU8 d 0 12 >>= fun _ => storeU64 d 1 a >>= fun _ => storeU8 d 9 dec >>= f) s =
      f () (((s.writeU8 (d + 0) 12).writeU64 (d + 1) a).writeU8 (d + 9) dec) := rfl

theorem nonDup_bind_eq {β : Type} (a : AccountView) (e : UInt64) (f : Unit → SolanaM β)
    (s : SvmState) (h : s.mem a = 0xFF) : (AccountView.requireNonDup a e >>= f) s = f () s := by
  simp [AccountView.requireNonDup, Bind.bind, SolanaM.bind, rawLoadU8, SolanaM.require,
    SvmState.readU8, h, SolanaM.pure]

theorem writeMeta_bind {β : Type} (m : Ptr) (acc : AccountView) (w g : UInt8)
    (f : Unit → SolanaM β) (s : SvmState) :
    (writeMeta m acc w g >>= f) s =
      f () (((s.writeU64 (m + 0) (acc + 8)).writeU8 (m + 8) w).writeU8 (m + 9) g) := rfl

theorem stackAlloc_bind_eq' {β : Type} (n : UInt64) (f : Ptr → SolanaM β) (s : SvmState) :
    (stackAlloc n >>= f) s = f (s.stackSp - ((n + 7) &&& 0xFFFFFFFFFFFFFFF8))
      { s with stackSp := s.stackSp - ((n + 7) &&& 0xFFFFFFFFFFFFFFF8) } := rfl

/-- The state `writeAccountInfo` leaves (it always succeeds). -/
def infoState (i : Ptr) (acc : AccountView) (s : SvmState) : SvmState :=
  match writeAccountInfo i acc s with
  | .ok _ t => t
  | .err _ t => t

theorem writeAccountInfo_bind {β : Type} (i : Ptr) (acc : AccountView) (f : Unit → SolanaM β)
    (s : SvmState) : (writeAccountInfo i acc >>= f) s = f () (infoState i acc s) := rfl

theorem infoState_frame (i : Ptr) (acc : AccountView) (s : SvmState) (hi : i.toNat + 56 ≤ 2 ^ 64)
    (x : UInt64) (hx : x.toNat < i.toNat ∨ i.toNat + 56 ≤ x.toNat) :
    (infoState i acc s).mem x = s.mem x := by
  simp only [infoState, writeAccountInfo, Bind.bind, SolanaM.bind, storeU64, rawStoreU64, storeU8,
    rawStoreU8, AccountView.dataLen, rawLoadU64, rawLoadU8]
  simp (disch := tk_disch) only [mem_writeU8_off, mem_writeU64_off]

theorem infoState_stackSp (i : Ptr) (acc : AccountView) (s : SvmState) :
    (infoState i acc s).stackSp = s.stackSp := rfl
theorem infoState_cpiHandler (i : Ptr) (acc : AccountView) (s : SvmState) :
    (infoState i acc s).cpiHandler = s.cpiHandler := rfl
theorem writeU64_stackSp' (s : SvmState) (p v : UInt64) : (s.writeU64 p v).stackSp = s.stackSp := rfl
theorem writeU8_stackSp' (s : SvmState) (p : UInt64) (v : UInt8) :
    (s.writeU8 p v).stackSp = s.stackSp := rfl
theorem writeU64_cpiHandler' (s : SvmState) (p v : UInt64) :
    (s.writeU64 p v).cpiHandler = s.cpiHandler := rfl
theorem writeU8_cpiHandler' (s : SvmState) (p : UInt64) (v : UInt8) :
    (s.writeU8 p v).cpiHandler = s.cpiHandler := rfl

theorem aligned920 : ((920 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 920 := by decide

/-- The four base accounts and the extras: each a non-duplicate entry above the stack. -/
def AccsOk (s : SvmState) (accs nExtras : UInt64) : Prop :=
  ∀ j, j < 4 + nExtras.toNat → ExtraOk s accs j

/-- Solanalib's `TransferChecked` value for the four base accounts read at entry, followed by one
meta per forwarded account. -/
def expectedTC (s : SvmState) (tok accs nExtras amount : UInt64) (decimals : UInt8) :
    CpiInstruction :=
  let base := transferCheckedInstruction
    { programId := keyOf s (tok + 8), source := keyOf s (accAt s accs 0 + 8),
      destination := keyOf s (accAt s accs 2 + 8), authority := keyOf s (accAt s accs 3 + 8),
      signers := [], amount := amount.toNat, mint := keyOf s (accAt s accs 1 + 8),
      decimals := decimals.toNat }
  { base with metas := base.metas ++ extraMetas s accs 4 nExtras.toNat }

set_option maxHeartbeats 8000000 in
theorem tokenTransferCheckedWithExtras_req (tok : AccountView) (accs nExtras amount : UInt64)
    (decimals : UInt8) (sig : UInt64) (s : SvmState) (hn : nExtras ≤ 8)
    (hsp : STACK_LO + 920 ≤ s.stackSp.toNat) (hsp2 : s.stackSp.toNat ≤ STACK_HI)
    (ha : s.stackSp.toNat ≤ accs.toNat ∧ accs.toNat + 96 ≤ 2 ^ 64)
    (Rt : OffStackRange (tok + 8) 32) (hacc : AccsOk s accs nExtras) :
    ∃ s1 : SvmState, Out (s.stackSp - 920) s s1 ∧
      s1.cpiHandler = s.cpiHandler ∧ s1.stackSp = s.stackSp - 920 ∧
      tokenTransferCheckedWithExtras tok accs nExtras amount decimals sig s =
        (do let rc ← sysInvokeSignedC (s.stackSp - 920) (s.stackSp - 920 + 232) (4 + nExtras) sig
              (if sig == 0 then 0 else 1)
            SolanaM.require (rc == 0) rc) s1 ∧
      reqOf s1 (s.stackSp - 920) = expectedTC s tok accs nExtras amount decimals := by
  have hb := sp_sub s.stackSp 920 hsp
  simp only [UInt64.reduceToNat] at hb
  have hnN : nExtras.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp hn
  have h4n : (4 + nExtras).toNat = 4 + nExtras.toNat := by
    simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega
  simp only [STACK_LO, STACK_HI, OffStackRange] at hsp hsp2 Rt
  -- everything after the four base slots, from any state that built them correctly
  have key : ∀ S1 : SvmState, Out (s.stackSp - 920) s S1 → S1.stackSp = s.stackSp - 920 →
      S1.cpiHandler = s.cpiHandler →
      metaList S1 (s.stackSp - 920 + 40) 4 = (expectedTC s tok accs 0 amount decimals).metas →
      KeysOff S1 (s.stackSp - 920 + 40) 4 →
      S1.readBytes (s.stackSp - 920 + 904) 10 = (expectedTC s tok accs 0 amount decimals).data →
      ∃ s1 : SvmState, Out (s.stackSp - 920) s s1 ∧
        s1.cpiHandler = s.cpiHandler ∧ s1.stackSp = s.stackSp - 920 ∧
        (writeCpiAccounts accs (s.stackSp - 920 + 40) (s.stackSp - 920 + 232) 4 (4 + nExtras) >>=
          fun _ => writeInstruction (s.stackSp - 920) (AccountView.keyPtr tok)
            (s.stackSp - 920 + 40) (4 + nExtras) (s.stackSp - 920 + 904) 10 >>= fun _ =>
          sysInvokeSignedC (s.stackSp - 920) (s.stackSp - 920 + 232) (4 + nExtras) sig
            (if sig == 0 then 0 else 1) >>= fun rc => SolanaM.require (rc == 0) rc) S1 =
        (do let rc ← sysInvokeSignedC (s.stackSp - 920) (s.stackSp - 920 + 232) (4 + nExtras) sig
              (if sig == 0 then 0 else 1)
            SolanaM.require (rc == 0) rc) s1 ∧
        reqOf s1 (s.stackSp - 920) = expectedTC s tok accs nExtras amount decimals := by
    generalize s.stackSp - 920 = b at hb ⊢
    intro S1 hO hsp1 hh1 hm4 hk4 hd
    have hx : ∀ j, j < (4 + nExtras).toNat → ExtraOk s accs j := by rw [h4n]; exact hacc
    obtain ⟨t, ht, hOt, hFt, hspt, hht, hmt, hkt⟩ := writeCpiAccounts_spec s accs b (4 + nExtras)
      (by omega) (by simp only [STACK_LO, STACK_HI]; omega) (by omega) hx
      nExtras.toNat 4 S1 (by rw [h4n]; simp only [UInt64.reduceToNat]; omega) (UInt64.le_iff_toNat_le.mpr (by rw [h4n]; simp only [UInt64.reduceToNat]; omega)) hO
    simp only [Bind.bind, SolanaM.bind, ht, writeInstruction, storeU64, rawStoreU64,
      UInt64.add_zero]
    refine ⟨_, ?_, ?_, ?_, rfl, ?_⟩
    · intro x hx
      rw [← hOt x hx]
      simp (disch := tk_disch) only [mem_writeU64_off]
    · exact hht.trans hh1
    · exact hspt.trans hsp1
    · have hbn : b.toNat + 920 ≤ STACK_HI := by simp only [STACK_HI]; omega
      simp only [UInt64.reduceToNat] at hFt
      have hOt' : ∀ x : UInt64, STACK_HI ≤ x.toNat → t.mem x = s.mem x := fun x hx =>
        hOt x (Or.inr (by simp only [STACK_HI] at hx hbn; omega))
      simp only [reqOf]
      simp (disch := tk_disch) only [readU64_writeU64_self, readU64_writeU64_ne]
      generalize hS : ((((t.writeU64 b (AccountView.keyPtr tok)).writeU64 (b + 8) (b + 40)).writeU64
        (b + 16) (4 + nExtras)).writeU64 (b + 24) (b + 904)).writeU64 (b + 32) 10 = S
      -- `S` differs from `t` only in the header `[b, b + 40)`
      have hSt : ∀ x : UInt64, (x.toNat < b.toNat ∨ b.toNat + 40 ≤ x.toNat) → S.mem x = t.mem x := by
        intro x hx; rw [← hS]
        simp (disch := tk_disch) only [mem_writeU64_off]
      have hSs : ∀ x : UInt64, STACK_HI ≤ x.toNat → S.mem x = s.mem x := fun x hx =>
        (hSt x (Or.inr (by simp only [STACK_HI] at hx hbn; omega))).trans
          (hOt x (Or.inr (by simp only [STACK_HI] at hx hbn; omega)))
      have hS1 : ∀ x : UInt64, STACK_HI ≤ x.toNat → S1.mem x = s.mem x := fun x hx =>
        hO x (Or.inr (by simp only [STACK_HI] at hx hbn; omega))
      have hb40 : (b + 40).toNat = b.toNat + 40 := by
        simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega
      have hb104 : (b + 40 + 4 * 16).toNat = b.toNat + 104 := by
        simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat]; omega
      have hb904 : (b + 904).toNat = b.toNat + 904 := by
        simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega
      have base : ∀ x : UInt64, (b + 40).toNat ≤ x.toNat → x.toNat < (b + 40).toNat + 16 * 4 →
          S.mem x = S1.mem x := fun x h1 h2 =>
        (hSt x (Or.inr (by omega))).trans (hFt x (Or.inl (by omega)))
      have rest : ∀ x : UInt64, (b + 40 + 4 * 16).toNat ≤ x.toNat →
          x.toNat < (b + 40 + 4 * 16).toNat + 16 * nExtras.toNat → S.mem x = t.mem x :=
        fun x h1 _ => hSt x (Or.inr (by omega))
      have dat : ∀ x : UInt64, (b + 904).toNat ≤ x.toNat → x.toNat < (b + 904).toNat + 10 →
          S.mem x = S1.mem x := fun x h1 _ =>
        (hSt x (Or.inr (by omega))).trans (hFt x (Or.inr (by omega)))
      simp only [expectedTC, keyOf, AccountView.keyPtr, ABI.accKeyOffset, UInt64.reduceToNat]
      rw [readBytes_congr Rt.2 (fun x h1 _ => hSs x (by simp only [STACK_HI]; omega))]
      rw [h4n, metaList_add,
        metaList_congr (s := S1) _ _ (by omega) base (fun x hx => (hSs x hx).trans (hS1 x hx).symm)
          hk4, hm4]
      have e64 : b + 40 + UInt64.ofNat (16 * 4) = b + 40 + 4 * 16 := rfl
      rw [e64, metaList_congr (s := t) _ _ (by omega) rest
          (fun x hx => (hSs x hx).trans (hOt' x hx).symm) hkt, hmt]
      rw [readBytes_congr (by omega) dat, hd]
      simp only [expectedTC, extraMetas, List.append_nil]
      rfl
  obtain ⟨⟨R0a, R0b⟩, N0⟩ := hacc 0 (by omega)
  obtain ⟨⟨R1a, R1b⟩, N1⟩ := hacc 1 (by omega)
  obtain ⟨⟨R2a, R2b⟩, N2⟩ := hacc 2 (by omega)
  obtain ⟨⟨R3a, R3b⟩, N3⟩ := hacc 3 (by omega)
  have e0 : accAt s accs 0 = s.readU64 accs := by simp [accAt]
  have e1 : accAt s accs 1 = s.readU64 (accs + 8) := rfl
  have e2 : accAt s accs 2 = s.readU64 (accs + 16) := rfl
  have e3 : accAt s accs 3 = s.readU64 (accs + 24) := rfl
  have hreq : decide (nExtras ≤ MAX_EXTRA_ACCOUNTS) = true := by simpa using hn
  unfold tokenTransferCheckedWithExtras
  rw [hreq, bind_eq_of_ok (require_true _ s), stackAlloc_bind_eq', aligned920]
  dsimp only
  rw [tc_stores, loadU64_bind, loadU64_bind, loadU64_bind, loadU64_bind]
  generalize hbd : s.stackSp - 920 = b at hb key ⊢
  have hbn : 8589934592 ≤ b.toNat ∧ b.toNat + 920 ≤ 8589938688 := by omega
  simp only [OffStackRange, STACK_HI] at R0a R1a R2a R3a
  generalize hS0 : (({ s with stackSp := b }.writeU8 (b + 904 + 0) 12).writeU64 (b + 904 + 1)
    amount).writeU8 (b + 904 + 9) decimals = S0
  have hS0o : ∀ x : UInt64, (x.toNat < b.toNat + 904 ∨ b.toNat + 920 ≤ x.toNat) →
      S0.mem x = s.mem x := by
    intro x hx; rw [← hS0]
    simp (disch := tk_disch) only [mem_writeU8_off, mem_writeU64_off]
  have rd : ∀ q : UInt64, q.toNat + 8 ≤ 2 ^ 64 → b.toNat + 920 ≤ q.toNat → S0.readU64 q = s.readU64 q :=
    fun q h1 h2 => readU64_congr h1 (fun x _ _ => hS0o x (Or.inr (by omega)))
  have a0 : S0.readU64 (accs + 0) = accAt s accs 0 := by
    rw [UInt64.add_zero, e0]; exact rd _ (by omega) (by omega)
  have q8 : (accs + 8).toNat = accs.toNat + 8 := by
    simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega
  have q16 : (accs + 16).toNat = accs.toNat + 16 := by
    simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega
  have q24 : (accs + 24).toNat = accs.toNat + 24 := by
    simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega
  have a1 : S0.readU64 (accs + 8) = accAt s accs 1 := by
    rw [e1]; exact rd _ (by omega) (by omega)
  have a2 : S0.readU64 (accs + 16) = accAt s accs 2 := by
    rw [e2]; exact rd _ (by omega) (by omega)
  have a3 : S0.readU64 (accs + 24) = accAt s accs 3 := by
    rw [e3]; exact rd _ (by omega) (by omega)
  rw [a0, a1, a2, a3]
  generalize hA0 : accAt s accs 0 = A0 at R0a R0b N0 ⊢
  generalize hA1 : accAt s accs 1 = A1 at R1a R1b N1 ⊢
  generalize hA2 : accAt s accs 2 = A2 at R2a R2b N2 ⊢
  generalize hA3 : accAt s accs 3 = A3 at R3a R3b N3 ⊢
  have n0 : S0.mem A0 = 0xFF := (hS0o A0 (Or.inr (by omega))).trans N0
  have n1 : S0.mem A1 = 0xFF := (hS0o A1 (Or.inr (by omega))).trans N1
  have n2 : S0.mem A2 = 0xFF := (hS0o A2 (Or.inr (by omega))).trans N2
  have n3 : S0.mem A3 = 0xFF := (hS0o A3 (Or.inr (by omega))).trans N3
  rw [nonDup_bind_eq _ _ _ _ n0, nonDup_bind_eq _ _ _ _ n1, nonDup_bind_eq _ _ _ _ n2,
    nonDup_bind_eq _ _ _ _ n3]
  rw [writeMeta_bind, writeMeta_bind, writeMeta_bind, writeMeta_bind]
  rw [writeAccountInfo_bind, writeAccountInfo_bind, writeAccountInfo_bind, writeAccountInfo_bind]
  generalize hM : ((((((((((((S0.writeU64 (b + 40 + 0) (A0 + 8)).writeU8 (b + 40 + 8) 1).writeU8
    (b + 40 + 9) 0).writeU64 (b + 40 + 16 + 0) (A1 + 8)).writeU8 (b + 40 + 16 + 8) 0).writeU8
    (b + 40 + 16 + 9) 0).writeU64 (b + 40 + 32 + 0) (A2 + 8)).writeU8 (b + 40 + 32 + 8) 1).writeU8
    (b + 40 + 32 + 9) 0).writeU64 (b + 40 + 48 + 0) (A3 + 8)).writeU8 (b + 40 + 48 + 8) 0).writeU8
    (b + 40 + 48 + 9) 1) = M
  have hMo : ∀ x : UInt64, (x.toNat < b.toNat + 40 ∨ b.toNat + 104 ≤ x.toNat) →
      M.mem x = S0.mem x := by
    intro x hx; rw [← hM]
    simp (disch := tk_disch) only [mem_writeU8_off, mem_writeU64_off]
  have hI : ∀ x : UInt64, (x.toNat < b.toNat + 232 ∨ b.toNat + 456 ≤ x.toNat) →
      (infoState (b + 232 + 168) A3 (infoState (b + 232 + 112) A2 (infoState (b + 232 + 56) A1
        (infoState (b + 232) A0 M)))).mem x = M.mem x := by
    intro x hx
    rw [infoState_frame _ _ _ (by tk_disch) _ (by tk_disch),
      infoState_frame _ _ _ (by tk_disch) _ (by tk_disch),
      infoState_frame _ _ _ (by tk_disch) _ (by tk_disch),
      infoState_frame _ _ _ (by tk_disch) _ (by tk_disch)]
  generalize hS1 : infoState (b + 232 + 168) A3 (infoState (b + 232 + 112) A2 (infoState
    (b + 232 + 56) A1 (infoState (b + 232) A0 M))) = S1 at hI ⊢
  have hS1sp : S1.stackSp = b ∧ S1.cpiHandler = s.cpiHandler := by
    rw [← hS1, ← hM, ← hS0]
    simp only [infoState_stackSp, infoState_cpiHandler, writeU64_stackSp', writeU8_stackSp',
      writeU64_cpiHandler', writeU8_cpiHandler']
    exact ⟨trivial, trivial⟩
  have hS1s : ∀ x : UInt64, STACK_HI ≤ x.toNat → S1.mem x = s.mem x := fun x hx =>
    (hI x (Or.inr (by simp only [STACK_HI] at hx; omega))).trans
      ((hMo x (Or.inr (by simp only [STACK_HI] at hx; omega))).trans
        (hS0o x (Or.inr (by simp only [STACK_HI] at hx; omega))))
  have hMs : ∀ x : UInt64, STACK_HI ≤ x.toNat → M.mem x = s.mem x := fun x hx =>
    (hMo x (Or.inr (by simp only [STACK_HI] at hx; omega))).trans
      (hS0o x (Or.inr (by simp only [STACK_HI] at hx; omega)))
  -- the four base slots in `M`
  have m0 : M.readU64 (b + 40) = A0 + 8 := by
    rw [← hM]; simp (disch := tk_disch) only [readU64_writeU64_self, readU64_writeU64_ne,
      readU64_writeU8_ne, UInt64.add_zero]
  have m1 : M.readU64 (b + 40 + 16) = A1 + 8 := by
    rw [← hM]; simp (disch := tk_disch) only [readU64_writeU64_self, readU64_writeU64_ne,
      readU64_writeU8_ne, UInt64.add_zero]
  have m2 : M.readU64 (b + 40 + 32) = A2 + 8 := by
    rw [← hM]; simp (disch := tk_disch) only [readU64_writeU64_self, readU64_writeU64_ne,
      readU64_writeU8_ne, UInt64.add_zero]
  have m3 : M.readU64 (b + 40 + 48) = A3 + 8 := by
    rw [← hM]; simp (disch := tk_disch) only [readU64_writeU64_self, readU64_writeU64_ne,
      readU64_writeU8_ne, UInt64.add_zero]
  have q32 : b + 40 + 16 + 16 = b + 40 + 32 := by rw [UInt64.add_assoc]; rfl
  have q48 : b + 40 + 32 + 16 = b + 40 + 48 := by rw [UInt64.add_assoc]; rfl
  have kk : ∀ A : UInt64, STACK_HI ≤ A.toNat → A.toNat + 88 ≤ 2 ^ 64 →
      M.readBytes (A + 8) 32 = s.readBytes (A + 8) 32 := fun A h1 h2 =>
    readBytes_congr (by tk_disch) (fun x hx _ => hMs x (by tk_disch))
  have hmeta : metaList M (b + 40) 4 =
      [⟨keyOf s (A0 + 8), 0, 1⟩, ⟨keyOf s (A1 + 8), 0, 0⟩, ⟨keyOf s (A2 + 8), 0, 1⟩,
        ⟨keyOf s (A3 + 8), 1, 0⟩] := by
    simp only [metaList, q32, q48, readU8_eq_mem, m0, m1, m2, m3, keyOf]
    rw [kk A0 (by simp only [STACK_HI]; omega) R0b, kk A1 (by simp only [STACK_HI]; omega) R1b,
      kk A2 (by simp only [STACK_HI]; omega) R2b, kk A3 (by simp only [STACK_HI]; omega) R3b]
    rw [← hM]
    simp (disch := tk_disch) only [mem_writeU8_off, mem_writeU64_off, mem_writeU8_self,
      UInt64.add_zero]
    rfl
  have hkM : KeysOff M (b + 40) 4 := by
    intro j hj
    simp only [OffStackRange]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
    · rw [show b + 40 + UInt64.ofNat (16 * 0) = b + 40 from by simp, m0]; tk_disch
    · rw [show b + 40 + UInt64.ofNat (16 * 1) = b + 40 + 16 from rfl, ← hM]
      simp (disch := tk_disch) only [readU64_writeU64_self, readU64_writeU64_ne,
        readU64_writeU8_ne, UInt64.add_zero]
      tk_disch
    · rw [show b + 40 + UInt64.ofNat (16 * 2) = b + 40 + 32 from by
        simp only [UInt64.add_assoc]; rfl, m2]; tk_disch
    · rw [show b + 40 + UInt64.ofNat (16 * 3) = b + 40 + 48 from by
        simp only [UInt64.add_assoc]; rfl, m3]; tk_disch
  have hslots : ∀ x : UInt64, (b + 40).toNat ≤ x.toNat → x.toNat < (b + 40).toNat + 16 * 4 →
      S1.mem x = M.mem x := fun x h1 h2 => hI x (Or.inl (by tk_disch))
  apply key
  · intro x hx
    rw [hI x (by omega), hMo x (by omega), hS0o x (by omega)]
  · exact hS1sp.1
  · exact hS1sp.2
  · rw [metaList_congr (s := M) _ _ (by tk_disch) hslots
      (fun x hx => (hS1s x hx).trans (hMs x hx).symm) hkM, hmeta]
    simp only [expectedTC, hA0, hA1, hA2, hA3, extraMetas, List.append_nil]
    rfl
  · intro j hj
    have hr : S1.readU64 (b + 40 + UInt64.ofNat (16 * j)) =
        M.readU64 (b + 40 + UInt64.ofNat (16 * j)) := by
      have hq : (b + 40 + UInt64.ofNat (16 * j)).toNat = b.toNat + 40 + 16 * j := by
        simp only [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat]; omega
      exact readU64_congr (by omega) (fun x h1 h2 => hI x (Or.inl (by omega)))
    rw [hr]; exact hkM j hj
  · rw [readBytes_congr (by tk_disch) (fun x h1 _ => (hI x (Or.inr (by tk_disch))).trans
      (hMo x (Or.inr (by tk_disch)))), ← hS0, UInt64.add_zero,
      readBytes_tc _ _ _ _ (by tk_disch)]
    simp only [expectedTC, transferCheckedInstruction,
      Solanalib.Specs.Core.Token.Instruction.transferCheckedData,
      Solanalib.Specs.Core.Instruction.make, UInt8.ofNat_toNat]
    rfl
