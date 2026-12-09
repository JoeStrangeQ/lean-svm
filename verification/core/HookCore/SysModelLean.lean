/-
  HookCore.SysModelLean
  lean-svm's built-in CPI callee (`defaultCpiHandler`) on the three System requests the hook
  sends, in closed form: exactly when it accepts, which bytes it changes and to what, and that
  `sol_invoke_signed_c`'s writable-account writeback keeps all of those changes.
-/
import HookCore.SysModelMem

namespace HookVerif.SysModel
open LeanSVM

/-! ## The writeback of `sol_invoke_signed_c` -/

/-- A callee that rejects (`rc ≠ 0`) leaves the whole state unchanged: `sol_invoke_signed_c`
returns `rc` and commits nothing. -/
theorem sysInvokeSignedC_reject (ix ip il sp sl : UInt64) (s : SvmState)
    (hok : ¬ (ix == 0 || (il != 0 && ip == 0) || il > 255) = true)
    (hrc : (s.cpiHandler s.mem (decodeCpiInvocation s.mem ix ip il sp sl s.callerProgramId
      s.txDataAllocated)).1 ≠ 0) :
    ∃ rc, sysInvokeSignedC ix ip il sp sl s = .ok rc s ∧ rc ≠ 0 := by
  unfold sysInvokeSignedC
  rw [if_neg hok]
  simp only []
  split
  · exact ⟨1, rfl, by decide⟩
  · split
    · rename_i h; exact ⟨_, rfl, by simpa using h⟩
    · rename_i h
      exact absurd h (by simpa using hrc)

/-- The writeback keeps the callee's memory when every changed byte is writable. -/
theorem writeback_id (mem m' : UInt64 → UInt8) (inv : CpiInvocation)
    (h : ∀ q, m' q ≠ mem q → cpiAddrWritable mem m' inv q = true) :
    (fun a => if cpiAddrWritable mem m' inv a then m' a else mem a) = m' := by
  funext a
  by_cases hw : cpiAddrWritable mem m' inv a = true
  · simp [hw]
  · have : m' a = mem a := Classical.byContradiction fun hc => hw (h a hc)
    simp [hw, this]

theorem sub_lt_of_range (p q : UInt64) (k : Nat) (hk : k < 2 ^ 64)
    (h1 : p.toNat ≤ q.toNat) (h2 : q.toNat < p.toNat + k) : q - p < UInt64.ofNat k := by
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h1),
    UInt64.toNat_ofNat', Nat.mod_eq_of_lt hk]
  omega

/-- A word is all zero bytes of the System program id. -/
def SysKey (mem : UInt64 → UInt8) (p : UInt64) : Prop :=
  memReadU64 mem p = 0 ∧ memReadU64 mem (p + 8) = 0 ∧ memReadU64 mem (p + 16) = 0 ∧
  memReadU64 mem (p + 24) = 0

/-- Two byte ranges `[a, a + m)` and `[b, b + n)` do not meet. -/
def Apart (a : UInt64) (m : Nat) (b : UInt64) (n : Nat) : Prop :=
  a.toNat + m ≤ b.toNat ∨ b.toNat + n ≤ a.toNat

theorem reject_shape {P Q : Prop} (mem : UInt64 → UInt8) (hP : ¬ P) :
    (((1 : UInt64), mem).1 = 0 ↔ P) ∧ (((1 : UInt64), mem).1 ≠ 0 → ((1 : UInt64), mem).2 = mem) ∧
      (((1 : UInt64), mem).1 = 0 → Q) :=
  ⟨⟨fun h => absurd (show (1 : UInt64) = 0 from h) (by decide), fun h => absurd h hP⟩,
    fun _ => rfl, fun h => absurd (show (1 : UInt64) = 0 from h) (by decide)⟩

theorem accept_shape {P Q : Prop} (mem m : UInt64 → UInt8) (hP : P) (hQ : Q) :
    (((0 : UInt64), m).1 = 0 ↔ P) ∧ (((0 : UInt64), m).1 ≠ 0 → ((0 : UInt64), m).2 = mem) ∧
      (((0 : UInt64), m).1 = 0 → Q) :=
  ⟨⟨fun _ => hP, fun _ => rfl⟩, fun h => absurd rfl h, fun _ => hQ⟩

theorem lt_toNat (x y : UInt64) : x < y ↔ x.toNat < y.toNat := UInt64.lt_iff_toNat_lt

/-! ## Transfer -/

/-- The account checks upstream lean-svm's System `Transfer` makes: `from` signs (directly or by
PDA seeds) and is writable in the callee's view, `to` is writable, `from` holds no data and is
owned by the System program. -/
def transferAuth (mem : UInt64 → UInt8) (inv : CpiInvocation) (src dst : CpiAccountInfo) : Bool :=
  cpiCalleeIsSigner mem inv 0 src && cpiCalleeIsWritable mem inv 0 src &&
    cpiCalleeIsWritable mem inv 1 dst && src.dataLen == 0 && memIsZero32 mem src.ownerPtr

theorem transferAuth_guard (mem : UInt64 → UInt8) (inv : CpiInvocation) (src dst : CpiAccountInfo) :
    (!cpiCalleeIsSigner mem inv 0 src || !cpiCalleeIsWritable mem inv 0 src ||
      !cpiCalleeIsWritable mem inv 1 dst || src.dataLen != 0 || !memIsZero32 mem src.ownerPtr) =
      !transferAuth mem inv src dst := by
  unfold transferAuth
  cases cpiCalleeIsSigner mem inv 0 src <;> cases cpiCalleeIsWritable mem inv 0 src <;>
    cases cpiCalleeIsWritable mem inv 1 dst <;> cases memIsZero32 mem src.ownerPtr <;>
    cases h : src.dataLen == 0 <;> simp [bne, h]

/-- **lean-svm's System `Transfer`, closed form.** For a request whose program id is the
System program, whose data is `u32 2 ‖ u64 amt` and whose first two account infos are `src`
and `dst` with disjoint lamport words: the callee accepts exactly when `transferAuth` holds,
`src` holds at least `amt` and `dst + amt` does not overflow; on accept it writes `src - amt`
and `dst + amt` and nothing else; on reject it changes nothing. -/
theorem lean_transfer (mem : UInt64 → UInt8) (inv : CpiInvocation) (src dst : CpiAccountInfo)
    (rest : List CpiAccountInfo) (amt : UInt64)
    (hinfos : inv.infos = src :: dst :: rest) (hkey : SysKey mem inv.progKeyPtr)
    (hlen : 12 ≤ inv.dataLen.toNat) (hop : memReadU32 mem inv.dataPtr = 2)
    (hamt : memReadU64 mem (inv.dataPtr + 4) = amt)
    (hs : src.lamportsPtr.toNat + 8 < 2 ^ 64) (hd : dst.lamportsPtr.toNat + 8 < 2 ^ 64)
    (hdis : Apart src.lamportsPtr 8 dst.lamportsPtr 8) :
    let S := memReadU64 mem src.lamportsPtr
    let D := memReadU64 mem dst.lamportsPtr
    let r := defaultCpiHandler mem inv
    (r.1 = 0 ↔ transferAuth mem inv src dst = true ∧ amt.toNat ≤ S.toNat ∧
      D.toNat + amt.toNat < 2 ^ 64) ∧
    (r.1 ≠ 0 → r.2 = mem) ∧
    (r.1 = 0 → memReadU64 r.2 src.lamportsPtr = S - amt ∧ memReadU64 r.2 dst.lamportsPtr = D + amt ∧
      (S - amt).toNat = S.toNat - amt.toNat ∧ (D + amt).toNat = D.toNat + amt.toNat ∧
      ∀ q, Apart q 1 src.lamportsPtr 8 → Apart q 1 dst.lamportsPtr 8 → r.2 q = mem q) := by
  intro S D r
  obtain ⟨k0, k1, k2, k3⟩ := hkey
  have l4 : ¬ inv.dataLen < 4 := by rw [lt_toNat]; simp; omega
  have l12 : ¬ inv.dataLen < 12 := by rw [lt_toNat]; simp; omega
  have hD : memReadU64 (memWriteU64 mem src.lamportsPtr (memReadU64 mem src.lamportsPtr - amt))
      dst.lamportsPtr = memReadU64 mem dst.lamportsPtr :=
    memReadU64_congr _ _ _ (by omega) fun q h1 h2 =>
      memWriteU64_off _ _ _ _ (by omega) (by unfold Apart at hdis; omega)
  have hr : r = defaultCpiHandler mem inv := rfl
  unfold defaultCpiHandler at hr
  simp only [k0, k1, k2, k3, UInt64.zero_or, beq_self_eq_true, if_true, l4, l12, if_false, hop,
    hinfos, hamt, transferAuth_guard] at hr
  rw [hD] at hr
  have hS : memReadU64 mem src.lamportsPtr = S := rfl
  have hD' : memReadU64 mem dst.lamportsPtr = D := rfl
  rw [hS, hD'] at hr
  clear_value r S D
  subst hr
  by_cases w : transferAuth mem inv src dst = true
  · rw [if_neg (by rw [w]; decide)]
    by_cases lt : S < amt
    · rw [if_pos lt]
      rw [lt_toNat] at lt
      exact reject_shape mem (by omega)
    · rw [if_neg lt]
      rw [lt_toNat] at lt
      by_cases ov : D + amt < D
      · rw [if_pos ov]
        rw [add_wraps_iff] at ov
        exact reject_shape mem (by omega)
      · rw [if_neg ov]
        rw [add_wraps_iff] at ov
        have e1 : (S - amt).toNat = S.toNat - amt.toNat :=
          UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
        have e2 : (D + amt).toNat = D.toNat + amt.toNat := by
          rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
        refine accept_shape mem _ ⟨w, by omega, by omega⟩ ⟨?_, ?_, e1, e2, ?_⟩
        · show memReadU64 (memWriteU64 (memWriteU64 mem src.lamportsPtr (S - amt))
            dst.lamportsPtr (D + amt)) src.lamportsPtr = S - amt
          rw [memReadU64_congr (memWriteU64 mem src.lamportsPtr (S - amt)) _ src.lamportsPtr (by omega)
            fun q h1 h2 => memWriteU64_off _ _ _ _ (by omega) (by unfold Apart at hdis; omega)]
          exact memReadU64_writeU64_self _ _ _ (by omega)
        · exact memReadU64_writeU64_self (memWriteU64 mem src.lamportsPtr (S - amt)) _ _ (by omega)
        · intro q a1 a2
          unfold Apart at a1 a2
          show memWriteU64 (memWriteU64 mem src.lamportsPtr (S - amt)) dst.lamportsPtr (D + amt) q =
            mem q
          rw [memWriteU64_off _ _ _ _ (by omega) (by omega),
            memWriteU64_off _ _ _ _ (by omega) (by omega)]
  · rw [if_pos (by simp at w; simp [w])]
    exact reject_shape mem (fun ⟨a, _⟩ => w a)

/-! ## Allocate -/

/-- The account checks upstream lean-svm's System `Allocate` makes: the account signs and is
writable in the callee's view, holds no data and is owned by the System program. -/
def allocateAuth (mem : UInt64 → UInt8) (inv : CpiInvocation) (acc : CpiAccountInfo) : Bool :=
  cpiCalleeIsSigner mem inv 0 acc && cpiCalleeIsWritable mem inv 0 acc && acc.dataLen == 0 &&
    memIsZero32 mem acc.ownerPtr

theorem allocateAuth_guard (mem : UInt64 → UInt8) (inv : CpiInvocation) (acc : CpiAccountInfo)
    (x y z : Bool) :
    (!cpiCalleeIsSigner mem inv 0 acc || !cpiCalleeIsWritable mem inv 0 acc || acc.dataLen != 0 ||
      !memIsZero32 mem acc.ownerPtr || x || y || z) = (!allocateAuth mem inv acc || x || y || z) := by
  unfold allocateAuth
  cases cpiCalleeIsSigner mem inv 0 acc <;> cases cpiCalleeIsWritable mem inv 0 acc <;>
    cases memIsZero32 mem acc.ownerPtr <;> cases h : acc.dataLen == 0 <;> simp [bne, h]

/-- **lean-svm's System `Allocate`, closed form.** Data `u32 8 ‖ u64 space`, first info
`acc`. Accepts exactly when `allocateAuth` holds, `space ≤ 10240` and the transaction's
data-growth budget (20 MiB) is not exceeded; on accept it writes `space` to the info's length
word (`infoPtr + 16`) and to the serialized length word (`lamportsPtr + 8`), zeroes `space`
data bytes and changes nothing else. -/
theorem lean_allocate (mem : UInt64 → UInt8) (inv : CpiInvocation) (acc : CpiAccountInfo)
    (rest : List CpiAccountInfo) (space : UInt64)
    (hinfos : inv.infos = acc :: rest) (hkey : SysKey mem inv.progKeyPtr)
    (hlen : 12 ≤ inv.dataLen.toNat) (hop : memReadU32 mem inv.dataPtr = 8)
    (hsp : memReadU64 mem (inv.dataPtr + 4) = space)
    (hi : (acc.infoPtr + 16).toNat + 8 < 2 ^ 64) (hl : (acc.lamportsPtr + 8).toNat + 8 < 2 ^ 64)
    (hdp : acc.dataPtr.toNat + space.toNat < 2 ^ 64)
    (d1 : Apart (acc.infoPtr + 16) 8 (acc.lamportsPtr + 8) 8)
    (d2 : Apart (acc.infoPtr + 16) 8 acc.dataPtr space.toNat)
    (d3 : Apart (acc.lamportsPtr + 8) 8 acc.dataPtr space.toNat) :
    let r := defaultCpiHandler mem inv
    (r.1 = 0 ↔ allocateAuth mem inv acc = true ∧ space.toNat ≤ 10240 ∧
      inv.txDataAllocated.toNat + space.toNat ≤ 20971520) ∧
    (r.1 ≠ 0 → r.2 = mem) ∧
    (r.1 = 0 → memReadU64 r.2 (acc.infoPtr + 16) = space ∧
      memReadU64 r.2 (acc.lamportsPtr + 8) = space ∧
      (∀ q, acc.dataPtr.toNat ≤ q.toNat → q.toNat < acc.dataPtr.toNat + space.toNat → r.2 q = 0) ∧
      ∀ q, Apart q 1 (acc.infoPtr + 16) 8 → Apart q 1 (acc.lamportsPtr + 8) 8 →
        Apart q 1 acc.dataPtr space.toNat → r.2 q = mem q) := by
  intro r
  obtain ⟨k0, k1, k2, k3⟩ := hkey
  have l4 : ¬ inv.dataLen < 4 := by rw [lt_toNat]; simp; omega
  have l12 : ¬ inv.dataLen < 12 := by rw [lt_toNat]; simp; omega
  have hr : r = defaultCpiHandler mem inv := rfl
  unfold defaultCpiHandler at hr
  simp only [k0, k1, k2, k3, UInt64.zero_or, beq_self_eq_true, if_true, l4, l12, if_false, hop,
    hinfos, hsp] at hr
  simp only [show ((8 : UInt32) == 2) = false from rfl, show ((8 : UInt32) == 8) = true from rfl,
    Bool.false_eq_true, if_false, if_true, allocateAuth_guard] at hr
  clear_value r
  subst hr
  by_cases c : allocateAuth mem inv acc = true ∧ space.toNat ≤ 10240 ∧
      inv.txDataAllocated.toNat + space.toNat ≤ 20971520
  · obtain ⟨c1, c3, c4⟩ := c
    have g1 : ¬ space > MAX_PERMITTED_DATA_INCREASE := by
      show ¬ (10240 : UInt64) < space; rw [lt_toNat]; simp; omega
    have g2 : ¬ inv.txDataAllocated + space < inv.txDataAllocated := by
      rw [add_wraps_iff]; omega
    have g3 : ¬ inv.txDataAllocated + space > MAX_TX_DATA_ALLOC := by
      show ¬ (20971520 : UInt64) < _
      rw [lt_toNat, UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]; simp; omega
    have cb : (!allocateAuth mem inv acc || decide (space > MAX_PERMITTED_DATA_INCREASE) ||
        decide (inv.txDataAllocated + space < inv.txDataAllocated) ||
        decide (inv.txDataAllocated + space > MAX_TX_DATA_ALLOC)) = false := by
      simp [c1, g1, g2, g3]
    rw [if_neg (by rw [cb]; decide)]
    unfold Apart at d1 d2 d3
    let M1 := memWriteU64 mem (acc.infoPtr + 16) space
    let M2 := memWriteU64 M1 (acc.lamportsPtr + 8) space
    have z : ∀ q, memZeroBytes M2 acc.dataPtr space.toNat q =
        if acc.dataPtr.toNat ≤ q.toNat ∧ q.toNat < acc.dataPtr.toNat + space.toNat then 0
        else M2 q := fun q => memZeroBytes_apply M2 _ _ q (by omega)
    refine accept_shape mem _ ⟨c1, c3, c4⟩ ⟨?_, ?_, ?_, ?_⟩
    · show memReadU64 (memZeroBytes M2 acc.dataPtr space.toNat) (acc.infoPtr + 16) = space
      rw [memReadU64_congr M2 _ _ (by omega) fun q h1 h2 => by rw [z, if_neg (by omega)]]
      rw [memReadU64_congr M1 _ _ (by omega) fun q h1 h2 =>
        memWriteU64_off _ _ _ _ (by omega) (by omega)]
      exact memReadU64_writeU64_self _ _ _ (by omega)
    · show memReadU64 (memZeroBytes M2 acc.dataPtr space.toNat) (acc.lamportsPtr + 8) = space
      rw [memReadU64_congr M2 _ _ (by omega) fun q h1 h2 => by rw [z, if_neg (by omega)]]
      exact memReadU64_writeU64_self _ _ _ (by omega)
    · intro q h1 h2
      show memZeroBytes M2 acc.dataPtr space.toNat q = 0
      rw [z, if_pos ⟨h1, h2⟩]
    · intro q a1 a2 a3
      unfold Apart at a1 a2 a3
      show memZeroBytes M2 acc.dataPtr space.toNat q = mem q
      rw [z, if_neg (by omega)]
      show memWriteU64 M1 (acc.lamportsPtr + 8) space q = mem q
      rw [memWriteU64_off _ _ _ _ (by omega) (by omega)]
      show memWriteU64 mem (acc.infoPtr + 16) space q = mem q
      rw [memWriteU64_off _ _ _ _ (by omega) (by omega)]
  · have cb : (!allocateAuth mem inv acc || decide (space > MAX_PERMITTED_DATA_INCREASE) ||
        decide (inv.txDataAllocated + space < inv.txDataAllocated) ||
        decide (inv.txDataAllocated + space > MAX_TX_DATA_ALLOC)) = true := by
      by_cases h1 : allocateAuth mem inv acc = true
      · by_cases h3 : space.toNat ≤ 10240
        · have h4 : ¬ inv.txDataAllocated.toNat + space.toNat ≤ 20971520 := fun h4 => c ⟨h1, h3, h4⟩
          by_cases w : inv.txDataAllocated + space < inv.txDataAllocated
          · simp [w]
          · have w' := w
            rw [add_wraps_iff] at w'
            have : inv.txDataAllocated + space > MAX_TX_DATA_ALLOC := by
              show (20971520 : UInt64) < _
              rw [lt_toNat, UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]; simp; omega
            simp [this]
        · have : space > MAX_PERMITTED_DATA_INCREASE := by
            show (10240 : UInt64) < space; rw [lt_toNat]; simp; omega
          simp [this]
      · simp [h1]
    rw [if_pos cb]
    exact reject_shape mem c

/-! ## Assign -/

/-- The account checks upstream lean-svm's System `Assign` makes when the owner changes: the
account signs and is writable in the callee's view, is owned by the System program and has
all-zero data. -/
def assignAuth (mem : UInt64 → UInt8) (inv : CpiInvocation) (acc : CpiAccountInfo) : Bool :=
  cpiCalleeIsSigner mem inv 0 acc && cpiCalleeIsWritable mem inv 0 acc &&
    memIsZero32 mem acc.ownerPtr && memAllZero mem acc.dataPtr acc.dataLen.toNat

/-- **lean-svm's System `Assign`, closed form.** Data `u32 1 ‖ owner(32)`, first info `acc`,
and the requested owner differs from the current one (otherwise upstream takes Agave's no-op
path). Accepts exactly when `assignAuth` holds; on accept it copies the 32 request bytes to the
owner field and changes nothing else. -/
theorem lean_assign (mem : UInt64 → UInt8) (inv : CpiInvocation) (acc : CpiAccountInfo)
    (rest : List CpiAccountInfo)
    (hinfos : inv.infos = acc :: rest) (hkey : SysKey mem inv.progKeyPtr)
    (hlen : 36 ≤ inv.dataLen.toNat) (hop : memReadU32 mem inv.dataPtr = 1)
    (ho : acc.ownerPtr.toNat + 32 < 2 ^ 64) (hw : (inv.dataPtr + 4).toNat + 32 < 2 ^ 64)
    (d : Apart acc.ownerPtr 32 (inv.dataPtr + 4) 32)
    (hne : memEq32 mem acc.ownerPtr (inv.dataPtr + 4) = false) :
    let r := defaultCpiHandler mem inv
    (r.1 = 0 ↔ assignAuth mem inv acc = true) ∧ (r.1 ≠ 0 → r.2 = mem) ∧
    (r.1 = 0 → (∀ i : Nat, i < 32 →
        r.2 (acc.ownerPtr + UInt64.ofNat i) = mem (inv.dataPtr + 4 + UInt64.ofNat i)) ∧
      ∀ q, Apart q 1 acc.ownerPtr 32 → r.2 q = mem q) := by
  intro r
  obtain ⟨k0, k1, k2, k3⟩ := hkey
  have l4 : ¬ inv.dataLen < 4 := by rw [lt_toNat]; simp; omega
  have l36 : ¬ inv.dataLen < 36 := by rw [lt_toNat]; simp; omega
  have hr : r = defaultCpiHandler mem inv := rfl
  unfold defaultCpiHandler at hr
  simp only [k0, k1, k2, k3, UInt64.zero_or, beq_self_eq_true, if_true, l4, l36, if_false, hop,
    hinfos] at hr
  simp only [show ((1 : UInt32) == 2) = false from rfl, show ((1 : UInt32) == 8) = false from rfl,
    show ((1 : UInt32) == 1) = true from rfl, Bool.false_eq_true, if_false, if_true, hne] at hr
  clear_value r
  subst hr
  unfold Apart at d
  have hg : (!cpiCalleeIsSigner mem inv 0 acc || !cpiCalleeIsWritable mem inv 0 acc ||
      !memIsZero32 mem acc.ownerPtr || !memAllZero mem acc.dataPtr acc.dataLen.toNat) =
      !assignAuth mem inv acc := by
    unfold assignAuth
    cases cpiCalleeIsSigner mem inv 0 acc <;> cases cpiCalleeIsWritable mem inv 0 acc <;>
      cases memIsZero32 mem acc.ownerPtr <;> cases memAllZero mem acc.dataPtr acc.dataLen.toNat <;>
      rfl
  rw [hg]
  by_cases c : assignAuth mem inv acc = true
  · rw [if_neg (by simp [c])]
    have cp := fun q => memCopyBytes_apply mem 32 acc.ownerPtr (inv.dataPtr + 4) q (by omega)
      (by omega) (by omega)
    refine accept_shape mem _ c ⟨?_, ?_⟩
    · intro i hi
      show memCopyBytes mem acc.ownerPtr (inv.dataPtr + 4) 32 _ = _
      have t : (acc.ownerPtr + UInt64.ofNat i).toNat = acc.ownerPtr.toNat + i :=
        toNat_add_lit _ _ (by omega) (by omega)
      rw [cp, if_pos (by omega), t, Nat.add_sub_cancel_left]
    · intro q a
      unfold Apart at a
      show memCopyBytes mem acc.ownerPtr (inv.dataPtr + 4) 32 q = mem q
      rw [cp, if_neg (by omega)]
  · rw [if_pos (by simp at c; simp [c])]
    exact reject_shape mem c

/-! ## The writeback keeps the accepted changes

Upstream `sol_invoke_signed_c` keeps a byte of the callee's memory only inside the write
window of a callee-writable account (`cpiWriteWindowOf`): its lamports (any change when the
callee owns the account, otherwise only a credit), and, when the callee owns it, its owner,
length words and data. The theorems below say each accepted System request writes only inside
those windows, so the writeback mask keeps the callee's memory unchanged. (The separate
per-transaction data-growth check of `sol_invoke_signed_c` is in `CfDefaultCpi.lean` and
`CfTxBudget.lean`.) -/

theorem sysOwned (mem : UInt64 → UInt8) (p k : UInt64) (hz : memIsZero32 mem p = true)
    (hk : SysKey mem k) : memEq32 mem p k = true := by
  obtain ⟨k0, k1, k2, k3⟩ := hk
  unfold memIsZero32 at hz
  simp only [beq_iff_eq] at hz
  have e3 := UInt64.or_eq_zero_iff.mp hz
  have e2 := UInt64.or_eq_zero_iff.mp e3.1
  have e1 := UInt64.or_eq_zero_iff.mp e2.1
  have z0 := e1.1
  have z1 := e1.2
  have z2 := e2.2
  have z3 := e3.2
  unfold memEq32
  simp [z0, z1, z2, z3, k0, k1, k2, k3]

theorem metaAllows_of_calleeWritable {mem : UInt64 → UInt8} {inv : CpiInvocation} {i : Nat}
    {info : CpiAccountInfo} (h : cpiCalleeIsWritable mem inv i info = true) :
    cpiMetaAllowsWrite mem inv info = true := by
  unfold cpiCalleeIsWritable at h
  unfold cpiMetaAllowsWrite
  split at h
  · cases h
  · rename_i hg
    rw [if_neg hg]
    split at h
    · rename_i m hm
      exact List.any_eq_true.mpr ⟨m, List.mem_of_getElem? hm, h⟩
    · cases h

theorem window_contains {mem m' : UInt64 → UInt8} {inv : CpiInvocation} {info : CpiAccountInfo}
    {q : UInt64} (hw : cpiMetaAllowsWrite mem inv info = true)
    (hc : ∀ w, cpiWriteWindowOf mem m' inv info = some w → w.contains q = true) :
    cpiAccountWritable mem m' inv info q = true := by
  unfold cpiAccountWritable
  cases e : cpiWriteWindowOf mem m' inv info with
  | none => unfold cpiWriteWindowOf at e; rw [if_neg (by simp [hw])] at e; cases e
  | some w => exact hc w e

theorem window_eq {mem m' : UInt64 → UInt8} {inv : CpiInvocation} {info : CpiAccountInfo}
    {w : CpiWriteWindow} (e : cpiWriteWindowOf mem m' inv info = some w) :
    w.lamportsPtr = info.lamportsPtr ∧ w.ownerPtr = info.ownerPtr ∧ w.infoPtr = info.infoPtr ∧
      w.dataPtr = info.dataPtr ∧
      w.isOwned = memEq32 mem info.ownerPtr inv.progKeyPtr ∧
      w.lamportsAllowed = (memEq32 mem info.ownerPtr inv.progKeyPtr ||
        decide (memReadU64 m' info.lamportsPtr ≥ memReadU64 mem info.lamportsPtr)) ∧
      w.maxLen = (if !memEq32 mem info.ownerPtr inv.progKeyPtr then 0 else
        if memReadU64 m' (info.infoPtr + 16) > info.dataLen then
          (if memReadU64 m' (info.infoPtr + 16) ≤ info.dataLen + MAX_PERMITTED_DATA_INCREASE then
            memReadU64 m' (info.infoPtr + 16) else info.dataLen + MAX_PERMITTED_DATA_INCREASE)
        else info.dataLen) := by
  unfold cpiWriteWindowOf at e
  split at e
  · cases e
  · cases e; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The writeback mask `sol_invoke_signed_c` applies to a callee result `m'`. -/
def writeback (mem m' : UInt64 → UInt8) (inv : CpiInvocation) : UInt64 → UInt8 :=
  fun a => if (inv.infos.filterMap (cpiWriteWindowOf mem m' inv)).any (·.contains a) then m' a
    else mem a

theorem writeback_eq (mem m' : UInt64 → UInt8) (inv : CpiInvocation)
    (h : ∀ q, m' q ≠ mem q → cpiAddrWritable mem m' inv q = true) : writeback mem m' inv = m' := by
  unfold writeback
  simp only [filterMap_any_contains_eq_cpiAddrWritable]
  exact writeback_id mem m' inv h

/-- Every byte the accepted `Transfer` changes lies in a lamport word the writeback keeps:
`from` is System-owned (so its lamports are in its window) and `to` is only credited. -/
theorem lean_transfer_commit (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (src dst : CpiAccountInfo) (rest : List CpiAccountInfo) (amt : UInt64)
    (hinfos : inv.infos = src :: dst :: rest) (hkey : SysKey mem inv.progKeyPtr)
    (hlen : 12 ≤ inv.dataLen.toNat) (hop : memReadU32 mem inv.dataPtr = 2)
    (hamt : memReadU64 mem (inv.dataPtr + 4) = amt)
    (hs : src.lamportsPtr.toNat + 8 < 2 ^ 64) (hd : dst.lamportsPtr.toNat + 8 < 2 ^ 64)
    (hdis : Apart src.lamportsPtr 8 dst.lamportsPtr 8) :
    (defaultCpiHandler mem inv).1 = 0 →
      writeback mem (defaultCpiHandler mem inv).2 inv = (defaultCpiHandler mem inv).2 := by
  obtain ⟨hiff, _, hacc⟩ := lean_transfer mem inv src dst rest amt hinfos hkey hlen hop hamt
    hs hd hdis
  intro h0
  obtain ⟨w, _, ov⟩ := hiff.mp h0
  obtain ⟨_, m1, _, e2, fr⟩ := hacc h0
  unfold transferAuth at w
  simp only [Bool.and_eq_true, beq_iff_eq] at w
  obtain ⟨⟨⟨⟨_, ws⟩, wd⟩, _⟩, wz⟩ := w
  apply writeback_eq
  intro q hq
  unfold cpiAddrWritable
  rw [hinfos, List.any_cons, List.any_cons]
  by_cases a1 : Apart q 1 src.lamportsPtr 8
  · by_cases a2 : Apart q 1 dst.lamportsPtr 8
    · exact absurd (fr q a1 a2) hq
    · unfold Apart at a2
      have hq' : q - dst.lamportsPtr < 8 := sub_lt_of_range _ _ 8 (by omega) (by omega) (by omega)
      have : cpiAccountWritable mem (defaultCpiHandler mem inv).2 inv dst q = true := by
        refine window_contains (metaAllows_of_calleeWritable wd) fun w e => ?_
        obtain ⟨el, -, -, -, -, ea, -⟩ := window_eq e
        have hge : memReadU64 (defaultCpiHandler mem inv).2 dst.lamportsPtr ≥
            memReadU64 mem dst.lamportsPtr := by
          rw [m1]; show _ ≤ _; rw [UInt64.le_iff_toNat_le, e2]; omega
        simp [CpiWriteWindow.contains, ea, el, hge, hq']
      simp [this]
  · unfold Apart at a1
    have hq' : q - src.lamportsPtr < 8 := sub_lt_of_range _ _ 8 (by omega) (by omega) (by omega)
    have : cpiAccountWritable mem (defaultCpiHandler mem inv).2 inv src q = true := by
      refine window_contains (metaAllows_of_calleeWritable ws) fun w e => ?_
      obtain ⟨el, -, -, -, -, ea, -⟩ := window_eq e
      simp [CpiWriteWindow.contains, ea, el, sysOwned mem _ _ wz hkey, hq']
    simp [this]

/-- The accepted `Assign` writes only the owner field of a System-owned, callee-writable info,
which is inside its write window, so the writeback keeps the callee's memory unchanged. -/
theorem lean_assign_commit (mem : UInt64 → UInt8) (inv : CpiInvocation) (acc : CpiAccountInfo)
    (rest : List CpiAccountInfo)
    (hinfos : inv.infos = acc :: rest) (hkey : SysKey mem inv.progKeyPtr)
    (hlen : 36 ≤ inv.dataLen.toNat) (hop : memReadU32 mem inv.dataPtr = 1)
    (ho : acc.ownerPtr.toNat + 32 < 2 ^ 64) (hw : (inv.dataPtr + 4).toNat + 32 < 2 ^ 64)
    (d : Apart acc.ownerPtr 32 (inv.dataPtr + 4) 32)
    (hne : memEq32 mem acc.ownerPtr (inv.dataPtr + 4) = false) :
    (defaultCpiHandler mem inv).1 = 0 →
      writeback mem (defaultCpiHandler mem inv).2 inv = (defaultCpiHandler mem inv).2 := by
  obtain ⟨hiff, _, hacc⟩ := lean_assign mem inv acc rest hinfos hkey hlen hop ho hw d hne
  intro h0
  have w := hiff.mp h0
  obtain ⟨_, fr⟩ := hacc h0
  unfold assignAuth at w
  simp only [Bool.and_eq_true] at w
  obtain ⟨⟨⟨_, ww⟩, wz⟩, _⟩ := w
  apply writeback_eq
  intro q hq
  unfold cpiAddrWritable
  rw [hinfos, List.any_cons]
  by_cases a : Apart q 1 acc.ownerPtr 32
  · exact absurd (fr q a) hq
  · unfold Apart at a
    have hq' : q - acc.ownerPtr < 32 := sub_lt_of_range _ _ 32 (by omega) (by omega) (by omega)
    have : cpiAccountWritable mem (defaultCpiHandler mem inv).2 inv acc q = true := by
      refine window_contains (metaAllows_of_calleeWritable ww) fun w e => ?_
      obtain ⟨-, eo, -, -, eow, -, -⟩ := window_eq e
      simp [CpiWriteWindow.contains, eo, eow, sysOwned mem _ _ wz hkey, hq']
    simp [this]

/-- The accepted `Allocate` writes only the two length words and the first `space` data bytes
of a System-owned, callee-writable info, all inside its write window, so the writeback keeps the
callee's memory unchanged. -/
theorem lean_allocate_commit (mem : UInt64 → UInt8) (inv : CpiInvocation) (acc : CpiAccountInfo)
    (rest : List CpiAccountInfo) (space : UInt64)
    (hinfos : inv.infos = acc :: rest) (hkey : SysKey mem inv.progKeyPtr)
    (hlen : 12 ≤ inv.dataLen.toNat) (hop : memReadU32 mem inv.dataPtr = 8)
    (hsp : memReadU64 mem (inv.dataPtr + 4) = space)
    (hi : (acc.infoPtr + 16).toNat + 8 < 2 ^ 64) (hl : (acc.lamportsPtr + 8).toNat + 8 < 2 ^ 64)
    (hdp : acc.dataPtr.toNat + space.toNat < 2 ^ 64)
    (d1 : Apart (acc.infoPtr + 16) 8 (acc.lamportsPtr + 8) 8)
    (d2 : Apart (acc.infoPtr + 16) 8 acc.dataPtr space.toNat)
    (d3 : Apart (acc.lamportsPtr + 8) 8 acc.dataPtr space.toNat) :
    (defaultCpiHandler mem inv).1 = 0 →
      writeback mem (defaultCpiHandler mem inv).2 inv = (defaultCpiHandler mem inv).2 := by
  obtain ⟨hiff, _, hacc⟩ := lean_allocate mem inv acc rest space hinfos hkey hlen hop hsp hi hl
    hdp d1 d2 d3
  intro h0
  obtain ⟨w, sm, _⟩ := hiff.mp h0
  obtain ⟨li, _, _, fr⟩ := hacc h0
  unfold allocateAuth at w
  simp only [Bool.and_eq_true, beq_iff_eq] at w
  obtain ⟨⟨⟨_, ww⟩, z⟩, wz⟩ := w
  have own := sysOwned mem _ _ wz hkey
  apply writeback_eq
  intro q hq
  unfold cpiAddrWritable
  rw [hinfos, List.any_cons]
  suffices h : cpiAccountWritable mem (defaultCpiHandler mem inv).2 inv acc q = true by simp [h]
  refine window_contains (metaAllows_of_calleeWritable ww) fun w e => ?_
  obtain ⟨el, -, ei, ed, eow, -, emax⟩ := window_eq e
  by_cases a1 : Apart q 1 (acc.infoPtr + 16) 8
  · by_cases a2 : Apart q 1 (acc.lamportsPtr + 8) 8
    · by_cases a3 : Apart q 1 acc.dataPtr space.toNat
      · exact absurd (fr q a1 a2 a3) hq
      · unfold Apart at a3
        have hq' : q - acc.dataPtr < space := by
          have := sub_lt_of_range acc.dataPtr q space.toNat space.toNat_lt (by omega) (by omega)
          simpa using this
        have hpos : (0 : UInt64) < space := by rw [lt_toNat]; simp; omega
        have hle : space ≤ 0 + MAX_PERMITTED_DATA_INCREASE := by
          show space ≤ 0 + 10240
          rw [UInt64.le_iff_toNat_le]; simp; omega
        have hle2 : space ≤ MAX_PERMITTED_DATA_INCREASE := by
          show space ≤ 10240
          rw [UInt64.le_iff_toNat_le]; simp; omega
        simp [CpiWriteWindow.contains, ed, eow, emax, own, li, z, hpos, hle, hle2, hq']
    · unfold Apart at a2
      have : q - (acc.lamportsPtr + 8) < 8 :=
        sub_lt_of_range _ _ 8 (by omega) (by omega) (by omega)
      simp [CpiWriteWindow.contains, el, eow, own, this]
  · unfold Apart at a1
    have : q - (acc.infoPtr + 16) < 8 := sub_lt_of_range _ _ 8 (by omega) (by omega) (by omega)
    simp [CpiWriteWindow.contains, ei, eow, own, this]

end HookVerif.SysModel
