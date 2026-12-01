/-
  HookVerif.SysModelLean
  lean-svm's built-in CPI callee (`defaultCpiHandler`) on the three System requests the hook
  sends, in closed form: exactly when it accepts, which bytes it changes and to what, and that
  `sol_invoke_signed_c`'s writable-account writeback keeps all of those changes.
-/
import HookVerif.SysModelMem

namespace HookVerif.SysModel
open LeanSVM

/-! ## The writeback of `sol_invoke_signed_c` -/

/-- What `sysInvokeSignedC` commits for a callee result `(rc, m')` on memory `mem`. -/
def commit (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (r : UInt64 × (UInt64 → UInt8)) : UInt64 × (UInt64 → UInt8) :=
  if r.1 != 0 then (r.1, mem)
  else (0, fun a => if cpiAddrWritable r.2 inv.infos a then r.2 a else mem a)

theorem sysInvokeSignedC_commit (ix ip il sp sl : UInt64) (s : SvmState)
    (hok : ¬ (ix == 0 || (il != 0 && ip == 0) || il > 255) = true) :
    let inv := decodeCpiInvocation s.mem ix ip il sp sl
    sysInvokeSignedC ix ip il sp sl s =
      .ok (commit s.mem inv (s.cpiHandler s.mem inv)).1
        { s with mem := (commit s.mem inv (s.cpiHandler s.mem inv)).2 } := by
  intro inv
  unfold sysInvokeSignedC commit
  rw [if_neg hok]
  simp only []
  split
  · rename_i h; simp only [h, if_true]; rfl
  · rename_i h; simp only [h, if_false, Bool.false_eq_true]; rfl

/-- The writeback keeps the callee's memory when every changed byte is writable. -/
theorem writeback_id (mem m' : UInt64 → UInt8) (infos : List CpiAccountInfo)
    (h : ∀ q, m' q ≠ mem q → cpiAddrWritable m' infos q = true) :
    (fun a => if cpiAddrWritable m' infos a then m' a else mem a) = m' := by
  funext a
  by_cases hw : cpiAddrWritable m' infos a = true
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

/-- **lean-svm's System `Transfer`, closed form.** For a request whose program id is the
System program, whose data is `u32 2 ‖ u64 amt` and whose first two account infos are `src`
and `dst` with disjoint lamport words: the callee accepts exactly when both infos are
writable, `src` holds at least `amt` and `dst + amt` does not overflow; on accept it writes
`src - amt` and `dst + amt` and nothing else; on reject it changes nothing. -/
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
    (r.1 = 0 ↔ src.isWritable = true ∧ dst.isWritable = true ∧ amt.toNat ≤ S.toNat ∧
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
    hinfos, hamt] at hr
  rw [hD] at hr
  have hS : memReadU64 mem src.lamportsPtr = S := rfl
  have hD' : memReadU64 mem dst.lamportsPtr = D := rfl
  rw [hS, hD'] at hr
  clear_value r S D
  subst hr
  by_cases w : src.isWritable = true ∧ dst.isWritable = true
  · have w' : (!src.isWritable || !dst.isWritable) = false := by simp [w.1, w.2]
    rw [if_neg (by rw [w']; decide)]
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
        refine accept_shape mem _ ⟨w.1, w.2, by omega, by omega⟩ ⟨?_, ?_, e1, e2, ?_⟩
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
  · have w' : (!src.isWritable || !dst.isWritable) = true := by
      cases h1 : src.isWritable <;> cases h2 : dst.isWritable <;> simp_all
    rw [if_pos w']
    exact reject_shape mem (fun ⟨a, b, _⟩ => w ⟨a, b⟩)

/-- Every byte the accepted `Transfer` changes lies in a lamport word of a writable info, so
`sol_invoke_signed_c` commits the callee's memory unchanged. -/
theorem lean_transfer_commit (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (src dst : CpiAccountInfo) (rest : List CpiAccountInfo) (amt : UInt64)
    (hinfos : inv.infos = src :: dst :: rest) (hkey : SysKey mem inv.progKeyPtr)
    (hlen : 12 ≤ inv.dataLen.toNat) (hop : memReadU32 mem inv.dataPtr = 2)
    (hamt : memReadU64 mem (inv.dataPtr + 4) = amt)
    (hs : src.lamportsPtr.toNat + 8 < 2 ^ 64) (hd : dst.lamportsPtr.toNat + 8 < 2 ^ 64)
    (hdis : Apart src.lamportsPtr 8 dst.lamportsPtr 8) :
    commit mem inv (defaultCpiHandler mem inv) = defaultCpiHandler mem inv := by
  obtain ⟨hiff, hrej, hacc⟩ := lean_transfer mem inv src dst rest amt hinfos hkey hlen hop hamt
    hs hd hdis
  unfold commit
  by_cases h0 : (defaultCpiHandler mem inv).1 = 0
  · have hb : ((defaultCpiHandler mem inv).1 != 0) = false := by simp [h0]
    rw [if_neg (by rw [hb]; decide)]
    obtain ⟨w1, w2, _⟩ := hiff.mp h0
    obtain ⟨_, _, _, _, fr⟩ := hacc h0
    rw [writeback_id]
    · exact Prod.ext h0.symm rfl
    · intro q hq
      unfold cpiAddrWritable
      rw [hinfos, List.any_cons, List.any_cons]
      by_cases a1 : Apart q 1 src.lamportsPtr 8
      · by_cases a2 : Apart q 1 dst.lamportsPtr 8
        · exact absurd (fr q a1 a2) hq
        · unfold Apart at a2
          have : q - dst.lamportsPtr < 8 := sub_lt_of_range _ _ 8 (by omega) (by omega) (by omega)
          simp [cpiAccountWritable, w2, this]
      · unfold Apart at a1
        have : q - src.lamportsPtr < 8 := sub_lt_of_range _ _ 8 (by omega) (by omega) (by omega)
        simp [cpiAccountWritable, w1, this]
  · have hb : ((defaultCpiHandler mem inv).1 != 0) = true := by simp [h0]
    rw [if_pos hb]
    exact Prod.ext rfl (hrej h0).symm

/-! ## Allocate -/

/-- **lean-svm's System `Allocate`, closed form.** Data `u32 8 ‖ u64 space`, first info
`acc`. Accepts exactly when `acc` is writable, its data length is 0 and `space ≤ 10240`; on
accept it writes `space` to the info's length word (`infoPtr + 16`) and to the serialized
length word (`lamportsPtr + 8`), zeroes `space` data bytes and changes nothing else. -/
theorem lean_allocate (mem : UInt64 → UInt8) (inv : CpiInvocation) (acc : CpiAccountInfo)
    (rest : List CpiAccountInfo) (space : UInt64)
    (hinfos : inv.infos = acc :: rest) (hkey : SysKey mem inv.progKeyPtr)
    (hlen : 12 ≤ inv.dataLen.toNat) (hop : memReadU32 mem inv.dataPtr = 8)
    (hsp : memReadU64 mem (inv.dataPtr + 4) = space)
    (hi : (acc.infoPtr + 16).toNat + 8 < 2 ^ 64) (hl : (acc.lamportsPtr + 8).toNat + 8 < 2 ^ 64)
    (hdp : acc.dataPtr.toNat + 10240 < 2 ^ 64)
    (d1 : Apart (acc.infoPtr + 16) 8 (acc.lamportsPtr + 8) 8)
    (d2 : Apart (acc.infoPtr + 16) 8 acc.dataPtr 10240)
    (d3 : Apart (acc.lamportsPtr + 8) 8 acc.dataPtr 10240) :
    let r := defaultCpiHandler mem inv
    (r.1 = 0 ↔ acc.isWritable = true ∧ acc.dataLen = 0 ∧ space.toNat ≤ 10240) ∧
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
    Bool.false_eq_true, if_false, if_true] at hr
  clear_value r
  subst hr
  by_cases c : acc.isWritable = true ∧ acc.dataLen = 0 ∧ space.toNat ≤ 10240
  · obtain ⟨c1, c2, c3⟩ := c
    have c3' : ¬ space > 10240 := by
      show ¬ (10240 : UInt64) < space; rw [lt_toNat]; simp; omega
    have cb : (!acc.isWritable || acc.dataLen != 0 || decide (space > 10240)) = false := by
      simp [c1, c2, c3']
    rw [if_neg (by rw [cb]; decide)]
    unfold Apart at d1 d2 d3
    let M1 := memWriteU64 mem (acc.infoPtr + 16) space
    let M2 := memWriteU64 M1 (acc.lamportsPtr + 8) space
    have z : ∀ q, memZeroBytes M2 acc.dataPtr space.toNat q =
        if acc.dataPtr.toNat ≤ q.toNat ∧ q.toNat < acc.dataPtr.toNat + space.toNat then 0
        else M2 q := fun q => memZeroBytes_apply M2 _ _ q (by omega)
    refine accept_shape mem _ ⟨c1, c2, c3⟩ ⟨?_, ?_, ?_, ?_⟩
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
  · have cb : (!acc.isWritable || acc.dataLen != 0 || decide (space > 10240)) = true := by
      cases h1 : acc.isWritable
      · simp
      · by_cases h2 : acc.dataLen = 0
        · have : space > 10240 := by
            show (10240 : UInt64) < space; rw [lt_toNat]
            have := fun h3 => c ⟨h1, h2, h3⟩; simp at this ⊢; omega
          simp [this]
        · simp [h2]
    rw [if_pos cb]
    exact reject_shape mem c

/-! ## Assign -/

/-- **lean-svm's System `Assign`, closed form.** Data `u32 1 ‖ owner(32)`, first info `acc`.
Accepts exactly when `acc` is writable; on accept it copies the 32 request bytes to the
owner field and changes nothing else. -/
theorem lean_assign (mem : UInt64 → UInt8) (inv : CpiInvocation) (acc : CpiAccountInfo)
    (rest : List CpiAccountInfo)
    (hinfos : inv.infos = acc :: rest) (hkey : SysKey mem inv.progKeyPtr)
    (hlen : 36 ≤ inv.dataLen.toNat) (hop : memReadU32 mem inv.dataPtr = 1)
    (ho : acc.ownerPtr.toNat + 32 < 2 ^ 64) (hw : (inv.dataPtr + 4).toNat + 32 < 2 ^ 64)
    (d : Apart acc.ownerPtr 32 (inv.dataPtr + 4) 32) :
    let r := defaultCpiHandler mem inv
    (r.1 = 0 ↔ acc.isWritable = true) ∧ (r.1 ≠ 0 → r.2 = mem) ∧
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
    show ((1 : UInt32) == 1) = true from rfl, Bool.false_eq_true, if_false, if_true] at hr
  clear_value r
  subst hr
  unfold Apart at d
  by_cases c : acc.isWritable = true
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

/-- The accepted `Assign` writes only the owner field of a writable info, so
`sol_invoke_signed_c` commits the callee's memory unchanged. -/
theorem lean_assign_commit (mem : UInt64 → UInt8) (inv : CpiInvocation) (acc : CpiAccountInfo)
    (rest : List CpiAccountInfo)
    (hinfos : inv.infos = acc :: rest) (hkey : SysKey mem inv.progKeyPtr)
    (hlen : 36 ≤ inv.dataLen.toNat) (hop : memReadU32 mem inv.dataPtr = 1)
    (ho : acc.ownerPtr.toNat + 32 < 2 ^ 64) (hw : (inv.dataPtr + 4).toNat + 32 < 2 ^ 64)
    (d : Apart acc.ownerPtr 32 (inv.dataPtr + 4) 32) :
    commit mem inv (defaultCpiHandler mem inv) = defaultCpiHandler mem inv := by
  obtain ⟨hiff, hrej, hacc⟩ := lean_assign mem inv acc rest hinfos hkey hlen hop ho hw d
  unfold commit
  by_cases h0 : (defaultCpiHandler mem inv).1 = 0
  · rw [if_neg (by simp [h0])]
    have w := hiff.mp h0
    obtain ⟨_, fr⟩ := hacc h0
    rw [writeback_id]
    · exact Prod.ext h0.symm rfl
    · intro q hq
      unfold cpiAddrWritable
      rw [hinfos, List.any_cons]
      by_cases a : Apart q 1 acc.ownerPtr 32
      · exact absurd (fr q a) hq
      · unfold Apart at a
        have : q - acc.ownerPtr < 32 := sub_lt_of_range _ _ 32 (by omega) (by omega) (by omega)
        simp [cpiAccountWritable, w, this]
  · rw [if_pos (by simp [h0])]
    exact Prod.ext rfl (hrej h0).symm

/-- The accepted `Allocate` writes only the two length words and the first `space` data bytes
of a writable info, all inside the writeback window, so `sol_invoke_signed_c` commits the
callee's memory unchanged. -/
theorem lean_allocate_commit (mem : UInt64 → UInt8) (inv : CpiInvocation) (acc : CpiAccountInfo)
    (rest : List CpiAccountInfo) (space : UInt64)
    (hinfos : inv.infos = acc :: rest) (hkey : SysKey mem inv.progKeyPtr)
    (hlen : 12 ≤ inv.dataLen.toNat) (hop : memReadU32 mem inv.dataPtr = 8)
    (hsp : memReadU64 mem (inv.dataPtr + 4) = space)
    (hi : (acc.infoPtr + 16).toNat + 8 < 2 ^ 64) (hl : (acc.lamportsPtr + 8).toNat + 8 < 2 ^ 64)
    (hdp : acc.dataPtr.toNat + 10240 < 2 ^ 64)
    (d1 : Apart (acc.infoPtr + 16) 8 (acc.lamportsPtr + 8) 8)
    (d2 : Apart (acc.infoPtr + 16) 8 acc.dataPtr 10240)
    (d3 : Apart (acc.lamportsPtr + 8) 8 acc.dataPtr 10240) :
    commit mem inv (defaultCpiHandler mem inv) = defaultCpiHandler mem inv := by
  obtain ⟨hiff, hrej, hacc⟩ := lean_allocate mem inv acc rest space hinfos hkey hlen hop hsp hi hl
    hdp d1 d2 d3
  unfold commit
  by_cases h0 : (defaultCpiHandler mem inv).1 = 0
  · rw [if_neg (by simp [h0])]
    obtain ⟨w, z, sm⟩ := hiff.mp h0
    obtain ⟨li, _, _, fr⟩ := hacc h0
    rw [writeback_id]
    · exact Prod.ext h0.symm rfl
    · intro q hq
      unfold cpiAddrWritable
      rw [hinfos, List.any_cons]
      by_cases a1 : Apart q 1 (acc.infoPtr + 16) 8
      · by_cases a2 : Apart q 1 (acc.lamportsPtr + 8) 8
        · by_cases a3 : Apart q 1 acc.dataPtr space.toNat
          · exact absurd (fr q a1 a2 a3) hq
          · unfold Apart at a3
            have hq' : q - acc.dataPtr < space := by
              have := sub_lt_of_range acc.dataPtr q space.toNat space.toNat_lt (by omega)
                (by omega)
              simpa using this
            have hpos : (0 : UInt64) < space := by rw [lt_toNat]; simp; omega
            have hle : space ≤ 0 + 10240 := by
              rw [UInt64.le_iff_toNat_le]; simp; omega
            have hle' : space ≤ 10240 := by rw [UInt64.le_iff_toNat_le]; simp; omega
            simp [cpiAccountWritable, w, z, li, hpos, hle, hle', hq']
        · unfold Apart at a2
          have : q - (acc.lamportsPtr + 8) < 8 :=
            sub_lt_of_range _ _ 8 (by omega) (by omega) (by omega)
          simp [cpiAccountWritable, w, this]
      · unfold Apart at a1
        have : q - (acc.infoPtr + 16) < 8 := sub_lt_of_range _ _ 8 (by omega) (by omega) (by omega)
        simp [cpiAccountWritable, w, this]
  · rw [if_pos (by simp [h0])]
    exact Prod.ext rfl (hrej h0).symm

end HookVerif.SysModel
