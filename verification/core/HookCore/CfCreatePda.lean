/-
  HookCore.CfCreatePda
  `createPdaAccount` (Transfer top-up when short, Allocate, Assign) against lean-svm's
  built-in callee: on success, off the stack only the payer's lamports and the new account's
  owner, lamports, data length and first `space` data bytes change, to exactly: payer −
  shortfall, owner = the key at `owner`, lamports = max(old, rent), length `space`, data zero.
-/
import HookCore.CfTransfer

namespace HookVerif
open LeanSVM LeanSVM.CPI LeanSVM.PdaCPI

/-- `[p, p + n)` and `[q, q + m)` are disjoint (as `Nat` ranges). -/
def CfDisj (p : UInt64) (n : Nat) (q : UInt64) (m : Nat) : Prop :=
  p.toNat + n ≤ q.toNat ∨ q.toNat + m ≤ p.toNat

theorem cf_sysKey_frame {s t : SvmState} {k : UInt64} (hk : CfSysKey s.mem k)
    (hr : k.toNat + 32 ≤ 2 ^ 64)
    (h : ∀ x : UInt64, k.toNat ≤ x.toNat → x.toNat < k.toNat + 32 → t.mem x = s.mem x) :
    CfSysKey t.mem k := by
  have e : ∀ j : UInt64, j.toNat ≤ 24 → (k + j).toNat = k.toNat + j.toNat := by
    intro j hj; simp only [UInt64.toNat_add]; omega
  have w : ∀ j : UInt64, j.toNat ≤ 24 → memReadU64 t.mem (k + j) = memReadU64 s.mem (k + j) := by
    intro j hj
    show t.readU64 (k + j) = s.readU64 (k + j)
    exact readU64_congr (by rw [e j hj]; omega) (fun x h1 h2 => h x (by rw [e j hj] at h1; omega)
      (by rw [e j hj] at h2; omega))
  have w0 := w 0 (by decide); simp only [UInt64.add_zero] at w0
  exact ⟨w0 ▸ hk.1, (w 8 (by decide)) ▸ hk.2.1, (w 16 (by decide)) ▸ hk.2.2.1,
    (w 24 (by decide)) ▸ hk.2.2.2⟩

theorem cf_readU64_frame {s t : SvmState} {p : UInt64} (hp : p.toNat + 8 ≤ 2 ^ 64)
    (h : ∀ x : UInt64, p.toNat ≤ x.toNat → x.toNat < p.toNat + 8 → t.mem x = s.mem x) :
    t.readU64 p = s.readU64 p := readU64_congr hp h

/-- The account-creation sequence, after the (optional) transfer: Allocate then Assign. -/
theorem cf_allocAssign_ok (sys pda : AccountView) (space owner sig : UInt64) (S T : SvmState)
    (hcpi : S.cpiHandler = defaultCpiHandler)
    (hsp : STACK_LO + 280 ≤ S.stackSp.toNat) (hsp2 : S.stackSp.toNat ≤ STACK_HI)
    (Rp : OffStackRange pda 96) (Rd : pda.toNat + 88 + space.toNat < 2 ^ 64)
    (Rs : OffStackRange (sys + 8) 32) (hsys : CfSysKey S.mem (sys + 8))
    (Ds : CfDisj (sys + 8) 32 (pda + 40) (48 + space.toNat))
    (Ro : OffStackRange owner 32) (Do : CfDisj owner 32 (pda + 40) (48 + space.toNat))
    (h : (systemAllocateWithSeeds sys pda space sig >>= fun _ =>
      systemAssignWithSeeds sys pda owner sig) S = .ok () T) :
    T.stackSp = S.stackSp - 128 - 152 ∧ SameEnv S T ∧ S.readU64 (pda + 80) = 0 ∧
      space ≤ 10240 ∧ S.mem (pda + 2) ≠ 0 ∧
      (∀ x : UInt64, OffStack x →
        (x.toNat < pda.toNat + 40 ∨ pda.toNat + 88 + space.toNat ≤ x.toNat) → T.mem x = S.mem x) ∧
      T.readU64 (pda + 72) = S.readU64 (pda + 72) ∧ T.readU64 (pda + 80) = space ∧
      (∀ x : UInt64, pda.toNat + 88 ≤ x.toNat → x.toNat < pda.toNat + 88 + space.toNat →
        T.mem x = 0) ∧
      T.readU64 (pda + 40) = S.readU64 owner ∧ T.readU64 (pda + 40 + 8) = S.readU64 (owner + 8) ∧
      T.readU64 (pda + 40 + 16) = S.readU64 (owner + 16) ∧
      T.readU64 (pda + 40 + 24) = S.readU64 (owner + 24) ∧
      T.txDataAllocated = S.txDataAllocated + space ∧
      S.txDataAllocated.toNat + space.toNat ≤ 20971520 := by
  obtain ⟨_, S1, h1, h2⟩ := bind_ok h
  obtain ⟨sp1, env1, d0, hsz, hw, fr1, len1, z1, tx1, bud⟩ :=
    cf_alloc_ok sys pda space sig S S1 hcpi (by omega) hsp2 Rp Rd Rs hsys h1
  simp only [STACK_LO, STACK_HI, OffStackRange, CfDisj] at hsp hsp2 Rp Rs Ro Do Ds
  have e40 : (pda + 40).toNat = pda.toNat + 40 := by simp only [UInt64.toNat_add]; cpi_disch
  have hb1 : S1.stackSp.toNat = S.stackSp.toNat - 128 := by rw [sp1]; exact sp_sub _ _ (by simp only [STACK_LO, UInt64.reduceToNat]; omega)
  have ks1 : CfSysKey S1.mem (sys + 8) := cf_sysKey_frame hsys (by omega) (fun x h1 h2 =>
    fr1 x (Or.inr (by simp only [STACK_HI]; omega)) (by rw [e40] at Ds; omega))
  obtain ⟨sp2, env2, fr2, o0, o1, o2, o3, tx2⟩ :=
    cf_assign_ok sys pda owner sig S1 T (env1.1.trans hcpi) (by rw [hb1]; simp only [STACK_LO]; omega)
      (by rw [hb1]; simp only [STACK_HI]; omega) (by simp only [OffStackRange, STACK_HI]; omega)
      (by simp only [OffStackRange, STACK_HI]; omega) (by simp only [OffStackRange, STACK_HI]; omega) ks1 h2
  have ow : ∀ j : UInt64, j.toNat ≤ 24 → S1.readU64 (owner + j) = S.readU64 (owner + j) := by
    intro j hj
    have ej : (owner + j).toNat = owner.toNat + j.toNat := by simp only [UInt64.toNat_add]; omega
    exact cf_readU64_frame (by rw [ej]; omega) (fun x h1 h2 => fr1 x (Or.inr (by simp only [STACK_HI]; omega))
      (by rw [ej] at h1 h2; rw [e40] at Do; omega))
  have ow0 := ow 0 (by decide); simp only [UInt64.add_zero] at ow0
  refine ⟨by rw [sp2, sp1], env1.trans env2, d0, hsz, hw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    by rw [tx2, tx1], bud⟩
  · intro x hx hout
    have hx' := hx
    simp only [OffStack, STACK_LO, STACK_HI] at hx'
    rw [fr2 x hx (by omega), fr1 x hx (by omega)]
  · have e72 : (pda + 72).toNat = pda.toNat + 72 := by simp only [UInt64.toNat_add]; cpi_disch
    rw [cf_readU64_frame (s := S1) (by omega) (fun x h1 h2 => fr2 x (Or.inr (by simp only [STACK_HI]; omega))
      (Or.inr (by omega))),
      cf_readU64_frame (s := S) (by omega) (fun x h1 h2 => fr1 x (Or.inr (by simp only [STACK_HI]; omega))
      (Or.inl (by omega)))]
  · have e80 : (pda + 80).toNat = pda.toNat + 80 := by simp only [UInt64.toNat_add]; cpi_disch
    rw [cf_readU64_frame (s := S1) (by omega) (fun x h1 h2 => fr2 x (Or.inr (by simp only [STACK_HI]; omega))
      (Or.inr (by omega)))]
    exact len1
  · intro x h1 h2
    rw [fr2 x (Or.inr (by simp only [STACK_HI]; omega)) (Or.inr (by omega))]; exact z1 x h1 h2
  · rw [o0, ow0]
  · rw [o1, ow 8 (by decide)]
  · rw [o2, ow 16 (by decide)]
  · rw [o3, ow 24 (by decide)]

theorem cf_add_sub_le (a b : UInt64) (h : a < b) : a + (b - a) = b := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.lt_iff_toNat_lt] at h
  rw [UInt64.toNat_add, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega)]
  have := b.toNat_lt
  omega

set_option maxHeartbeats 4000000 in
/-- **`createPdaAccount` with the built-in callee.** Let `cur` be the new account's lamports at
entry. On success: when `cur < rent` the payer had at least `rent - cur`; off the stack every
byte outside the payer's lamports and `[pda + 40, pda + 88 + space)` is unchanged; the new
account's lamports are `rent` if `cur < rent`, else `cur`; the payer's lamports drop by exactly
`rent - cur` when `cur < rent`, else are unchanged; the data length is `space`, the data bytes are
zero, and the owner is the key at `owner`. The account had data length 0 and was writable. -/
theorem cf_createPda_ok (sys payer pda : AccountView) (space rent owner sig : UInt64)
    (S T : SvmState) (hcpi : S.cpiHandler = defaultCpiHandler)
    (hsp : STACK_LO + 480 ≤ S.stackSp.toNat) (hsp2 : S.stackSp.toNat ≤ STACK_HI)
    (Rpay : OffStackRange payer 96) (Rp : OffStackRange pda 96)
    (Rd : pda.toNat + 88 + space.toNat < 2 ^ 64)
    (Rs : OffStackRange (sys + 8) 32) (hsys : CfSysKey S.mem (sys + 8))
    (Ro : OffStackRange owner 32)
    (Ds : CfDisj (sys + 8) 32 (pda + 40) (48 + space.toNat))
    (Do : CfDisj owner 32 (pda + 40) (48 + space.toNat))
    (Dp : CfDisj (payer + 72) 8 pda (88 + space.toNat))
    (Dsp : CfDisj (sys + 8) 32 (payer + 72) 8) (Dop : CfDisj owner 32 (payer + 72) 8)
    (h : createPdaAccount sys payer pda space rent owner sig S = .ok () T) :
    S.stackSp.toNat - 480 ≤ T.stackSp.toNat ∧ T.stackSp.toNat ≤ S.stackSp.toNat ∧ SameEnv S T ∧
      S.readU64 (pda + 80) = 0 ∧ space ≤ 10240 ∧ S.mem (pda + 2) ≠ 0 ∧
      (S.readU64 (pda + 72) < rent → rent - S.readU64 (pda + 72) ≤ S.readU64 (payer + 72)) ∧
      (∀ x : UInt64, OffStack x → (x.toNat < payer.toNat + 72 ∨ payer.toNat + 80 ≤ x.toNat) →
        (x.toNat < pda.toNat + 40 ∨ pda.toNat + 88 + space.toNat ≤ x.toNat) → T.mem x = S.mem x) ∧
      T.readU64 (pda + 72) =
        (if S.readU64 (pda + 72) < rent then rent else S.readU64 (pda + 72)) ∧
      T.readU64 (payer + 72) = (if S.readU64 (pda + 72) < rent then
        S.readU64 (payer + 72) - (rent - S.readU64 (pda + 72)) else S.readU64 (payer + 72)) ∧
      T.readU64 (pda + 80) = space ∧
      (∀ x : UInt64, pda.toNat + 88 ≤ x.toNat → x.toNat < pda.toNat + 88 + space.toNat →
        T.mem x = 0) ∧
      T.readU64 (pda + 40) = S.readU64 owner ∧ T.readU64 (pda + 40 + 8) = S.readU64 (owner + 8) ∧
      T.readU64 (pda + 40 + 16) = S.readU64 (owner + 16) ∧
      T.readU64 (pda + 40 + 24) = S.readU64 (owner + 24) ∧
      T.txDataAllocated = S.txDataAllocated + space ∧
      S.txDataAllocated.toNat + space.toNat ≤ 20971520 := by
  rw [createPdaAccount_steps] at h
  have Rs' := Rs; have Rp' := Rp; have Rpay' := Rpay; have Ro' := Ro
  simp only [STACK_LO, STACK_HI, OffStackRange, CfDisj] at hsp hsp2 Rs Rp Rpay Ro Ds Do Dp Dsp Dop
  have e40 : (pda + 40).toNat = pda.toNat + 40 := by simp only [UInt64.toNat_add]; cpi_disch
  have e72 : (payer + 72).toNat = payer.toNat + 72 := by simp only [UInt64.toNat_add]; cpi_disch
  have p72 : (pda + 72).toNat = pda.toNat + 72 := by simp only [UInt64.toNat_add]; cpi_disch
  rw [e40] at Ds Do
  rw [e72] at Dp Dsp Dop
  split at h
  · next hlt =>
    obtain ⟨_, S1, h1, h2⟩ := bind_ok h
    obtain ⟨sp1, env1, _, _, hle, _, fr1, l1, l2, tx1⟩ :=
      cf_transfer_ok sys payer pda _ S S1 hcpi (by simp only [STACK_LO]; omega) hsp2 Rpay' Rp' Rs'
        hsys (by omega) h1
    have hb1 : S1.stackSp.toNat = S.stackSp.toNat - 200 := by
      rw [sp1]; exact sp_sub _ _ (by simp only [STACK_LO, UInt64.reduceToNat]; omega)
    have ks1 : CfSysKey S1.mem (sys + 8) := cf_sysKey_frame hsys (by omega) (fun x h1 h2 =>
      fr1 x (Or.inr (by simp only [STACK_HI]; omega)) (by omega) (by omega))
    have Do' : CfDisj owner 32 (pda + 40) (48 + space.toNat) := by
      simp only [CfDisj]; rw [e40]; omega
    have Ds' : CfDisj (sys + 8) 32 (pda + 40) (48 + space.toNat) := by
      simp only [CfDisj]; rw [e40]; omega
    obtain ⟨sp2, env2, d0, hsz, hw, fr2, l3, len, z, o0, o1, o2, o3, tx2, bud⟩ :=
      cf_allocAssign_ok sys pda space owner sig S1 T (env1.1.trans hcpi)
        (by rw [hb1]; simp only [STACK_LO]; omega) (by rw [hb1]; simp only [STACK_HI]; omega)
        Rp' Rd Rs' ks1 Ds' Ro' Do' h2
    have q1 := sp_sub S1.stackSp 128 (by simp only [STACK_LO, UInt64.reduceToNat]; omega)
    simp only [UInt64.reduceToNat] at q1
    have q2 := sp_sub (S1.stackSp - 128) 152 (by rw [q1]; simp only [STACK_LO, UInt64.reduceToNat]; omega)
    simp only [UInt64.reduceToNat] at q2
    have hb2 : T.stackSp.toNat = S.stackSp.toNat - 480 := by rw [sp2, q2, q1, hb1]; omega
    have ow : ∀ j : UInt64, j.toNat ≤ 24 → S1.readU64 (owner + j) = S.readU64 (owner + j) := by
      intro j hj
      have ej : (owner + j).toNat = owner.toNat + j.toNat := by simp only [UInt64.toNat_add]; omega
      exact cf_readU64_frame (by rw [ej]; omega) (fun x h1 h2 =>
        fr1 x (Or.inr (by simp only [STACK_HI]; omega)) (by rw [ej] at h1 h2; omega)
          (by rw [ej] at h1 h2; omega))
    have ow0 := ow 0 (by decide); simp only [UInt64.add_zero] at ow0
    have d0' : S.readU64 (pda + 80) = 0 := by
      have e80 : (pda + 80).toNat = pda.toNat + 80 := by simp only [UInt64.toNat_add]; cpi_disch
      rw [← cf_readU64_frame (s := S) (t := S1) (by omega) (fun x h1 h2 =>
        fr1 x (Or.inr (by simp only [STACK_HI]; omega)) (by omega) (by omega))]
      exact d0
    have hw' : S.mem (pda + 2) ≠ 0 := by
      have e2 : (pda + 2).toNat = pda.toNat + 2 := by simp only [UInt64.toNat_add]; cpi_disch
      rw [← fr1 (pda + 2) (Or.inr (by rw [e2]; simp only [STACK_HI]; omega)) (by omega)
        (by omega)]
      exact hw
    have pay : T.readU64 (payer + 72) = S1.readU64 (payer + 72) :=
      cf_readU64_frame (by omega) (fun x h1 h2 =>
        fr2 x (Or.inr (by simp only [STACK_HI]; omega)) (by omega))
    refine ⟨by omega, by omega, env1.trans env2, d0', hsz, hw', fun _ => hle, ?_, ?_, ?_, len,
      z, ?_, ?_, ?_, ?_, by rw [tx2, tx1], by rw [← tx1]; exact bud⟩
    · intro x hx o1' o2'
      have hx' := hx
      simp only [OffStack, STACK_LO, STACK_HI] at hx'
      rw [fr2 x hx (by omega), fr1 x hx o1' (by omega)]
    · rw [if_pos hlt, l3, l2, cf_add_sub_le _ _ hlt]
    · rw [if_pos hlt, pay, l1]
    · rw [o0, ow0]
    · rw [o1, ow 8 (by decide)]
    · rw [o2, ow 16 (by decide)]
    · rw [o3, ow 24 (by decide)]
  · next hge =>
    obtain ⟨sp2, env2, d0, hsz, hw, fr2, l3, len, z, o0, o1, o2, o3, tx2, bud⟩ :=
      cf_allocAssign_ok sys pda space owner sig S T hcpi
        (by simp only [STACK_LO]; omega) hsp2 Rp' Rd Rs' hsys
        (by simp only [CfDisj]; rw [e40]; omega) Ro' (by simp only [CfDisj]; rw [e40]; omega) h
    have q1 := sp_sub S.stackSp 128 (by simp only [STACK_LO, UInt64.reduceToNat]; omega)
    simp only [UInt64.reduceToNat] at q1
    have q2 := sp_sub (S.stackSp - 128) 152 (by rw [q1]; simp only [STACK_LO, UInt64.reduceToNat]; omega)
    simp only [UInt64.reduceToNat] at q2
    have hb2 : T.stackSp.toNat = S.stackSp.toNat - 280 := by rw [sp2, q2, q1]; omega
    have pay : T.readU64 (payer + 72) = S.readU64 (payer + 72) :=
      cf_readU64_frame (by omega) (fun x h1 h2 =>
        fr2 x (Or.inr (by simp only [STACK_HI]; omega)) (by omega))
    refine ⟨by omega, by omega, env2, d0, hsz, hw, fun h => absurd h hge, ?_, ?_, ?_, len, z,
      o0, o1, o2, o3, tx2, bud⟩
    · intro x hx _ o2'
      exact fr2 x hx o2'
    · rw [if_neg hge, l3]
    · rw [if_neg hge, pay]

end HookVerif
