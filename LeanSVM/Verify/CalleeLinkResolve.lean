/-
  LeanSVM.Verify.CalleeLinkResolve
  Agave `solana-program-runtime 4.3.2` (`translate_accounts_common`) CPI Account Key Resolution
  and Duplicate-Meta Canonicalization:

  1. Generic key-lookup resolution (`resolveKey`, `resolveKeys`) with Qwen4-verified lemmas.
  2. Agave CPI resolution (`resolveCpiInfo`, `resolveCpiInfos`, `cpiMetasResolveOk`):
     tolerable of reordered `inv.infos` and extra unused `inv.infos`; fails closed on missing keys
     or privilege escalation against the resolved canonical `AccountInfo`.
  3. Duplicate `SolAccountMeta` canonicalization (`cpiCalleeAccSpecsOf`, `cpiCalleeAccSpecs`):
     first occurrence is a non-duplicate `SerializedAccSpec` with merged flags; later occurrences
     are 8-byte duplicate aliases (`isDup = true`, `dupIdx = first occurrence index`).

  Pure Lean 4 kernel (`[propext, Classical.choice, Quot.sound]` only), 0 sorry, 0 warnings.
-/
import LeanSVM.Verify.InputCpiSpecs

namespace LeanSVM.Verify

open LeanSVM

/-! ===========================================================================
    SECTION 1: GENERIC KEY-LOOKUP RESOLUTION (`resolveKey` / `resolveKeys`)
    =========================================================================== -/

/-- Find the first element `a ∈ infos` whose `keyOf a` equals `k`. -/
def resolveKey {α κ : Type} [DecidableEq κ] (keyOf : α → κ) (infos : List α) (k : κ) : Option α :=
  infos.find? (fun a => keyOf a == k)

/-- Resolve every requested key in `ks` (in `ks` order) against `infos` using `resolveKey`. -/
def resolveKeys {α κ : Type} [DecidableEq κ] (keyOf : α → κ) (infos : List α) : List κ → Option (List α)
  | [] => some []
  | k :: ks =>
    match resolveKey keyOf infos k, resolveKeys keyOf infos ks with
    | some a, some rest => some (a :: rest)
    | _, _ => none

theorem cpi_find_none_iff_not_mem {α κ : Type} [DecidableEq κ]
    (keyOf : α → κ) (infos : List α) (k : κ) :
    resolveKey keyOf infos k = none ↔ ∀ a ∈ infos, keyOf a ≠ k := by
  constructor
  · intro h a ha hne; exact (List.find?_eq_none.mp h) a ha (by simp [hne])
  · intro h; rw [resolveKey, List.find?_eq_none]; intro a ha; simp [h a ha]

theorem cpi_find_some_mem_and_key {α κ : Type} [DecidableEq κ]
    (keyOf : α → κ) (infos : List α) (k : κ) (a : α)
    (h : resolveKey keyOf infos k = some a) :
    a ∈ infos ∧ keyOf a = k :=
  ⟨List.mem_of_find?_eq_some h,
   beq_iff_eq.mp (List.find?_some (p := fun x => keyOf x == k) (a := a) (l := infos) h)⟩

theorem cpi_resolveKeys_keys_eq {α κ : Type} [DecidableEq κ]
    (keyOf : α → κ) (infos : List α) :
    ∀ (ks : List κ) (res : List α),
      resolveKeys keyOf infos ks = some res → res.map keyOf = ks := by
  intro ks
  induction ks with
  | nil => intro res h; simp [resolveKeys] at h; subst h; rfl
  | cons k ks ih =>
    intro res h
    cases hA : resolveKey keyOf infos k with
    | none => rw [resolveKeys, hA] at h; cases h
    | some a =>
      cases hB : resolveKeys keyOf infos ks with
      | none => rw [resolveKeys, hA, hB] at h; cases h
      | some rest =>
        rw [resolveKeys, hA, hB] at h
        have hEq : res = a :: rest := by cases h; rfl
        subst hEq
        have hHead := List.find?_some (p := fun x => keyOf x == k) hA
        simp only [List.map_cons, List.cons.injEq]
        exact ⟨beq_iff_eq.mp hHead, ih rest hB⟩

theorem cpi_resolveKeys_length {α κ : Type} [DecidableEq κ]
    (keyOf : α → κ) (infos : List α) (ks : List κ) (res : List α)
    (h : resolveKeys keyOf infos ks = some res) :
    res.length = ks.length := by
  simpa using congrArg List.length (cpi_resolveKeys_keys_eq keyOf infos ks res h)

theorem cpi_resolveKeys_mem_subset {α κ : Type} [DecidableEq κ]
    (keyOf : α → κ) (infos : List α) (ks : List κ) (res : List α)
    (h : resolveKeys keyOf infos ks = some res) :
    ∀ a ∈ res, a ∈ infos := by
  induction ks generalizing res with
  | nil => simp [resolveKeys] at h; subst h; intro a ha; cases ha
  | cons k ks ih =>
    unfold resolveKeys at h
    cases hk : resolveKey keyOf infos k with
    | none => simp [hk] at h
    | some a =>
      cases hrest : resolveKeys keyOf infos ks with
      | none => simp [hk, hrest] at h
      | some rest =>
        simp only [hk, hrest, Option.some.injEq] at h; subst h
        intro x hx; cases hx with
        | head => exact List.mem_of_find?_eq_some hk
        | tail _ hb => exact ih rest hrest x hb

theorem nodup_map_keyOf_inj {α κ : Type} (keyOf : α → κ) :
    ∀ (l : List α) (x y : α), (l.map keyOf).Nodup → x ∈ l → y ∈ l → keyOf x = keyOf y → x = y := by
  intro l
  induction l with
  | nil => intro x y _ hx; cases hx
  | cons z zs ih =>
    intro x y hNd hx hy h
    rw [List.map_cons, List.nodup_cons] at hNd
    rcases List.mem_cons.mp hx with hx' | hx'
    · subst hx'
      rcases List.mem_cons.mp hy with hy' | hy'
      · exact hy'.symm
      · exact (hNd.1 (List.mem_map.mpr ⟨y, hy', h.symm⟩)).elim
    · rcases List.mem_cons.mp hy with hy' | hy'
      · subst hy'; exact (hNd.1 (List.mem_map.mpr ⟨x, hx', h⟩)).elim
      · exact ih x y hNd.2 hx' hy' h

private theorem find?_eq_some_of_unique {α κ : Type} [DecidableEq κ] (keyOf : α → κ) (a : α) (k : κ) :
    ∀ (l : List α), keyOf a = k → (∀ x ∈ l, keyOf x = k → x = a) → a ∈ l →
      l.find? (fun b => keyOf b == k) = some a := by
  intro l
  induction l with
  | nil => intro _ _ ha; cases ha
  | cons z zs ih =>
    intro hka hU ha
    cases hz : keyOf z == k with
    | true =>
      have hza : z = a := hU z List.mem_cons_self (beq_iff_eq.mp hz)
      rw [List.find?_cons, hz, hza]
    | false =>
      rw [List.find?_cons, hz]
      refine ih hka (fun x hx hxk => hU x (List.mem_cons_of_mem z hx) hxk) ?_
      rcases List.mem_cons.mp ha with h | h
      · subst h; rw [beq_iff_eq.mpr hka] at hz; cases hz
      · exact h

theorem cpi_resolveKey_eq_of_subset_unique {α κ : Type} [DecidableEq κ]
    (keyOf : α → κ) (infos₁ infos₂ : List α) (k : κ) (a : α)
    (_hNd1 : (infos₁.map keyOf).Nodup) (hNd2 : (infos₂.map keyOf).Nodup)
    (hSub : ∀ x ∈ infos₁, x ∈ infos₂) (hRes : resolveKey keyOf infos₁ k = some a) :
    resolveKey keyOf infos₂ k = some a := by
  have ⟨hMem1, hka⟩ := cpi_find_some_mem_and_key keyOf infos₁ k a hRes
  have hMem2 : a ∈ infos₂ := hSub a hMem1
  exact find?_eq_some_of_unique keyOf a k infos₂ hka
    (fun x hx hxk => nodup_map_keyOf_inj keyOf infos₂ x a hNd2 hx hMem2 (hxk.trans hka.symm)) hMem2

theorem cpi_resolveKeys_eq_of_subset_unique {α κ : Type} [DecidableEq κ]
    (keyOf : α → κ) (infos₁ infos₂ : List α) (ks : List κ) (res : List α)
    (hNd1 : (infos₁.map keyOf).Nodup) (hNd2 : (infos₂.map keyOf).Nodup)
    (hSub : ∀ x ∈ infos₁, x ∈ infos₂) (hRes : resolveKeys keyOf infos₁ ks = some res) :
    resolveKeys keyOf infos₂ ks = some res := by
  induction ks generalizing res with
  | nil => simpa [resolveKeys] using hRes
  | cons k ks ih =>
    unfold resolveKeys at hRes ⊢
    cases hk : resolveKey keyOf infos₁ k with
    | none => simp [hk] at hRes
    | some a =>
      cases hrest : resolveKeys keyOf infos₁ ks with
      | none => simp [hk, hrest] at hRes
      | some rest =>
        simp only [hk, hrest] at hRes
        rw [cpi_resolveKey_eq_of_subset_unique keyOf infos₁ infos₂ k a hNd1 hNd2 hSub hk, ih rest hrest]
        exact hRes

theorem cpi_resolveKeys_eq_of_perm_unique {α κ : Type} [DecidableEq κ]
    (keyOf : α → κ) (infos₁ infos₂ : List α) (ks : List κ) (res : List α)
    (hNd1 : (infos₁.map keyOf).Nodup) (hPerm : infos₁.Perm infos₂)
    (hRes : resolveKeys keyOf infos₁ ks = some res) :
    resolveKeys keyOf infos₂ ks = some res :=
  cpi_resolveKeys_eq_of_subset_unique keyOf infos₁ infos₂ ks res hNd1
    ((hPerm.map keyOf).nodup_iff.mp hNd1) (fun _ hx => hPerm.mem_iff.mp hx) hRes

theorem cpi_resolveKeys_none_iff_exists_missing {α κ : Type} [DecidableEq κ]
    (keyOf : α → κ) (infos : List α) (ks : List κ) :
    resolveKeys keyOf infos ks = none ↔ ∃ k ∈ ks, ∀ a ∈ infos, keyOf a ≠ k := by
  induction ks with
  | nil => simp [resolveKeys]
  | cons k ks ih =>
    unfold resolveKeys
    cases hk : resolveKey keyOf infos k with
    | none =>
      exact ⟨fun _ => ⟨k, List.mem_cons_self, (cpi_find_none_iff_not_mem keyOf infos k).mp hk⟩, fun _ => rfl⟩
    | some a =>
      have ⟨hMem, hKey⟩ := cpi_find_some_mem_and_key keyOf infos k a hk
      cases hrest : resolveKeys keyOf infos ks with
      | none =>
        obtain ⟨k', hk', hMiss'⟩ := ih.mp hrest
        exact ⟨fun _ => ⟨k', List.mem_cons_of_mem k hk', hMiss'⟩, fun _ => rfl⟩
      | some rest =>
        constructor
        · intro h; cases h
        · rintro ⟨k', hk', hMiss'⟩
          rcases List.mem_cons.mp hk' with rfl | hk''
          · exact absurd hKey (hMiss' a hMem)
          · have hNone : resolveKeys keyOf infos ks = none := ih.mpr ⟨k', hk'', hMiss'⟩
            rw [hNone] at hrest; cases hrest

theorem cpi_resolveKeys_getElem {α κ : Type} [DecidableEq κ]
    (keyOf : α → κ) (infos : List α) (ks : List κ) (res : List α)
    (hRes : resolveKeys keyOf infos ks = some res) :
    ∀ (i : Nat) (hi : i < ks.length) (hri : i < res.length),
      resolveKey keyOf infos (ks[i]'hi) = some (res[i]'hri) := by
  induction ks generalizing res with
  | nil => intro i hi; simp at hi
  | cons k ks ih =>
    unfold resolveKeys at hRes
    cases hk : resolveKey keyOf infos k with
    | none => simp [hk] at hRes
    | some a =>
      cases hrest : resolveKeys keyOf infos ks with
      | none => simp [hk, hrest] at hRes
      | some rest =>
        simp only [hk, hrest, Option.some.injEq] at hRes; subst hRes
        intro i hi hri; cases i with
        | zero => exact hk
        | succ i' => exact ih rest hrest i' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hri)

theorem cpi_resolveKeys_positional_of_nodup {α κ : Type} [DecidableEq κ]
    (keyOf : α → κ) (infos : List α) (hNd : (infos.map keyOf).Nodup) :
    resolveKeys keyOf infos (infos.map keyOf) = some infos := by
  have hAux : ∀ (sub : List α), (sub.map keyOf).Nodup → (∀ x ∈ sub, x ∈ infos) →
      resolveKeys keyOf infos (sub.map keyOf) = some sub := by
    intro sub hNdSub hSub
    induction sub with
    | nil => rfl
    | cons a rest ih =>
      rw [List.map_cons, List.nodup_cons] at hNdSub
      have haMem := hSub a List.mem_cons_self
      have hHead : resolveKey keyOf infos (keyOf a) = some a :=
        find?_eq_some_of_unique keyOf a (keyOf a) infos rfl
          (fun x hx hxk => nodup_map_keyOf_inj keyOf infos x a hNd hx haMem hxk) haMem
      simp [resolveKeys, hHead, ih hNdSub.2 (fun x hx => hSub x (List.mem_cons_of_mem a hx))]
  exact hAux infos hNd (fun _ hx => hx)

/-! ===========================================================================
    SECTION 2: AGAVE CPI ACCOUNT RESOLUTION & PRIVILEGE CHECKS
    =========================================================================== -/

theorem decodeCpiMetas_length (mem : UInt64 → UInt8) (metasPtr : UInt64) :
    ∀ n : Nat, (decodeCpiMetas mem metasPtr n).length = n
  | 0 => rfl
  | k + 1 => by simp [decodeCpiMetas, decodeCpiMetas_length mem (metasPtr + 16) k]

def cpiInfoKey (mem : UInt64 → UInt8) (info : CpiAccountInfo) : Pubkey := memReadPubkey mem info.keyPtr
def cpiMetaKey (mem : UInt64 → UInt8) (m : CpiAccountMeta) : Pubkey := memReadPubkey mem m.pubkeyPtr

/-- Locate the FIRST `info ∈ inv.infos` whose pubkey matches `pkPtr`. -/
def resolveCpiInfo (mem : UInt64 → UInt8) (inv : CpiInvocation) (pkPtr : UInt64) : Option CpiAccountInfo :=
  resolveKey (cpiInfoKey mem) inv.infos (memReadPubkey mem pkPtr)

/-- Resolve all decoded `SolAccountMeta`s in `inv` against `inv.infos` by pubkey lookup. -/
def resolveCpiInfos (mem : UInt64 → UInt8) (inv : CpiInvocation) : Option (List CpiAccountInfo) :=
  resolveKeys (cpiInfoKey mem) inv.infos
    ((decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).map (cpiMetaKey mem))

/-- Agave CPI resolution & privilege-escalation check (`cpiMetasResolveOk = cpiPrivilegesValid`). -/
def cpiMetasResolveOk (mem : UInt64 → UInt8) (inv : CpiInvocation) : Bool :=
  cpiPrivilegesValid mem inv

theorem resolveCpiInfo_eq_find? (mem : UInt64 → UInt8) (inv : CpiInvocation) (pkPtr : UInt64) :
    resolveCpiInfo mem inv pkPtr = inv.infos.find? (fun info => memEq32 mem info.keyPtr pkPtr) := by
  unfold resolveCpiInfo resolveKey cpiInfoKey
  congr 1; funext info
  apply Bool.eq_iff_iff.mpr
  have h1 := memEq32_iff_readPubkey { SvmState.empty with mem := mem } info.keyPtr pkPtr
  exact (@beq_iff_eq Pubkey instBEqOfDecidableEq _ _).trans h1.symm

theorem resolveCpiInfos_length {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {resolved : List CpiAccountInfo} (h : resolveCpiInfos mem inv = some resolved) :
    resolved.length = inv.metasLen.toNat := by
  simpa [List.length_map, decodeCpiMetas_length] using cpi_resolveKeys_length (cpiInfoKey mem) inv.infos _ resolved h

theorem resolveCpiInfos_keys_eq {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {resolved : List CpiAccountInfo} (h : resolveCpiInfos mem inv = some resolved) :
    resolved.map (cpiInfoKey mem) = (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).map (cpiMetaKey mem) :=
  cpi_resolveKeys_keys_eq (cpiInfoKey mem) inv.infos _ resolved h

theorem resolveCpiInfos_mem_subset {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {resolved : List CpiAccountInfo} (h : resolveCpiInfos mem inv = some resolved) :
    ∀ info ∈ resolved, info ∈ inv.infos := cpi_resolveKeys_mem_subset (cpiInfoKey mem) inv.infos _ resolved h

theorem resolveCpiInfos_none_iff_exists_missing (mem : UInt64 → UInt8) (inv : CpiInvocation) :
    resolveCpiInfos mem inv = none ↔
      ∃ m ∈ decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat,
        ∀ info ∈ inv.infos, memReadPubkey mem info.keyPtr ≠ memReadPubkey mem m.pubkeyPtr := by
  unfold resolveCpiInfos; rw [cpi_resolveKeys_none_iff_exists_missing]
  exact ⟨fun ⟨k, hk, hM⟩ => let ⟨m, hm, he⟩ := List.mem_map.mp hk;
           ⟨m, hm, fun info hi => by change cpiInfoKey mem info ≠ cpiMetaKey mem m; rw [he]; exact hM info hi⟩,
         fun ⟨m, hm, hM⟩ => ⟨cpiMetaKey mem m, List.mem_map.mpr ⟨m, hm, rfl⟩, hM⟩⟩

theorem resolveCpiInfos_getElem {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {resolved : List CpiAccountInfo} (h : resolveCpiInfos mem inv = some resolved)
    {i : Nat} (hm : i < (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).length) (hr : i < resolved.length) :
    resolveCpiInfo mem inv ((decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat)[i]'hm).pubkeyPtr = some (resolved[i]'hr) := by
  have h1 := cpi_resolveKeys_getElem (cpiInfoKey mem) inv.infos _ resolved h i (by simp [hm]) hr
  rw [List.getElem_map] at h1; exact h1

/-- **Extra-Unused-Info Invariance (`resolveCpiInfos_eq_of_subset_unique`)**. -/
theorem resolveCpiInfos_eq_of_subset_unique (mem : UInt64 → UInt8) (inv₁ inv₂ : CpiInvocation)
    (resolved : List CpiAccountInfo) (hMetasPtr : inv₂.metasPtr = inv₁.metasPtr)
    (hMetasLen : inv₂.metasLen = inv₁.metasLen) (hNd1 : (inv₁.infos.map (cpiInfoKey mem)).Nodup)
    (hNd2 : (inv₂.infos.map (cpiInfoKey mem)).Nodup) (hSub : ∀ info ∈ inv₁.infos, info ∈ inv₂.infos)
    (hRes : resolveCpiInfos mem inv₁ = some resolved) : resolveCpiInfos mem inv₂ = some resolved := by
  unfold resolveCpiInfos at hRes ⊢; rw [hMetasPtr, hMetasLen]
  exact cpi_resolveKeys_eq_of_subset_unique (cpiInfoKey mem) inv₁.infos inv₂.infos _ resolved hNd1 hNd2 hSub hRes

/-- **Permutation Invariance (`resolveCpiInfos_eq_of_perm_unique`)**. -/
theorem resolveCpiInfos_eq_of_perm_unique (mem : UInt64 → UInt8) (inv₁ inv₂ : CpiInvocation)
    (resolved : List CpiAccountInfo) (hMetasPtr : inv₂.metasPtr = inv₁.metasPtr)
    (hMetasLen : inv₂.metasLen = inv₁.metasLen) (hNd1 : (inv₁.infos.map (cpiInfoKey mem)).Nodup)
    (hPerm : inv₁.infos.Perm inv₂.infos) (hRes : resolveCpiInfos mem inv₁ = some resolved) :
    resolveCpiInfos mem inv₂ = some resolved := by
  unfold resolveCpiInfos at hRes ⊢; rw [hMetasPtr, hMetasLen]
  exact cpi_resolveKeys_eq_of_perm_unique (cpiInfoKey mem) inv₁.infos inv₂.infos _ resolved hNd1 hPerm hRes

private theorem metas_all_ok_iff_resolve (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (metas : List CpiAccountMeta) :
    metas.all (fun m =>
      match inv.infos.find? (fun info => memEq32 mem info.keyPtr m.pubkeyPtr) with
      | none => false
      | some info =>
        (!m.isWritable || info.isWritable) &&
        (!m.isSigner || info.isSigner ||
          cpiSignedBySeeds mem inv.callerProgramId info.keyPtr inv.seedsPtr inv.seedsLen)) = true ↔
    ∃ resolved,
      resolveKeys (cpiInfoKey mem) inv.infos (metas.map (cpiMetaKey mem)) = some resolved ∧
      ∀ (i : Nat) (hm : i < metas.length) (hr : i < resolved.length),
        (!(metas[i]'hm).isWritable || (resolved[i]'hr).isWritable) = true ∧
        (!(metas[i]'hm).isSigner || (resolved[i]'hr).isSigner ||
          cpiSignedBySeeds mem inv.callerProgramId (resolved[i]'hr).keyPtr inv.seedsPtr inv.seedsLen) = true := by
  induction metas with
  | nil => simp [resolveKeys]
  | cons m rest ih =>
    simp only [List.all_cons, List.map_cons, Bool.and_eq_true]
    rw [← resolveCpiInfo_eq_find?]
    cases hHead : resolveCpiInfo mem inv m.pubkeyPtr with
    | none =>
      have hH' : resolveKey (cpiInfoKey mem) inv.infos (cpiMetaKey mem m) = none := hHead
      exact ⟨fun h => by simp at h, fun ⟨_, hRes, _⟩ => by simp [resolveKeys, hH'] at hRes⟩
    | some info0 =>
      have hH' : resolveKey (cpiInfoKey mem) inv.infos (cpiMetaKey mem m) = some info0 := hHead
      dsimp only; rw [Bool.and_eq_true, ih]
      constructor
      · rintro ⟨⟨hW0, hS0⟩, ⟨restRes, hTailRes, hTailPriv⟩⟩
        refine ⟨info0 :: restRes, by simp [resolveKeys, hH', hTailRes], fun i hm hr => ?_⟩
        cases i with
        | zero => exact ⟨hW0, hS0⟩
        | succ i' => exact hTailPriv i' (Nat.lt_of_succ_lt_succ hm) (Nat.lt_of_succ_lt_succ hr)
      · rintro ⟨resolved, hRes, hPriv⟩
        cases hTail : resolveKeys (cpiInfoKey mem) inv.infos (rest.map (cpiMetaKey mem)) with
        | none => simp [resolveKeys, hH', hTail] at hRes
        | some restRes =>
          simp only [resolveKeys, hH', hTail, Option.some.injEq] at hRes; subst hRes
          exact ⟨⟨(hPriv 0 (by simp) (by simp)).1, (hPriv 0 (by simp) (by simp)).2⟩,
            restRes, rfl, fun i' hm' hr' => hPriv (i' + 1) (Nat.succ_lt_succ hm') (Nat.succ_lt_succ hr')⟩

theorem cpiMetasResolveOk_eq_true_iff (mem : UInt64 → UInt8) (inv : CpiInvocation) :
    cpiMetasResolveOk mem inv = true ↔
      inv.seedsLen ≤ MAX_CPI_SIGNERS ∧ (inv.seedsLen ≠ 0 → inv.seedsPtr ≠ 0) ∧
      inv.metasLen ≤ 255 ∧ (inv.metasLen ≠ 0 → inv.metasPtr ≠ 0) ∧
      ∃ resolved,
        resolveCpiInfos mem inv = some resolved ∧
        ∀ (i : Nat) (hm : i < (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).length)
          (hr : i < resolved.length),
          (!((decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat)[i]'hm).isWritable ||
            (resolved[i]'hr).isWritable) = true ∧
          (!((decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat)[i]'hm).isSigner ||
            (resolved[i]'hr).isSigner ||
            cpiSignedBySeeds mem inv.callerProgramId (resolved[i]'hr).keyPtr inv.seedsPtr inv.seedsLen) = true := by
  unfold cpiMetasResolveOk cpiPrivilegesValid
  by_cases hSeed : (inv.seedsLen > MAX_CPI_SIGNERS || (inv.seedsLen != 0 && inv.seedsPtr == 0)) = true
  · simp only [hSeed, ↓reduceIte]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at hSeed
    exact Iff.intro (fun h => Bool.noConfusion h) fun ⟨h1, h2, _⟩ => hSeed.elim
      (fun hGt => absurd (UInt64.not_lt.mpr h1) (by simpa [GT.gt] using hGt))
      (fun ⟨hNe, hZ⟩ => absurd hZ (h2 hNe))
  · simp only [hSeed, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq, not_or, not_and] at hSeed
    by_cases hMeta : (inv.metasLen > 255 || (inv.metasLen != 0 && inv.metasPtr == 0)) = true
    · simp only [hMeta, ↓reduceIte]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at hMeta
      exact Iff.intro (fun h => Bool.noConfusion h) fun ⟨_, _, h3, h4, _⟩ => hMeta.elim
        (fun hGt => absurd (UInt64.not_lt.mpr h3) (by simpa [GT.gt] using hGt))
        (fun ⟨hNe, hZ⟩ => absurd hZ (h4 hNe))
    · simp only [hMeta, Bool.false_eq_true, ↓reduceIte]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq, not_or, not_and] at hMeta
      have hSeedOk : inv.seedsLen ≤ MAX_CPI_SIGNERS ∧ (inv.seedsLen ≠ 0 → inv.seedsPtr ≠ 0) :=
        ⟨UInt64.not_lt.mp (by simpa [GT.gt] using hSeed.1), hSeed.2⟩
      have hMetaOk : inv.metasLen ≤ 255 ∧ (inv.metasLen ≠ 0 → inv.metasPtr ≠ 0) :=
        ⟨UInt64.not_lt.mp (by simpa [GT.gt] using hMeta.1), hMeta.2⟩
      by_cases hZ : (inv.metasLen == 0) = true
      · have hZNat : inv.metasLen.toNat = 0 := by rw [beq_iff_eq.mp hZ]; rfl
        simp only [hZ, ↓reduceIte, resolveCpiInfos, hZNat, decodeCpiMetas, List.map_nil, resolveKeys]
        exact ⟨fun _ => ⟨hSeedOk.1, hSeedOk.2, hMetaOk.1, hMetaOk.2, [], rfl, fun _ hm => by cases hm⟩,
               fun _ => trivial⟩
      · simp only [hZ, Bool.false_eq_true, ↓reduceIte]
        have hAll := metas_all_ok_iff_resolve mem inv (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat)
        exact ⟨fun h => ⟨hSeedOk.1, hSeedOk.2, hMetaOk.1, hMetaOk.2, hAll.mp h⟩,
               fun h => hAll.mpr h.2.2.2.2⟩

theorem cpiMetasResolveOk_of_subset_unique (mem : UInt64 → UInt8) (inv₁ inv₂ : CpiInvocation)
    (hMetasPtr : inv₂.metasPtr = inv₁.metasPtr) (hMetasLen : inv₂.metasLen = inv₁.metasLen)
    (hSeedsPtr : inv₂.seedsPtr = inv₁.seedsPtr) (hSeedsLen : inv₂.seedsLen = inv₁.seedsLen)
    (hCaller : inv₂.callerProgramId = inv₁.callerProgramId)
    (hNd1 : (inv₁.infos.map (cpiInfoKey mem)).Nodup) (hNd2 : (inv₂.infos.map (cpiInfoKey mem)).Nodup)
    (hSub : ∀ info ∈ inv₁.infos, info ∈ inv₂.infos) (hOk : cpiMetasResolveOk mem inv₁ = true) :
    cpiMetasResolveOk mem inv₂ = true := by
  obtain ⟨hS1, hS2, hM1, hM2, resolved, hRes1, hPriv⟩ := (cpiMetasResolveOk_eq_true_iff mem inv₁).mp hOk
  have hRes2 := resolveCpiInfos_eq_of_subset_unique mem inv₁ inv₂ resolved hMetasPtr hMetasLen hNd1 hNd2 hSub hRes1
  refine (cpiMetasResolveOk_eq_true_iff mem inv₂).mpr ?_
  rw [hSeedsLen, hSeedsPtr, hMetasLen, hMetasPtr, hCaller]
  exact ⟨hS1, hS2, hM1, hM2, resolved, by simpa [← hMetasPtr, ← hMetasLen] using hRes2, hPriv⟩

theorem cpiMetasResolveOk_of_perm_unique (mem : UInt64 → UInt8) (inv₁ inv₂ : CpiInvocation)
    (hMetasPtr : inv₂.metasPtr = inv₁.metasPtr) (hMetasLen : inv₂.metasLen = inv₁.metasLen)
    (hSeedsPtr : inv₂.seedsPtr = inv₁.seedsPtr) (hSeedsLen : inv₂.seedsLen = inv₁.seedsLen)
    (hCaller : inv₂.callerProgramId = inv₁.callerProgramId)
    (hNd1 : (inv₁.infos.map (cpiInfoKey mem)).Nodup) (hPerm : inv₁.infos.Perm inv₂.infos)
    (hOk : cpiMetasResolveOk mem inv₁ = true) :
    cpiMetasResolveOk mem inv₂ = true :=
  cpiMetasResolveOk_of_subset_unique mem inv₁ inv₂ hMetasPtr hMetasLen hSeedsPtr hSeedsLen hCaller
    hNd1 ((hPerm.map _).nodup_iff.mp hNd1) (fun _ hx => hPerm.mem_iff.mp hx) hOk

/-! ===========================================================================
    SECTION 3: PRIVILEGE MERGING & DUPLICATE-META CANONICALIZATION
    =========================================================================== -/

/-- Effective Agave callee signer privilege for `info` across `inv`'s `SolAccountMeta` table. -/
def cpiMetaAllowsSign (mem : UInt64 → UInt8) (inv : CpiInvocation) (info : CpiAccountInfo) : Bool :=
  if inv.metasLen == 0 || inv.metasPtr == 0 then false
  else
    let auth := info.isSigner ||
      cpiSignedBySeeds mem inv.callerProgramId info.keyPtr inv.seedsPtr inv.seedsLen
    auth && (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).any
      (fun m => m.isSigner && memEq32 mem info.keyPtr m.pubkeyPtr)

theorem cpiCalleeIsSigner_implies_cpiMetaAllowsSign (mem : UInt64 → UInt8)
    (inv : CpiInvocation) (idx : Nat) (info : CpiAccountInfo)
    (h : cpiCalleeIsSigner mem inv idx info = true) :
    cpiMetaAllowsSign mem inv info = true := by
  unfold cpiCalleeIsSigner at h; unfold cpiMetaAllowsSign
  by_cases hBad : (inv.metasLen == 0 || inv.metasPtr == 0) = true
  · simp [hBad] at h
  · simp only [hBad, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases hGet : (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat)[idx]? with
    | none => simp [hGet] at h
    | some m =>
      rw [hGet] at h; simp only [Bool.and_eq_true] at h ⊢
      exact ⟨h.2, List.any_eq_true.mpr ⟨m, List.mem_of_getElem? hGet, (Bool.and_eq_true _ _).mpr ⟨h.1.1, h.1.2⟩⟩⟩

/-- Build the non-duplicate sBPF v1 `SerializedAccSpec` for one canonical resolved CPI `info`. -/
def cpiCalleeAccSpec (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (info : CpiAccountInfo) : SerializedAccSpec :=
  { isDup := false, dupIdx := ABI.nonDupMarker,
    isSigner := if cpiMetaAllowsSign mem inv info then 1 else 0,
    isWritable := if cpiMetaAllowsWrite mem inv info then 1 else 0,
    -- The executable flag belongs to the caller's serialized account header.
    isExecutable :=
      let slot := info.keyPtr - ABI.accKeyOffset
      if slot ≥ ACC_MEM_LO + 8 && mem slot == ABI.nonDupMarker &&
          info.ownerPtr == slot + ABI.accOwnerOffset &&
          info.lamportsPtr == slot + ABI.accLamportsOffset &&
          info.dataPtr == AccountView.dataPtr slot then
        if mem (slot + ABI.accIsExecutableOffset) == 0 then 0 else 1
      else 0,
    key := memReadPubkey mem info.keyPtr, owner := memReadPubkey mem info.ownerPtr,
    lamports := memReadU64 mem info.lamportsPtr, dataLen := info.dataLen }

/-- Build `SerializedAccSpec`s over resolved CPI accounts with 8-byte duplicate aliases. -/
def cpiCalleeAccSpecsAux (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (seenRev : List Pubkey) : List CpiAccountInfo → List SerializedAccSpec
  | [] => []
  | info :: rest =>
    let k := cpiInfoKey mem info
    let spec : SerializedAccSpec :=
      match findKeyIdx k seenRev.reverse with
      | some j => { isDup := true, dupIdx := UInt8.ofNat j, key := k }
      | none   => cpiCalleeAccSpec mem inv info
    spec :: cpiCalleeAccSpecsAux mem inv (k :: seenRev) rest

def cpiCalleeAccSpecsOf (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (resolved : List CpiAccountInfo) : List SerializedAccSpec :=
  cpiCalleeAccSpecsAux mem inv [] resolved

/-- Full list of marshaled callee `SerializedAccSpec`s for `(mem, inv)`. -/
def cpiCalleeAccSpecs (mem : UInt64 → UInt8) (inv : CpiInvocation) : List SerializedAccSpec :=
  match resolveCpiInfos mem inv with
  | none => []
  | some resolved => cpiCalleeAccSpecsOf mem inv resolved

theorem cpiCalleeAccSpecsAux_length (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (seenRev : List Pubkey) (infos : List CpiAccountInfo) :
    (cpiCalleeAccSpecsAux mem inv seenRev infos).length = infos.length := by
  induction infos generalizing seenRev with | nil => rfl | cons _ _ ih => simp [cpiCalleeAccSpecsAux, ih]

theorem cpiCalleeAccSpecsOf_length (mem : UInt64 → UInt8) (inv : CpiInvocation) (resolved : List CpiAccountInfo) :
    (cpiCalleeAccSpecsOf mem inv resolved).length = resolved.length := cpiCalleeAccSpecsAux_length mem inv [] resolved

theorem cpiCalleeAccSpecs_length {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {resolved : List CpiAccountInfo} (h : resolveCpiInfos mem inv = some resolved) :
    (cpiCalleeAccSpecs mem inv).length = resolved.length := by simp [cpiCalleeAccSpecs, h, cpiCalleeAccSpecsOf_length]

theorem findKeyIdx_eq_some_of_first (k : Pubkey) :
    ∀ (xs : List Pubkey) (i : Nat) (hi : i < xs.length),
      xs[i]'hi = k → (∀ (t : Nat) (ht : t < i), xs[t]'(by omega) ≠ k) → findKeyIdx k xs = some i := by
  intro xs; induction xs with
  | nil => intro i hi; simp at hi
  | cons x rest ih =>
    intro i hi hxi hfirst; cases i with
    | zero => simp only [List.getElem_cons_zero] at hxi; simp [findKeyIdx, hxi]
    | succ i' =>
      have hbf : (x == k) = false := beq_false_of_ne (hfirst 0 (Nat.zero_lt_succ i'))
      simp [findKeyIdx, hbf, ih i' (Nat.lt_of_succ_lt_succ hi) hxi (fun t ht => hfirst (t + 1) (Nat.succ_lt_succ ht))]

theorem findKeyIdx_eq_none_of_forall_ne (k : Pubkey) :
    ∀ (xs : List Pubkey), (∀ x ∈ xs, x ≠ k) → findKeyIdx k xs = none := by
  intro xs hne; induction xs with
  | nil => rfl
  | cons x rest ih => simp [findKeyIdx, beq_false_of_ne (hne x List.mem_cons_self), ih (fun y hy => hne y (List.mem_cons_of_mem x hy))]

theorem cpiCalleeAccSpecsAux_getElem (mem : UInt64 → UInt8) (inv : CpiInvocation) :
    ∀ (seenRev : List Pubkey) (infos : List CpiAccountInfo) (k : Nat) (hk : k < infos.length),
      (cpiCalleeAccSpecsAux mem inv seenRev infos)[k]'(by rw [cpiCalleeAccSpecsAux_length]; exact hk) =
        let info := infos[k]'hk
        let prefixKeys := seenRev.reverse ++ List.take k (infos.map (cpiInfoKey mem))
        match findKeyIdx (cpiInfoKey mem info) prefixKeys with
        | some j => { isDup := true, dupIdx := UInt8.ofNat j, key := cpiInfoKey mem info }
        | none   => cpiCalleeAccSpec mem inv info := by
  intro seenRev infos; induction infos generalizing seenRev with
  | nil => intro k hk; simp at hk
  | cons info0 rest ih =>
    intro k hk; cases k with
    | zero => simp [cpiCalleeAccSpecsAux]
    | succ k' =>
      have hPref : (cpiInfoKey mem info0 :: seenRev).reverse ++ List.take k' (rest.map (cpiInfoKey mem)) =
          seenRev.reverse ++ List.take (k' + 1) ((info0 :: rest).map (cpiInfoKey mem)) := by simp [List.append_assoc]
      simpa [cpiCalleeAccSpecsAux, hPref] using ih (cpiInfoKey mem info0 :: seenRev) k' (Nat.lt_of_succ_lt_succ hk)

theorem cpiCalleeAccSpecsOf_getElem (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (resolved : List CpiAccountInfo) {k : Nat} (hk : k < resolved.length) :
    (cpiCalleeAccSpecsOf mem inv resolved)[k]'(by rw [cpiCalleeAccSpecsOf_length]; exact hk) =
      match findKeyIdx (cpiInfoKey mem (resolved[k]'hk)) (List.take k (resolved.map (cpiInfoKey mem))) with
      | some j => { isDup := true, dupIdx := UInt8.ofNat j, key := cpiInfoKey mem (resolved[k]'hk) }
      | none   => cpiCalleeAccSpec mem inv (resolved[k]'hk) :=
  cpiCalleeAccSpecsAux_getElem mem inv [] resolved k hk

theorem cpiCalleeAccSpecsOf_dupIdx_ne_marker (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (resolved : List CpiAccountInfo) (hLen : resolved.length ≤ 255)
    {k : Nat} (hk : k < (cpiCalleeAccSpecsOf mem inv resolved).length)
    (hDup : ((cpiCalleeAccSpecsOf mem inv resolved)[k]'hk).isDup = true) :
    ((cpiCalleeAccSpecsOf mem inv resolved)[k]'hk).dupIdx ≠ ABI.nonDupMarker := by
  have hkr : k < resolved.length := by simpa [cpiCalleeAccSpecsOf_length] using hk
  rw [cpiCalleeAccSpecsOf_getElem mem inv resolved hkr] at hDup ⊢
  cases hf : findKeyIdx (cpiInfoKey mem (resolved[k]'hkr)) (List.take k (resolved.map (cpiInfoKey mem))) with
  | none => rw [hf] at hDup; cases hDup
  | some j =>
    have hj := findKeyIdx_lt hf
    have hlt255 : j < 255 := by simp only [List.length_take, List.length_map] at hj; omega
    intro heq
    have ht := congrArg UInt8.toNat heq
    have h255 : ABI.nonDupMarker.toNat = 255 := rfl
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega), h255] at ht; omega

theorem cpiCalleeAccSpecsOf_nonDup_eq (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (resolved : List CpiAccountInfo) {k : Nat} (hk : k < resolved.length)
    (hNonDup : ((cpiCalleeAccSpecsOf mem inv resolved)[k]'(by
      rw [cpiCalleeAccSpecsOf_length]; exact hk)).isDup = false) :
    (cpiCalleeAccSpecsOf mem inv resolved)[k]'(by rw [cpiCalleeAccSpecsOf_length]; exact hk) =
      cpiCalleeAccSpec mem inv (resolved[k]'hk) := by
  rw [cpiCalleeAccSpecsOf_getElem mem inv resolved hk] at hNonDup ⊢
  cases hf : findKeyIdx (cpiInfoKey mem (resolved[k]'hk)) (List.take k (resolved.map (cpiInfoKey mem))) with
  | none => rfl
  | some j => rw [hf] at hNonDup; cases hNonDup

theorem cpiCalleeAccSpecsOf_eq_map_of_nodup (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (resolved : List CpiAccountInfo) (hNd : (resolved.map (cpiInfoKey mem)).Nodup) :
    cpiCalleeAccSpecsOf mem inv resolved = resolved.map (cpiCalleeAccSpec mem inv) := by
  have hAux : ∀ (seenRev : List Pubkey) (infos : List CpiAccountInfo),
      (infos.map (cpiInfoKey mem)).Nodup → (∀ a ∈ infos, cpiInfoKey mem a ∉ seenRev.reverse) →
      cpiCalleeAccSpecsAux mem inv seenRev infos = infos.map (cpiCalleeAccSpec mem inv) := by
    intro seenRev infos hNdI hDisj
    induction infos generalizing seenRev with
    | nil => rfl
    | cons a rest ih =>
      rw [List.map_cons, List.nodup_cons] at hNdI
      have hNone : findKeyIdx (cpiInfoKey mem a) seenRev.reverse = none :=
        findKeyIdx_eq_none_of_forall_ne _ _ fun x hx heq => hDisj a List.mem_cons_self (heq ▸ hx)
      have hTail : ∀ b ∈ rest, cpiInfoKey mem b ∉ (cpiInfoKey mem a :: seenRev).reverse := by
        intro b hb hmem
        simp only [List.reverse_cons, List.mem_append, List.mem_singleton] at hmem
        rcases hmem with h | h
        · exact hDisj b (List.mem_cons_of_mem a hb) h
        · exact hNdI.1 (h ▸ List.mem_map.mpr ⟨b, hb, rfl⟩)
      simp [cpiCalleeAccSpecsAux, hNone, ih (cpiInfoKey mem a :: seenRev) hNdI.2 hTail]
  exact hAux [] resolved hNd (fun _ _ h => by cases h)

theorem cpiCalleeAccSpecs_keys_eq {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {resolved : List CpiAccountInfo} (hRes : resolveCpiInfos mem inv = some resolved) :
    (cpiCalleeAccSpecs mem inv).map (·.key) =
      (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).map (cpiMetaKey mem) := by
  rw [← resolveCpiInfos_keys_eq hRes]
  unfold cpiCalleeAccSpecs; rw [hRes]
  apply List.ext_getElem (by simp [cpiCalleeAccSpecsOf_length])
  intro k hk1 _
  have hkr : k < resolved.length := by simpa [cpiCalleeAccSpecsOf_length] using hk1
  simp only [List.getElem_map]
  rw [cpiCalleeAccSpecsOf_getElem mem inv resolved hkr]
  cases findKeyIdx (cpiInfoKey mem (resolved[k]'hkr)) (List.take k (resolved.map (cpiInfoKey mem))) <;> rfl

end LeanSVM.Verify
