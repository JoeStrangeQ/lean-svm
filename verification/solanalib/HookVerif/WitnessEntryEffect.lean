/-
  HookVerif.WitnessEntryEffect
  Witnesses and negative controls for the read-back lemmas and the `SetConfig` / `Execute`
  parts of `EntryEffect`.

  * `rb_readBack_self`: reading back the memory a run starts with gives the accounts it starts
    with. So `Loaded`, `ReadBack` and `rb_InFrame` hold together for every input (with `t = s`):
    `rb_hookEffect_hyps_witness`.
  * Controls: a config write of data byte 16 (a mint byte, outside `SetConfig`'s proven window)
    and an entry write of data byte 8 (a mint byte, outside `Execute`'s window 72..80) are not
    `HookAcctStep`s: with a hash that binds the address to the mint, they break the invariant
    of that account. So the windows the two theorems prove are what keeps the invariant.
-/
import HookVerif.EntryEffectNoCpi
import HookVerif.WitnessSol
import HookVerif.InvariantWitness

namespace HookVerif
open LeanSVM
open Solanalib.Runtime (Bytes slice u64le leNat records recordOffset serialize slotOf recordV1
  Frame TxState Profile Account Pubkey MM_INPUT_START MAX_PERMITTED_DATA_INCREASE pad8
  rentEpochField CryptoPrimitives findProgramAddressBytes)
open LeanSVM.TransferHook (ascii)

section
variable {s : SvmState} {p : Profile} {ts : TxState} {f : Frame}

/-- **Reading back the entry memory gives the entry accounts** (lamports below `2^64`). -/
theorem rb_readBack_self (hL : Loaded s (serialize .v1 p ts f))
    (hlam : ∀ j (hj : j < f.accounts.length), (ts.acct (f.accounts[j]).txIdx).lamports < 2 ^ 64) :
    ReadBack p ts f s ts := by
  refine ⟨rfl, fun _ _ => rfl, fun j hj hacct => ?_⟩
  have hroom := hL.room
  have hend := rb_rec_end (p := p) (ts := ts) hj hacct
  unfold MAX_PERMITTED_DATA_INCREASE at hend
  have hj' : j < (records .v1 p ts f).length := by rw [records_length']; exact hj
  have hrec := acct_record (p := p) (ts := ts) hj hacct
  have hfields := Solanalib.Runtime.recordV1_fields (f.accounts[j]).signer
    (f.accounts[j]).writable (ts.key (f.accounts[j]).txIdx) (ts.acct (f.accounts[j]).txIdx)
    (rentEpochField p (ts.acct (f.accounts[j]).txIdx))
  have hrl := rb_rec_len (p := p) (ts := ts) hj hacct
  have hlen := rb_loaded_dataLen hL hj hacct
  have hlm := hL.record_u64 hj' (k := 72) (v := (ts.acct (f.accounts[j]).txIdx).lamports)
    (by rw [hrec]; exact hfields.2.2.2.1) (by rw [hrl]; omega) (hlam j hj)
  rw [inAt_add 40 (by simp; omega), inAt_add 72 (by simp; omega), inAt_add 80 (by simp; omega),
    inAt_add 88 (by simp; omega)]
  simp only [UInt64.reduceToNat]
  rw [hlm, hlen, UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt (hlam j hj),
    Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, rfl, ?_⟩
  · symm; apply rb_loaded_readBytes hL _ (by omega)
    rw [Solanalib.Runtime.slice_serialize_record hj' (by rw [hrl]; omega), hrec, hfields.2.2.1]
  · symm; apply rb_loaded_readBytes hL _ (by omega)
    rw [Solanalib.Runtime.slice_serialize_record hj' (by rw [hrl]; omega), hrec,
      hfields.2.2.2.2.2]

end

/-- **Witness (hypotheses of `rb_record` / `rb_hookEffect` / `rb_record_same`)**: for every
input that fits (`< 2^62` bytes, lamports `< 2^64`), the memory holding it satisfies `Loaded`,
reads back as the same accounts, and is in every frame relative to itself. -/
theorem rb_hookEffect_hyps_witness (p : Profile) (ts : TxState) (f : Frame) (W : Nat → Prop)
    (hroom : (serialize .v1 p ts f).length < 2 ^ 62)
    (hlam : ∀ j (hj : j < f.accounts.length), (ts.acct (f.accounts[j]).txIdx).lamports < 2 ^ 64) :
    ∃ s : SvmState, Loaded s (serialize .v1 p ts f) ∧ ReadBack p ts f s ts ∧
      rb_InFrame p ts f s s W :=
  have hL := memOf_loaded _ hroom
  ⟨_, hL, rb_readBack_self hL hlam, fun _ _ _ => rfl⟩

/-- The concrete Solanalib input of `WitnessSol` (an `Execute` frame, 6 accounts) meets them. -/
theorem rb_hookEffect_hyps_concrete :
    (serialize .v1 Solanalib.Runtime.mainnet sTs sFrame).length < 2 ^ 62 →
    ∃ s : SvmState, Loaded s sBytes ∧ ReadBack Solanalib.Runtime.mainnet sTs sFrame s sTs := by
  intro hroom
  have hL := memOf_loaded _ hroom
  refine ⟨_, hL, rb_readBack_self hL ?_⟩
  intro j hj
  have : j < 6 := hj
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> decide +revert

/-! ### Negative controls -/

/-- A hash that binds the address to the mint: 7s when the seeds contain 32 bytes `0xAA`
(the mint below), 8s otherwise. No point is on the curve. -/
def rbC : CryptoPrimitives :=
  ⟨fun bs => if bs.count 0xAA = 32 then List.replicate 32 7 else List.replicate 32 8,
    fun _ => false⟩

/-- A config for mint `0xAA…`, and the same with data byte 16 (first mint byte) set to 0. -/
def rbCfg : Bytes := cfgTag ++ List.replicate 12 0 ++ List.replicate 32 0xAA ++ List.replicate 48 0
def rbCfg16 : Bytes :=
  cfgTag ++ List.replicate 12 0 ++ [0] ++ List.replicate 31 0xAA ++ List.replicate 48 0

/-- An entry for mint `0xAA…`, wallet `3…`, and the same with data byte 8 (first mint byte) 0. -/
def rbEnt : Bytes :=
  entTag ++ [255, 1, 0, 0] ++ List.replicate 32 0xAA ++ List.replicate 32 3 ++ List.replicate 16 0
def rbEnt8 : Bytes :=
  entTag ++ [255, 1, 0, 0] ++ [0] ++ List.replicate 31 0xAA ++ List.replicate 32 3 ++
    List.replicate 16 0

def rbAcct (d : Bytes) : Account := ⟨1, d, wP, false, 0⟩

theorem rb_find_cfg :
    findProgramAddressBytes rbC [ascii "config", cfgMint rbCfg] wP.bytes =
      some (wK.bytes, 255) := by decide +kernel
theorem rb_find_cfg16 :
    findProgramAddressBytes rbC [ascii "config", cfgMint rbCfg16] wP.bytes =
      some (List.replicate 32 8, 255) := by decide +kernel
theorem rb_find_ent :
    findProgramAddressBytes rbC [ascii "wallet", entMint rbEnt, entWallet rbEnt] wP.bytes =
      some (wK.bytes, 255) := by decide +kernel
theorem rb_find_ent8 :
    findProgramAddressBytes rbC [ascii "wallet", entMint rbEnt8, entWallet rbEnt8] wP.bytes =
      some (List.replicate 32 8, 255) := by decide +kernel

theorem rb_cfg_isConfig : IsConfig rbCfg := ⟨by decide, by decide⟩
theorem rb_cfg16_isConfig : IsConfig rbCfg16 := ⟨by decide, by decide⟩
theorem rb_ent_isEntry : IsEntry rbEnt := ⟨by decide, by decide⟩
theorem rb_ent8_isEntry : IsEntry rbEnt8 := ⟨by decide, by decide⟩

theorem rb_ne78 : List.replicate 32 (8 : UInt8) ≠ wK.bytes := by decide

/-- **Control for `setConfigEffect_holds`**: a config account at its derived address keeps the
invariant; writing only data byte 16 (outside the window `SetConfig` is proven to write) makes
a change that is no `HookAcctStep` and breaks the invariant. -/
theorem control_cfgMintWrite_not_step :
    SameExcept rbCfg rbCfg16 (fun j => j = 16) ∧
      OwnedOk rbC wP wK (rbAcct rbCfg) ∧ ¬ OwnedOk rbC wP wK (rbAcct rbCfg16) ∧
      ¬ HookAcctStep rbC wP wK (rbAcct rbCfg) (rbAcct rbCfg16) := by
  have hok : OwnedOk rbC wP wK (rbAcct rbCfg) := fun _ =>
    ⟨fun _ => ⟨255, rb_find_cfg⟩, fun he => absurd he (cfg_not_entry rb_cfg_isConfig.2),
      fun hl => absurd hl (cfg_not_list rb_cfg_isConfig.2)⟩
  have hbad : ¬ OwnedOk rbC wP wK (rbAcct rbCfg16) := fun h => by
    obtain ⟨b, hb⟩ := (h rfl).1 rb_cfg16_isConfig
    rw [show (rbAcct rbCfg16).data = rbCfg16 from rfl, rb_find_cfg16] at hb
    exact rb_ne78 (Prod.mk.inj (Option.some.inj hb)).1
  refine ⟨⟨by decide, fun j hj => ?_⟩, hok, hbad, fun hs => hbad (hookAcctStep_ownedOk hs hok)⟩
  by_cases hl : j < 96
  · have := (by decide : ∀ j, j < 96 → j ≠ 16 → rbCfg16[j]? = rbCfg[j]?) j hl hj
    exact this
  · rw [List.getElem?_eq_none (by simp [rbCfg16, cfgTag]; omega),
      List.getElem?_eq_none (by simp [rbCfg, cfgTag]; omega)]

/-- **Control for `executeEffect_holds`**: the same for a wallet entry and data byte 8 (outside
the window 72..80 `Execute` is proven to write). -/
theorem control_entMintWrite_not_step :
    SameExcept rbEnt rbEnt8 (fun j => j = 8) ∧
      OwnedOk rbC wP wK (rbAcct rbEnt) ∧ ¬ OwnedOk rbC wP wK (rbAcct rbEnt8) ∧
      ¬ HookAcctStep rbC wP wK (rbAcct rbEnt) (rbAcct rbEnt8) := by
  have hok : OwnedOk rbC wP wK (rbAcct rbEnt) := fun _ =>
    ⟨fun hc => absurd hc (ent_not_config rb_ent_isEntry.2), fun _ => ⟨255, rb_find_ent⟩,
      fun hl => absurd hl (ent_not_list rb_ent_isEntry.2)⟩
  have hbad : ¬ OwnedOk rbC wP wK (rbAcct rbEnt8) := fun h => by
    obtain ⟨b, hb⟩ := (h rfl).2.1 rb_ent8_isEntry
    rw [show (rbAcct rbEnt8).data = rbEnt8 from rfl, rb_find_ent8] at hb
    exact rb_ne78 (Prod.mk.inj (Option.some.inj hb)).1
  refine ⟨⟨by decide, fun j hj => ?_⟩, hok, hbad, fun hs => hbad (hookAcctStep_ownedOk hs hok)⟩
  by_cases hl : j < 88
  · exact (by decide : ∀ j, j < 88 → j ≠ 8 → rbEnt8[j]? = rbEnt[j]?) j hl hj
  · rw [List.getElem?_eq_none (by simp [rbEnt8, entTag]; omega),
      List.getElem?_eq_none (by simp [rbEnt, entTag]; omega)]

/-- **Control for `entryEffect_of_parts`**: the five parts are not trivially true. With the
hash `rbC`, the account change of `control_cfgMintWrite_not_step` is a transaction-state
change that is no `HookEffect`, so a handler run producing it would refute the part for its
discriminator. -/
theorem control_part_has_content :
    ∃ ts ts' : TxState, ts'.keys = ts.keys ∧ ¬ HookEffect rbC wP ts ts' := by
  let ts : TxState :=
    { keys := [wK], accts := [rbAcct rbCfg], lamportsDelta := 0, resizeDelta := 0, stack := [],
      trace := [], returnData := (wP, []), topIndex := 0 }
  let ts' : TxState := { ts with accts := [rbAcct rbCfg16] }
  refine ⟨ts, ts', rfl, fun h => control_cfgMintWrite_not_step.2.2.2 ?_⟩
  exact h.2 0

end HookVerif
