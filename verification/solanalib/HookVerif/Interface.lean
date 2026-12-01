/-
  HookVerif.Interface
  Item 3: the validation lists the hook writes, decoded and resolved by Solanalib's value-level
  model of `spl-tlv-account-resolution` / `spl-transfer-hook-interface`
  (`Solanalib.Specs.Core.Token.Hook`: `decodeValidation`, `decodeSeeds`, `resolveSeed`,
  `resolve`, `deescalate`).

  * `shape{0,1}_decodes`  : Solanalib decodes the two list shapes to the expected metas.
  * `shape{0,1}_resolves` : each meta resolves to `findProgramAddress` of exactly the seeds the
    hook uses — `["config", mint]` and `["wallet", mint, owner-of-token-account]` (source for
    the sender entry, destination for the receiver entry) — with signer = false and
    writable = true only for the sender entry, and the account-data seed fails (never resolves
    to something else) when the token account's data is shorter than 64 bytes.
  * `resolved_privileges` : after the interface's privilege reduction the extras are never
    signers.
-/
import HookVerif.Witness
import HookVerif.Pda
import Solanalib.Specs.Core.TokenRequestHooks
import Solanalib.Specs.Core.Address

namespace HookVerif
open LeanSVM LeanSVM.TransferHook Examples.TransferHook
open Solanalib.Specs.Core.Token.Hook (ExtraMeta decodeValidation decodeSeeds resolveSeed resolve
  deescalate Observations)
open Solanalib.Specs.Core (Address.Crypto Address.tryFind)

/-- The hook's config meta: PDA of the hook program from `[Literal "config", AccountKey 1]`. -/
def cfgMeta : ExtraMeta := ⟨1, .ofBytes configSeedCfg, false, false⟩
/-- The wallet metas: `[Literal "wallet", AccountKey 1, AccountData(i, 32, 32)]`. -/
def walletMeta (i : UInt8) (writable : Bool) : ExtraMeta :=
  ⟨1, .ofBytes (walletSeedCfg i), false, writable⟩

set_option maxRecDepth 100000 in
/-- Solanalib's `decodeValidation` (full TLV admission + Execute lookup + POD slice) accepts
list shape 0 as exactly the config meta. -/
theorem shape0_decodes : decodeValidation (shapeBytes 0) = .ok [cfgMeta] := by rfl

set_option maxRecDepth 100000 in
/-- … and list shape 1 as config, writable sender entry, read-only receiver entry. -/
theorem shape1_decodes :
    decodeValidation (shapeBytes 1) = .ok [cfgMeta, walletMeta 0 true, walletMeta 2 false] := by
  rfl

/-! ### Resolution -/

theorem cfg_seeds :
    decodeSeeds cfgMeta.configuration =
      .ok [.literal (ascii "config"), .accountKey 1] := by rfl

theorem wallet_seeds (i : UInt8) (hi : i = 0 ∨ i = 2) (w : Bool) :
    decodeSeeds (walletMeta i w).configuration =
      .ok [.literal (ascii "wallet"), .accountKey 1, .accountData i.toNat 32 32] := by
  rcases hi with rfl | rfl <;> rfl

/-- The config meta resolves to the canonical `["config", mint]` PDA of the hook program, as a
read-only non-signer (for any crypto primitives, instruction data and accounts with a mint at
index 1). -/
theorem cfg_resolves (crypto : Address.Crypto) (ix : Solanalib.Runtime.Bytes)
    (prog : Solanalib.Runtime.Pubkey) (accts : Observations) (mintKey : Solanalib.Runtime.Pubkey)
    (d : Option Solanalib.Runtime.Bytes) (h1 : accts[1]? = some (mintKey, d)) :
    resolve crypto ix prog accts cfgMeta =
      match Address.tryFind ⟨crypto, [ascii "config", mintKey.bytes], prog⟩ with
      | some (key, _) => .ok (Solanalib.Specs.Core.Instruction.accountMeta key false false)
      | none => .error .noViableProgramAddress := by
  unfold resolve
  have htag : cfgMeta.discriminator.toNat = 1 := rfl
  simp only [htag, Nat.one_ne_zero, ite_false, true_or, ite_true]
  rw [cfg_seeds]
  simp only [Solanalib.Specs.Core.Token.Hook.liftError, Except.mapError, bind, Except.bind, pure,
    Except.pure, List.mapM_cons, List.mapM_nil, resolveSeed, h1]
  cases Address.tryFind ⟨crypto, [ascii "config", mintKey.bytes], prog⟩ <;> rfl

/-- The wallet meta for token account `i` (0 = source, 2 = destination) resolves to the
canonical `["wallet", mint, data[32..64] of account i]` PDA — the owner field of the token
account — with the requested writability and never as a signer; and fails with
`AccountDataTooSmall` if that account has fewer than 64 data bytes. -/
theorem wallet_resolves (crypto : Address.Crypto) (ix : Solanalib.Runtime.Bytes)
    (prog : Solanalib.Runtime.Pubkey) (accts : Observations) (mintKey tokKey :
        Solanalib.Runtime.Pubkey)
    (dm : Option Solanalib.Runtime.Bytes) (tokData : Solanalib.Runtime.Bytes) (i : UInt8)
    (hi : i = 0 ∨ i = 2) (w : Bool)
    (h1 : accts[1]? = some (mintKey, dm)) (hi' : accts[i.toNat]? = some (tokKey, some tokData)) :
    resolve crypto ix prog accts (walletMeta i w) =
      if 64 ≤ tokData.length then
        match Address.tryFind ⟨crypto, [ascii "wallet", mintKey.bytes,
            Solanalib.Runtime.slice tokData 32 32], prog⟩ with
        | some (key, _) => .ok (Solanalib.Specs.Core.Instruction.accountMeta key false w)
        | none => .error .noViableProgramAddress
      else .error (.program Solanalib.Specs.Core.Token.Hook.accountDataTooSmall) := by
  unfold resolve
  have htag : (walletMeta i w).discriminator.toNat = 1 := rfl
  simp only [htag, Nat.one_ne_zero, ite_false, true_or, ite_true]
  rw [wallet_seeds i hi w]
  simp only [Solanalib.Specs.Core.Token.Hook.liftError, Except.mapError, bind, Except.bind, pure,
    Except.pure, List.mapM_cons, List.mapM_nil, resolveSeed, h1, hi']
  by_cases hl : 64 ≤ tokData.length
  · rw [if_pos (by omega), if_pos hl]
    rfl
  · rw [if_neg (by omega), if_neg hl]

/-- `Address.tryFind` IS lean-svm's bump search: with Solanalib's crypto instantiated by
lean-svm's SHA-256 and the curve oracle of the state, the address the interface resolves for a
seed list is the one `sol_try_find_program_address` returns in the hook (`findBump_eq`). -/
theorem tryFind_is_findBump (s : SvmState) (p n prog : UInt64) (hn : n.toNat ≤ 15)
    (hok : s.seedLensOk p n.toNat = true) :
    (Address.tryFind ⟨⟨primsOf s⟩, seedList s p n.toNat,
        Solanalib.Runtime.Pubkey.ofBytes (s.readBytes prog 32)⟩).map
      (fun x => (x.1.bytes, x.2)) =
      (s.findBump p n prog 255).map (fun x => ((Solanalib.Runtime.Pubkey.ofBytes x.1).bytes,
          x.2)) := by
  rw [tryFind_eq s p n prog 0 0 hn hok]
  unfold Address.tryFind
  have hb : (Solanalib.Runtime.Pubkey.ofBytes (s.readBytes prog
      32)).bytes = s.readBytes prog 32 := by
    simp [Solanalib.Runtime.Pubkey.ofBytes, readBytes_length]
  simp only [hb, Option.map_map]
  rfl

/-- After the interface's privilege reduction an extra account is never a signer, and an extra
that is NOT already in the instruction keeps the writability the list requested. -/
theorem resolved_privileges (previous : List Solanalib.Runtime.CpiMeta)
    (m : Solanalib.Runtime.CpiMeta) :
    (deescalate previous m).signerByte = 0 ∧ (deescalate previous m).key = m.key ∧
      (previous.filter (fun prior => prior.key == m.key) = [] →
        (deescalate previous m).writableByte = m.writableByte) := by
  refine ⟨rfl, rfl, fun h => ?_⟩
  simp [deescalate, h]

end HookVerif
