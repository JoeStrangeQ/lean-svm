# Transfer hook against Solanalib

Checks the Lean transfer hook (`Examples/TransferHook.lean`) against the Solana Foundation's
Lean models, [Solanalib](https://github.com/solana-foundation/leanprover-solanalib).

Everything here is a Lean proof checked by the kernel. The only axioms used are `propext`,
`Classical.choice` and `Quot.sound` (checked by a build target, see below). There is no
`sorry`, no `native_decide`, no `bv_decide` and no axiom of our own.

The hook itself is unchanged. `build/transfer_hook.so` has 16,640 bytes and sha256
`0c56ee6c00beb0849b3529adaa693f2821bf60a0971d37ca0dea2a70dd67383a`.

The proofs are in two libraries. `../core` (`HookCore`, 59 modules, 820 declarations) needs
only lean-svm. This one (`HookVerif`, 49 modules, 733 more declarations) adds the proofs whose
statements use Solanalib, and imports `HookCore`. Files named below are in
`../core/HookCore/` or `HookVerif/`; a file name in both holds the lean-svm half in `HookCore`
and the Solanalib half here. `../core/README.md` lists the headline theorems on its side.

Names are in the `HookVerif` namespace in both libraries. "At entry" means read from
the memory the program starts with. "Memory level" means lean-svm's byte memory during one
instruction. "Account level" means Solanalib's accounts. "Bank level" means Solanalib's
transaction processing (`ProcTx`).

Most headline theorems have a witness (a concrete input that meets every hypothesis, checked
by running the real handler in the kernel) and a negative control (a changed handler or input
for which the statement is false). Where a witness is weak, "Weaker than the name suggests"
says so.

## Assumptions

They are hypotheses in the statements. There are no axioms.

| Name | Plain meaning | Used by |
| --- | --- | --- |
| `hsp` | At entry the stack pointer is the top of the 4 KiB frame, `0x200001000`, as the SBPF v3 VM sets it. | every handler theorem |
| `ExecRegions`, `R…`, `OffStackRange`, `CfDisj` | The accounts and fields a handler reads lie outside the stack, do not wrap around 2^64 and do not overlap. Handler-level theorems assume it; from `Loaded` it is proven. | handler-level theorems |
| `Loaded s (serialize .v1 p ts f)`, `f.accounts.length ≤ 255` | Agave puts Solanalib's `serialize` bytes at `0x400000000`. We trust Solanalib's model of Agave (its `TRUST.md`). | `…_sol`, `entrypoint_…` and effect theorems |
| `P ≠ Ids.sysvarOwner`, `P ≠ Ids.systemProgram` | The hook's program id is not the sysvar owner and not the System program. | invariant theorems |
| `Inv C P init` | The invariant holds in the starting state (true before deployment: `inv_of_no_hook_accounts`). | invariant theorems |
| Curve check | "Is on curve" is a field of the crypto parameter `C`, any function. No library computes curve points. | address theorems, invariant |
| SHA-256 | lean-svm's Lean implementation. Collisions are not ruled out; `binding_or_collision` says what a second preimage needs. | address theorems |
| CPI callee | In handler theorems marked "any callee" it is the state's `cpiHandler`, any function. In the frame and effect theorems it is lean-svm's built-in `defaultCpiHandler` (System Transfer, Allocate, Assign). How far this built-in matches Solanalib's System program is below ("System callee"). | CPI and frame theorems, `RunLinkC` |
| `RunLinkC W C P` (`FxiwChain.lean`) | Every successful Solanalib run of the hook is a lean-svm run of `entrypoint` on the same input bytes (with the assumptions above and the built-in callee), the accounts after it are read back from the input region (`ReadBack`: owner at record + 40, lamports at + 72, data length at + 80, data at + 88), and lean-svm's crypto in that run is the bank's `C`. It is the output twin of `Loaded`. Solanalib has no link between its program traces and lean-svm, so it cannot be proven here. | `reachable_inv_closed`, `reachable_entry_unique_closed` |

`RunLink` (`InvariantLink.lean`) is the same without the crypto match. `RunLinkC.runLink`
shows `RunLinkC` implies it.

## Proven

### Execute allows only what the policy allows

| Theorem | File | Statement |
| --- | --- | --- |
| `execute_ok_policy` | `Execute.lean` | `handleExecute` ok ⇒ the policy allows the transfer read at entry (config, amount, token owners; for list shape 1 the wallet entries and running total) |
| `execute_ok_policy_sol`, `entrypoint_execute_ok_policy` | `BridgeExec.lean` | the same over Solanalib's accounts and `f.data`, from the entrypoint |
| `entrypoint_execute_denied` | `BridgeExec.lean` | policy says no ⇒ the entrypoint returns an error |
| `rb_execute_srcEntry_checks` | `ExecEntryChecks.lean` | on success with 3 metas, a sender entry owned by the hook had 88 data bytes and the `THWE` tag at entry |

Witnesses `witness_ok`, `witness1_ok`, `witness_hypotheses`. Controls `witness_paused_denied`,
`witness1_cap_denied`, `control_no_policy_breaks_theorem`.

### Account and address checks

| Theorem | File | Statement on ok |
| --- | --- | --- |
| `setConfig_ok_requires`, `setWallet_ok_requires`, `initialize_ok_requires`, `updateList_ok_requires` | `Checks.lean` | signer, writable, owner, size, magic, mint binding, System program, mint hook and authority, "still empty" (data length 0), duplicates |
| `setConfig_ok_sol`, `initialize_ok_sol` | `ChecksSol.lean` | the same in Solanalib terms |
| `initialize_ok_pda` | `ChecksPdaInit.lean` | validation key = `findProgramAddressBytes ["extra-account-metas", mint]`; config key = the same for `["config", mint]` |
| `setWallet_ok_pda` | `ChecksPdaWallet.lean` | new entry: key = `findProgramAddressBytes ["wallet", mint, wallet]` |
| `br_find_create`, `br_initialize_create`, `br_setWallet_create` | `BrSignerSeeds.lean` | a bump-search result is `createProgramAddressBytes` of the seeds + its bump; so on success the list, config and new entry keys are each `createProgramAddressBytes` of their seeds + a one-byte bump |
| `initialize_ok_owner_system`, `setWallet_new_ok_owner_system` | `ChecksOwner.lean` | the accounts `Initialize` and `SetWallet` (new entry) create were owned by the System program at entry (all-zero owner) |
| `fxiw_setWallet_owned_entry` | `FxiwSetWalletOwned.lean` | existing entry: it was an 88-byte `THWE` entry at entry |
| `updateList_ok_validation`, `execute_ok_validation` | `ChecksPdaExec.lean` | validation key = SHA-256(seed ‖ mint ‖ stored bump ‖ program id ‖ `"ProgramDerivedAddress"`) |
| `binding_is_pda`, `binding_or_collision` | `Pda.lean` | the last two are Solanalib's `createProgramAddressBytes` when off curve; another preimage needs a SHA-256 collision |
| `findBump_eq`, `tryFind_eq`, `createProgramAddress_eq`, `pdaMatches3_spec` | `Pda.lean`, `PdaRead.lean` | lean-svm's address syscalls compute Solanalib's functions and hash exactly the expected bytes |

`SetWallet` on an entry the hook already owns checks the stored mint and wallet fields, not
the address. The derived-address invariant is what makes that enough.

Witnesses `init_witness_hypotheses`, `setWallet_witness_hypotheses`,
`updateList_witness_hypotheses`, `validation_witness_hypotheses`, `setConfig_witness_ok`.
Controls `control_initNoPda_breaks`, `control_swNoPda_breaks`, `control_ulNoPda_breaks`,
`control_noPda_breaks_theorem`, `control_noSigner_breaks`.

### The validation-list writer

| Theorem | File | Statement |
| --- | --- | --- |
| `writeValidationList_any` | `Shift.lean` | at any base, any memory, both shapes: succeeds and leaves exactly `shapeBytes shape` (51 or 121 bytes) |
| `writeValidationList_any_frame` | `WriterFrame.lean` | if the range does not wrap, every byte outside it is unchanged |
| `writeValidationList_any_decodes` | `Shift.lean` | Solanalib's `decodeValidation` reads those bytes as the config meta, or config + writable sender entry + receiver entry |
| `shape0_decodes`, `shape1_decodes`, `cfg_resolves`, `wallet_resolves`, `resolved_privileges` | `Interface.lean` | the metas resolve with Solanalib's resolver as expected |

### Interface

`execute_disc_solanalib`, `validation_seed_solanalib`, `executeInstruction_shape`,
`execute_data_decoded` (`Conformance.lean`): the Execute discriminator, validation seed and
instruction layout are Solanalib's. lean-svm's `program_discs_spec`: the five discriminators
are distinct SHA-256 name hashes. `execute_ok_policy_sol` reads the accounts in Token-2022's
order. `rb_entryRun_disc` (`EntryEffectParts.lean`): a successful run has at least 8 data
bytes and one of the five discriminators.

### Rent and CPI requests

| Theorem | File | Statement |
| --- | --- | --- |
| `getRentExemptMinimum_ok`, `rentExemptMinimumOf_eq_minBalance`, `getRentExemptMinimum_mainnet` | `Rent.lean` | the rent helper is Solanalib's `minBalance`, no overflow; mainnet values |
| `refund_conserves`, `refund_wraps_without_system_guarantee` | `Rent.lean` | the shrink refund conserves lamports when the account holds at least the new minimum; without that it wraps |
| `systemTransfer_req`, `systemAllocate_req`, `systemAssign_req` | `CpiSymSystem.lean` | for every input, each helper writes only its stack buffer and hands `sol_invoke_signed_c` exactly Solanalib's `systemTransfer` / `systemAllocate` / `systemAssign` instruction bytes |
| `createPdaAccount_steps` | `CpiSymHandlers.lean` | account creation is: transfer of the exact shortfall (only when short), then allocate, then assign |
| `updateList_topup` | `CpiSymHandlers.lean` | on `UpdateExtraAccountMetaList` success the top-up transfer, when needed, is for exactly `rent - lamports` at the new size |
| `tokenTransferCheckedWithExtras_req` | `CpiSymToken.lean` | the token CPI helper (used by `Examples/HookedTransfer.lean`, not by the hook) sends Solanalib's `transferCheckedInstruction` plus one meta per extra account |

Witnesses `transfer_witness`, `allocate_witness`, `assign_witness` (`CpiSymWitness.lean`),
`updateList_topup_witness`, `tc_witness`. Controls `control_transfer_flag`,
`control_transfer_amount`, `control_size_off_by_one`, `tc_control_extras`, `tc_control_amount`.

### Memory frames per instruction

Success (with the built-in callee where a CPI runs):

| Theorem | File | Statement on ok |
| --- | --- | --- |
| `setConfig_ok_frame` | `SetConfigFrame.lean` | every byte outside config data bytes 5, 8..11 and 48..96 is unchanged; those are exactly the instruction's values |
| `execute_ok_frame`, `entrypoint_execute_ok_frame` | `ExecOkFrame.lean`, `ExecFrameSol.lean` | off the stack only the sender entry's running total (entry data 72..80) may change, to old + amount, no wrap, at most the cap |
| `cf_setWallet_owned_ok_frame` | `CfSetWalletOwned.lean` | existing entry: only entry data byte 5 changes, to the instruction's flag byte; no CPI |
| `cf_setWallet_new_ok_frame` | `CfSetWalletNew.lean` | new entry: off the stack only the payer's lamports and the entry's owner (= program id), lamports, data length and 88 data bytes change, to exact values |
| `fxiw_initialize_ok_frame` | `FxiwInitFrame.lean` | off the stack only the payer's lamports and the validation and config accounts' owner, lamports, length and data change; the list is `shapeBytes sh`, the config is 96 bytes with `THCF` and the mint key |
| `br_initialize_ok_owner` | `BrInitOwner.lean` | same hypotheses; also the validation and config accounts' owner bytes = the program id at entry (`cf_setWallet_new_ok_frame` already states it for the entry) |
| `fxul_updateList_ok_frame` | `FxulFrame.lean` | only the payer's and validation account's lamports, the list length and bytes, and config byte 7 change; lamports are conserved |
| `cf_createPda_ok`, `cf_default_transfer/allocate/assign` | `CfCreatePda.lean`, `CfDefaultCpi.lean` | the creation helper and each System call, exact bytes written |

Witnesses `setConfig_frame_witness`, `exec_ok_witness`, `cf_setWallet_owned_witness`,
`cf_setWallet_new_witness`, `fxul_frame_witness_grow`, `fxul_frame_witness_shrink`. Controls
`control_setConfigWrite_breaks`, `control_execEarlyWrite_ok_breaks`,
`cf_control_ownedWrite_breaks`, `cf_control_newWrite_breaks`, `fxul_control_burn`.

Failure:

| Theorem | File | Level | Statement |
| --- | --- | --- | --- |
| `setConfig_err_keeps` | `ErrFrame.lean` | memory | every error of `SetConfig` leaves the state as at entry |
| `execute_err_keeps`, `entrypoint_execute_err_keeps` | `ExecFrame.lean`, `ExecFrameSol.lean` | memory | every error of `Execute` leaves memory off the stack as at entry |
| `initialize_fail_after_write` | `WitnessMemNotFrame.lean` | memory | FALSE for `Initialize`: a callee whose first call succeeds and whose next call fails leaves a change in memory on error |
| `updateList_fail_after_direct_write` | `WitnessUpdateListDirect.lean` | memory | FALSE for `UpdateExtraAccountMetaList`, with no CPI (see Findings) |
| `procTx_frame`, `failed_tx_keeps_accounts`, `feesOnly_keeps_accounts` | `Rollback.lean` | bank | any outcome other than success changes no account except the fee payer and the durable-nonce account |

`SetWallet` (new entry) runs the same `createPdaAccount` as `Initialize`, so the same
fail-after-a-successful-CPI case applies to it; it has no separate checked witness. The
bank-level `procTx_frame` covers all three.

### Account-level effects

`ReadBack` (`InvariantLink.lean`) reads accounts back from the input region after a run;
`rb_record`, `rb_hookEffect` (`ReadBackAcct.lean`) turn a memory frame into account changes.
`HookAcctStep` (`InvariantHook.lean`) lists the allowed per-account changes.

| Theorem | File | Statement |
| --- | --- | --- |
| `executeEffect_holds`, `setConfigEffect_holds` | `EntryEffectNoCpi.lean` | every successful read-back run of `Execute` / `SetConfig` changes accounts only by `HookAcctStep`s (any `C`) |
| `updateListEffect_holds` | `FxulEffect.lean` | the same for `UpdateExtraAccountMetaList` (list rewritten in place, config byte 7, payer lamports; any `C`) |
| `fxiw_initializeEffect` | `FxiwInitialize.lean` | the same for `Initialize`: list and config created at the mint's derived addresses — for runs whose crypto is `C` |
| `fxiw_setWalletEffect` | `FxiwSetWallet.lean` | the same for `SetWallet`: flag byte only, or a new entry at the derived address of (mint, wallet) — for runs whose crypto is `C` |
| `entryEffectC_holds` | `InvariantClosed.lean` | all five together: `EntryEffectC C P`, no open hypothesis (via `entryEffectC_of_updateList`, `FxiwChain.lean`) |

Witnesses `rb_hookEffect_hyps_witness`, `fxiw_setWallet_entNew_witness`,
`fxiw_init_cfgNew_witness`, `fxiw_init_listNew_witness`, `entryRunC_exists`. Controls
`rb_control_window`, `control_cfgMintWrite_not_step`, `control_entMintWrite_not_step`,
`fxul_control_listToConfig`, `fxiw_control_unlinked`, `fxiw_init_control_unlinked`,
`control_closed_needs_crypto`.

### Derived-address invariant

`Inv` (`InvariantDefs.lean`): every account owned by the hook whose data is a config (96
bytes, `THCF`), a wallet entry (88 bytes, `THWE`) or a validation list sits at the address the
hook derives from the seed fields stored in its data.

| Theorem | File | Statement | Hook-side assumption |
| --- | --- | --- | --- |
| `Exec.inv`, `ProcInstr.inv`, `ProcMessage.inv` | `InvariantExec.lean` | every step of Solanalib's execution other than a run of the hook keeps it | `HookRunsPreserve` |
| `procTx_inv` | `InvariantTx.lean` | every transaction, any outcome, keeps it | `ExecPreserves` |
| `hookAcctStep_ownedOk`, `invTs_of_hookEffect` | `InvariantHook.lean` | each `HookAcctStep` keeps it | none |
| `reachable_inv`, `reachable_entry_unique` | `InvariantMain.lean` | holds in every reachable state; one accepted entry per (mint, wallet) | `HookRunsPreserve` |
| `reachable_inv_linked`, `reachable_entry_unique_linked` | `InvariantLink.lean` | the same | `RunLink`, `EntryEffect` |
| `reachable_inv_linkedC`, `reachable_entry_unique_linkedC` | `FxiwChain.lean` | the same | `RunLinkC`, `UpdateExtraAccountMetaList` part |
| `hookRunsPreserve_closed`, `reachable_inv_closed`, `reachable_entry_unique_closed` | `InvariantClosed.lean` | the same | `RunLinkC` only |
| `entry_unique`, `config_unique`, `entry_at_derived` | `InvariantHook.lean` | under the invariant, an accepted entry or config is the one at its derived address | none |
| `inv_of_no_hook_accounts` | `InvariantMain.lean` | with no hook-owned account the invariant holds | none |

Witnesses `wInv`, `entry_unique_witness`, `runLink_undeployed`, `runLinkC_undeployed`.
Controls `control_noAddressCheck_breaks`, `control_configAnywhere_not_step`.

### System callee: lean-svm's built-in vs Solanalib

| Theorem | File | Statement |
| --- | --- | --- |
| `lean_transfer`, `lean_allocate`, `lean_assign`, `…_commit` | `SysModelLean.lean` | lean-svm's callee in closed form: when it accepts, what it changes, and that the writeback keeps it |
| `sol_transfer_ok_iff`, `sol_allocate_ok_iff`, `sol_assign_ok_iff`, `…_effect` | `SysModelSol.lean` | Solanalib's System program in closed form |
| `transfer_sim`, `allocate_sim`, `assign_sim` | `SysModelSim.lean` | when the account fields agree as the callee sees them (`TransferFields` / `AllocFields` / `AssignFields`: signer, writable, data, System owner), with the data-growth budget available (Allocate) and a changed owner (Assign), both accept the same requests and leave the same lamports, data and owner |
| `br_transfer_words`, `br_allocate_words`, `br_assign_words`, `br_systemTransfer_words` | `BrSysWords.lean` | the request bytes the hook sends (`systemTransfer_req` etc.) give the op word, amount and owner bytes the simulations read at the data pointer |
| `br_transfer_sim_req`, `br_allocate_sim_req`, `br_assign_sim_req` | `BrSysWords.lean` | each simulation applied to the hook's request, with those word hypotheses discharged |
| `topup_keeps_pda`, `allocate_gives_assign` | `SysModelHook.lean` | inside `createPdaAccount`, each step keeps what the next step's simulation reads |

Data-growth counter (`txDataAllocated`, the 20 MiB per-transaction budget of
`sol_invoke_signed_c`):

| Theorem | File | Statement |
| --- | --- | --- |
| `cf_invoke_ok` | `CfDefaultCpi.lean` | a successful call adds its growth `g` to the counter and the sum stays within 20 MiB |
| `cpiTotalDataIncrease_zero`, `cpiTotalDataIncrease_alloc` | `CfDefaultCpi.lean` | a call that grows no length adds 0; the hook's Allocate adds exactly `space` |
| `lean_allocate_growth`, `default_noGrowth_commit` | `CfTxBudget.lean` | for the hook's Allocate the budget check reduces to `counter + space ≤ 20 MiB`; with no growth it always passes |
| `cf_transfer_ok`, `cf_assign_ok` | `CfTransfer.lean`, `CfAssign.lean` | the counter is unchanged |
| `cf_alloc_ok`, `cf_createPda_ok` | `CfAlloc.lean`, `CfCreatePda.lean` | the counter rises by exactly `space`, and the old counter + `space` was within 20 MiB |

Witnesses `transfer_witness`, `allocate_witness`, `assign_witness` (`SysModelWitness.lean`).
Control `control_assign_needs_zero`. Agreement on rejection: `rej_*` (see Findings).

## Findings

1. **lean-svm's System callee now makes Agave's checks.** Older lean-svm accepted a Transfer
   from a payer that holds data or is not System-owned, a Transfer without signer, an Allocate
   of a non-System account or past the 20 MiB budget, an Assign with data or of a non-System
   account, and skipped the CPI privilege check. Upstream lean-svm rejects all of these, like
   Agave: `rej_transfer_from_has_data`, `rej_transfer_from_not_system`,
   `rej_transfer_no_signer`, `rej_allocate_not_system`, `rej_allocate_budget`,
   `rej_assign_nonzero_data`, `rej_assign_not_system` (`SysModelWitness.lean`). Both accept an
   Assign to the current owner of a read-only account (`agree_assign_noop_readonly`).
   `div_privilege` shows Solanalib's privilege check.
2. **`UpdateExtraAccountMetaList` can fail after its own writes.** On shrink it resizes the
   list account and sets its lamports, then adds the excess to the payer with an overflow
   check. If that check fails it returns an error with the changes in memory
   (`updateList_fail_after_direct_write`). This needs a payer near 2^64 lamports. Agave drops
   the writes of a failed transaction (`procTx_frame`), so there is no on-chain effect.
3. **lean-svm's memory is total.** Unmapped bytes read as 0. In the generated corpus, 3 of
   2000 malformed inputs return an error in Lean where the real VM aborts (`../sbpf/README.md`).
4. **Solanalib's sBPF interpreter runs out of call frames after 64 calls in total**, not 64
   nested calls (`seqCalls_70_faults`, `../sbpf/HookSbpf/Divergence.lean`).
5. **Crypto link.** `RunLink` does not say lean-svm's SHA-256 and curve check are the bank's
   `C`. Without that, the account-level effect of `Initialize` and `SetWallet` is false
   (`fxiw_control_unlinked`, `fxiw_init_control_unlinked`; `fxiw_setWalletEffect_false` in
   `FxiwOrigFalse.lean` refutes the original `SetWalletEffect`, given one successful new-entry
   run as a hypothesis). `RunLinkC` adds it.

## Weaker than the name suggests

- `reachable_inv_closed` and `reachable_entry_unique_closed` still assume `RunLinkC`, which
  cannot be proven here. The invariant is proven for the hook only through that link.
- `runLink_undeployed` and `runLinkC_undeployed` are vacuous: the link holds because the hook
  has no successful run. They show the assumption is consistent, not that it holds for the
  deployed hook. A non-vacuous witness would need a concrete Solanalib world with a
  successful hook run; kernel-evaluating `serialize` + `entrypoint` did not finish (see Notes).
- `fxiw_setWalletEffect_false` is conditional: it assumes one successful new-entry `SetWallet`
  run under all-on-curve crypto; no such run is constructed in the kernel.
- `entryRunC_exists` only shows the crypto match excludes no lean-svm run; it does not show
  the match holds.
- `fxiw_initializeEffect`, `fxiw_setWalletEffect` hold only for runs whose crypto is `C`.
- The effect and frame theorems assume lean-svm's built-in System callee, which accepts more
  than Agave (Findings 1). The simulations hold only under the stated preconditions.
- `initialize_ok_owner_system` and `setWallet_new_ok_owner_system` have no witness or control of
  their own; the success runs in `WitnessInit` and `CfWitnessSetWalletNew` meet their hypotheses.
- `accepted_at_derived` unfolds the invariant; it adds nothing.
- `updateList_topup` is about the top-up request, not the final lamports
  (`fxul_updateList_ok_frame` gives those).
- `control_topup_full_rent` is an arithmetic fact, not a run of a changed handler.

## Not proven

| Item | Reason |
| --- | --- |
| `RunLinkC` | Solanalib has no link between its program runs and lean-svm. Assumption by design. |
| Signer seeds in memory = seeds + bump of the derived address | Proven: the seeds + bump the hook derives give the account key (`br_initialize_create`, `br_setWallet_create`). Not proven: that the seed array read at `invoke_signed` (signer struct at `0x200000E90` / `0x200000EA0` pointing to `(0x200000ED8, 3)` / `(0x200000F10, 3)`; third seed is the bump byte at `0x200000F60` / `0x200000F88`) still holds those bytes when `createPdaAccount` makes its CPIs. Needs a stack frame through `getRentExemptMinimum` and the transfer CPI inside `createPdaAccount`. Upstream lean-svm checks the seeds at the CPI (`cpiPrivilegesValid`). |
| `SetWallet` memory-level fail-after-write | Not separately witnessed; same helper as `Initialize`. |
| Solanalib's CPI privilege check | Not applied to the hook's CPIs. |
| Token-2022 side | Execution of the token CPI and Token-2022's account order for admin instructions are not modelled. |
| Data growth by direct resize | `UpdateExtraAccountMetaList` resizes the list account itself (`resizeAccount`, 51 ↔ 121 bytes, at most +70). lean-svm has no counter for direct resizes; Agave adds them to the same per-transaction budget. There is nothing in the model to state it against. |
| Compiled bytes | See "What this shows and does not show". |

## What this shows and does not show

Shows, for the Lean source `Examples.TransferHook.entrypoint` run with lean-svm's semantics:
the checks each handler makes on success, the exact memory each handler may change, that the
CPI requests are Solanalib's instruction bytes, and (with `RunLinkC`) Solanalib's account-level
effects and the derived-address invariant.

Does not show:

- Anything about the compiled `.so` by proof. `lean-svm build --certify` checks the compiler's
  steps after lowering for this program (see `../sbpf/README.md`), but no theorem links the
  source run proven here to the bytes. The link would need: a proof that lowering
  (`Lower.lean`) preserves the meaning of the source, the syscall and spill hypotheses of
  upstream's refinement theorems for this program (CPI, SHA-256, PDA, rent and memset are not
  covered upstream), and memory safety of every load and store, which upstream takes as a
  hypothesis. Upstream did this for `Examples.CertifiedCounter` (115 instructions, no
  syscalls); the hook has 2,114 instructions, 34 helpers, 66 spills and CPIs, so it is not
  attempted here.
- That memory accesses stay inside mapped regions. lean-svm's memory is total (Findings 3).
  The frame theorems bound the writes of successful runs only.
- That the built-in System callee is Agave's System program, beyond the simulations above.
- Token-2022's side of the transfer.

The compiled bytes are covered by evidence only: the three-way run and the 2,000-input corpus
in `../sbpf`, and the LiteSVM suites in `scripts/build-and-test.sh`.

## How to reproduce

- Solanalib commit `8f3f5c6dcf4de6e175fecaefe6d589bdeb0b047e`, cloned next to this repo
  (`../../../solanalib` from here). `solanalib.patch` sets `lean-toolchain` to `v4.36.0`,
  removes the Mathlib `require` (no Solanalib library imports Mathlib) and empties
  `lake-manifest.json`.

```sh
./setup-solanalib.sh                         # clone at the pinned commit + apply the patch
lake build                                   # all proofs (builds ../core first)
lake build HookVerifAudit                    # fails unless only the 3 standard axioms are used
```

`lake build HookVerifAudit` checks all 1,553 `HookVerif` declarations of both libraries.
`cd ../core && lake build HookCoreAudit` checks the 820 of `HookCore` alone, without
Solanalib.

## Notes

Kernel-evaluating the entrypoint over Solanalib's `serialize` (about 62 KB of list-backed
memory) did not finish in 25 minutes, so kernel witnesses use hand-built buffers in the same
layout. The `../sbpf` run executes the same `serialize` bytes natively.
