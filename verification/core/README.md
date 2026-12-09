# Transfer hook proofs over lean-svm only

`HookCore` holds every proof about the Lean transfer hook (`Examples/TransferHook.lean`) that
needs nothing but lean-svm. It builds without Solanalib. The proofs that state results in
Solanalib's terms are in `../solanalib` (`HookVerif`), which imports this library.

Names stay in the `HookVerif` namespace, so theorem names did not change when files moved.
Modules are `HookCore.X`; `../solanalib/HookVerif/X.lean` holds the Solanalib half of a split
file of the same name.

## Build

```sh
cd verification/core
lake build HookCore         # all lean-svm-only proofs
lake build HookCoreAudit    # fails unless only propext, Classical.choice, Quot.sound are used
```

The audit checks 820 declarations. No `sorry`, `native_decide`, `bv_decide` or axiom of our own.

## What is here

59 modules and the audit. The headline theorems in this library:

- Policy and checks: `execute_ok_policy`, `rb_execute_srcEntry_checks`, `setConfig_ok_requires`,
  `setWallet_ok_requires`, `initialize_ok_requires`, `updateList_ok_requires`,
  `initialize_ok_owner_system`, `setWallet_new_ok_owner_system`, `fxiw_setWallet_owned_entry`,
  `updateList_ok_validation`, `execute_ok_validation`, `pdaMatches3_spec`.
- List writer: `writeValidationList_any`, `writeValidationList_any_frame`.
- Rent and CPI: `getRentExemptMinimum_ok`, `refund_conserves`,
  `refund_wraps_without_system_guarantee`, `createPdaAccount_steps`, `updateList_topup`.
- Memory frames: `setConfig_ok_frame`, `execute_ok_frame`, `cf_setWallet_owned_ok_frame`,
  `cf_setWallet_new_ok_frame`, `fxiw_initialize_ok_frame`, `br_initialize_ok_owner`,
  `fxul_updateList_ok_frame`, `cf_createPda_ok`, `cf_default_transfer/allocate/assign`,
  `setConfig_err_keeps`, `execute_err_keeps`, `initialize_fail_after_write`,
  `updateList_fail_after_direct_write`.
- lean-svm's System callee: `lean_transfer`, `lean_allocate`, `lean_assign` and their
  `…_commit` theorems.
- Data-growth counter: `cf_invoke_ok`, `lean_allocate_growth`, `default_noGrowth_commit`, and
  the counter parts of `cf_transfer_ok`, `cf_alloc_ok`, `cf_assign_ok`, `cf_createPda_ok`.

Their witnesses and controls are here too.

## What is not here, and why

A proof is on the Solanalib side when its statement or proof uses a Solanalib definition:
`findProgramAddressBytes` and `createProgramAddressBytes` (derived addresses), the System and
Token instruction constructors (CPI request bytes), `minBalance` (rent), the validation-list
decoder and meta resolver, `serialize` and accounts (`_sol` and `entrypoint_` theorems),
the bank (`ProcTx`, rollback, the invariant) and Solanalib's System program (the
simulations). See `../solanalib/README.md`.
