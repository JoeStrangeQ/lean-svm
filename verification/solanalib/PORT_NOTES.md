# Port to upstream syscall models

Proofs moved from the old in-repo syscall models (commit `dae0618`) to upstream lean-svm's
`sysSha256`, `sysCreateProgramAddress`, `sysTryFindProgramAddress`, `sysGetRent` and CPI handler.

## Approach

- `HookVerif/PdaModel.lean` re-defines the old pointer-level names (`seedLensOk`, `pdaHash`,
  `findBump`, `isOnCurve`) on top of the upstream model and proves they agree with it
  (`decode_eq`, `findBump_eq_loop`, `sysTry_eq`). `isOnCurve h` is now `!Ed25519.isOffCurveBytes h`,
  a real decoder rather than an oracle field.
- `seedLensOk` now also requires a non-null pointer for every non-empty seed (upstream
  `decodeSignerSeedGroup`).
- Proofs must not let the kernel unfold `tryFindPda` (255 SHA-256 + Ed25519 runs): `generalize`
  the result before `cases`, never `split` on it.

## Statement changes

- `getRentExemptMinimum_mainnet_accepts` (Rent): new hypothesis `s.stackSp.toNat % 8 = 0`.
  Upstream `sysGetRent` aborts on a misaligned buffer. `getRentExemptMinimum_ok` and
  `getRentExemptMinimum_mainnet` keep their statements (an abort is not `ok`).
- Rent fields keep their names as abbreviations of `s.rent.*` (`PdaModel`), so statements
  mentioning `s.rentLamportsPerByte` / `s.rentExemptionThreshold` are unchanged.

- `seedLensOk_iff` (Pda): right side gains `seedPtrsOk s p n` (each non-empty seed has a
  non-null pointer), because upstream's seed decoder rejects such seeds. Callers only use the
  length half.
- `findBump_eq`, `tryFind_eq`, `createProgramAddress_eq`, `create_with_bump` (Pda): statements
  unchanged; `primsOf s` now carries the real Ed25519 test instead of an oracle field, and
  `seedLensOk` is the stricter upstream check.
- `SvmState.isOnCurve` is `@[irreducible]` (use `SvmState.isOnCurve_eq`), so no tactic or
  kernel check evaluates the curve decoder.

- `findPda_bind_ok` (ChecksPda): new hypothesis `out.toNat + 32 ≤ 2 ^ 64` (upstream writes the
  bump before the address; the old write order is recovered only without wrap-around). All
  callers pass concrete stack addresses.
- `findPda_bind_some` (ChecksPda): was an equation from `seedLensOk` + `findBump = some`; now an
  implication from a successful run (`... = .ok b T → f () ... = .ok b T`), because upstream
  also fails on null pointers/overlap that the old lemma did not see. `findPda_bind_run` gains
  the guard hypotheses (`out, bump, prog ≠ 0`, seed array non-null, no overlap, no wrap).
- `initSeeds_lensV`, `initSeeds_lensC`, `walletBuf_lens` (ChecksPda): new hypotheses `mk ≠ 0`
  (and `wk ≠ 0`): upstream rejects a non-empty seed with a null pointer. The handler proofs no
  longer use them; they take the seed check from the successful `findPda` instead
  (`findPda_bind_ok`), so `initialize_ok_pda`, `setWallet_ok_pda` and the frame theorems keep
  their statements.
- `wallet_core` (ChecksPda): new hypothesis `hok` (seed check of the wallet buffer), supplied by
  the successful `findPda`.
- `sha256_bind` (PdaRead): new hypothesis `vp.toNat % 8 = 0` (upstream alignment check).
- `memZeroBytes_apply`, `memCopyBytes_apply` (SysModelMem): same statements, new proofs for the
  closed-form upstream definitions.
- `lean_transfer` (SysModelLean): acceptance was `src.isWritable ∧ dst.isWritable ∧ funds ∧ no
  overflow`; now `transferAuth` (callee-side signer and writable flags from the meta table,
  `from` holds no data, `from` System-owned) `∧ funds ∧ no overflow`. Effects unchanged.
- `lean_allocate`: acceptance was `writable ∧ dataLen = 0 ∧ space ≤ 10240`; now
  `allocateAuth` (signer, writable, no data, System-owned) `∧ space ≤ 10240 ∧ tx budget
  (txDataAllocated + space ≤ 20 MiB)`. Effects unchanged.
- `lean_assign`: new hypothesis `memEq32 owner request = false` (upstream takes Agave's no-op
  path when the owner is unchanged); acceptance was `writable`, now `assignAuth` (signer,
  writable, System-owned, all-zero data). Effects unchanged.
- `lean_transfer_commit`, `lean_allocate_commit`, `lean_assign_commit`: were
  `commit mem inv r = r` for the old byte-mask writeback; now
  `r.1 = 0 → writeback mem r.2 inv = r.2` for upstream's per-account write windows
  (`cpiWriteWindowOf`). Upstream's separate per-transaction data-growth check is not covered.
- `sysInvokeSignedC_commit` replaced by `sysInvokeSignedC_reject` (a rejecting callee leaves the
  state unchanged); the old equation does not hold for the new commit (privilege check,
  growth budget, return data).
- `transfer_sim`, `allocate_sim`, `assign_sim` (SysModelSim): the preconditions
  `TransferPre`/`AllocatePre`/`AssignPre` (checks old lean-svm skipped) are replaced by field
  correspondences (`TransferFields`, `AllocFields`, `AssignFields`: signer/writable as the
  callee sees them, data length, System ownership, zeroed data). Upstream lean-svm now makes
  those checks itself, so the simulations no longer need them as assumptions.
  `allocate_sim` keeps a budget assumption on both sides (`AllocatePre` is now only Agave's
  budget; `hbud` is lean-svm's). `assign_sim` assumes the request changes the owner on both
  sides (`hne`, `hown`) instead of `w ≠ systemProgram`.

- `SysModelWitness`: witnesses now carry a `SolAccountMeta` table (upstream takes signer and
  writable flags from it). The divergences `div_*` ("lean-svm accepts, Solanalib rejects")
  are false upstream, because lean-svm now makes those checks; they become `rej_*` (both
  reject when the lean-svm request has the same field change). `div_assign_noop_readonly`
  becomes `agree_assign_noop_readonly` (both accept the no-op).

- `lean_allocate`, `lean_allocate_commit`, `allocate_sim`, `br_allocate_sim_req`: the data
  range bounds (`hdp`, `d2`, `d3`) use `space` bytes instead of 10240, so callers that only know
  the requested range can use them (`allocate_sim` already assumes `space ≤ 10240`, so there it
  is a weaker hypothesis).

- `cf_invoke_ok` (CfDefaultCpi): the state after the call is now `{ s with mem := commit,
  txDataAllocated, returnData, returnDataProgramId }` (upstream updates those too), given as an
  existential. `cfCommit` is upstream's write-window writeback. `cf_default_transfer`,
  `cf_default_allocate`, `cf_default_assign` add the range/disjointness hypotheses of the
  `SysModelLean` closed forms and also conclude that the commit keeps the whole proposal.
- `cf_default_assign`: on accept, either the owner already equals the request (upstream's no-op
  path, memory unchanged) or `acc` is writable and the owner bytes are copied. The writable
  conclusion holds only in the second case.
- `cf_assign_ok` (CfAssign): drops the conclusion `S.mem (pda + 2) ≠ 0` (account writable),
  false on the no-op path. No caller used it; `cf_alloc_ok` still gives it for the account.
- `allocate_gives_assignPre` (SysModelHook) → `allocate_gives_assign`: concludes the
  Solanalib-side facts `assign_sim` now reads (signer, System owner, zeroed data, owner ≠
  request) instead of the removed `AssignPre`. `control_assignPre_needs_zero` →
  `control_assign_needs_zero` (the zeroed-data fact fails without `Allocate`).

- Witness and control states (`CfWitnessSetWalletNew`, `ControlsPda`) set
  `callerProgramId := wProg`; `CpiSymWitness` sets the signer/writable record bytes of its
  accounts (upstream rejects privilege escalation before calling the callee).
- `ControlsPda`: the wrong-address accounts of `iStateBad` / `swStateBad` now sign themselves
  (record signer byte 1). Without that, upstream's CPI privilege check already rejects the
  no-address-check copies, so `control_initNoPda_ok` / `control_swNoPda_ok` would be false.
  `initBad_facts` / `swBad_facts` use the canonical bumps (251, 252).

## Rebase onto upstream main b972df5 (ghost CPI trace, key-resolved CPI accounts)

- `cf_invoke_ok` (CfDefaultCpi): the existential state after the call gained the new
  `cpiTrace := s.cpiTrace ++ [inv]` field; it now also states the counter exactly
  (`txDataAllocated := s.txDataAllocated + cpiTotalDataIncrease …`) and the 20 MiB bound
  without wrap, instead of leaving `txDataAllocated` existential. Stronger; the three callers
  only changed their `obtain` patterns.
- No other proof needed a change: the key-resolution change in upstream touches
  `LeanSVM.Verify` (callee-link lemmas), not the `Runtime` definitions these proofs unfold.

## Split into `HookCore` (lean-svm only) and `HookVerif` (Solanalib)

- 48 files moved unchanged (imports renamed) to `../core/HookCore`. 10 files were split by
  declaration: `Cpi`, `CpiSymBase`, `CpiSymSystem`, `CpiSymHandlers`, `Pda`, `Rent`,
  `ChecksPda`, `ChecksPdaInit`, `ChecksPdaWallet`, `Shift`. The Solanalib halves stay here
  under the same file names. Theorem names and the `HookVerif` namespace are unchanged.
- `memBytes`, `xKey`, `xSpecs` (Cpi), `signersOf` (CpiSymBase), `seedList` (Pda): type
  `Bytes` written as `List UInt8` (Solanalib's `Bytes` is that type). Same statements.
- New `leVal` and `readU64_leVal` (ReadBack): a copy of Solanalib's `leNat` and its lemma, so
  `ReadBack` does not need Solanalib. `readU64_of_bytes` and `readBytes8_eq_of_readU64` are
  stated with `leVal` instead of `leNat` (same definition, different name).
- `ExecFrame` no longer imports `BridgeExec` (unused); `ExecFrameSol` imports it directly.
- The `cpi_read` tactic macro moved to the Solanalib half of `CpiSymSystem` (it names
  `metaList` and `keyOf`, which are Solanalib-side).

## Data-growth counter (`txDataAllocated`)

New conjuncts at the end of these statements (stronger; callers only changed `obtain`
patterns):

- `cf_transfer_ok`, `cf_assign_ok`: `T.txDataAllocated = S.txDataAllocated`.
- `cf_alloc_ok`, `cf_allocAssign_ok`, `cf_createPda_ok`:
  `T.txDataAllocated = S.txDataAllocated + space ∧ S.txDataAllocated.toNat + space.toNat ≤ 20971520`.
- Shape lemmas `cf_transfer_shape`, `cf_alloc_shape`, `cf_assign_shape`: the buffer-writing
  prefix keeps `txDataAllocated`.

New theorems: `cpiTotalDataIncrease_zero`, `cpiTotalDataIncrease_alloc` (CfDefaultCpi),
`lean_allocate_growth`, `default_noGrowth_commit` (CfTxBudget).

Not covered: direct resizes (`resizeAccount` in `UpdateExtraAccountMetaList`, at most +70
bytes). lean-svm does not count them; Agave adds them to the same budget.

## Dropped or false theorems

- `NoFail.sha256` (StackFrame): false now; `sysSha256` aborts on bad arguments instead of
  returning `1`. Replaced by `ErrKeeps.sha256` (an abort leaves the state unchanged), which is all
  `StackOnly.sha256` needed. `StackOnly.sha256` keeps its statement.

## Other edits

- `MAX_PERMITTED_DATA_INCREASE` is now also defined by upstream lean-svm; files that meant
  Solanalib's constant now name it in full.

## Status

- Branch `hook-rebase-dec09`, rebased on upstream main `b972df5`.
- `cd verification/core && lake build HookCore HookCoreAudit`: passes; audit 820 declarations,
  only `propext`, `Classical.choice`, `Quot.sound`. Needs lean-svm only.
- `cd verification/solanalib && lake build HookVerif HookVerifAudit`: passes; audit 1,553
  declarations (both libraries), same three axioms.
- Witnesses (`WitnessInit`) use the canonical bumps (validation 251, config 255, wallet 252)
  and spell seeds as byte lists (`ascii` was too slow in the kernel).
- Hook binaries: default `build/transfer_hook.so` 16,640 B (unchanged); `--certify` build
  17,248 B. Both pass the LiteSVM suites, `run-raw-vm.sh` (10/10) and `run-corpus.sh 2000
  20261201 100` (Lean 1384 ok / 616 fail; solana-sbpf differs on the same 3 out-of-region
  inputs; model 100/100 same). See `../sbpf/README.md`.
