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

## Dropped or false theorems

- `NoFail.sha256` (StackFrame): false now; `sysSha256` aborts on bad arguments instead of
  returning `1`. Replaced by `ErrKeeps.sha256` (an abort leaves the state unchanged), which is all
  `StackOnly.sha256` needed. `StackOnly.sha256` keeps its statement.

## Other edits

- `MAX_PERMITTED_DATA_INCREASE` is now also defined by upstream lean-svm; files that meant
  Solanalib's constant now name it in full.

## Status

- Builds: `Steps`, `PdaModel`, `Rent`, `StackFrame`, `Bridge`, `Pda`.
