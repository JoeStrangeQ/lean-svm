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

(none yet)

## Dropped or false theorems

(none yet)

## Status

- Builds: `Steps`, `PdaModel`.
