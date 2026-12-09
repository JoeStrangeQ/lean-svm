# The compiled hook against Solanalib's sBPF model

Checks that `build/transfer_hook.so` (SBPF v3, 16,640 bytes, sha256 `0c56ee6c…383a`) does what
the Lean source says. Solanalib's `Solanalib.SBPF` model covers sBPF v1/v2 only, so this project
adds a small SBPF v3 layer and runs the real bytes. This is evidence, not a proof that the
compiler is correct.

## Commands

```sh
cd verification/sbpf
lake build                                          # HookSbpf theorems + hook-sbpf-check
.lake/build/bin/hook-sbpf-check ../../build/transfer_hook.so
RUSTUP_TOOLCHAIN=1.97.1 ./run-raw-vm.sh             # three-way run, needs ../solanalib built
HOOK_SO=build/transfer_hook.cert.so ./run-raw-vm.sh # same, on the --certify binary
```

`HOOK_SO` (a path from the repo root) selects the binary for `run-raw-vm.sh`, `run-corpus.sh`
and the LiteSVM suites (`svm-runner`).

`run-raw-vm.sh` builds `hook-sbpf-diff` (Lean) and `raw-vm` (Rust, solana-sbpf 0.23,
`--offline`, private target dir), then runs both on every input.

## The v3 layer (`HookSbpf/V3.lean`)

Solanalib's `step` runs every instruction except three, which follow solana-sbpf 0.23
(`interpreter.rs`, `SBPFVersion::V3`):

- `call` src=1: internal call to `pc + 1 + imm`, fixed 4 KiB frames, at most 64 frames;
- `call` src=0: static syscall by murmur3 hash;
- `exit`: return to the saved frame, or end at depth 0.

Frames are a plain list. This sidesteps Solanalib's frame defect (below).

Proven (`decide`, kernel):

| Name | Statement |
| --- | --- |
| `relCall_v3` | the relative call returns 42 (Solanalib alone: 0) |
| `seqCalls_70_v3`, `seqCalls_200_v3` | 70 / 200 sequential calls return 7 (Solanalib alone faults) |
| `selfCall_depth` | unbounded recursion faults at the 64th nested call, like `CallDepthExceeded` |

## Three-way run (evidence)

Ten inputs, covering all five instructions: the kernel witnesses of `../solanalib`
(`Witness`, `WitnessChecks`, `WitnessInit`) and one buffer made by Solanalib's own `serialize`
(`WitnessSol.sBytes`). For each input, three runs:

1. `hook-sbpf-diff`: the `.so` in Solanalib's sBPF model + the v3 layer;
2. the Lean source, `Examples.TransferHook.entrypoint`, with lean-svm's semantics;
3. `raw-vm`: the `.so` in solana-sbpf 0.23, the VM inside LiteSVM 0.18.

Compared: exit code and every byte of the input region after the run.

| Input | Exit code | Instructions | Result |
| --- | --- | --- | --- |
| Execute shape 0, allowed | 0 | 655 | same in all three |
| Execute shape 0, paused | 0x7444 | 650 | same |
| Execute shape 1, limit on, allowed (writes the running total) | 0 | 953 | same |
| Execute shape 1, over cap | 0x7444 | 932 | same |
| SetConfig, signed | 0 | 182 | same |
| SetConfig, not signed | 0x800000000 | 122 | same |
| Execute, Solanalib `serialize` buffer | 0 | 655 | same |
| Initialize, shape 0 | 0 | 1312 | same |
| SetWallet, creates the entry | 0 | 770 | same |
| UpdateExtraAccountMetaList, shape 0 | 0 | 554 | same |

The instruction counts of runs 1 and 3 are equal too.

Syscalls are modelled the same way on all three sides (lean-svm's meaning): `sol_sha256`,
`sol_memset_`, `sol_get_rent_sysvar` (6960 per byte, threshold 1.0), `sol_try_find_program_address`
(bumps 255 down to 1 with the real Ed25519 off-curve test), and `sol_invoke_signed_c` as
lean-svm's privilege check (PDA signers checked against the program id) followed by a callee
that accepts and changes nothing. So the run checks the hook's own code and the privileges it
asks for, not what the System program does.

## Generated corpus (evidence)

`./run-corpus.sh [N] [SEED] [M]` makes N mutated copies of the ten inputs (1 to 4 bytes set to
0, 1 or a random value), runs each in the Lean source and in solana-sbpf 0.23, and the first M
also in Solanalib's model + v3 layer. Run with N = 2000, seed 20261201, M = 100 (reproduced
on 2026-12-09, for both binaries, with `RUSTUP_TOOLCHAIN=1.97.1 ./run-corpus.sh 2000 20261201 100`; the script
exits 1 because of the 3 differences below):

- Lean: 1384 succeed, 616 fail (all five instructions, both list shapes).
- solana-sbpf vs Lean: 1997 agree on exit code and every input byte; 3 differ.
- The 3 differences: a mutated data length moves the account cursor outside the input region.
  solana-sbpf aborts (`AccessViolation`), while lean-svm's memory is total (unmapped bytes read
  as 0) and the Lean run returns an error code. Both reject the transaction, but the model does
  not express the abort. Agave serializes consistent lengths, so this input cannot reach the
  program; still, it is a limit of the lean-svm memory model.
- Solanalib model + v3 layer vs Lean on the first 100: all 100 agree (none of the 3 above is among them).

## Certified binary

`lake exe lean-svm build Examples.TransferHook Examples.TransferHook.entrypoint -o
build/transfer_hook.cert.so --certify` builds the hook through upstream's
`compileEntrypointCertified`.

| | Default | `--certify` |
| --- | --- | --- |
| Size | 16,640 B | 17,248 B |
| sha256 | `0c56ee6c…67383a` | `e6122322…bd23707` |
| LiteSVM suites, Lean vs Rust (6,113 tx) | pass | pass |
| `run-raw-vm.sh` | 10/10 same | 10/10 same |
| `run-corpus.sh 2000 20261201 100` | 1384 ok / 616 fail; 3 differ (above) | same, same 3 |
| CU: Initialize / SetWallet | 15,637 / 5,682 | 15,673 / 5,703 |
| CU: Execute shape 0 / 1 | 822 / 1,105 | 863 / 1,162 |
| CU: Token-2022 transfer, 2 cases | 13,583 / 22,264 | 13,624 / 22,322 |

Full hashes: default `0c56ee6c00beb0849b3529adaa693f2821bf60a0971d37ca0dea2a70dd67383a`,
certified `e6122322eb3b79aa9f2215586150d63b197a2119f3f2090968ea6996ebd23707`. The certified
binary has 2,114 instructions, 34 helpers and 66 spill slots; its raw-VM runs take 3 to 7%
more instructions (no peephole pass).

What `--certify` checks, for this program, on every build:

- `certifyLoweredProg`: the lowered IR keeps upstream's structure and ABI rules.
- `validateOptProgram`: each optimizer step (405 here) keeps the meaning of the IR.
- `validateProgramRefinement`: register allocation and code generation keep it.
- It skips the peephole pass, so the shipped bytes are the checked ones.

Each checker has a soundness theorem upstream. The checks themselves run in the compiled
`lean-svm` program, not in the kernel.

What stays trusted:

- Lowering (`Lower.lean`) from the `SolanaM` source to the IR. Nothing links the source
  proofs in `../core` and `../solanalib` to the IR.
- The native run of the checkers, and the ELF writer (`emitElf`); the ELF is not loaded and
  verified in the kernel for the hook.
- The hypotheses of upstream's refinement theorems: syscall handlers refine their IR meaning
  (not proven upstream for CPI, SHA-256, PDA, rent, memset), spills are safe, and every load
  and store translates (memory safety is assumed, not derived).
- The theorems relate runs that halt in the IR; they do not prove the program halts.

## What this does not show

- It is not a proof for all inputs. A full proof would link the Lean source to the bytes:
  lowering, the syscall and memory hypotheses above, and a source-level proof that every
  access is in a mapped region. Upstream did this end to end for `Examples.CertifiedCounter`
  (115 instructions, no syscalls, no spills). For the hook (2,114 instructions, 34 helpers,
  66 spills, CPIs) it is not attempted.
- Fault-freedom (no access outside mapped regions) is not proven. Upstream takes memory safety
  as a hypothesis; proving it here needs, for all five handlers, that every load and store
  stays in the input region or stack, also on failing paths. The frame theorems cover writes
  of successful runs only.
- Real CPIs are not part of the run (see above). LiteSVM covers them end to end in
  `scripts/build-and-test.sh`, on its own scenarios, not on these bytes.
- The v3 layer reuses Solanalib's ALU, load and store semantics (`.v1` mode). They agree with
  solana-sbpf on these runs; that is the only check of them here.

## Where Solanalib's sBPF model diverges from v3 (`HookSbpf/Divergence.lean`, proven)

| Name | Statement |
| --- | --- |
| `relCall_v1`, `relCall_v2`, `relCall_not_v3` | relative calls are read as absolute |
| `absCall_v2` | with an absolute target the same program returns 42 |
| `syscall_faults_v1/v2`, `no_syscalls` | static syscalls fault; the registry is empty |
| `seqCalls_10` | 10 sequential calls return 7 |
| `seqCalls_70_faults` | 70 sequential calls fault (should return 7) |

Other gaps: no `v3` in `SBPFV`; `verifyInstr .v2` rejects the hook's `lddw` and `mul`; no ELF
loader or input region (this project extracts `.text` and builds the memory).

## Defect found in Solanalib

Call frames run out after 64 calls in total, not 64 nested calls. `pushFrame` writes the frame
with `List.set` at index `callDepth` (`Interpreter.lean:290`); `evalExit` removes the list's last
element on each return (`Interpreter.lean:337`). The list starts with 64 entries
(`State.lean:89`), so after 64 returns it is empty, `set` does nothing, and the next return pops
`emptyFrame` (pc 0, r6–r10 = 0). Repro: `seqCalls_70_faults`. A fix is to keep the list on
return (`callFrames := ss.callFrames` in `evalExit`); the v3 layer avoids the issue instead, and
`seqCalls_70_v3` shows the expected result. Solanalib itself is not patched.
