# `lean-svm` — Native Lean 4 → Solana sBPF v3 Optimizing Compiler Toolchain

> **⚠️ Educational & Research Purposes Only — Not Audited for Production Use**
>
> This software, compiler toolchain, formal proofs, and example programs are provided **strictly for educational and research purposes**. They have **not** undergone an independent third-party security audit and are **not** intended for production deployment or custody of real user funds. Formal proofs cover only the explicitly stated models and properties and do not guarantee the absence of bugs in unmodeled runtime boundaries, compiler passes, or downstream integrations. Use at your own risk — provided **"AS IS"** without warranty of any kind under the [Apache License 2.0](LICENSE).

`lean-svm` is a **native, zero-dependency Lean 4 to Solana SVM (sBPF) compiler toolchain** that compiles formally verified Lean 4 programs **directly from Lean's monomorphic LCNF IR into minimal Solana sBPF ELF64 (`.so`) bytecode** — with **zero heap allocations**, **no C runtime**, **no LLVM**, and **no external Lean dependencies**.

Write Solana on-chain programs in Lean 4, prove critical invariants (lamport conservation, constant-product $k' \ge k$, LTV solvency, monotonic Dutch price decay, overflow rejection) directly in Lean 4's kernel with zero `sorry` and zero custom axioms, and compile the exact same definitions directly to sBPF binaries that **beat hand-rolled `#![no_std]` Rust (`rustc` + LLVM 22 `-O3`)** on both `.so` object size and Compute Units (CUs).

---

## Benchmarks (Verified on Real LiteSVM `0.18.2` / sBPF v3)

### Head-to-Head: `lean-svm` (Lean 4, sBPF v3) vs Hand-Rolled `#![no_std]` Rust (Solana `rustc 1.95` / LLVM 22 `-O3 -C lto=fat -C strip=symbols`)

All Rust baselines are zero-dependency `#![no_std]` raw-pointer programs (leaner than Anchor and Pinocchio), compiled with Solana platform-tools `v1.58`, and executed on identical transactions in `litesvm`.

*† `TransferHook` row: `execute` alone (list shape 0 / shape 1 with every rule on). Its Rust twin ([`benchmarks/rust-transfer-hook`](benchmarks/rust-transfer-hook/src/lib.rs)) was compiled with platform-tools `v1.57` (`v1.58` unavailable on the measuring machine) and is differential-tested against the Lean build on **6,102** identical transactions (identical outcomes, error codes, and account bytes).*

| Program | LeanSVM `.so` | Rust `-O3` `.so` | Size Advantage | LeanSVM CUs | Rust `-O3` CUs | Heap |
|---|---:|---:|---:|---:|---:|---:|
| **Noop** | **352 B** | 1,136 B | **3.23× smaller** | **2 CU** | 2 CU | 0 B |
| **Counter** (init / inc / add, owner+size hardened) | **1,256 B** | 1,696 B | **1.35× smaller** | **45 / 50 / 52 CU** | 27 / 32 / 37 CU | 0 B |
| **Vault** (3 accs + owner+alias+32B eq + `sol_log_`) | **1,952 B** | 2,304 B | **1.18× smaller** | **195 CU** | 177 CU | 0 B |
| **DutchAuction** (Token-2022 NFT + Clock + CPI + pinned IDs) | **7,832 B** | 12,984 B | **1.66× smaller** | **3,367 / 4,743 CU** | 3,167 / 4,806 CU | 0 B |
| **TransferHook** (Token-2022 hook: 5 ixs, PDAs, lists, rent, CPI)† | **16,416 B** | 16,592 B | **1.01× smaller** | **812 / 1,092 CU** | 687 / 986 CU | 0 B |

### Full Formally Verified DeFi & NFT Protocol Suite (SPL Token + SPL Token-2022 on LiteSVM)

| Program | Instructions | `.text` | Stack | Heap | `.so` Size | LiteSVM CUs | Formal Lean 4 Proofs |
|---|---:|---:|---:|---:|---:|---|---|
| [`Examples.Noop`](Examples/Noop.lean) | 2 | 16 B | 0 B | 0 B | **352 B** | 2 | `noop_always_succeeds` |
| [`Examples.Counter`](Examples/Counter.lean) | 115 | 920 B | 0 B | 0 B | **1,256 B** | 45 / 50 / 52 | `counter_increment_adds_one`, `counter_increment_overflow_rejected`, `counter_rejects_wrong_owner` |
| [`Examples.Vault`](Examples/Vault.lean) | 181 | 1,448 B | 0 B | 0 B | **1,952 B** | 195 | `vault_transfer_conserves_lamports`, `vault_rejects_insufficient_funds` |
| [`Examples.HashCheck`](Examples/HashCheck.lean) | 100 | 800 B | 56 B | 0 B | **1,304 B** | 413 | `sol_sha256` + `sol_get_clock_sysvar` + `sol_log_` |
| [`Examples.Amm`](Examples/Amm.lean) (SPL + Token-2022) | 1,350 | 10,800 B | 384 B | 0 B | **11,136 B** | init 292, addLiq 4,761, swap 4,761, remLiq 4,779 | `amm_swap_preserves_k`, `amm_swap_never_drains_reserve` |
| [`Examples.Lending`](Examples/Lending.lean) (SPL + Token-2022) | 1,414 | 11,312 B | 384 B | 0 B | **11,648 B** | init 463, dep 1,812, bor 3,569, liq 5,084, rep 3,443 | `lending_repay_monotone`, `lending_healthy_cannot_be_liquidated`, `lending_initObligation_zero_inits_dirty_mem` |
| [`Examples.DutchAuction`](Examples/DutchAuction.lean) (Token-2022 NFT) | 937 | 7,496 B | 384 B | 0 B | **7,832 B** | create 3,367, buyNow 4,743 | `dutchPrice_bounded`, `dutchPrice_monotone` |
| [`Examples.BondingCurve`](Examples/BondingCurve.lean) (Token-2022 Mint/Burn) | 991 | 7,928 B | 304 B | 0 B | **8,264 B** | init 227, buy 5,032, sell 3,837 | `curve_buy_preserves_k`, `curve_sell_bounded_by_reserve` |
| [`Examples.TransferHook`](Examples/TransferHook.lean) (Token-2022 Transfer Hook) | 2,010 | 16,080 B | 488 B | 0 B | **16,416 B** | init 15,637, update 2,062 / 829, setConfig 182, setWallet 5,682, execute 812 / 1,092 | `policy_paused_denies`, `policy_over_cap_denies`, `policy_limit_bounded`, `applyPolicy_ok_allows`, `writeValidationList_shape1_exact`, `writeConfig_zero_inits_dirty_mem` |
| [`Examples.HookedTransfer`](Examples/HookedTransfer.lean) (Hooked Token-2022 CPI) | 389 | 3,112 B | 976 B | 0 B | **3,448 B** | 24,027 (incl. Token-2022 + hook) | `LeanSVM.TransferHook` (`tokenTransferCheckedWithExtras`) |

*(Note: For CPI programs, ~1,200–4,200 CUs of the transaction total come from the SPL Token / Token-2022 / System Program CPI executions themselves; LeanSVM program compute overhead is typically only ~100–400 CUs. `TransferHook` `execute` is the hook alone (list shape 0 / shape 1 with every rule on); a full Token-2022 `TransferChecked` through the hook costs **13,573 / 22,251 CU**, almost all of it Token-2022's own extra-account PDA resolution.)*

---

## Compiler Architecture

```
Lean 4 Source (.lean) + Kernel-Checked Proofs (Prop)
   │
   ▼  Lean 4 Elaborator & Kernel (erases all proofs, types, universes)
Lean 4 Monomorphic LCNF (`Lean.Compiler.LCNF.monoExt`)
   │
   ▼  LeanSVM.Compiler.Lower
      • Zero-cost erasure of `SvmState` ghost tokens, `Unit`, `Prop`
      • Scalar Replacement of Aggregates (SROA) for structs & slices
      • Unboxed `SvmStep` / `Option` / `Bool` / enums (0 heap objects)
      • Join-point continuation inlining (O(N) code size)
      • Tail-recursive functions → zero-call CFG loops
      • Call-site-count smart auto-outlining into 1-CU sBPF `call` functions
      • Automatic stack argument-packing for `> 5`-arg outlined helpers (up to 12 scalar params)
      • Reusable per-function out-pointer & arg-pack stack slots + high-water-mark frame reuse
   │
   ▼  LeanSVM.Compiler.Optimize (fixed-point SSA pipeline)
      • Copy & constant block-parameter propagation
      • SSA unsigned interval range analysis (`VRange`: safe `ALU32 → ALU64` promotion, redundant low-bit mask elimination, range-proven comparison/branch folding)
      • Constant folding & power-of-2 strength reduction (`mul/div/mod` → `lsh/rsh/and`)
      • Immediate operand folding (`binImm`, `storeImm` → `stdw`/`stw`/`sth`/`stb`) and constant-length `sol_memset_` inline expansion (`≤ 5` stores / `≤ 40 B`)
      • Address-offset & direct `r10` stack load/store folding (`[r10 - off]`)
      • Compare-and-branch fusion & operand flipping (`1 <= r` → `r >= 1`)
      • Local pure-ALU CSE, load-CSE, store-to-load forwarding, DCE, and interprocedural dead-helper elimination (`removeDeadHelpers`)
      • Constant-return AND variable-return exit-block tail-merging (eliminates hot-path error spills!)
      • Balanced O(log2 N) binary-search switch dispatch (`switchDispatchPass`)
      • Formally verified constant-edge & dispatch jump threading (`jumpThreadPass`) with strict SSA unique-def & live-param safety guards
   │
   ▼  LeanSVM.Compiler.RegAlloc
      • Loop-aware RPO block ordering + natural loop 10× use weighting
      • SSA constant rematerialization (`Loc.imm`, zero register pressure / zero spills)
      • Exact iterative backward `liveIn`/`liveOut` CFG liveness
      • Coalescing linear-scan allocator over sBPF `r0..r9` (`r6..r9` callee-saved across calls)
      • Lifetime-verified spill-slot recycling (0 stack bytes when no spills or stack buffers)
   │
   ▼  LeanSVM.Compiler.Validate (formally verified Translation Validator)
      • Mandatory post-optimize strict-SSA unique-def + CFG/call-target/shift-immediate check (`checkProgramCFG`, `checkFuncSSA`)
      • Mandatory post-RegAlloc allocation & live-range interference certificate (`checkAllocCert`)
      • Mandatory post-Peephole sBPF v3 legality verifier (`checkSbpfProgram` — forbids `SUB64_IMM`/`SUB32_IMM`, verifies all jump/call/stack bounds)
      • Certifies frame bounds (`≤ 4096 B`), spill-slot disjointness from user `stackAlloc` buffers,
        `r5` scratch safety, callee-saved call preservation, and pairwise live-range non-interference
   │
   ▼  LeanSVM.Compiler.CodeGen + LeanSVM.SBPF.Peephole
      • Commutative 2-address operand swapping (1 insn instead of 3)
      • Cycle-safe parallel register/stack edge moves + zero-cost no-op edge elision
      • Basic-block register value tracking (`bbValueTrackPass` across constants & stack slots)
      • Branch-over-jump inversion, jump-to-exit forwarding, `mov+ldx` folding, `lddw` shrinking
   │
   ▼  LeanSVM.SBPF.ELF
      • Direct sBPF v3 ELF64 `.so` linker & serializer (`e_flags = 3`, static syscalls, 0 relocations)
      • Zero-copy contiguous RO sections (`Section::Borrowed`); dynamic tables omitted when unused
      • Pure, timestamp-free, bit-for-bit reproducible ELF emission (`compileEntrypoint_deterministic` + CI `cmp -s`/`sha256sum` verification)
```

---

## Project Layout

- [`LeanSVM/Types.lean`](LeanSVM/Types.lean) — Zero-copy `Ptr`, `AccountView`, `ByteSlice`, `Err`, and Solana ABI v1 offsets
- [`LeanSVM/Sha256.lean`](LeanSVM/Sha256.lean) — Pure, zero-dependency FIPS 180-4 SHA-256 with kernel-checked NIST test vectors (`""`, `"abc"`, 56B multi-block)
- [`LeanSVM/Runtime.lean`](LeanSVM/Runtime.lean) — Pure functional `SvmState` verification model + `@[noinline]` hardware/syscall intrinsics (exact `sol_memcmp_`, full 40B `sol_get_clock_sysvar`, byte-exact `sol_sha256`, `sol_create_program_address` / `sol_try_find_program_address` (with an Ed25519 on-curve oracle), `sol_get_rent_sysvar`, and Agave write-protected `sol_invoke_signed_c` with built-in SPL Token / Token-2022 / System Program CPI handler + universal frame & mutation proofs)
- [`LeanSVM/Input.lean`](LeanSVM/Input.lean) — Demand-driven zero-copy account cursor, inline/auto-outlined 32-byte `pubkeyEq`/`pubkeyCopy`, checked arithmetic
- [`LeanSVM/Math.lean`](LeanSVM/Math.lean) — Overflow-safe 128-bit `mulDiv64` / `mulDiv64Ceil` (fast 64-bit path + shared 128-bit fallback) & Newton `isqrt64`, with kernel-checked exact 128-bit arithmetic + memory-frame specs (`mul128_split_exact`, `div128Loop_exact`, `mulDiv64_ok_spec`, `mulDiv64Ceil_ok_spec`)
- [`LeanSVM/CPI.lean`](LeanSVM/CPI.lean) — Zero-heap stack-allocated `sol_invoke_signed_c` CPIs for **SPL Token**, **SPL Token-2022** (`TransferChecked`, `MintTo`, `Burn`, `InitializeAccount3`), PDA signing, and `SystemProgram` (`Transfer`, PDA-signed `Allocate`, PDA-signed `Assign`), plus formally verified canonical program-ID pinning (`checkSystemProg`, `checkTokenProg`, `checkTokenOr2022Prog`) and dirty-memory zero-initialization (`zeroWords`, `zeroWords_exact`)
- [`LeanSVM/PdaCPI.lean`](LeanSVM/PdaCPI.lean) — Arbitrary-seed PDA toolkit: shared seed arrays for `sol_try_find_program_address` / `sol_create_program_address` / `sol_invoke_signed_c`, canonical `findPda`, pre-funding-immune `createPdaAccount` (`Transfer` + PDA-signed `Allocate` + `Assign`), live `getRentExemptMinimum` (`sol_get_rent_sysvar`, exact for any `2^k` threshold, kernel-checked SIMD-0194 default), and in-place `resizeAccount`
- [`LeanSVM/TransferHook.lean`](LeanSVM/TransferHook.lean) — **Token-2022 Transfer Hook Toolkit** (see below): kernel-checked `spl-transfer-hook-interface` discriminators, byte-exact `ExtraAccountMetaList` TLV writer, bounded TLV extension walk + `transferring` gate, `sol_sha256` PDA binding, and `TransferChecked` CPI forwarding up to 8 extra accounts
- [`LeanSVM/SBPF/`](LeanSVM/SBPF/) — Native sBPF v3 ISA encoder, Murmur3-32 hasher, disassembler, peephole & value-tracking optimizer, and ELF64 `.so` linker
- [`LeanSVM/Compiler/`](LeanSVM/Compiler/) — `IR`, `Lower`, `Optimize`, `RegAlloc`, **`Validate`**, `CodeGen`, `Driver`, **`Proofs`**, and **`LowerProofs`** (0 `sorry`, 0 custom axioms, strictly zero external deps)
- [`.agents/skills/svm-security-testing/SKILL.md`](.agents/skills/svm-security-testing/SKILL.md) — Reusable agent & developer security skill covering common SVM vulnerabilities (same-tx account revival, dirty-buffer init, owner/size/discriminator checks, spoofed `noop.so` CPIs, SPL/lamport self-transfer aliasing, share-pool inflation, and LiteSVM + `SvmState.mem` proof patterns)

---

## Formal Compiler Soundness (`LeanSVM/Compiler/Proofs.lean`)

The production compiler passes (`Lower`, `CodeGen`, `RegAlloc`, `Validate`, `Optimize`, `Peephole`, `Driver`, `ELF`, and `ISA`) are directly machine-checked against a formal small-step **sBPF v3 (SIMD-0174)** machine semantics in [`LeanSVM/Compiler/Proofs.lean`](LeanSVM/Compiler/Proofs.lean) (**107 public theorems**, **171 incl. private lemmas**, **0 `sorry`**, **0 custom axioms**, plus 16 syscall/CPI/memory-model theorems in [`LeanSVM/Runtime.lean`](LeanSVM/Runtime.lean), 9 CPI pinning/zero-init theorems in [`LeanSVM/CPI.lean`](LeanSVM/CPI.lean), 4 exact 128-bit math theorems in [`LeanSVM/Math.lean`](LeanSVM/Math.lean), and 4 FIPS 180-4 SHA-256 theorems in [`LeanSVM/Sha256.lean`](LeanSVM/Sha256.lean)):

- **Bit-for-Bit Reproducible Builds & Exact sBPF v3 ELF Header Validity:** **`compileEntrypoint_deterministic`** proves that the pure compilation pipeline (`Optimize` → `Validate` → `RegAlloc` → `CodeGen` → `Peephole` → `ELF`) emits byte-for-byte identical `.so` images for identical inputs, verified end-to-end across independent CLI invocations via `cmp -s` + `sha256sum` in [`scripts/build-and-test.sh`](scripts/build-and-test.sh); **`pushEhdr_sbpf_v3_header_exact`** proves production `SBPF.pushEhdr` emits exact `\x7fELF`, `ELFCLASS64 (2)`, `ELFDATA2LSB (1)`, `ET_DYN (3)`, `EM_BPF (247)`, and **`e_flags = 3` (`SBPFVersion::V3`)**.
- **Certified Translation Validator & End-to-End RegAlloc → CodeGen Bridges:** **`checkProgramCFG_sound`**, **`checkFuncSSA_sound`** (enforces strict SSA unique-definition across params, block params, and statement defs), **`checkSbpfProgram_forbids_subImm`** (guarantees zero `SUB64_IMM`/`SUB32_IMM` in validated binaries), **`locWellFormed_sound`**, **`locsConflict_false_sound`**, **`vregLocValid_sound`**, **`stmtDstValid_sound`**, **`checkStmtsBackward_sound`**, **`checkAllocCert_stack_frame_sound`**, **`checkAllocCert_bridges_emitStmt_binOp`**, **`checkAllocCert_bridges_emitStmt_binImm`**, **`checkAllocCert_bridges_emitStmt_mov_neg64_constImm`**, and **`checkAllocCert_bridges_emitStmt_load_and_stack`** (proves that every `checkAllocCert = true` certificate directly discharges `CodeGen` register-validity, scratch-disjointness, and live-after non-interference across ALU/imm/mov/neg/const/load/stack statements — removing `RegAlloc` from the TCB!).
- **Dominator Tree & Terminator Soundness:** **`idom_strictDom_irreflexive_and_acyclic`** (proves Cooper–Harvey–Kennedy RPO `strictlyDominates` is strictly decreasing, irreflexive, and antisymmetric — ruling out alias cycles) and **`codegen_ret_and_branch_sound`** (proves `CodeGen` `.ret`, `.brCmp`, and `.brCmpImm` terminator emission across normal and fallthrough-inverted layouts).
- **True sBPF v3 (SIMD-0174) ISA Soundness & Trap Preservation:** **`sbpf_opcodes_disjoint`** (proves all ALU/LDX/STX/ST_IMM/NEG64 opcodes pairwise distinct on sBPF v3, ruling out the `0x87` collision), **`neg64_v3_sound`** (`NEG64 (0x87)`, SIMD-0377), **`subImm_to_addImm_sound`** & **`sub32_binOp_to_add32_imm_sound`** (normalizing `subImm` to `addImm (-imm)` under true sBPF v3 `imm - dst` semantics), **`BinOp.evalConst_sound`**, **`binOp32_to_binImm_sound`**, **`BinOp.maskShiftImm_sound`**, and **`divMod_hasSideEffect_sound`** (DCE preserves division/modulo-by-zero traps).
- **Exact Solana sBPF `ALU32` Sign-Extension Semantics:** `signExt32U32_toUInt32`, **`evalAlu32SBPF_fixup`** (models real Agave sBPF v3 sign-extension on `add32`/`sub32`/`mul32` and proves the emitted `mov32 d, d` fixup restores exact zero-extended Lean `UInt32` semantics across every `emitStmt` binOp/binImm path).
- **Memory & Stack Disjointness:** `loadBytes_storeBytes_b8_same`, `loadBytes_storeBytes_b1_same`, `loadBytes_storeBytes_b8_nonOverlapping_stack` (proves non-overlapping 8-byte stack-slot invalidation in `bbValueTrackPass`).
- **ISA Encoding & Constant Materialization:** **`pushRawInsn_roundtrip`** (bit-for-bit 8-byte binary encoding/decoding inverse on production `SBPF.pushRawInsn`), `fitsInt32_signExt32`, `fitsUInt32_zeroExt32`, `emitConst64_sound`, `JmpCond.invert_sound`, `CmpOp.toJmpCond_sound`, `CmpOp.invert_sound`, `CmpOp.flip_sound`, `BinOp.isCommutative_sound`.
- **Lowering Fallibility Analysis (Closes Transitive Error-Elision Bugs):** **`mayFailCheck_sound`**, **`mayFailCheck_unknown_failSafe`** (proves transitive `codeMayFail` soundness across arbitrary helper call chains and fail-safe rejection of unknown/external callees).
- **Optimizer, CFG Transform, Interval Range Analysis, Inline `memset` & Dead-Helper Soundness:** `log2IfPow2_spec`, `mul64_pow2_eq_lsh64`, `div64_pow2_eq_rsh64`, `mod64_pow2_eq_and64`, `posInt32_imm_ext_eq`, `opt_algebraic_identities`, `add64_combine_imm_sound`, **`switchDispatch_bst_sound`**, **`jumpThread_constEdge_sound`**, **`jumpThread_jmpInline_sound`**, **`cfgCleanup_forward_sound`**, **`VRange.join_sound`**, **`VRange.forMemSize_sound`**, **`VRange.evalBinOp_sound`**, **`VRange.evalBinImm_sound`**, **`VRange.canPromoteAlu32_sound`**, **`VRange.canPromoteAlu32_imm_sound`**, **`VRange.lowBitMask_noop_sound`**, **`VRange.evalCmp?_sound`**, **`planMemsetStores_sound`**, and **`removeDeadHelpers_sound`**.
- **Peephole & Basic-Block Value Tracking Soundness:** `shrinkInsn_sound`, `peephole_mov_ldx_sound`, `peephole_mov_swap_drop_sound`, `peephole_stx_ldx_b8_same_sound`, `peephole_stx_ldx_b8_diff_sound`, `peephole_add64_combine_sound`, **`peephole_exit_fusion_sound`**, **`peephole_branch_over_jump_sound`**, **`peephole_ja_exit_and_fallthrough_sound`**, **`bbValueTrack_sound`**, **`overwritesRegWithoutReading_sound`**, **`peephole_fallible_ret_check_sound`**, **`peephole_dead_mov_sound`**, **`peephole_mov32_copy_narrow_sound`**, and **`peephole_redundant_mov32_elim_sound`**.
- **CodeGen Soundness, Cycle-Safe Moves & Zero-Clobber Frame Conditions:** `loadVReg_sound`, `storeVReg_sound`, `emitSingleLocMove_sound`, **`emitParallelLocMoves_regSwap_sound`**, **`emitParallelLocMoves_stackSwap_sound`** (cycle-breaking 2-register and 2-stack-slot swaps directly on production `CodeGen.emitParallelLocMoves`), **`emitStmt_cmp_sound`**, **`emitStmt_binOp_sound`** (all 21 64/32-bit ops with direct `dst` scratch loading across all reg/stack/imm combinations), `emitStmt_binImm_sound`, `emitStmt_constImm_sound`, `emitStmt_mov_sound`, `emitStmt_neg64_sound`, `emitStmt_load_sound`, `emitStmt_store_sound`, `emitStmt_storeImm_sound`, `emitStmt_loadStack_sound`, `emitStmt_storeStack_sound`, `emitStmt_storeStackImm_sound`, `emitStmt_stackAddr_sound`.
- **RegAlloc Scratch Safety:** `funcUsesScratchR5_complete` (proves `r5` is reserved whenever any `.binOp`, `.cmp`, `.store`, or `.brCmp` reloads a `.stack` or rematerialized `.imm` operand into `r5`).
- **LCNF Lowering, SROA, Arithmetic Primitives & Whole-Program CFG Refinement ([`LeanSVM/Compiler/LowerProofs.lean`](LeanSVM/Compiler/LowerProofs.lean)):**
  - Formal small-step `SbfIR` operational semantics (`IRState`, `evalIRStmt`, `evalIRTerm`, `evalIRBlock`, `evalIRStep`, `evalIRSteps`).
  - `ValLayout` & SROA soundness (`unpackValFromRegs_succeeds`, `unpackListFromRegs_succeeds`, `unpackListFromRegs_field_disjoint_slices`, `packValToLayout_width_exact`, `packValToLayout_erased_rejects_live`, `valToReg_rejects_tagged_payload`, `stripRedArg_sound`, `hardwareIntrinsicRuntimeArity_complete` across all 18 `@[noinline]` intrinsics, `tryLowerPrimitive_redArg_rejects_dropped_param`).
  - Bit-exact scalar primitive lowering proofs directly on production `Lower.lean`: `lowerBinScalar_sound`, `lowerBinScalar_lean_widths_exact` (`UInt8`/`UInt16`/`UInt32`/`UInt64`), `lowerSaturatingSub_sound` (exact `Nat.sub` / zero underflow wrap), `lowerDivModScalar_64_sound` & `lowerDivModScalar_32_sound` (Lean 4 total `x/0 = 0`, `x%0 = x` with 32-bit masking), and `lowerCmpScalar_sound` (all 10 comparison ops).
  - Whole-program CFG translation validation & block-by-block refinement (`validateIrFunc_sound`, `evalIRStmt_refines_emitStmt`, `evalIRStmts_refines_emitStmtList`, `validateBlockCodegen_sound`, **`validateCfgRefinement_sound`**).
- [`Examples/`](Examples/) — 10 formally verified Solana programs (`Noop`, `Counter`, `Vault`, `HashCheck`, `Amm`, `Lending`, `DutchAuction`, `BondingCurve`, `TransferHook`, `HookedTransfer`)
- [`svm-runner/`](svm-runner/) — Minimal-dependency LiteSVM (`0.18.2` / Agave `4.x`, sBPF v3) end-to-end test & Rust comparison benchmark runner
- [`benchmarks/`](benchmarks/) — Zero-dep `#![no_std]` hand-rolled Rust baseline programs

---

## Token-2022 Transfer Hook Toolkit (`LeanSVM/TransferHook.lean` + `Examples/TransferHook.lean`)

A complete, general-purpose **SPL Token-2022 transfer hook** written in Lean 4 — every transfer of a hooked mint CPIs into a **pure, kernel-checked `policy`** that you can swap for your own rule — verified byte-for-byte against the **official `spl-tlv-account-resolution` / `spl-transfer-hook-interface` crates**, the **official off-chain resolver**, a real **`solana-test-validator` 4.4.2 + `spl-token` CLI 5.7.1**, and real Token-2022 in LiteSVM (zero mocks):

- **Interface-Exact Wire Format:** **`execute_disc_spec`**, **`init_disc_spec`**, **`update_disc_spec`** (SHA-256 discriminators computed by the pure `LeanSVM.Sha256` in the kernel), **`encodeMetaList_length`**, **`packSeeds_length`**, and the `SvmState.mem` theorems **`writeValidationList_shape0_exact`** / **`writeValidationList_shape1_exact`** (from ARBITRARY dirty memory, the runtime writer emits exactly the interface bytes); `svm-runner` additionally asserts every on-chain list `==` `ExtraAccountMetaList::init` for every shape the program can write.
- **Swappable Pure Policy:** pause, per-transfer cap, sender / receiver **allowlists & blocklists** (per-wallet entry PDAs resolved by Token-2022 through `AccountData` seeds on the token accounts' owner field — no size limit), and a **per-wallet cumulative send limit** kept in writable hook state: **`policy_paused_denies`**, **`policy_over_cap_denies`**, **`policy_sender_allowlist`**, **`policy_sender_blocklist`**, **`policy_receiver_allowlist`**, **`policy_receiver_blocklist`**, **`policy_limit_bounded`** (allowed ⇒ `sent + amount ≤ walletCap` over ℕ, so the write-back never wraps), **`policy_allows_iff`**, **`policy_off_ignores_lists`**, and the handler-tail theorems **`applyPolicy_ok_allows`** / **`applyPolicy_denied`** (`Execute`'s final step returns `ok` only when `policy = true`; a denial writes nothing).
- **Canonical PDAs & Live Rent (new intrinsics):** `InitializeExtraAccountMetaList` derives **canonical** bumps on-chain with `sol_try_find_program_address` (no caller-supplied bumps), creates PDAs pre-funding-immune, and sizes rent from `sol_get_rent_sysvar` (**`rentExemptMinimum_spec`**, **`rentExemptMinimumOf_pre_simd0194`**); `Execute` re-binds the validation PDA with one `sol_sha256` against the stored canonical bump — **812 CU vs 2,135 CU** with `sol_create_program_address`.
- **Full Interface Coverage:** `UpdateExtraAccountMetaList` grows / shrinks the validation account in place (`resizeAccount`, rent top-up / refund) between the 1-meta and 3-meta shapes; **`writeConfig_zero_inits_dirty_mem`** proves config init leaves no dirty byte behind.
- **Lean vs. Hand-Rolled Rust Differential:** an independently written `#![no_std]` Rust twin ([`benchmarks/rust-transfer-hook`](benchmarks/rust-transfer-hook/src/lib.rs), same instructions, layouts, error codes and policy) runs every hook scenario and fuzz case below on identical inputs — **6,102 transactions, 0 divergences** in success/failure, error code, or resulting account bytes.
- **Adversarial Testing:** 3,000 forced-flag `Execute` + 300 real transfers differential-tested against a Rust mirror of `policy` (fixed seed), **127** forged-account substitutions across every slot of all 6 instruction shapes, 2,500 malformed-TLV mutations with **0 VM aborts** (it found and fixed a zero-length-extension over-read), plus TransferFee (`transfer_checked_with_fee`), Metadata, PermanentDelegate, DefaultAccountState, ImmutableOwner, delegate, 2-of-3 multisig, self-transfer (Token-2022 skips the hook), two-mint isolation, and frozen (all-zero authority) configs.

---

## Quick Start

```bash
# 1. Build SDK, compiler, and verify all Lean 4 formal proofs
lake build

# 2. Compile any Lean 4 entrypoint directly to a Solana sBPF v3 .so binary
lake exe lean-svm build Examples.Amm Examples.Amm.entrypoint -o build/amm.so

# Optional flags:
#   --dump-ir      Print raw and optimized SbfIR
#   --dump-asm     Print generated sBPF v3 assembly

# 3. Run full build + compile + LiteSVM verification & head-to-head Rust benchmarks
./scripts/build-and-test.sh

# 4. Optional: drive the transfer hook with the official `spl-token` CLI on `solana-test-validator`
./scripts/hook-e2e.sh
```

---

## Consensus Equivalence to `asymmetric-research/lean-svm` (`equiv-asymmetric-svm/`)

To keep core `lean-svm` strictly zero-dependency, the machine-checked equivalence suite against [`asymmetric-research/lean-svm`](https://github.com/asymmetric-research/lean-svm) (rev `61170a60b7ce`, Firedancer/Agave consensus sBPF v3 + SVM runtime specification) lives in the standalone sub-package [`equiv-asymmetric-svm/`](equiv-asymmetric-svm/):

- [`EquivAsymmetricSvm/SbpfV3EncodingEquiv.lean`](equiv-asymmetric-svm/EquivAsymmetricSvm/SbpfV3EncodingEquiv.lean) — bit-exact `pushRawInsn` → `Svm.RawInstr.ofWord` → `Svm.decode .v3` roundtrip across all `LeanSVM.SBPF.Insn` variants, plus exact Murmur3-32 syscall hash equality (`hashSyscallName = Svm.symbolKey`) across all 23 Solana syscalls.
- [`EquivAsymmetricSvm/CompilerSemEquiv.lean`](equiv-asymmetric-svm/EquivAsymmetricSvm/CompilerSemEquiv.lean) — bridges `LeanSVM.Compiler.Proofs` (`evalAlu64`, `evalAlu32SBPF`, `evalJmpCond`, `execInsn`, `execStraight`, `emitConst64`) and all control-flow instructions (`ja`, `jccReg`, `jccImm`, `callSyscall`, `exit`) directly to `Svm.aluEval .v3`, `Svm.Cond.eval`, `Svm.step`, and `Svm.run`.
- [`EquivAsymmetricSvm/RuntimeAndElfEquiv.lean`](equiv-asymmetric-svm/EquivAsymmetricSvm/RuntimeAndElfEquiv.lean) — `pushEhdr` ↔ `Svm.Elf.Ehdr.read` (`v3` / SIMD-0189), static verifier acceptance under `Svm.verifyInstr` across all valid emitted sBPF v3 instructions, and bit-exact `LeanSVM` ↔ `Svm.Memory` load/store agreement.
- [`EquivAsymmetricSvm/BountyEndToEndTransfer.lean`](equiv-asymmetric-svm/EquivAsymmetricSvm/BountyEndToEndTransfer.lean) — transfers `LeanSVM` `SvmState` safety/conservation/authorization invariants onto `Svm.run`, `Svm.Conformance.observe`, and multi-transaction `Svm.SlotBank` traces (`Svm.SlotBank.commit_conserves`, `Svm.SlotBank.failed_txn_preserves_program`, `Svm.run_exit_keeps`).
- [`EquivAsymmetricSvm/LowerAndCfgEquiv.lean`](equiv-asymmetric-svm/EquivAsymmetricSvm/LowerAndCfgEquiv.lean) — bridges `LeanSVM.Compiler.LowerProofs` (`IRState`, `evalIRStep`, `evalIRSteps`, `validateCfgRefinement`) directly into `asymmetric-research/lean-svm`'s `Svm.step`, `Svm.run`, and `CompiledProgramRefines` (`execMachBlock_refines_svm_v3`, `lowered_ir_block_step_refines_svm_v3`, **`lowered_ir_func_refines_asymmetric_svm_run`**, `lowered_ir_builds_compiled_program_refines`, **`lowered_ir_preserves_bounty_inv`**).

```bash
cd equiv-asymmetric-svm && lake build
```

---

## License & Disclaimer

Licensed under the [Apache License, Version 2.0](LICENSE).

This repository is experimental and provided **for educational and research purposes only**. Do not deploy compiled binaries or example programs to mainnet with real funds without thorough independent auditing and end-to-end verification.
