/-
  LeanSVM.PdaCPI
  Program Derived Address toolkit for PDAs whose seeds do not fit the fixed
  `[tag(4B), keySeed(32B), bump(1B)]` shape of `LeanSVM.CPI`:

  - **Seed arrays:** `n` 16-byte `SolSignerSeedC` `{addr, len}` descriptors, shared by
    `sol_try_find_program_address` (first `n` seeds), `sol_create_program_address` and
    `sol_invoke_signed_c` (the same `n` seeds plus the 1-byte bump as seed `n`).
  - **Canonical derivation:** `findPda` (`sol_try_find_program_address`) and `requirePda`
    (`sol_create_program_address` with a stored bump).
  - **Pre-funding-safe creation:** `createPdaAccount` = `Transfer` top-up + PDA-signed
    `Allocate` + PDA-signed `Assign` (never `CreateAccount`, which a 1-lamport donation bricks).
  - **Live rent:** `getRentExemptMinimum` via `sol_get_rent_sysvar`, with the pure
    `rentExemptMinimumOf` model and kernel-checked defaults.
  - **In-place realloc:** `resizeAccount` (ABI v1 `data_len` rewrite, zero-filled growth,
    `MAX_PERMITTED_DATA_INCREASE` bound).
-/
import LeanSVM.Types
import LeanSVM.Runtime
import LeanSVM.Input
import LeanSVM.CPI

namespace LeanSVM.PdaCPI

open LeanSVM.CPI

/-! ### Seed Arrays -/

/-- Store seed descriptor `i` (`{ptr, len}`) of the seed array at `arr`. -/
@[inline] def seedDesc (arr i ptr len : UInt64) : SolanaM Unit := do
  storeU64 arr (i * 16) ptr
  storeU64 arr (i * 16 + 8) len

/-- Write a 1-element `SolSignerSeedsC` `{arr, n}` at `sig` and return `sig`. -/
@[inline] def signerFor (sig arr n : UInt64) : SolanaM Ptr := do
  storeU64 sig 0 arr
  storeU64 sig 8 n
  return sig

/-- Canonical PDA of the `n` seeds at `arr` for `progId` via `sol_try_find_program_address`:
    writes the address to `outKey` and the bump byte to `outBump`. -/
@[noinline] def findPda (arr n progId outKey outBump : UInt64) : SolanaM Unit := do
  let rc ← tryFindProgramAddress arr n progId outKey outBump
  SolanaM.require (rc == 0) Err.invalidSeeds

/-- `true` iff `expected` is the canonical PDA of the `n` seeds at `arr` for `progId`. -/
@[noinline] def isCanonicalPda (expected arr n progId : UInt64) : SolanaM Bool := do
  -- 32B address + 8B bump
  let buf ← stackAlloc 40
  findPda arr n progId buf (buf + 32)
  pubkeyEq buf expected

/-- `SystemProgram::Allocate` (opcode 8u32) for `pdaAcc`, signed by the seeds in `signersPtr`
    (a 1-element `SolSignerSeedsC` array). -/
@[noinline] def systemAllocateWithSeeds (sysProg pdaAcc : AccountView) (space : UInt64)
    (signersPtr : Ptr) : SolanaM Unit := do
  -- 40B ix + 16B meta + 56B info + 16B data = 128 bytes
  let buf ← stackAlloc 128
  let metas := buf + 40
  let infos := buf + 56
  let data  := buf + 112
  storeU32 data 0 8
  storeU64 data 4 space
  writeMeta metas pdaAcc 1 1
  writeAccountInfo infos pdaAcc
  writeInstruction buf (AccountView.keyPtr sysProg) metas 1 data 12
  let rc ← sysInvokeSignedC buf infos 1 signersPtr 1
  SolanaM.require (rc == 0) rc

/-- `SystemProgram::Assign` (opcode 1u32) of `pdaAcc` to `newOwnerKeyPtr`, signed by the seeds
    in `signersPtr`. -/
@[noinline] def systemAssignWithSeeds (sysProg pdaAcc : AccountView) (newOwnerKeyPtr : Ptr)
    (signersPtr : Ptr) : SolanaM Unit := do
  -- 40B ix + 16B meta + 56B info + 40B data = 152 bytes
  let buf ← stackAlloc 152
  let metas := buf + 40
  let infos := buf + 56
  let data  := buf + 112
  storeU32 data 0 1
  pubkeyCopy (data + 4) newOwnerKeyPtr
  writeMeta metas pdaAcc 1 1
  writeAccountInfo infos pdaAcc
  writeInstruction buf (AccountView.keyPtr sysProg) metas 1 data 36
  let rc ← sysInvokeSignedC buf infos 1 signersPtr 1
  SolanaM.require (rc == 0) rc

/-- Create a program-owned PDA without `CreateAccount`, so a pre-funded address cannot block it:
    top up to `rentLamports` from `payer` (signer), then `Allocate` + `Assign` signed by
    `signersPtr`. Fails if `pdaAcc` already has data or a non-System owner. -/
@[noinline] def createPdaAccount (sysProg payer pdaAcc : AccountView) (space rentLamports : UInt64)
    (ownerKeyPtr signersPtr : Ptr) : SolanaM Unit := do
  let cur ← AccountView.lamports pdaAcc
  if cur < rentLamports then
    systemTransfer sysProg payer pdaAcc (rentLamports - cur)
  systemAllocateWithSeeds sysProg pdaAcc space signersPtr
  systemAssignWithSeeds sysProg pdaAcc ownerKeyPtr signersPtr

/-- Rent-exempt minimum `((128 + space) * lamportsPerByte) <<< thresholdLog2` for an
    exemption threshold of exactly `2 ^ thresholdLog2` years (pure model of
    `Rent::minimum_balance`; exact because multiplying by a power of two is exact in `f64`). -/
def rentExemptMinimumOf (lamportsPerByte thresholdLog2 space : UInt64) : UInt64 :=
  ((128 + space) * lamportsPerByte) <<< thresholdLog2

/-- SIMD-0194 default `Rent` (`6960` lamports per byte, threshold `1.0`). -/
def rentExemptMinimum (space : UInt64) : UInt64 :=
  rentExemptMinimumOf 6960 0 space

/-- Resize `acc` (owned by the running program) to `newLen` bytes in place by rewriting the
    ABI v1 `data_len` header: growth is zero-filled and bounded by `MAX_PERMITTED_DATA_INCREASE`
    over the instruction's original length. Rent top-up / refund is the caller's job. -/
@[noinline] def resizeAccount (acc : AccountView) (newLen : UInt64) : SolanaM Unit := do
  let orig := (← rawLoadU32 (acc + ABI.accOrigDataLenOffset)).toUInt64
  SolanaM.require (newLen <= orig + ABI.maxPermittedDataIncrease) Err.invalidRealloc
  let cur ← AccountView.dataLen acc
  if newLen > cur then memset (AccountView.dataPtr acc + cur) 0 (newLen - cur)
  rawStoreU64 (acc + ABI.accDataLenOffset) newLen

/-- Largest account size `getRentExemptMinimum` accepts (Solana `MAX_PERMITTED_DATA_LENGTH`). -/
abbrev MAX_ACCOUNT_SPACE : UInt64 := 10485760

/-- Read the live Rent sysvar via `sol_get_rent_sysvar` and return the rent-exempt minimum for
    `space` bytes. Supports thresholds that are exact powers of two `2^k`, `0 ≤ k ≤ 7` (every
    cluster value to date); anything else fails with `unsupportedSysvar` rather than guessing.
    Overflow-free: `space ≤ 10 MiB` and `lamports_per_byte < 2^32` keep the result `< 2^63`. -/
@[noinline] def getRentExemptMinimum (space : UInt64) : SolanaM UInt64 := do
  SolanaM.require (space <= MAX_ACCOUNT_SPACE) Err.invalidArgument
  let buf ← stackAlloc 24
  let rc ← getRent buf
  SolanaM.require (rc == 0) Err.unsupportedSysvar
  let lpby ← loadU64 buf 0
  let thr  ← loadU64 buf 8
  SolanaM.require (lpby < 0x100000000) Err.unsupportedSysvar
  -- f64 2^k: zero sign + zero fraction, biased exponent 1023 + k
  SolanaM.require ((thr &&& 0x800FFFFFFFFFFFFF) == 0) Err.unsupportedSysvar
  let exp := thr >>> 52
  SolanaM.require (exp >= 1023 && exp <= 1030) Err.unsupportedSysvar
  return rentExemptMinimumOf lpby (exp - 1023) space

/-- **THEOREM (`rentExemptMinimum_spec`)**: the SIMD-0194 default is exactly
    `(128 + space) * 6960`, with no wraparound for any account up to 1 GB. -/
theorem rentExemptMinimum_spec (space : UInt64) (h : space.toNat ≤ 1_000_000_000) :
    (rentExemptMinimum space).toNat = (128 + space.toNat) * 6960 := by
  unfold rentExemptMinimum rentExemptMinimumOf
  have hsh : ∀ x : UInt64, x <<< (0 : UInt64) = x := by
    intro x; apply UInt64.toNat_inj.mp; simp
  rw [hsh]
  have h128 : (128 : UInt64).toNat = 128 := rfl
  have h6960 : (6960 : UInt64).toNat = 6960 := rfl
  rw [UInt64.toNat_mul, UInt64.toNat_add, h128, h6960]
  have e1 : (128 + space.toNat) % 2 ^ 64 = 128 + space.toNat := Nat.mod_eq_of_lt (by omega)
  rw [e1]
  exact Nat.mod_eq_of_lt (by omega)

/-- **THEOREM (`rentExemptMinimumOf_pre_simd0194`)**: the pre-SIMD-0194 rent
    (`3480` lamports per byte-year, threshold `2.0 = 2^1`) gives the same minimum. -/
theorem rentExemptMinimumOf_pre_simd0194 (space : UInt64) :
    rentExemptMinimumOf 3480 1 space = rentExemptMinimum space := by
  unfold rentExemptMinimum rentExemptMinimumOf
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_shiftLeft, UInt64.toNat_mul, UInt64.toNat_add, Nat.shiftLeft_eq]
  have h1 : (1 : UInt64).toNat % 64 = 1 := rfl
  have h0 : (0 : UInt64).toNat % 64 = 0 := rfl
  have a : (128 : UInt64).toNat = 128 := rfl
  have b : (3480 : UInt64).toNat = 3480 := rfl
  have c : (6960 : UInt64).toNat = 6960 := rfl
  rw [h1, h0, a, b, c]
  omega

end LeanSVM.PdaCPI
