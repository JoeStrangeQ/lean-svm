/-
  Examples.SyscallRegression
  End-to-end LiteSVM regression for the PDA syscall intrinsics:
  1. `sol_try_find_program_address` (canonical bump search, 2 seeds)
  2. `sol_create_program_address` (re-derivation from 3 seeds incl. the found bump byte)
  3. `sol_get_rent_sysvar` + `getRentExemptMinimum` (live rent-exempt minimum)

  Instruction data: `[key:Pubkey]` (32 bytes, used as seed 2)

  Accounts:
    0. `[writable]` Output buffer account (128 bytes, owned by this program)
       - `[0..32]`  : `create_program_address(["pda", key, [bump]], program_id)`
       - `[32..64]` : `try_find_program_address(["pda", key], program_id).0`
       - `[64]`     : canonical bump
       - `[72..80]` : `Rent.lamports_per_byte_year`
       - `[80..88]` : `Rent.exemption_threshold` (raw `f64` bits)
       - `[88]`     : `Rent.burn_percent`
       - `[96..104]`: rent-exempt minimum for a 165-byte account
-/
import LeanSVM

open LeanSVM

namespace Examples.SyscallRegression

/-- Rent-exempt minimum `((128 + space) * lamportsPerByte) <<< thresholdLog2` for an
    exemption threshold of exactly `2 ^ thresholdLog2` years. -/
def rentExemptMinimumOf (lamportsPerByte thresholdLog2 space : UInt64) : UInt64 :=
  ((128 + space) * lamportsPerByte) <<< thresholdLog2

/-- Read the live Rent sysvar via `sol_get_rent_sysvar` and return the rent-exempt minimum for
    `space ≤ 10 MiB` bytes. Only thresholds `2^k`, `0 ≤ k ≤ 7`, are accepted (exact in `f64`);
    anything else fails with `unsupportedSysvar` rather than guessing. -/
@[noinline] def getRentExemptMinimum (space : UInt64) : SolanaM UInt64 := do
  SolanaM.require (space <= 10485760) Err.invalidArgument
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

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (outAcc, ix, progId) ← Input.parse1 input
  SolanaM.require (← AccountView.isWritable outAcc) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr outAcc) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen outAcc) == 128) Err.invalidAccountData
  SolanaM.require (ix.len == 32) Err.invalidInstructionData
  let d := AccountView.dataPtr outAcc
  -- 3 × 16B seed descriptors + 8B literal = 56 bytes
  let seeds ← stackAlloc 56
  let lit := seeds + 48
  storeU64 lit 0 0x616470 -- "pda"
  storeU64 seeds 0  lit
  storeU64 seeds 8  3
  storeU64 seeds 16 ix.ptr
  storeU64 seeds 24 32
  storeU64 seeds 32 (d + 64)
  storeU64 seeds 40 1
  -- 1. canonical bump search over ["pda", key]
  let rcFind ← tryFindProgramAddress seeds 2 progId (d + 32) (d + 64)
  SolanaM.require (rcFind == 0) Err.invalidSeeds
  -- 2. re-derive with ["pda", key, [bump]]
  let rcCreate ← createProgramAddress seeds 3 progId d
  SolanaM.require (rcCreate == 0) Err.invalidSeeds
  -- 3. Rent sysvar into a stack buffer (copied out), then the derived minimum
  let rent ← stackAlloc 24
  let rcRent ← getRent rent
  SolanaM.require (rcRent == 0) Err.unsupportedSysvar
  storeU64 d 72 (← loadU64 rent 0)
  storeU64 d 80 (← loadU64 rent 8)
  storeU8  d 88 (← loadU8 rent 16)
  let minBal ← getRentExemptMinimum 165
  storeU64 d 96 minBal

end Examples.SyscallRegression
