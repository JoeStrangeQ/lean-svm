/-
  LeanSVM.PdaCPI
  System Program CPIs signed by a caller-built `SolSignerSeedsC` array, for PDAs whose seeds
  do not fit the fixed `[tag(4B), keySeed(32B), bump(1B)]` shape of `LeanSVM.CPI`.

  `sol_invoke_signed_c` itself re-derives the PDA from the given seeds and fails unless it
  matches the signing account, so a caller-supplied bump cannot forge a signature.

  Seed buffer layout written by `writeSigner3` (64 bytes):
    [0..48)  3 × `SolSignerSeedC` `{addr, len}` : `[literal, key(32B), bump(1B)]`
    [48..64) 1 × `SolSignerSeedsC` `{seeds_addr, 3}`
-/
import LeanSVM.Types
import LeanSVM.Runtime
import LeanSVM.Input
import LeanSVM.CPI

namespace LeanSVM.PdaCPI

open LeanSVM.CPI

/-- Size of the buffer `writeSigner3` fills. -/
abbrev SIGNER3_SIZE : UInt64 := 64

/-- Fill `sbuf` with a 3-seed signer `[literal(litLen B), key(32B), bump(1B)]` and return the
    pointer to the 1-element `SolSignerSeedsC` array. `bumpPtr` points to the 1-byte bump. -/
@[inline] def writeSigner3 (sbuf litPtr litLen keyPtr bumpPtr : Ptr) : SolanaM Ptr := do
  storeU64 sbuf 0  litPtr
  storeU64 sbuf 8  litLen
  storeU64 sbuf 16 keyPtr
  storeU64 sbuf 24 32
  storeU64 sbuf 32 bumpPtr
  storeU64 sbuf 40 1
  storeU64 sbuf 48 sbuf
  storeU64 sbuf 56 3
  return sbuf + 48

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

/-- Rent-exempt minimum balance under the default `Rent` sysvar
    (`3480` lamports per byte-year, `2` years, `128` bytes of account overhead). -/
def rentExemptMinimum (space : UInt64) : UInt64 :=
  (128 + space) * 6960

theorem rentExemptMinimum_spec (space : UInt64) (h : space.toNat ≤ 1_000_000_000) :
    (rentExemptMinimum space).toNat = (128 + space.toNat) * 3480 * 2 := by
  unfold rentExemptMinimum
  have h128 : (128 : UInt64).toNat = 128 := rfl
  have h6960 : (6960 : UInt64).toNat = 6960 := rfl
  rw [UInt64.toNat_mul, UInt64.toNat_add, h128, h6960]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

end LeanSVM.PdaCPI
