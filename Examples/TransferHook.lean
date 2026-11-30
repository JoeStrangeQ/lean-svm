/-
  Examples.TransferHook
  General-purpose SPL Token-2022 transfer hook written in Lean 4, with a swappable pure policy.

  Every Token-2022 transfer of a mint whose `TransferHook` extension points at this program CPIs
  into `Execute`. The program reads a per-mint config PDA (resolved by Token-2022 from the
  validation account) and asks `policy` whether to allow the transfer. The built-in policy is a
  pause switch plus a max-amount-per-transfer cap, both settable by the config authority.
  To write your own rule, replace `policy` (and its theorems); nothing else needs to change.

  PDAs (seeds hashed with this program ID):
    validation : ["extra-account-metas", mint]  (interface-defined; holds the extra-account list)
    config     : ["config", mint]

  Validation account (51 bytes): `ExtraAccountMetaList` with one entry, the config PDA
    (kind 1, seeds `[Literal "config", AccountKey 1]`, read-only).

  Config account (80 bytes):
    [0..4)   magic      : u32 = "THCF"
    [4]      configBump : u8
    [5]      paused     : u8  (0 = live, nonzero = paused)
    [6]      listBump   : u8  (bump of the validation PDA)
    [7]      reserved   : u8
    [8..40)  mint       : Pubkey
    [40..72) authority  : Pubkey (all-zero = config frozen forever)
    [72..80) maxAmount  : u64 (per-transfer cap; `u64::MAX` = no cap)

  Instructions (8-byte discriminators):
    InitializeExtraAccountMetaList (interface disc), data
        [disc, listBump:u8, configBump:u8, paused:u8, maxAmount:u64, authority:Pubkey] (51 B)
      Accounts (6): [validation(W), mint, mintAuthority(S), systemProgram, config(W), payer(W,S)]
      The first four accounts follow the interface; the payload is program-specific.
    SetConfig (`sha256("lean-svm-transfer-hook:set-config")[..8]`), data
        [disc, paused:u8, maxAmount:u64, newAuthority:Pubkey] (49 B)
      Accounts (2): [config(W), authority(S)]
    Execute (interface disc), data [disc, amount:u64]
      Accounts (6): [source, mint, destination, owner/delegate, validation, config]
-/
import LeanSVM

open LeanSVM
open LeanSVM.CPI
open LeanSVM.PdaCPI
open LeanSVM.TransferHook

namespace Examples.TransferHook

/-! ### Policy (pure; swap this for your own rule) -/

/-- A 32-byte public key as four little-endian words, so policies can compare keys purely. -/
structure Key where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  w3 : UInt64

/-- The part of the config account the policy sees. -/
structure PolicyConfig where
  paused    : Bool
  maxAmount : UInt64

/-- The built-in rule: allow iff not paused and `amount ≤ maxAmount`.
    Owners are passed so a replacement rule can use them (allowlists, blocklists, ...). -/
@[inline] def policy (cfg : PolicyConfig) (amount : UInt64) (_srcOwner _dstOwner : Key) : Bool :=
  !cfg.paused && amount ≤ cfg.maxAmount

/-! ### Layout -/

abbrev CONFIG_MAGIC : UInt32 := 0x46434854 -- "THCF" LE
abbrev SET_CONFIG_DISC : UInt64 := 0xafd3d82e0fc1c198

private abbrev offMagic      : UInt64 := 0
private abbrev offConfigBump : UInt64 := 4
private abbrev offPaused     : UInt64 := 5
private abbrev offListBump   : UInt64 := 6
private abbrev offMint       : UInt64 := 8
private abbrev offAuthority  : UInt64 := 40
private abbrev offMaxAmount  : UInt64 := 72
abbrev CONFIG_SIZE : UInt64 := 80

/-- One extra account: the config PDA. -/
abbrev META_COUNT : UInt32 := 1
abbrev LIST_SIZE  : UInt64 := 51

/-- `"config"` as a LE word (6 bytes). -/
abbrev CONFIG_SEED_W : UInt64 := 0x6769666e6f63
abbrev CONFIG_SEED_LEN : UInt64 := 6

/-- Custom error: the policy denied the transfer. -/
abbrev errTransferDenied : UInt64 := 0x7444 -- Custom(29764)

/-! ### Account checks -/

/-- Config account owned by this program, exact size, live magic. -/
@[noinline] def checkConfig (config : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr config) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen config) == CONFIG_SIZE) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU32 config offMagic) == CONFIG_MAGIC) Err.invalidAccountData

/-- Write the one-entry validation list: config PDA `["config", mint]`, read-only. -/
@[noinline] def writeValidationList (d : Ptr) : SolanaM Unit := do
  writeMetaListHeader d META_COUNT
  let e := metaEntry d 0
  writeMetaSeeded e 0 0
  let cfg := e + 1
  seedLiteralHeader cfg 0 6
  storeU32 cfg 2 0x666e6f63 -- "conf"
  storeU16 cfg 6 0x6769     -- "ig"
  seedAccountKey cfg 8 1

/-- Re-init guard: `acc` must still be an empty System-owned account. -/
@[noinline] def requireEmptySystemAccount (acc : AccountView) : SolanaM Unit := do
  let o := AccountView.ownerPtr acc
  let w := (← loadU64 o 0) ||| (← loadU64 o 8) ||| (← loadU64 o 16) ||| (← loadU64 o 24)
  SolanaM.require (w == 0) Err.accountAlreadyInitialized
  SolanaM.require ((← AccountView.dataLen acc) == 0) Err.accountAlreadyInitialized

/-! ### Handlers -/

@[noinline] def handleInitialize (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64) :
    SolanaM Unit := do
  SolanaM.require (n >= 6) Err.notEnoughAccountKeys
  SolanaM.require (ixLen >= 51) Err.invalidInstructionData
  let validation := a0
  let mint     ← AccountView.nextCursor validation
  let mintAuth ← AccountView.nextCursor mint
  let sysProg  ← AccountView.nextCursor mintAuth
  let config   ← AccountView.nextCursor sysProg
  let payerRaw ← AccountView.nextCursor config
  AccountView.requireNonDup validation
  AccountView.requireNonDup mint
  AccountView.requireNonDup mintAuth
  AccountView.requireNonDup sysProg
  AccountView.requireNonDup config
  -- the payer is often the mint authority itself (account index 2)
  let payer ← AccountView.resolveDup payerRaw 2 mintAuth
  checkSystemProg sysProg
  SolanaM.require (← AccountView.isSigner payer) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable payer) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable validation) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable config) Err.invalidAccountData
  requireHookedMint mint progId
  requireMintAuthority mint mintAuth
  -- re-init guard: both PDAs must still be empty System accounts
  requireEmptySystemAccount validation
  requireEmptySystemAccount config
  let paused ← loadU8 ixPtr 10
  SolanaM.require (paused <= 1) Err.invalidArgument
  let maxAmount ← loadU64 ixPtr 11
  let mintKey := AccountView.keyPtr mint
  -- 24B validation seed + 8B config seed + 2 × 64B signer bufs = 160 bytes
  let sbuf ← stackAlloc 160
  let litV := sbuf
  let litC := sbuf + 24
  writeValidationSeed litV
  storeU64 litC 0 CONFIG_SEED_W
  let signV ← writeSigner3 (sbuf + 32) litV VALIDATION_SEED_LEN mintKey (ixPtr + 8)
  let signC ← writeSigner3 (sbuf + 96) litC CONFIG_SEED_LEN mintKey (ixPtr + 9)
  -- validation list (invoke_signed proves validation == PDA(["extra-account-metas", mint, listBump]))
  createPdaAccount sysProg payer validation LIST_SIZE (rentExemptMinimum LIST_SIZE) progId signV
  writeValidationList (AccountView.dataPtr validation)
  -- config (invoke_signed proves config == PDA(["config", mint, configBump]))
  createPdaAccount sysProg payer config CONFIG_SIZE (rentExemptMinimum CONFIG_SIZE) progId signC
  let d := AccountView.dataPtr config
  zeroWords d 0 (CONFIG_SIZE >>> 3)
  storeU32 d offMagic CONFIG_MAGIC
  storeU8  d offConfigBump (← loadU8 ixPtr 9)
  storeU8  d offPaused paused
  storeU8  d offListBump (← loadU8 ixPtr 8)
  pubkeyCopy (d + offMint) mintKey
  pubkeyCopy (d + offAuthority) (ixPtr + 19)
  storeU64 d offMaxAmount maxAmount

@[noinline] def handleSetConfig (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64) :
    SolanaM Unit := do
  SolanaM.require (n >= 2) Err.notEnoughAccountKeys
  SolanaM.require (ixLen >= 49) Err.invalidInstructionData
  let config := a0
  let authority ← AccountView.nextCursor config
  AccountView.requireNonDup config
  AccountView.requireNonDup authority Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable config) Err.invalidAccountData
  checkConfig config progId
  SolanaM.require (← AccountView.isSigner authority) Err.missingRequiredSignature
  SolanaM.require (← pubkeyEq (AccountView.dataPtr config + offAuthority) (AccountView.keyPtr authority))
    Err.missingRequiredSignature
  let paused ← loadU8 ixPtr 8
  SolanaM.require (paused <= 1) Err.invalidArgument
  let maxAmount ← loadU64 ixPtr 9
  AccountView.writeDataU8 config offPaused paused
  AccountView.writeDataU64 config offMaxAmount maxAmount
  pubkeyCopy (AccountView.dataPtr config + offAuthority) (ixPtr + 17)

/-- Load the 32-byte key at `p` as a `Key`. -/
@[inline] def loadKey (p : Ptr) : SolanaM Key := do
  return { w0 := (← loadU64 p 0), w1 := (← loadU64 p 8), w2 := (← loadU64 p 16), w3 := (← loadU64 p 24) }

@[noinline] def handleExecute (a0 : AccountView) (n : UInt64) (progId : Ptr) (ix : LeanSVM.ByteSlice) :
    SolanaM Unit := do
  SolanaM.require (n >= 6) Err.notEnoughAccountKeys
  let amount ← parseExecuteAmount ix
  let source     := a0
  let mint       ← AccountView.nextCursor source
  let dest       ← AccountView.nextCursor mint
  let authority  ← AccountView.nextCursor dest
  let validation ← AccountView.nextCursor authority
  let config     ← AccountView.nextCursor validation
  AccountView.requireNonDup source HookErr.incorrectAccount
  AccountView.requireNonDup mint HookErr.incorrectAccount
  AccountView.requireNonDup dest HookErr.incorrectAccount
  AccountView.requireNonDup validation HookErr.incorrectAccount
  AccountView.requireNonDup config HookErr.incorrectAccount
  let mintKey := AccountView.keyPtr mint
  -- token accounts of this mint, both mid-transfer (blocks direct calls)
  requireTokenAccountOfMint source mintKey
  requireTokenAccountOfMint dest mintKey
  requireTransferring source
  requireTransferring dest
  -- config: ours, bound to this mint
  checkConfig config progId
  SolanaM.require (← pubkeyEq (AccountView.dataPtr config + offMint) mintKey) HookErr.incorrectAccount
  -- validation: ours, an Execute list, and exactly PDA(["extra-account-metas", mint, listBump])
  checkMetaList validation progId LIST_SIZE
  let lit ← stackAlloc 24
  writeValidationSeed lit
  SolanaM.require (← pdaMatches3 (AccountView.keyPtr validation) lit VALIDATION_SEED_LEN mintKey
    (AccountView.dataPtr config + offListBump) progId) HookErr.incorrectAccount
  -- policy
  let cfg : PolicyConfig := {
    paused := (← AccountView.readDataU8 config offPaused) != 0,
    maxAmount := (← AccountView.readDataU64 config offMaxAmount) }
  let srcOwner ← loadKey (AccountView.dataPtr source + Token2022.accOwnerOffset)
  let dstOwner ← loadKey (AccountView.dataPtr dest + Token2022.accOwnerOffset)
  SolanaM.require (policy cfg amount srcOwner dstOwner) errTransferDenied

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (n, a0, ix, progId) ← Input.parseIxOnly input
  SolanaM.require (ix.len >= 8) Err.invalidInstructionData
  let disc ← loadU64 ix.ptr 0
  if disc == EXECUTE_DISC then
    handleExecute a0 n progId ix
  else if disc == SET_CONFIG_DISC then
    handleSetConfig a0 n progId ix.ptr ix.len
  else if disc == INIT_EXTRA_METAS_DISC then
    handleInitialize a0 n progId ix.ptr ix.len
  else
    SolanaM.fail Err.invalidInstructionData

/-! ### Formal Verification Theorems (Kernel-Checked, 0 `sorry`) -/

/-- Paused ⇒ every transfer is denied, whatever the amount or parties. -/
theorem policy_paused_denies (cfg : PolicyConfig) (amount : UInt64) (src dst : Key)
    (h : cfg.paused = true) : policy cfg amount src dst = false := by
  simp [policy, h]

/-- Amount over the cap ⇒ denied. -/
theorem policy_over_cap_denies (cfg : PolicyConfig) (amount : UInt64) (src dst : Key)
    (h : cfg.maxAmount < amount) : policy cfg amount src dst = false := by
  have : ¬ amount ≤ cfg.maxAmount := fun hle => absurd h (UInt64.not_lt.mpr hle)
  simp [policy, this]

/-- Allowed ⇒ not paused and within the cap (exact characterisation). -/
theorem policy_allows_iff (cfg : PolicyConfig) (amount : UInt64) (src dst : Key) :
    policy cfg amount src dst = true ↔ cfg.paused = false ∧ amount ≤ cfg.maxAmount := by
  simp [policy]

/-- A cap of `u64::MAX` never limits an unpaused config. -/
theorem policy_uncapped_allows (amount : UInt64) (src dst : Key) :
    policy { paused := false, maxAmount := 0xFFFFFFFFFFFFFFFF } amount src dst = true := by
  simp only [policy, Bool.not_false, Bool.true_and, decide_eq_true_eq]
  exact UInt64.le_iff_toNat_le.mpr (by have := amount.toNat_lt; simp; omega)

set_option maxRecDepth 40000 in
/-- `SET_CONFIG_DISC = sha256("lean-svm-transfer-hook:set-config")[..8]`, distinct from the interface ones. -/
theorem set_config_disc_spec :
    discOf "lean-svm-transfer-hook:set-config" = SET_CONFIG_DISC ∧
    SET_CONFIG_DISC ≠ EXECUTE_DISC ∧ SET_CONFIG_DISC ≠ INIT_EXTRA_METAS_DISC ∧
    SET_CONFIG_DISC ≠ UPDATE_EXTRA_METAS_DISC := by
  refine ⟨rfl, by decide, by decide, by decide⟩

/-- Layout sanity: the last config field ends exactly at `CONFIG_SIZE`, which is 8-aligned;
    the validation list holds `META_COUNT` entries. -/
theorem config_layout : offMaxAmount + 8 = CONFIG_SIZE ∧ CONFIG_SIZE % 8 = 0 ∧
    offAuthority + 32 ≤ offMaxAmount ∧ offMint + 32 ≤ offAuthority := by decide

theorem list_size_spec : LIST_SIZE.toNat = metaListSize META_COUNT.toNat := by decide

/-- The bytes `writeValidationList` puts in the seed config are `packSeeds [Literal "config", AccountKey 1]`. -/
theorem config_seed_word : leU64 (ascii "config") = CONFIG_SEED_W ∧
    leU64 ((ascii "config").take 4) = 0x666e6f63 ∧ leU64 ((ascii "config").drop 4) = 0x6769 := by
  decide

end Examples.TransferHook
