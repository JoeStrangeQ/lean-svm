/-
  LeanSVM.TransferHook
  Reusable building blocks for SPL Token-2022 transfer-hook programs (`spl-transfer-hook-interface`).

  - Instruction discriminators: first 8 bytes of `sha256("spl-transfer-hook-interface:<name>")`,
    kernel-checked against the pure `LeanSVM.Sha256.hash` (values match `spl-transfer-hook-interface 2.1.0`).
  - `Execute` layout: data `[disc(8), amount:u64]`; accounts
    `[0 source, 1 mint, 2 destination, 3 authority, 4 validation PDA ["extra-account-metas", mint], 5.. extras]`.
  - `ExtraAccountMetaList` TLV writer, byte-exact with `spl-tlv-account-resolution 0.11`:
      [0..8)   `Execute` discriminator
      [8..12)  u32 value length = `4 + 35 * count`
      [12..16) u32 count
      [16..)   `count` × 35-byte `ExtraAccountMeta` `{kind:u8, address_config:[u8;32], is_signer:u8, is_writable:u8}`
    with kind `0` = fixed pubkey and kind `1` = PDA of the hook program from packed seeds
    (`Literal [1,len,bytes]`, `InstructionData [2,index,len]`, `AccountKey [3,index]`,
    `AccountData [4,accIndex,dataIndex,len]`).
  - Token-2022 TLV extension lookup and the `TransferHookAccount.transferring` check, which Token-2022
    sets on source and destination only for the duration of its CPI into the hook. Requiring it is what
    stops anyone from invoking `Execute` directly.
  - PDA address check via `sol_sha256` against a stored canonical bump (cheaper than
    `sol_create_program_address`'s fixed 1,500 CU for accounts already owned by the program).
  - `tokenTransferCheckedWithExtras`: Token-2022 `TransferChecked` CPI that forwards up to 8 extra
    accounts (hook program, validation PDA, resolved extras) so a Lean program can move a hooked token.
-/
import LeanSVM.Types
import LeanSVM.Runtime
import LeanSVM.Input
import LeanSVM.CPI
import LeanSVM.Sha256

namespace LeanSVM.TransferHook

open LeanSVM.CPI

/-! ### Byte helpers for kernel-checked constants -/

/-- ASCII bytes of a string literal. -/
def ascii (s : String) : List UInt8 := s.toList.map (fun c => c.toNat.toUInt8)

/-- Little-endian `UInt64` from up to 8 bytes. -/
def leU64 (bs : List UInt8) : UInt64 := bs.foldr (fun b acc => acc * 256 + b.toUInt64) 0

/-- SPL discriminator of a hash preimage: the first 8 bytes of its SHA-256, read little-endian. -/
def discOf (preimage : String) : UInt64 := leU64 ((Sha256.hash (ascii preimage)).take 8)

/-! ### Interface discriminators -/

/-- `Execute` (`[105, 37, 101, 197, 75, 251, 102, 26]`). -/
abbrev EXECUTE_DISC : UInt64 := 0x1a66fb4bc5652569
/-- `InitializeExtraAccountMetaList` (`[43, 34, 13, 49, 167, 88, 235, 235]`). -/
abbrev INIT_EXTRA_METAS_DISC : UInt64 := 0xebeb58a7310d222b
/-- `UpdateExtraAccountMetaList` (`[157, 105, 42, 146, 102, 85, 241, 174]`). -/
abbrev UPDATE_EXTRA_METAS_DISC : UInt64 := 0xaef15566922a699d

/-! ### Interface error codes (`TransferHookError`, returned as `Custom(n)`) -/

namespace HookErr
  abbrev incorrectAccount               : UInt64 := 2110272652
  abbrev mintHasNoMintAuthority         : UInt64 := 2110272653
  abbrev incorrectMintAuthority         : UInt64 := 2110272654
  abbrev programCalledOutsideOfTransfer : UInt64 := 2110272655
end HookErr

/-! ### `Execute` instruction layout -/

namespace Execute
  abbrev source      : UInt64 := 0
  abbrev mint        : UInt64 := 1
  abbrev destination : UInt64 := 2
  abbrev authority   : UInt64 := 3
  abbrev validation  : UInt64 := 4
  /-- Index of the first extra account resolved from the validation list. -/
  abbrev firstExtra  : UInt64 := 5
  /-- `[disc(8), amount:u64]` -/
  abbrev dataLen     : UInt64 := 16
end Execute

/-- Parse `Execute` instruction data: require the discriminator and return `amount`. -/
@[inline] def parseExecuteAmount (ix : LeanSVM.ByteSlice) : SolanaM UInt64 := do
  SolanaM.require (ix.len >= Execute.dataLen) Err.invalidInstructionData
  SolanaM.require ((← loadU64 ix.ptr 0) == EXECUTE_DISC) Err.invalidInstructionData
  loadU64 ix.ptr 8

/-! ### Seed literals -/

/-- `"extra-account-metas"` (19 bytes) as LE words: bytes 0..8, 8..16, 16..19. -/
abbrev VALIDATION_SEED_W0 : UInt64 := 0x63612d6172747865
abbrev VALIDATION_SEED_W1 : UInt64 := 0x656d2d746e756f63
abbrev VALIDATION_SEED_W2 : UInt64 := 0x736174
abbrev VALIDATION_SEED_LEN : UInt64 := 19

/-- `"ProgramDerivedAddress"` (21 bytes) as LE words: bytes 0..8, 8..16, 16..21. -/
abbrev PDA_MARKER_W0 : UInt64 := 0x446d6172676f7250
abbrev PDA_MARKER_W1 : UInt64 := 0x6441646576697265
abbrev PDA_MARKER_W2 : UInt64 := 0x7373657264
abbrev PDA_MARKER_LEN : UInt64 := 21

/-- Write `"extra-account-metas"` at `p` (19 bytes; `p` needs 24 writable bytes). -/
@[inline] def writeValidationSeed (p : Ptr) : SolanaM Unit := do
  storeU64 p 0 VALIDATION_SEED_W0
  storeU64 p 8 VALIDATION_SEED_W1
  storeU64 p 16 VALIDATION_SEED_W2

/-! ### Token-2022 account layout & TLV extensions -/

namespace Token2022
  /-- Base `Account` length; mints are padded to this length when they carry extensions. -/
  abbrev baseLen            : UInt64 := 165
  /-- `AccountType` byte after the base state (`1` = mint, `2` = token account). -/
  abbrev accountTypeOffset  : UInt64 := 165
  abbrev accountTypeMint    : UInt8  := 1
  abbrev accountTypeAccount : UInt8  := 2
  /-- First TLV entry `[type:u16, len:u16, value]`. -/
  abbrev tlvStart           : UInt64 := 166
  /-- `ExtensionType::TransferHook` (mint): value `[authority(32), program_id(32)]`. -/
  abbrev extTransferHook        : UInt16 := 14
  /-- `ExtensionType::TransferHookAccount` (token account): value `[transferring:u8]`. -/
  abbrev extTransferHookAccount : UInt16 := 15
  /-- Token account: `mint` at 0, `owner` at 32, `amount` at 64. -/
  abbrev accMintOffset   : UInt64 := 0
  abbrev accOwnerOffset  : UInt64 := 32
  abbrev accAmountOffset : UInt64 := 64
  /-- Mint: `COption<Pubkey>` mint authority at 0 (u32 tag + key), `decimals` at 44, `is_initialized` at 45. -/
  abbrev mintAuthTagOffset    : UInt64 := 0
  abbrev mintAuthKeyOffset    : UInt64 := 4
  abbrev mintDecimalsOffset   : UInt64 := 44
  abbrev mintInitializedOffset : UInt64 := 45
  /-- Upper bound on TLV entries walked (defensive loop fuel). -/
  abbrev maxExtensions : UInt64 := 64
end Token2022

/-- `true` iff the 32 bytes at `k` are the Token-2022 program ID. -/
@[noinline] def isToken2022 (k : Ptr) : SolanaM Bool := do
  let w0 ← loadU64 k 0
  let w1 ← loadU64 k 8
  let w2 ← loadU64 k 16
  let w3 ← loadU64 k 24
  return w0 == TOKEN_2022_W0 && w1 == TOKEN_2022_W1 && w2 == TOKEN_2022_W2 && w3 == TOKEN_2022_W3

/-- Walk the TLV area `[off, dlen)` of account data `data` for extension `extType` whose value is
    at least `minLen` bytes. Returns the data offset of the value, or `0` when absent, too short,
    or malformed (entry running past `dlen`, more than `fuel` entries). -/
def findExtLoop (data off dlen : UInt64) (extType : UInt16) (minLen fuel : UInt64) : SolanaM UInt64 := do
  if h : fuel == 0 then return 0
  else
    if off + 4 > dlen then return 0
    let t ← loadU16 data off
    let l ← loadU16 data (off + 2)
    let next := off + 4 + l.toUInt64
    if next > dlen then return 0
    if t == extType then return (if l.toUInt64 >= minLen then off + 4 else 0)
    if t == 0 then return 0
    findExtLoop data next dlen extType minLen (fuel - 1)
termination_by fuel.toNat
decreasing_by
  have hne : fuel.toNat ≠ 0 := by
    intro hz
    have h0 : fuel = 0 := UInt64.toNat_inj.mp (by rw [hz]; rfl)
    exact h (by rw [h0]; rfl)
  have h1 : (1 : UInt64).toNat = 1 := rfl
  change (fuel - 1).toNat < fuel.toNat
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]
  omega

/-- Data offset of extension `extType` (value `≥ minLen` bytes) in Token-2022 account `acc` of kind
    `accountType` (`1` mint, `2` token account), or `0` when the account has no such extension. -/
@[noinline] def findExtension (acc : AccountView) (extType : UInt16) (accountType : UInt8) (minLen : UInt64) :
    SolanaM UInt64 := do
  let dlen ← AccountView.dataLen acc
  if dlen <= Token2022.tlvStart then return 0
  let kind ← AccountView.readDataU8 acc Token2022.accountTypeOffset
  if kind != accountType then return 0
  findExtLoop (AccountView.dataPtr acc) Token2022.tlvStart dlen extType minLen Token2022.maxExtensions

/-- Require Token-2022 token account `tokenAcc` to be mid-transfer
    (`TransferHookAccount.transferring != 0`). Token-2022 sets the flag on source and destination
    right before its CPI into the hook and clears it right after, so outside a real transfer this
    fails with `ProgramCalledOutsideOfTransfer`. The caller must already have pinned the owner to
    Token-2022. -/
@[noinline] def requireTransferring (tokenAcc : AccountView) : SolanaM Unit := do
  let off ← findExtension tokenAcc Token2022.extTransferHookAccount Token2022.accountTypeAccount 1
  SolanaM.require (off != 0) HookErr.programCalledOutsideOfTransfer
  let flag ← AccountView.readDataU8 tokenAcc off
  SolanaM.require (flag != 0) HookErr.programCalledOutsideOfTransfer

/-- Require Token-2022 token account `tokenAcc` (owner pinned to Token-2022, full base state)
    to hold mint `mintKey`. -/
@[noinline] def requireTokenAccountOfMint (tokenAcc : AccountView) (mintKey : Ptr) : SolanaM Unit := do
  SolanaM.require (← isToken2022 (AccountView.ownerPtr tokenAcc)) HookErr.incorrectAccount
  SolanaM.require ((← AccountView.dataLen tokenAcc) >= Token2022.baseLen) HookErr.incorrectAccount
  SolanaM.require (← pubkeyEq (AccountView.dataPtr tokenAcc) mintKey) HookErr.incorrectAccount

/-- Require `mint` to be an initialized Token-2022 mint whose `TransferHook` extension names
    `progId` as the hook program. -/
@[noinline] def requireHookedMint (mint : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← isToken2022 (AccountView.ownerPtr mint)) HookErr.incorrectAccount
  let off ← findExtension mint Token2022.extTransferHook Token2022.accountTypeMint 64
  SolanaM.require (off != 0) HookErr.incorrectAccount
  SolanaM.require ((← AccountView.readDataU8 mint Token2022.mintInitializedOffset) == 1)
    Err.uninitializedAccount
  SolanaM.require (← pubkeyEq (AccountView.dataPtr mint + off + 32) progId) HookErr.incorrectAccount

/-- Require `signer` to be the signing mint authority of `mint` (interface `Initialize` rule). -/
@[noinline] def requireMintAuthority (mint signer : AccountView) : SolanaM Unit := do
  SolanaM.require (← AccountView.isSigner signer) Err.missingRequiredSignature
  let tag ← AccountView.readDataU32 mint Token2022.mintAuthTagOffset
  SolanaM.require (tag == 1) HookErr.mintHasNoMintAuthority
  SolanaM.require (← pubkeyEq (AccountView.dataPtr mint + Token2022.mintAuthKeyOffset)
    (AccountView.keyPtr signer)) HookErr.incorrectMintAuthority

/-! ### `ExtraAccountMetaList` TLV writer -/

abbrev META_LIST_HEADER_LEN : UInt64 := 16
abbrev EXTRA_META_LEN       : UInt64 := 35
/-- `ExtraAccountMeta.discriminator`: fixed pubkey. -/
abbrev META_KIND_FIXED  : UInt8 := 0
/-- `ExtraAccountMeta.discriminator`: PDA of the hook program from packed seeds. -/
abbrev META_KIND_SEEDED : UInt8 := 1

/-- Account size for a list of `n` metas (`ExtraAccountMetaList::size_of(n)`). -/
def metaListSize (n : Nat) : Nat := 16 + 35 * n

/-- Write the list header for `count` entries at `d`. -/
@[inline] def writeMetaListHeader (d : Ptr) (count : UInt32) : SolanaM Unit := do
  storeU64 d 0 EXECUTE_DISC
  storeU32 d 8 (4 + 35 * count)
  storeU32 d 12 count

/-- Pointer to entry `i` of a list at `d`. -/
@[inline] def metaEntry (d : Ptr) (i : UInt64) : Ptr := d + META_LIST_HEADER_LEN + EXTRA_META_LEN * i

/-- Write a fixed-address entry (kind 0) at `entry`. -/
@[inline] def writeMetaFixed (entry keyPtr : Ptr) (isSigner isWritable : UInt8) : SolanaM Unit := do
  storeU8 entry 0 META_KIND_FIXED
  pubkeyCopy (entry + 1) keyPtr
  storeU8 entry 33 isSigner
  storeU8 entry 34 isWritable

/-- Start a seed-derived entry (kind 1) at `entry` with a zeroed seed config; fill the seeds at
    `entry + 1` with the `seed*` writers below (32 bytes total). -/
@[inline] def writeMetaSeeded (entry : Ptr) (isSigner isWritable : UInt8) : SolanaM Unit := do
  storeU8 entry 0 META_KIND_SEEDED
  storeU64 (entry + 1) 0 0
  storeU64 (entry + 1) 8 0
  storeU64 (entry + 1) 16 0
  storeU64 (entry + 1) 24 0
  storeU8 entry 33 isSigner
  storeU8 entry 34 isWritable

/-- `Seed::Literal` header `[1, len]` at `cfg + off`; the `len` bytes follow at `cfg + off + 2`. -/
@[inline] def seedLiteralHeader (cfg off : UInt64) (len : UInt8) : SolanaM Unit := do
  storeU8 cfg off 1
  storeU8 cfg (off + 1) len

/-- `Seed::InstructionData { index, length }` = `[2, index, length]` at `cfg + off`. -/
@[inline] def seedInstructionData (cfg off : UInt64) (index length : UInt8) : SolanaM Unit := do
  storeU8 cfg off 2
  storeU8 cfg (off + 1) index
  storeU8 cfg (off + 2) length

/-- `Seed::AccountKey { index }` = `[3, index]` at `cfg + off`. -/
@[inline] def seedAccountKey (cfg off : UInt64) (index : UInt8) : SolanaM Unit := do
  storeU8 cfg off 3
  storeU8 cfg (off + 1) index

/-- `Seed::AccountData { account_index, data_index, length }` = `[4, a, d, l]` at `cfg + off`. -/
@[inline] def seedAccountData (cfg off : UInt64) (accountIndex dataIndex length : UInt8) :
    SolanaM Unit := do
  storeU8 cfg off 4
  storeU8 cfg (off + 1) accountIndex
  storeU8 cfg (off + 2) dataIndex
  storeU8 cfg (off + 3) length

/-- Require `list` to be this program's validation account holding an `Execute` list with
    exactly `size` bytes. -/
@[noinline] def checkMetaList (list : AccountView) (progId : Ptr) (size : UInt64) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr list) progId) HookErr.incorrectAccount
  SolanaM.require ((← AccountView.dataLen list) == size) HookErr.incorrectAccount
  SolanaM.require ((← AccountView.readDataU64 list 0) == EXECUTE_DISC) HookErr.incorrectAccount

/-- Require `list` to be this program's validation account holding a well-formed `Execute`
    list (`len == 4 + 35 * count`, `dataLen == 16 + 35 * count`) and return `count`. -/
@[noinline] def checkMetaListCount (list : AccountView) (progId : Ptr) : SolanaM UInt64 := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr list) progId) HookErr.incorrectAccount
  let dlen ← AccountView.dataLen list
  SolanaM.require (dlen >= META_LIST_HEADER_LEN) HookErr.incorrectAccount
  SolanaM.require ((← AccountView.readDataU64 list 0) == EXECUTE_DISC) HookErr.incorrectAccount
  let count := (← AccountView.readDataU32 list 12).toUInt64
  SolanaM.require (count <= 64) HookErr.incorrectAccount
  SolanaM.require ((← AccountView.readDataU32 list 8).toUInt64 == 4 + EXTRA_META_LEN * count)
    HookErr.incorrectAccount
  SolanaM.require (dlen == META_LIST_HEADER_LEN + EXTRA_META_LEN * count) HookErr.incorrectAccount
  return count

/-! ### PDA address check via `sol_sha256` -/

/-- `true` iff `expected` equals `sha256(literal ‖ key(32) ‖ bump ‖ progId ‖ "ProgramDerivedAddress")`,
    i.e. `create_program_address([literal, key, [bump]], progId)` minus the off-curve test. Use it to
    bind an account that is already owned by `progId` (so it was created through `invoke_signed`,
    which did run the off-curve test) to the seeds a caller claims for it. -/
@[noinline] def pdaMatches3 (expected litPtr litLen keyPtr bumpPtr progId : Ptr) : SolanaM Bool := do
  -- 5 × 16B slices + 24B marker + 32B digest = 136 bytes
  let buf ← stackAlloc 136
  let marker := buf + 80
  let out := buf + 104
  storeU64 marker 0 PDA_MARKER_W0
  storeU64 marker 8 PDA_MARKER_W1
  storeU64 marker 16 PDA_MARKER_W2
  storeU64 buf 0  litPtr
  storeU64 buf 8  litLen
  storeU64 buf 16 keyPtr
  storeU64 buf 24 32
  storeU64 buf 32 bumpPtr
  storeU64 buf 40 1
  storeU64 buf 48 progId
  storeU64 buf 56 32
  storeU64 buf 64 marker
  storeU64 buf 72 PDA_MARKER_LEN
  let rc ← sha256 buf 5 out
  SolanaM.require (rc == 0) Err.invalidSeeds
  pubkeyEq out expected

/-! ### `TransferChecked` with forwarded extra accounts -/

/-- Most extra accounts `tokenTransferCheckedWithExtras` forwards. -/
abbrev MAX_EXTRA_ACCOUNTS : UInt64 := 8

/-- Write metas/infos for `accs[i..n)` into slots `i..n`. Every forwarded account must be a full
    (non-duplicate) entry; its writable/signer flags are forwarded as-is. -/
def writeCpiAccounts (accs metas infos i n : UInt64) : SolanaM Unit := do
  if h : i >= n then return ()
  else
    let acc ← loadU64 accs (i * 8)
    AccountView.requireNonDup acc
    let isSig ← rawLoadU8 (acc + ABI.accIsSignerOffset)
    let isWrt ← rawLoadU8 (acc + ABI.accIsWritableOffset)
    writeMeta (metas + i * 16) acc isWrt isSig
    writeAccountInfo (infos + i * 56) acc
    writeCpiAccounts accs metas infos (i + 1) n
termination_by n.toNat - i.toNat
decreasing_by
  have hlt : i < n := by
    rcases UInt64.lt_or_le i n with hl | hl
    · exact hl
    · exact absurd (by simpa using hl) h
  have hi : i.toNat < n.toNat := UInt64.lt_iff_toNat_lt.mp hlt
  have h1 : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add]
    have : (1 : UInt64).toNat = 1 := rfl
    rw [this, Nat.mod_eq_of_lt (by have := n.toNat_lt; omega)]
  rw [h1]; omega

/-- Token-2022 `TransferChecked` (opcode 12) that also forwards `nExtras ≤ 8` extra accounts.
    `accs` points to `4 + nExtras` `AccountView`s: `[source, mint, destination, authority, extras..]`.
    For a hooked mint the extras must include the hook program, its validation PDA and every
    account that list resolves to. Every account must be a full (non-duplicate) entry.
    `signersPtr` is `0` (unsigned) or a 1-element `SolSignerSeedsC` array for a PDA authority.
    The caller pins `tokProg`. -/
@[noinline] def tokenTransferCheckedWithExtras (tokProg : AccountView) (accs : Ptr)
    (nExtras amount : UInt64) (decimals : UInt8) (signersPtr : Ptr) : SolanaM Unit := do
  SolanaM.require (nExtras <= MAX_EXTRA_ACCOUNTS) Err.notEnoughAccountKeys
  -- 40B ix + 12 × 16B metas + 12 × 56B infos + 16B data = 920 bytes
  let buf ← stackAlloc 920
  let metas := buf + 40
  let infos := buf + 232
  let data  := buf + 904
  storeU8  data 0 12
  storeU64 data 1 amount
  storeU8  data 9 decimals
  let source    ← loadU64 accs 0
  let mint      ← loadU64 accs 8
  let dest      ← loadU64 accs 16
  let authority ← loadU64 accs 24
  AccountView.requireNonDup source
  AccountView.requireNonDup mint
  AccountView.requireNonDup dest
  AccountView.requireNonDup authority
  writeMeta metas        source    1 0
  writeMeta (metas + 16) mint      0 0
  writeMeta (metas + 32) dest      1 0
  writeMeta (metas + 48) authority 0 1
  writeAccountInfo infos         source
  writeAccountInfo (infos + 56)  mint
  writeAccountInfo (infos + 112) dest
  writeAccountInfo (infos + 168) authority
  let n := 4 + nExtras
  writeCpiAccounts accs metas infos 4 n
  writeInstruction buf (AccountView.keyPtr tokProg) metas n data 10
  let signersLen : UInt64 := if signersPtr == 0 then 0 else 1
  let rc ← sysInvokeSignedC buf infos n signersPtr signersLen
  SolanaM.require (rc == 0) rc

/-! ### Pure byte model of `ExtraAccountMeta` and its seeds -/

/-- Seed configs as packed by `spl-tlv-account-resolution` (`Seed::pack`). -/
inductive Seed where
  | literal (bytes : List UInt8)
  | instructionData (index length : UInt8)
  | accountKey (index : UInt8)
  | accountData (accountIndex dataIndex length : UInt8)

def Seed.pack : Seed → List UInt8
  | .literal bs => 1 :: bs.length.toUInt8 :: bs
  | .instructionData i l => [2, i, l]
  | .accountKey i => [3, i]
  | .accountData a d l => [4, a, d, l]

/-- 32-byte `address_config` for a seed list (zero padded; `none` if it does not fit). -/
def packSeeds (seeds : List Seed) : Option (List UInt8) :=
  let bs := (seeds.map Seed.pack).flatten
  if bs.length ≤ 32 then some (bs ++ List.replicate (32 - bs.length) 0) else none

/-- 35-byte `ExtraAccountMeta` encoding. -/
def encodeMeta (kind : UInt8) (addressConfig : List UInt8) (isSigner isWritable : Bool) : List UInt8 :=
  kind :: addressConfig ++ [if isSigner then 1 else 0, if isWritable then 1 else 0]

/-- Whole TLV list encoding for a list of 35-byte entries. -/
def encodeMetaList (entries : List (List UInt8)) : List UInt8 :=
  let n := entries.length
  let u32 (x : Nat) : List UInt8 := [x.toUInt8, (x / 256).toUInt8, (x / 65536).toUInt8, (x / 16777216).toUInt8]
  [0x69, 0x25, 0x65, 0xc5, 0x4b, 0xfb, 0x66, 0x1a] ++ u32 (4 + 35 * n) ++ u32 n ++ entries.flatten

/-! ### Formal checks (kernel `rfl` / `decide`, 0 `sorry`) -/

set_option maxRecDepth 40000 in
/-- `EXECUTE_DISC = sha256("spl-transfer-hook-interface:execute")[..8]`. -/
theorem execute_disc_spec : discOf "spl-transfer-hook-interface:execute" = EXECUTE_DISC := by
  rfl

set_option maxRecDepth 40000 in
/-- `INIT_EXTRA_METAS_DISC = sha256("spl-transfer-hook-interface:initialize-extra-account-metas")[..8]`. -/
theorem init_disc_spec :
    discOf "spl-transfer-hook-interface:initialize-extra-account-metas" = INIT_EXTRA_METAS_DISC := by
  rfl

set_option maxRecDepth 40000 in
/-- `UPDATE_EXTRA_METAS_DISC = sha256("spl-transfer-hook-interface:update-extra-account-metas")[..8]`. -/
theorem update_disc_spec :
    discOf "spl-transfer-hook-interface:update-extra-account-metas" = UPDATE_EXTRA_METAS_DISC := by
  rfl

/-- The three interface discriminators are pairwise distinct. -/
theorem discs_distinct :
    EXECUTE_DISC ≠ INIT_EXTRA_METAS_DISC ∧ EXECUTE_DISC ≠ UPDATE_EXTRA_METAS_DISC ∧
    INIT_EXTRA_METAS_DISC ≠ UPDATE_EXTRA_METAS_DISC := by decide

/-- The seed words spell `"extra-account-metas"` and `"ProgramDerivedAddress"`. -/
theorem validation_seed_bytes :
    leU64 ((ascii "extra-account-metas").take 8) = VALIDATION_SEED_W0 ∧
    leU64 (((ascii "extra-account-metas").drop 8).take 8) = VALIDATION_SEED_W1 ∧
    leU64 ((ascii "extra-account-metas").drop 16) = VALIDATION_SEED_W2 ∧
    (ascii "extra-account-metas").length = VALIDATION_SEED_LEN.toNat := by decide

theorem pda_marker_bytes :
    leU64 ((ascii "ProgramDerivedAddress").take 8) = PDA_MARKER_W0 ∧
    leU64 (((ascii "ProgramDerivedAddress").drop 8).take 8) = PDA_MARKER_W1 ∧
    leU64 ((ascii "ProgramDerivedAddress").drop 16) = PDA_MARKER_W2 ∧
    (ascii "ProgramDerivedAddress").length = PDA_MARKER_LEN.toNat := by decide

/-- The header leading bytes are the `Execute` discriminator in little-endian order. -/
theorem metaList_header_disc : leU64 [0x69, 0x25, 0x65, 0xc5, 0x4b, 0xfb, 0x66, 0x1a] = EXECUTE_DISC := by
  decide

/-- Every encoded meta is 35 bytes when its seed config is 32 bytes. -/
theorem encodeMeta_length (kind : UInt8) (cfg : List UInt8) (s w : Bool) (h : cfg.length = 32) :
    (encodeMeta kind cfg s w).length = 35 := by
  simp [encodeMeta, h]

/-- A packed seed config is always exactly 32 bytes. -/
theorem packSeeds_length (seeds : List Seed) (cfg : List UInt8) (h : packSeeds seeds = some cfg) :
    cfg.length = 32 := by
  unfold packSeeds at h
  dsimp only at h
  split at h
  · next hle => cases h; rw [List.length_append, List.length_replicate]; omega
  · cases h

/-- The encoded list length is `metaListSize n` for `n` 35-byte entries. -/
theorem encodeMetaList_length (entries : List (List UInt8)) (h : ∀ e ∈ entries, e.length = 35) :
    (encodeMetaList entries).length = metaListSize entries.length := by
  unfold encodeMetaList metaListSize
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_flatten]
  have : (entries.map List.length).sum = 35 * entries.length := by
    induction entries with
    | nil => rfl
    | cons e es ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      rw [h e (by simp), ih (fun x hx => h x (by simp [hx]))]
      omega
  simp [this]

theorem metaListSize_one : metaListSize 1 = 51 := by decide
theorem metaListSize_three : metaListSize 3 = 121 := by decide

/-- The validation list Token-2022 must resolve for a per-mint `["config", mint]` PDA. -/
theorem config_seed_pack :
    packSeeds [.literal (ascii "config"), .accountKey 1] =
      some ([1, 6, 0x63, 0x6f, 0x6e, 0x66, 0x69, 0x67, 3, 1] ++ List.replicate 22 0) := by decide

end LeanSVM.TransferHook
