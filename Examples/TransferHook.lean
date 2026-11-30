/-
  Examples.TransferHook
  General-Purpose SPL Token-2022 Transfer Hook written in Lean 4 with a swappable, kernel-checked
  pure `policy` (pause, per-transfer cap, sender / receiver allowlists & blocklists, and a
  per-wallet cumulative send limit kept in writable hook state).

  Every Token-2022 transfer of a mint whose `TransferHook` extension names this program CPIs into
  `Execute` with the accounts Token-2022 resolves from the validation list. `Execute` reads the
  per-mint config and the sender / receiver wallet entries and asks `policy` to allow or deny.

  Writing your own rule: edit `policy` (a pure `PolicyConfig → Transfer → Bool`) and its theorems.
  `Transfer` already carries the amount, both owners (as `Key`s), both wallet-entry flags and the
  sender's running total; everything else (account checks, PDA binding, the `transferring` gate)
  stays as is.

  PDAs (canonical bumps, found on-chain with `sol_try_find_program_address`):
    validation : ["extra-account-metas", mint]   (interface-defined `ExtraAccountMetaList`)
    config     : ["config", mint]
    entry      : ["wallet", mint, wallet]        (one per listed / limited wallet)

  Validation list shapes (switchable with `UpdateExtraAccountMetaList`):
    shape 0 (51 B)  : [config]
    shape 1 (121 B) : [config,
                       entry ["wallet", AccountKey 1, AccountData(0, 32, 32)]  (writable; sender owner),
                       entry ["wallet", AccountKey 1, AccountData(2, 32, 32)]] (receiver owner)
    The two entries are resolved by Token-2022 from the owner field (bytes 32..64) of the source
    and destination token accounts, so the wallet lists scale without any size limit.

  Config Account State Layout (96 bytes):
    [0..4]   magic        : u32 = "THCF"
    [4]      configBump   : u8
    [5]      paused       : u8   (0 / 1)
    [6]      listBump     : u8   (validation PDA bump)
    [7]      listShape    : u8   (0 / 1, mirrors the validation list)
    [8]      senderMode   : u8   (0 off, 1 allowlist, 2 blocklist)
    [9]      receiverMode : u8   (0 off, 1 allowlist, 2 blocklist)
    [10]     limitOn      : u8   (0 / 1, per-wallet cumulative send limit)
    [16..48] mint         : Pubkey
    [48..80] authority    : Pubkey (all-zero = frozen forever)
    [80..88] maxAmount    : u64  (per-transfer cap)
    [88..96] walletCap    : u64  (per-wallet cumulative send limit)

  Wallet Entry State Layout (88 bytes):
    [0..4]   magic  : u32 = "THWE"
    [4]      bump   : u8
    [5]      flags  : u8   (bit 0 = on the sender list, bit 1 = on the receiver list)
    [8..40]  mint   : Pubkey
    [40..72] wallet : Pubkey
    [72..80] sent   : u64  (cumulative amount sent while `limitOn`)

  Instructions (8-byte discriminators):
    InitializeExtraAccountMetaList (interface) : [disc, shape:u8, paused:u8, maxAmount:u64, authority:Pubkey]
      Accounts (6): [validation(W), mint, mintAuthority(S), systemProgram, config(W), payer(W,S)]
    UpdateExtraAccountMetaList (interface)     : [disc, shape:u8]
      Accounts (6): [validation(W), mint, authority(S), systemProgram, config(W), payer(W,S)]
    SetConfig  : [disc, paused:u8, senderMode:u8, receiverMode:u8, limitOn:u8, maxAmount:u64,
                  walletCap:u64, newAuthority:Pubkey]
      Accounts (2): [config(W), authority(S)]
    SetWallet  : [disc, wallet:Pubkey, flags:u8]
      Accounts (5): [config, entry(W), authority(S), systemProgram, payer(W,S)]
    Execute (interface) : [disc, amount:u64]
      Accounts (6 | 8): [source, mint, destination, owner/delegate, validation, config,
                         senderEntry(W), receiverEntry]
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

abbrev MODE_OFF   : UInt8 := 0
abbrev MODE_ALLOW : UInt8 := 1
abbrev MODE_BLOCK : UInt8 := 2

/-- The part of the config account the policy sees. -/
structure PolicyConfig where
  paused       : Bool
  maxAmount    : UInt64
  senderMode   : UInt8
  receiverMode : UInt8
  limitOn      : Bool
  walletCap    : UInt64

/-- One transfer as the policy sees it. -/
structure Transfer where
  amount    : UInt64
  srcOwner  : Key
  dstOwner  : Key
  srcListed : Bool
  dstListed : Bool
  srcSent   : UInt64

/-- List rule for one side: allowlist ⇒ must be listed, blocklist ⇒ must not be listed. -/
@[inline] def listOk (mode : UInt8) (listed : Bool) : Bool :=
  if mode == MODE_ALLOW then listed else if mode == MODE_BLOCK then !listed else true

/-- Cumulative limit: `srcSent + amount ≤ walletCap`, written without overflow. -/
@[inline] def limitOk (cfg : PolicyConfig) (t : Transfer) : Bool :=
  !cfg.limitOn || (t.amount ≤ cfg.walletCap && t.srcSent ≤ cfg.walletCap - t.amount)

/-- The built-in rule. -/
@[inline] def policy (cfg : PolicyConfig) (t : Transfer) : Bool :=
  !cfg.paused && t.amount ≤ cfg.maxAmount &&
  listOk cfg.senderMode t.srcListed && listOk cfg.receiverMode t.dstListed &&
  limitOk cfg t

/-- Does this config need the wallet entries in the validation list? -/
@[inline] def needsEntries (cfg : PolicyConfig) : Bool :=
  cfg.senderMode != MODE_OFF || cfg.receiverMode != MODE_OFF || cfg.limitOn

/-! ### Layout -/

abbrev CONFIG_MAGIC : UInt32 := 0x46434854 -- "THCF" LE
abbrev ENTRY_MAGIC  : UInt32 := 0x45574854 -- "THWE" LE
abbrev SET_CONFIG_DISC : UInt64 := 0xafd3d82e0fc1c198
abbrev SET_WALLET_DISC : UInt64 := 0xc6d5debe540a487f

private abbrev offMagic        : UInt64 := 0
private abbrev offConfigBump   : UInt64 := 4
private abbrev offPaused       : UInt64 := 5
private abbrev offListBump     : UInt64 := 6
private abbrev offListShape    : UInt64 := 7
private abbrev offSenderMode   : UInt64 := 8
private abbrev offReceiverMode : UInt64 := 9
private abbrev offLimitOn      : UInt64 := 10
private abbrev offMint         : UInt64 := 16
private abbrev offAuthority    : UInt64 := 48
private abbrev offMaxAmount    : UInt64 := 80
private abbrev offWalletCap    : UInt64 := 88
abbrev CONFIG_SIZE : UInt64 := 96

private abbrev entBump   : UInt64 := 4
private abbrev entFlags  : UInt64 := 5
private abbrev entMint   : UInt64 := 8
private abbrev entWallet : UInt64 := 40
private abbrev entSent   : UInt64 := 72
abbrev ENTRY_SIZE : UInt64 := 88

abbrev FLAG_SENDER   : UInt8 := 1
abbrev FLAG_RECEIVER : UInt8 := 2

/-- Validation list size for shape `0` (1 entry) / `1` (3 entries). -/
@[inline] def listSize (shape : UInt8) : UInt64 := if shape == 0 then 51 else 121

/-- `"config"` / `"wallet"` as LE words (6 bytes each). -/
abbrev CONFIG_SEED_W : UInt64 := 0x6769666e6f63
abbrev WALLET_SEED_W : UInt64 := 0x74656c6c6177

/-- Custom errors. -/
abbrev errTransferDenied : UInt64 := 0x7444 -- Custom(29764): the policy said no
abbrev errListShape      : UInt64 := 0x7445 -- Custom(29765): config needs entries the list lacks

/-! ### Account checks -/

/-- Config account owned by this program, exact size, live magic. -/
@[noinline] def checkConfig (config : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr config) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen config) == CONFIG_SIZE) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU32 config offMagic) == CONFIG_MAGIC) Err.invalidAccountData

/-- `config` checked, and `authority` is its signing authority. -/
@[noinline] def checkConfigAuthority (config authority : AccountView) (progId : Ptr) : SolanaM Unit := do
  checkConfig config progId
  SolanaM.require (← AccountView.isSigner authority) Err.missingRequiredSignature
  SolanaM.require (← pubkeyEq (AccountView.dataPtr config + offAuthority) (AccountView.keyPtr authority))
    Err.missingRequiredSignature

/-- Re-init guard: `acc` must still be an empty System-owned account. -/
@[noinline] def requireEmptySystemAccount (acc : AccountView) : SolanaM Unit := do
  let o := AccountView.ownerPtr acc
  let w := (← loadU64 o 0) ||| (← loadU64 o 8) ||| (← loadU64 o 16) ||| (← loadU64 o 24)
  SolanaM.require (w == 0) Err.accountAlreadyInitialized
  SolanaM.require ((← AccountView.dataLen acc) == 0) Err.accountAlreadyInitialized

/-- Load the policy view of a checked config account. -/
@[inline] def loadPolicyConfig (config : AccountView) : SolanaM PolicyConfig := do
  return {
    paused       := (← AccountView.readDataU8 config offPaused) != 0,
    maxAmount    := (← AccountView.readDataU64 config offMaxAmount),
    senderMode   := (← AccountView.readDataU8 config offSenderMode),
    receiverMode := (← AccountView.readDataU8 config offReceiverMode),
    limitOn      := (← AccountView.readDataU8 config offLimitOn) != 0,
    walletCap    := (← AccountView.readDataU64 config offWalletCap) }

/-- Load the 32-byte key at `p` as a `Key`. -/
@[inline] def loadKey (p : Ptr) : SolanaM Key := do
  return { w0 := (← loadU64 p 0), w1 := (← loadU64 p 8), w2 := (← loadU64 p 16), w3 := (← loadU64 p 24) }

/-- Fill the 3-seed array `["wallet", mint, wallet]` (+ bump slot) at `arr`; `lit` holds 8 bytes. -/
@[inline] def walletSeeds (arr lit mintKey walletKey bumpPtr : Ptr) : SolanaM Unit := do
  storeU64 lit 0 WALLET_SEED_W
  seedDesc arr 0 lit 6
  seedDesc arr 1 mintKey 32
  seedDesc arr 2 walletKey 32
  seedDesc arr 3 bumpPtr 1

/-- Read a wallet entry for (`mintKey`, `walletKey`). A program-owned entry must be exactly the
    entry for that pair; anything else counts as "no entry", and when `needProof` is set (a
    blocklist, where "no entry" means "allowed") its address must be the canonical PDA.
    Returns `0x100 ||| flags` for a live entry, `0` otherwise. -/
@[noinline] def readEntry (entry : AccountView) (mintKey walletKey progId : Ptr) (needProof : Bool) :
    SolanaM UInt64 := do
  if (← pubkeyEq (AccountView.ownerPtr entry) progId) then
    SolanaM.require ((← AccountView.dataLen entry) == ENTRY_SIZE) HookErr.incorrectAccount
    SolanaM.require ((← AccountView.readDataU32 entry offMagic) == ENTRY_MAGIC) HookErr.incorrectAccount
    SolanaM.require (← pubkeyEq (AccountView.dataPtr entry + entMint) mintKey) HookErr.incorrectAccount
    SolanaM.require (← pubkeyEq (AccountView.dataPtr entry + entWallet) walletKey) HookErr.incorrectAccount
    return 0x100 ||| (← AccountView.readDataU8 entry entFlags).toUInt64
  else
    if needProof then
      -- 4 × 16B seeds + 8B literal + 8B bump
      let buf ← stackAlloc 80
      walletSeeds buf (buf + 64) mintKey walletKey (buf + 72)
      SolanaM.require (← isCanonicalPda (AccountView.keyPtr entry) buf 3 progId) HookErr.incorrectAccount
    return 0

/-- Write the validation list for `shape` at `d` (every byte of `listSize shape` is set). -/
@[noinline] def writeValidationList (d : Ptr) (shape : UInt8) : SolanaM Unit := do
  writeMetaListHeader d (if shape == 0 then 1 else 3)
  let e0 := metaEntry d 0
  writeMetaSeeded e0 0 0
  seedLiteralHeader (e0 + 1) 0 6
  storeU32 (e0 + 1) 2 0x666e6f63 -- "conf"
  storeU16 (e0 + 1) 6 0x6769     -- "ig"
  seedAccountKey (e0 + 1) 8 1
  if shape != 0 then
    let e1 := metaEntry d 1
    writeMetaSeeded e1 0 1
    seedLiteralHeader (e1 + 1) 0 6
    storeU32 (e1 + 1) 2 0x6c6c6177 -- "wall"
    storeU16 (e1 + 1) 6 0x7465     -- "et"
    seedAccountKey (e1 + 1) 8 1
    seedAccountData (e1 + 1) 10 0 32 32
    let e2 := metaEntry d 2
    writeMetaSeeded e2 0 0
    seedLiteralHeader (e2 + 1) 0 6
    storeU32 (e2 + 1) 2 0x6c6c6177
    storeU16 (e2 + 1) 6 0x7465
    seedAccountKey (e2 + 1) 8 1
    seedAccountData (e2 + 1) 10 2 32 32

/-- Write every config field from dirty memory (zeroed first, then filled). -/
@[noinline] def writeConfig (d : Ptr) (configBump listBump shape paused : UInt8) (maxAmount : UInt64)
    (mintKey authorityKey : Ptr) : SolanaM Unit := do
  zeroWords d 0 (CONFIG_SIZE >>> 3)
  storeU32 d offMagic CONFIG_MAGIC
  storeU8  d offConfigBump configBump
  storeU8  d offPaused paused
  storeU8  d offListBump listBump
  storeU8  d offListShape shape
  pubkeyCopy (d + offMint) mintKey
  pubkeyCopy (d + offAuthority) authorityKey
  storeU64 d offMaxAmount maxAmount

/-! ### Handlers -/

@[noinline] def handleInitialize (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64) :
    SolanaM Unit := do
  SolanaM.require (n >= 6) Err.notEnoughAccountKeys
  SolanaM.require (ixLen >= 50) Err.invalidInstructionData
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
  let payer ← AccountView.resolveDup payerRaw 2 mintAuth
  checkSystemProg sysProg
  SolanaM.require (← AccountView.isSigner payer) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable payer) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable validation) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable config) Err.invalidAccountData
  requireHookedMint mint progId
  requireMintAuthority mint mintAuth
  requireEmptySystemAccount validation
  requireEmptySystemAccount config
  let shape ← loadU8 ixPtr 8
  let paused ← loadU8 ixPtr 9
  SolanaM.require (shape <= 1 && paused <= 1) Err.invalidArgument
  let maxAmount ← loadU64 ixPtr 10
  let mintKey := AccountView.keyPtr mint
  -- validation seeds [24B literal][3 × 16B descs], config seeds [8B literal][3 × 16B descs],
  -- 2 × (32B key + 8B bump), 2 × 16B signers = 320 bytes
  let buf ← stackAlloc 320
  let litV := buf
  let arrV := buf + 24
  let litC := buf + 72
  let arrC := buf + 80
  let outV := buf + 128
  let outC := buf + 168
  let sigV := buf + 208
  let sigC := buf + 224
  writeValidationSeed litV
  seedDesc arrV 0 litV VALIDATION_SEED_LEN
  seedDesc arrV 1 mintKey 32
  seedDesc arrV 2 (outV + 32) 1
  storeU64 litC 0 CONFIG_SEED_W
  seedDesc arrC 0 litC 6
  seedDesc arrC 1 mintKey 32
  seedDesc arrC 2 (outC + 32) 1
  -- canonical bumps, and the passed accounts must be exactly those PDAs
  findPda arrV 2 progId outV (outV + 32)
  findPda arrC 2 progId outC (outC + 32)
  SolanaM.require (← pubkeyEq outV (AccountView.keyPtr validation)) HookErr.incorrectAccount
  SolanaM.require (← pubkeyEq outC (AccountView.keyPtr config)) HookErr.incorrectAccount
  let listLen := listSize shape
  let rentV ← getRentExemptMinimum listLen
  createPdaAccount sysProg payer validation listLen rentV progId (← signerFor sigV arrV 3)
  writeValidationList (AccountView.dataPtr validation) shape
  let rentC ← getRentExemptMinimum CONFIG_SIZE
  createPdaAccount sysProg payer config CONFIG_SIZE rentC progId (← signerFor sigC arrC 3)
  writeConfig (AccountView.dataPtr config) (← loadU8 outC 32) (← loadU8 outV 32) shape paused
    maxAmount mintKey (ixPtr + 18)

@[noinline] def handleUpdateList (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64) :
    SolanaM Unit := do
  SolanaM.require (n >= 6) Err.notEnoughAccountKeys
  SolanaM.require (ixLen >= 9) Err.invalidInstructionData
  let validation := a0
  let mint      ← AccountView.nextCursor validation
  let authority ← AccountView.nextCursor mint
  let sysProg   ← AccountView.nextCursor authority
  let config    ← AccountView.nextCursor sysProg
  let payerRaw  ← AccountView.nextCursor config
  AccountView.requireNonDup validation
  AccountView.requireNonDup mint
  AccountView.requireNonDup authority Err.missingRequiredSignature
  AccountView.requireNonDup sysProg
  AccountView.requireNonDup config
  let payer ← AccountView.resolveDup payerRaw 2 authority
  checkSystemProg sysProg
  SolanaM.require (← AccountView.isSigner payer) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable payer) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable validation) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable config) Err.invalidAccountData
  checkConfigAuthority config authority progId
  let mintKey := AccountView.keyPtr mint
  SolanaM.require (← pubkeyEq (AccountView.dataPtr config + offMint) mintKey) HookErr.incorrectAccount
  let _ ← checkMetaListCount validation progId
  let lit ← stackAlloc 24
  writeValidationSeed lit
  SolanaM.require (← pdaMatches3 (AccountView.keyPtr validation) lit VALIDATION_SEED_LEN mintKey
    (AccountView.dataPtr config + offListBump) progId) HookErr.incorrectAccount
  let shape ← loadU8 ixPtr 8
  SolanaM.require (shape <= 1) Err.invalidArgument
  if shape == 0 then
    SolanaM.require (!needsEntries (← loadPolicyConfig config)) errListShape
  let newLen := listSize shape
  let oldLen ← AccountView.dataLen validation
  let rent ← getRentExemptMinimum newLen
  let cur ← AccountView.lamports validation
  if cur < rent then
    systemTransfer sysProg payer validation (rent - cur)
  resizeAccount validation newLen
  if newLen < oldLen then
    -- refund the now-excess rent to the payer (both accounts writable; we own `validation`)
    let cur2 ← AccountView.lamports validation
    let excess := cur2 - rent
    let pl ← AccountView.lamports payer
    AccountView.setLamports validation rent
    AccountView.setLamports payer (← checkedAdd64 pl excess)
  writeValidationList (AccountView.dataPtr validation) shape
  AccountView.writeDataU8 config offListShape shape

@[noinline] def handleSetConfig (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64) :
    SolanaM Unit := do
  SolanaM.require (n >= 2) Err.notEnoughAccountKeys
  SolanaM.require (ixLen >= 60) Err.invalidInstructionData
  let config := a0
  let authority ← AccountView.nextCursor config
  AccountView.requireNonDup config
  AccountView.requireNonDup authority Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable config) Err.invalidAccountData
  checkConfigAuthority config authority progId
  let paused  ← loadU8 ixPtr 8
  let sMode   ← loadU8 ixPtr 9
  let rMode   ← loadU8 ixPtr 10
  let limitOn ← loadU8 ixPtr 11
  SolanaM.require (paused <= 1 && sMode <= 2 && rMode <= 2 && limitOn <= 1) Err.invalidArgument
  -- a list-shape-0 mint cannot turn on rules that need wallet entries (would brick transfers)
  let shape ← AccountView.readDataU8 config offListShape
  SolanaM.require (shape != 0 || (sMode == 0 && rMode == 0 && limitOn == 0)) errListShape
  let d := AccountView.dataPtr config
  storeU8 d offPaused paused
  storeU8 d offSenderMode sMode
  storeU8 d offReceiverMode rMode
  storeU8 d offLimitOn limitOn
  storeU64 d offMaxAmount (← loadU64 ixPtr 12)
  storeU64 d offWalletCap (← loadU64 ixPtr 20)
  pubkeyCopy (d + offAuthority) (ixPtr + 28)

@[noinline] def handleSetWallet (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64) :
    SolanaM Unit := do
  SolanaM.require (n >= 5) Err.notEnoughAccountKeys
  SolanaM.require (ixLen >= 41) Err.invalidInstructionData
  let config := a0
  let entry     ← AccountView.nextCursor config
  let authority ← AccountView.nextCursor entry
  let sysProg   ← AccountView.nextCursor authority
  let payerRaw  ← AccountView.nextCursor sysProg
  AccountView.requireNonDup config
  AccountView.requireNonDup entry
  AccountView.requireNonDup authority Err.missingRequiredSignature
  AccountView.requireNonDup sysProg
  let payer ← AccountView.resolveDup payerRaw 2 authority
  checkSystemProg sysProg
  checkConfigAuthority config authority progId
  SolanaM.require (← AccountView.isWritable entry) Err.invalidAccountData
  let flags ← loadU8 ixPtr 40
  SolanaM.require (flags <= 3) Err.invalidArgument
  let mintKey := AccountView.dataPtr config + offMint
  let walletKey := ixPtr + 8
  if (← pubkeyEq (AccountView.ownerPtr entry) progId) then
    let st ← readEntry entry mintKey walletKey progId false
    SolanaM.require (st != 0) HookErr.incorrectAccount
    AccountView.writeDataU8 entry entFlags flags
  else
    SolanaM.require (← AccountView.isSigner payer) Err.missingRequiredSignature
    SolanaM.require (← AccountView.isWritable payer) Err.invalidAccountData
    requireEmptySystemAccount entry
    -- 4 × 16B seeds + 8B literal + 32B key + 8B bump + 16B signer
    let buf ← stackAlloc 128
    let key := buf + 72
    walletSeeds buf (buf + 64) mintKey walletKey (key + 32)
    findPda buf 3 progId key (key + 32)
    SolanaM.require (← pubkeyEq key (AccountView.keyPtr entry)) HookErr.incorrectAccount
    let rent ← getRentExemptMinimum ENTRY_SIZE
    createPdaAccount sysProg payer entry ENTRY_SIZE rent progId (← signerFor (buf + 112) buf 4)
    let d := AccountView.dataPtr entry
    zeroWords d 0 (ENTRY_SIZE >>> 3)
    storeU32 d offMagic ENTRY_MAGIC
    storeU8  d entBump (← loadU8 key 32)
    storeU8  d entFlags flags
    pubkeyCopy (d + entMint) mintKey
    pubkeyCopy (d + entWallet) walletKey

/-- Final step of `Execute`: decide, and on allow record the sender's running total. -/
@[inline] def applyPolicy (cfg : PolicyConfig) (t : Transfer) (srcEntry : AccountView) : SolanaM Unit := do
  SolanaM.require (policy cfg t) errTransferDenied
  if cfg.limitOn then
    AccountView.writeDataU64 srcEntry entSent (t.srcSent + t.amount)

@[noinline] def handleExecute (a0 : AccountView) (n : UInt64) (progId : Ptr) (ix : LeanSVM.ByteSlice) :
    SolanaM Unit := do
  SolanaM.require (n >= 6) Err.notEnoughAccountKeys
  let amount ← parseExecuteAmount ix
  let source     := a0
  let mint       ← AccountView.nextCursor source
  let destRaw    ← AccountView.nextCursor mint
  let authority  ← AccountView.nextCursor destRaw
  let validation ← AccountView.nextCursor authority
  let config     ← AccountView.nextCursor validation
  AccountView.requireNonDup source HookErr.incorrectAccount
  AccountView.requireNonDup mint HookErr.incorrectAccount
  AccountView.requireNonDup validation HookErr.incorrectAccount
  AccountView.requireNonDup config HookErr.incorrectAccount
  -- a self-transfer passes the source again as destination
  let dest ← AccountView.resolveDup destRaw 0 source HookErr.incorrectAccount
  let mintKey := AccountView.keyPtr mint
  -- token accounts of this mint, both mid-transfer (blocks direct calls)
  requireTokenAccountOfMint source mintKey
  requireTokenAccountOfMint dest mintKey
  requireTransferring source
  requireTransferring dest
  -- config: ours, bound to this mint
  checkConfig config progId
  SolanaM.require (← pubkeyEq (AccountView.dataPtr config + offMint) mintKey) HookErr.incorrectAccount
  -- validation: ours, well-formed, exactly PDA(["extra-account-metas", mint, listBump])
  let count ← checkMetaListCount validation progId
  let lit ← stackAlloc 24
  writeValidationSeed lit
  SolanaM.require (← pdaMatches3 (AccountView.keyPtr validation) lit VALIDATION_SEED_LEN mintKey
    (AccountView.dataPtr config + offListBump) progId) HookErr.incorrectAccount
  let cfg ← loadPolicyConfig config
  let srcOwnerPtr := AccountView.dataPtr source + Token2022.accOwnerOffset
  let dstOwnerPtr := AccountView.dataPtr dest + Token2022.accOwnerOffset
  let srcOwner ← loadKey srcOwnerPtr
  let dstOwner ← loadKey dstOwnerPtr
  if count == 1 then
    SolanaM.require (!needsEntries cfg) errListShape
    applyPolicy cfg { amount, srcOwner, dstOwner, srcListed := false, dstListed := false, srcSent := 0 } source
  else
    SolanaM.require (count == 3 && n >= 8) HookErr.incorrectAccount
    let srcEntry ← AccountView.nextCursor config
    let dstRaw   ← AccountView.nextCursor srcEntry
    AccountView.requireNonDup srcEntry HookErr.incorrectAccount
    -- same owner on both sides resolves to the same entry (account index 6)
    let dstEntry ← AccountView.resolveDup dstRaw 6 srcEntry HookErr.incorrectAccount
    let srcSt ← readEntry srcEntry mintKey srcOwnerPtr progId (cfg.senderMode == MODE_BLOCK)
    let dstSt ← readEntry dstEntry mintKey dstOwnerPtr progId (cfg.receiverMode == MODE_BLOCK)
    let srcSent ← if cfg.limitOn then
        SolanaM.require (srcSt != 0) errTransferDenied
        SolanaM.require (← AccountView.isWritable srcEntry) HookErr.incorrectAccount
        AccountView.readDataU64 srcEntry entSent
      else pure 0
    applyPolicy cfg {
      amount, srcOwner, dstOwner,
      srcListed := (srcSt &&& FLAG_SENDER.toUInt64) != 0,
      dstListed := (dstSt &&& FLAG_RECEIVER.toUInt64) != 0,
      srcSent } srcEntry

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (n, a0, ix, progId) ← Input.parseIxOnly input
  SolanaM.require (ix.len >= 8) Err.invalidInstructionData
  let disc ← loadU64 ix.ptr 0
  if disc == EXECUTE_DISC then
    handleExecute a0 n progId ix
  else if disc == SET_WALLET_DISC then
    handleSetWallet a0 n progId ix.ptr ix.len
  else if disc == SET_CONFIG_DISC then
    handleSetConfig a0 n progId ix.ptr ix.len
  else if disc == INIT_EXTRA_METAS_DISC then
    handleInitialize a0 n progId ix.ptr ix.len
  else if disc == UPDATE_EXTRA_METAS_DISC then
    handleUpdateList a0 n progId ix.ptr ix.len
  else
    SolanaM.fail Err.invalidInstructionData

/-! ### Formal Verification Theorems (Kernel-Checked, 0 `sorry`) -/

/-- Formal theorem: paused ⇒ every transfer is denied, whatever the amount, parties or lists. -/
theorem policy_paused_denies (cfg : PolicyConfig) (t : Transfer) (h : cfg.paused = true) :
    policy cfg t = false := by
  simp [policy, h]

/-- Formal theorem: an amount over the per-transfer cap is denied. -/
theorem policy_over_cap_denies (cfg : PolicyConfig) (t : Transfer) (h : cfg.maxAmount < t.amount) :
    policy cfg t = false := by
  have : ¬ t.amount ≤ cfg.maxAmount := fun hle => absurd h (UInt64.not_lt.mpr hle)
  simp [policy, this]

/-- Formal theorem: sender allowlist ⇒ an unlisted sender is denied. -/
theorem policy_sender_allowlist (cfg : PolicyConfig) (t : Transfer)
    (hm : cfg.senderMode = MODE_ALLOW) (hl : t.srcListed = false) : policy cfg t = false := by
  simp [policy, listOk, hm, hl, MODE_ALLOW, MODE_BLOCK]

/-- Formal theorem: sender blocklist ⇒ a listed sender is denied. -/
theorem policy_sender_blocklist (cfg : PolicyConfig) (t : Transfer)
    (hm : cfg.senderMode = MODE_BLOCK) (hl : t.srcListed = true) : policy cfg t = false := by
  simp [policy, listOk, hm, hl, MODE_ALLOW, MODE_BLOCK]

/-- Formal theorem: receiver allowlist ⇒ an unlisted receiver is denied. -/
theorem policy_receiver_allowlist (cfg : PolicyConfig) (t : Transfer)
    (hm : cfg.receiverMode = MODE_ALLOW) (hl : t.dstListed = false) : policy cfg t = false := by
  simp [policy, listOk, hm, hl, MODE_ALLOW, MODE_BLOCK]

/-- Formal theorem: receiver blocklist ⇒ a listed receiver is denied. -/
theorem policy_receiver_blocklist (cfg : PolicyConfig) (t : Transfer)
    (hm : cfg.receiverMode = MODE_BLOCK) (hl : t.dstListed = true) : policy cfg t = false := by
  simp [policy, listOk, hm, hl, MODE_ALLOW, MODE_BLOCK]

/-- Formal theorem: with the limit on, an allowed transfer keeps the sender's running total
    within `walletCap` over ℕ — so the `srcSent + amount` written back never wraps. -/
theorem policy_limit_bounded (cfg : PolicyConfig) (t : Transfer)
    (hon : cfg.limitOn = true) (h : policy cfg t = true) :
    t.srcSent.toNat + t.amount.toNat ≤ cfg.walletCap.toNat ∧
    (t.srcSent + t.amount).toNat = t.srcSent.toNat + t.amount.toNat := by
  simp only [policy, limitOk, hon, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨_, ha, hs⟩ := h
  have ha' := UInt64.le_iff_toNat_le.mp ha
  have hs' := UInt64.le_iff_toNat_le.mp hs
  rw [UInt64.toNat_sub_of_le _ _ ha] at hs'
  have hcap := cfg.walletCap.toNat_lt
  refine ⟨by omega, ?_⟩
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]

/-- Formal theorem: exact characterisation of an allowed transfer. -/
theorem policy_allows_iff (cfg : PolicyConfig) (t : Transfer) :
    policy cfg t = true ↔
      cfg.paused = false ∧ t.amount ≤ cfg.maxAmount ∧
      listOk cfg.senderMode t.srcListed = true ∧ listOk cfg.receiverMode t.dstListed = true ∧
      limitOk cfg t = true := by
  simp [policy, Bool.and_assoc]

/-- Formal theorem: `Execute`'s final step returning `ok` implies `policy = true`. -/
theorem applyPolicy_ok_allows (cfg : PolicyConfig) (t : Transfer) (e : AccountView)
    (s s' : SvmState) (h : applyPolicy cfg t e s = .ok () s') : policy cfg t = true := by
  unfold applyPolicy SolanaM.require SolanaM.fail at h
  simp only [Bind.bind, SolanaM.bind] at h
  by_cases hp : policy cfg t = true
  · exact hp
  · simp [hp] at h

/-- Formal theorem: on a denied transfer the final step fails with `errTransferDenied` and
    leaves memory untouched (no running-total write). -/
theorem applyPolicy_denied (cfg : PolicyConfig) (t : Transfer) (e : AccountView) (s : SvmState)
    (h : policy cfg t = false) : applyPolicy cfg t e s = .err errTransferDenied s := by
  unfold applyPolicy SolanaM.require SolanaM.fail
  simp [Bind.bind, SolanaM.bind, h]

/-- Formal theorem: a config that needs no wallet entries ignores list membership. -/
theorem policy_off_ignores_lists (cfg : PolicyConfig) (t : Transfer)
    (h : needsEntries cfg = false) (a b : Bool) :
    policy cfg { t with srcListed := a, dstListed := b } = policy cfg t := by
  simp only [needsEntries, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at h
  obtain ⟨⟨hs, hr⟩, hl⟩ := h
  simp [policy, listOk, limitOk, hs, hr, hl, MODE_ALLOW, MODE_BLOCK, MODE_OFF]

set_option maxRecDepth 40000 in
/-- `SET_CONFIG_DISC` / `SET_WALLET_DISC` are the SHA-256 discriminators of their names and
    distinct from each other and from the interface ones. -/
theorem program_discs_spec :
    discOf "lean-svm-transfer-hook:set-config" = SET_CONFIG_DISC ∧
    discOf "lean-svm-transfer-hook:set-wallet" = SET_WALLET_DISC ∧
    [SET_CONFIG_DISC, SET_WALLET_DISC, EXECUTE_DISC, INIT_EXTRA_METAS_DISC,
      UPDATE_EXTRA_METAS_DISC].Nodup := by
  refine ⟨rfl, rfl, by decide⟩

/-- Layout sanity: fields are disjoint, end exactly at the 8-aligned sizes, and the two list
    shapes have the interface sizes. -/
theorem layout_spec :
    offWalletCap + 8 = CONFIG_SIZE ∧ CONFIG_SIZE % 8 = 0 ∧ offMaxAmount + 8 = offWalletCap ∧
    offAuthority + 32 = offMaxAmount ∧ offMint + 32 = offAuthority ∧ offLimitOn < offMint ∧
    entSent + 8 + 8 = ENTRY_SIZE ∧ ENTRY_SIZE % 8 = 0 ∧ entWallet + 32 = entSent ∧
    entMint + 32 = entWallet ∧
    (listSize 0).toNat = metaListSize 1 ∧ (listSize 1).toNat = metaListSize 3 := by decide

/-- The seed words spell `"config"` and `"wallet"`, and the list's packed seed configs are what
    `spl-tlv-account-resolution` packs for `[Literal, AccountKey 1(, AccountData)]`. -/
theorem seed_words_spec :
    leU64 (ascii "config") = CONFIG_SEED_W ∧ leU64 (ascii "wallet") = WALLET_SEED_W ∧
    leU64 ((ascii "config").take 4) = 0x666e6f63 ∧ leU64 ((ascii "config").drop 4) = 0x6769 ∧
    leU64 ((ascii "wallet").take 4) = 0x6c6c6177 ∧ leU64 ((ascii "wallet").drop 4) = 0x7465 ∧
    packSeeds [.literal (ascii "wallet"), .accountKey 1, .accountData 0 32 32] =
      some ([1, 6, 0x77, 0x61, 0x6c, 0x6c, 0x65, 0x74, 3, 1, 4, 0, 32, 32] ++ List.replicate 18 0) := by
  decide

end Examples.TransferHook

namespace Examples.TransferHook

/-! ### Memory-Level Writer Specs (`SvmState.mem`, arbitrary dirty memory) -/

/-- Packed seed config of the config meta: `[Literal "config", AccountKey 1]`. -/
def configSeedCfg : List UInt8 := [1, 6, 0x63, 0x6f, 0x6e, 0x66, 0x69, 0x67, 3, 1] ++ List.replicate 22 0
/-- Packed seed config of a wallet meta: `[Literal "wallet", AccountKey 1, AccountData(i, 32, 32)]`. -/
def walletSeedCfg (i : UInt8) : List UInt8 :=
  [1, 6, 0x77, 0x61, 0x6c, 0x6c, 0x65, 0x74, 3, 1, 4, i, 32, 32] ++ List.replicate 18 0

/-- The interface bytes of the two shipped list shapes. -/
def shapeBytes : UInt8 → List UInt8
  | 0 => encodeMetaList [encodeMeta 1 configSeedCfg false false]
  | _ => encodeMetaList [encodeMeta 1 configSeedCfg false false,
                         encodeMeta 1 (walletSeedCfg 0) false true,
                         encodeMeta 1 (walletSeedCfg 2) false false]

/-- The seed configs are exactly what `spl-tlv-account-resolution` packs. -/
theorem shape_seed_cfgs_packed :
    packSeeds [.literal (ascii "config"), .accountKey 1] = some configSeedCfg ∧
    packSeeds [.literal (ascii "wallet"), .accountKey 1, .accountData 0 32 32] = some (walletSeedCfg 0) ∧
    packSeeds [.literal (ascii "wallet"), .accountKey 1, .accountData 2 32 32] = some (walletSeedCfg 2) := by
  decide

/-- Final state of a `SolanaM` step (on success or failure). -/
def stateAfter (m : SolanaM Unit) (s : SvmState) : SvmState :=
  match m s with
  | .ok _ s' => s'
  | .err _ s' => s'

/-- `true` iff a `SolanaM` step succeeds. -/
def succeeds (m : SolanaM Unit) (s : SvmState) : Bool :=
  match m s with
  | .ok _ _ => true
  | .err _ _ => false

/-- Fixed, 8-aligned account-data base used by the memory-level writer theorems. -/
abbrev specBase : UInt64 := 0x400000060

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- Formal theorem: starting from ARBITRARY dirty memory `s`, the runtime list writer leaves
    exactly the interface bytes `shapeBytes 0` (51 B) — every byte is written, none is inherited. -/
theorem writeValidationList_shape0_exact (s : SvmState) :
    succeeds (writeValidationList specBase 0) s = true ∧
    (stateAfter (writeValidationList specBase 0) s).readBytes specBase 51 = shapeBytes 0 := by
  exact ⟨rfl, rfl⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- Formal theorem: the same for list shape 1 (121 B, three metas). -/
theorem writeValidationList_shape1_exact (s : SvmState) :
    succeeds (writeValidationList specBase 1) s = true ∧
    (stateAfter (writeValidationList specBase 1) s).readBytes specBase 121 = shapeBytes 1 := by
  exact ⟨rfl, rfl⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- Formal theorem (dirty-buffer init, SKILL #2): from ARBITRARY dirty memory and for ANY field
    values, the config writer leaves the magic `"THCF"`, zeroed rule bytes `[8..16)` (modes and
    limit OFF, reserved zero) and a zeroed `walletCap` `[88..96)` — no byte is inherited. -/
theorem writeConfig_zero_inits_dirty_mem (s : SvmState) (cb lb shape paused : UInt8) (maxAmount : UInt64) :
    succeeds (writeConfig specBase cb lb shape paused maxAmount 0x400002000 0x400003000) s = true ∧
    let s' := stateAfter (writeConfig specBase cb lb shape paused maxAmount 0x400002000 0x400003000) s
    s'.readBytes specBase 4 = [0x54, 0x48, 0x43, 0x46] ∧
    s'.readBytes (specBase + 4) 4 = [cb, paused, lb, shape] ∧
    s'.readBytes (specBase + 8) 8 = List.replicate 8 0 ∧
    s'.readBytes (specBase + 88) 8 = List.replicate 8 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> with_unfolding_all rfl

end Examples.TransferHook
