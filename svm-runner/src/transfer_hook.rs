//! LiteSVM end-to-end, differential & fuzz suite for `Examples.TransferHook` +
//! `Examples.HookedTransfer` against REAL SPL Token-2022 (zero mocks), the official
//! `spl-tlv-account-resolution` list encoder and the official off-chain extra-account resolver.

use {
    super::{load_so, SPL_TOKEN_2022_ID, SPL_TOKEN_ID, SYSTEM_PROGRAM_ID},
    litesvm::LiteSVM,
    solana_account::Account,
    solana_address::Address,
    solana_instruction::{account_meta::AccountMeta, Instruction},
    solana_keypair::Keypair,
    solana_message::Message,
    solana_signer::Signer,
    solana_transaction::Transaction,
    spl_tlv_account_resolution::{account::ExtraAccountMeta, seeds::Seed, state::ExtraAccountMetaList},
    spl_token_2022_interface::{
        extension::{self, BaseStateWithExtensions, ExtensionType},
        instruction as t22,
        state::{Account as TokenAccount, AccountState, Mint},
    },
    spl_transfer_hook_interface::instruction::ExecuteInstruction,
    std::{
        future::Future,
        pin::pin,
        sync::{
            atomic::{AtomicBool, AtomicU64, Ordering},
            Mutex,
        },
        task::{Context, Poll, Waker},
    },
};

// ---------------------------------------------------------------------------------
// Constants (mirror `Examples/TransferHook.lean`)
// ---------------------------------------------------------------------------------

const EXECUTE_DISC: [u8; 8] = [105, 37, 101, 197, 75, 251, 102, 26];
const INIT_DISC: [u8; 8] = [43, 34, 13, 49, 167, 88, 235, 235];
const UPDATE_DISC: [u8; 8] = [157, 105, 42, 146, 102, 85, 241, 174];
const SET_CONFIG_DISC: [u8; 8] = [152, 193, 193, 15, 46, 216, 211, 175];
const SET_WALLET_DISC: [u8; 8] = [127, 72, 10, 84, 190, 222, 213, 198];
const ERR_OUTSIDE_TRANSFER: u32 = 2_110_272_655;
const ERR_INCORRECT_ACCOUNT: u32 = 2_110_272_652;
const ERR_INCORRECT_MINT_AUTH: u32 = 2_110_272_654;
const ERR_DENIED: u32 = 0x7444;
const ERR_LIST_SHAPE: u32 = 0x7445;
const CONFIG_SIZE: usize = 96;
const ENTRY_SIZE: usize = 88;
const DEC: u8 = 6;

// ---------------------------------------------------------------------------------
// Small helpers
// ---------------------------------------------------------------------------------

// ---------------------------------------------------------------------------------
// Lean-vs-Rust differential harness: every suite runs once per implementation with identical,
// deterministic keys / addresses; every transaction outcome + resulting account state is traced.
// ---------------------------------------------------------------------------------

static KP_NEXT: AtomicU64 = AtomicU64::new(1);
static ADDR_NEXT: AtomicU64 = AtomicU64::new(1);
static RUST_RUN: AtomicBool = AtomicBool::new(false);
static TRACE: Mutex<Vec<String>> = Mutex::new(Vec::new());

/// The Lean hook binary under `build/`: `transfer_hook.so`, or the file named by `HOOK_SO`
/// (for example `HOOK_SO=transfer_hook.cert.so` for the `--certify` build).
fn lean_hook_so() -> &'static str {
    static NAME: std::sync::OnceLock<String> = std::sync::OnceLock::new();
    NAME.get_or_init(|| std::env::var("HOOK_SO").unwrap_or_else(|_| "transfer_hook.so".into()))
}

/// The hook binary under test (`Examples.TransferHook` or its `#![no_std]` Rust twin).
fn hook_so() -> &'static str {
    if RUST_RUN.load(Ordering::Relaxed) { "rust/rust_transfer_hook.so" } else { lean_hook_so() }
}

/// Deterministic, resettable unique addresses (identical across the Lean and Rust runs).
fn uniq() -> Address {
    let n = ADDR_NEXT.fetch_add(1, Ordering::Relaxed);
    let mut b = [0xA5u8; 32];
    b[..8].copy_from_slice(&n.to_le_bytes());
    Address::new_from_array(b)
}

/// Suite banners are printed once (on the Lean run).
macro_rules! say { ($($t:tt)*) => { if !RUST_RUN.load(Ordering::Relaxed) { println!($($t)*); } }; }

fn hex(b: &[u8]) -> String { b.iter().map(|x| format!("{x:02x}")).collect() }

/// Record one transaction: its input, its outcome, and the full state of every account it names.
fn trace(svm: &LiteSVM, ixs: &[Instruction], res: &TxResult) {
    use sha2::{Digest, Sha256};
    let mut e = String::new();
    for ix in ixs {
        e += &format!("ix prog={} data={} accts=[", ix.program_id, hex(&ix.data));
        for m in &ix.accounts { e += &format!("{}{}{} ", m.pubkey, if m.is_signer { "s" } else { "" }, if m.is_writable { "w" } else { "" }); }
        e += "]\n";
    }
    e += &match res { Ok(_) => "=> Ok".to_string(), Err(x) => format!("=> {:?}", x.err) };
    let mut seen = vec![];
    for m in ixs.iter().flat_map(|ix| ix.accounts.iter()) {
        if seen.contains(&m.pubkey) { continue; }
        seen.push(m.pubkey);
        if let Some(a) = svm.get_account(&m.pubkey) {
            if a.executable { continue; }
            let h = Sha256::digest(&a.data);
            e += &format!("\n   {} owner={} lamports={} len={} data#{}", m.pubkey, a.owner, a.lamports, a.data.len(), hex(&h[..8]));
        }
    }
    TRACE.lock().unwrap().push(e);
}

/// Deterministic keypairs (fixed CU numbers: PDA bump searches depend on the keys).
fn kp() -> Keypair {
    let n = KP_NEXT.fetch_add(1, Ordering::Relaxed);
    let mut secret = [0x4Cu8; 32];
    secret[..8].copy_from_slice(&n.to_le_bytes());
    Keypair::new_from_array(secret)
}

/// Deterministic xorshift64* PRNG (fixed seeds -> reproducible fuzz runs).
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }
    fn below(&mut self, n: u64) -> u64 { self.next() % n }
    fn coin(&mut self) -> bool { self.next() & 1 == 1 }
}

/// Drive an always-ready future (the off-chain resolver only awaits our synchronous fetch).
fn block_on<F: Future>(f: F) -> F::Output {
    let mut f = pin!(f);
    let mut cx = Context::from_waker(Waker::noop());
    loop {
        if let Poll::Ready(v) = f.as_mut().poll(&mut cx) {
            return v;
        }
    }
}

type TxResult = litesvm::types::TransactionResult;

/// Send `ixs` in one transaction, always on a fresh blockhash (identical retries are legal).
fn send(svm: &mut LiteSVM, payer: &Keypair, signers: &[&Keypair], ixs: &[Instruction]) -> TxResult {
    svm.expire_blockhash();
    let msg = Message::new(ixs, Some(&payer.pubkey()));
    let mut all: Vec<&Keypair> = vec![payer];
    let needed = |k: &Address| ixs.iter().any(|ix| ix.accounts.iter().any(|m| m.is_signer && m.pubkey == *k));
    for s in signers {
        if needed(&s.pubkey()) && !all.iter().any(|k| k.pubkey() == s.pubkey()) {
            all.push(s);
        }
    }
    let res = svm.send_transaction(Transaction::new(&all, msg, svm.latest_blockhash()));
    trace(svm, ixs, &res);
    res
}

fn err_text(res: TxResult, what: &str) -> String {
    match res {
        Ok(_) => panic!("{what}: expected failure but the transaction succeeded"),
        Err(e) => format!("{:?}", e.err),
    }
}

fn expect_custom(res: TxResult, code: u32, what: &str) {
    let e = err_text(res, what);
    assert!(e.contains(&format!("Custom({code})")), "{what}: expected Custom({code}), got {e}");
}

/// A failure that is a clean program error: never an access violation / VM abort.
fn expect_clean_err(res: TxResult, what: &str) -> String {
    let e = err_text(res, what);
    assert!(!e.contains("ProgramFailedToComplete"), "{what}: VM abort instead of a clean error: {e}");
    e
}

fn balance(svm: &LiteSVM, acc: &Address) -> u64 {
    u64::from_le_bytes(svm.get_account(acc).unwrap().data[64..72].try_into().unwrap())
}

// ---------------------------------------------------------------------------------
// Token-2022 fixtures (built with the official `spl-token-2022-interface` instruction builders)
// ---------------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq)]
enum MintExt { TransferFee, Metadata, PermanentDelegate, DefaultState }

fn create_mint(svm: &mut LiteSVM, payer: &Keypair, auth: &Keypair, hook: Address, exts: &[MintExt]) -> Address {
    let mint = uniq();
    let mut types = vec![ExtensionType::TransferHook];
    for e in exts {
        types.push(match e {
            MintExt::TransferFee => ExtensionType::TransferFeeConfig,
            MintExt::Metadata => ExtensionType::MetadataPointer,
            MintExt::PermanentDelegate => ExtensionType::PermanentDelegate,
            MintExt::DefaultState => ExtensionType::DefaultAccountState,
        });
    }
    // Put some extensions BEFORE TransferHook in the TLV area, so the hook's walk has to skip them.
    types.rotate_left(1);
    let len = ExtensionType::try_calculate_account_len::<Mint>(&types).unwrap();
    svm.set_account(mint, Account { lamports: 1_000_000_000, data: vec![0; len], owner: SPL_TOKEN_2022_ID, ..Default::default() }).unwrap();
    let mut ixs = vec![];
    for t in &types {
        ixs.push(match t {
            ExtensionType::TransferHook =>
                extension::transfer_hook::instruction::initialize(&SPL_TOKEN_2022_ID, &mint, Some(auth.pubkey()), Some(hook)).unwrap(),
            ExtensionType::TransferFeeConfig =>
                extension::transfer_fee::instruction::initialize_transfer_fee_config(&SPL_TOKEN_2022_ID, &mint, Some(&auth.pubkey()), Some(&auth.pubkey()), 100, 1_000).unwrap(),
            ExtensionType::MetadataPointer =>
                extension::metadata_pointer::instruction::initialize(&SPL_TOKEN_2022_ID, &mint, Some(auth.pubkey()), Some(mint)).unwrap(),
            ExtensionType::PermanentDelegate =>
                t22::initialize_permanent_delegate(&SPL_TOKEN_2022_ID, &mint, &auth.pubkey()).unwrap(),
            ExtensionType::DefaultAccountState =>
                extension::default_account_state::instruction::initialize_default_account_state(&SPL_TOKEN_2022_ID, &mint, &AccountState::Initialized).unwrap(),
            _ => unreachable!(),
        });
    }
    ixs.push(t22::initialize_mint2(&SPL_TOKEN_2022_ID, &mint, &auth.pubkey(), None, DEC).unwrap());
    send(svm, payer, &[], &ixs).expect("mint init failed");
    if exts.contains(&MintExt::Metadata) {
        let ix = spl_token_metadata_interface::instruction::initialize(
            &SPL_TOKEN_2022_ID, &mint, &auth.pubkey(), &mint, &auth.pubkey(),
            "Lean Hook".into(), "LHK".into(), "https://example.invalid/lhk.json".into());
        send(svm, payer, &[auth], &[ix]).expect("token metadata init failed");
    }
    mint
}

fn create_token_account(svm: &mut LiteSVM, payer: &Keypair, mint: Address, owner: Address, immutable_owner: bool) -> Address {
    let acc = uniq();
    let mint_data = svm.get_account(&mint).unwrap().data;
    let mint_state = extension::StateWithExtensions::<Mint>::unpack(&mint_data).unwrap();
    let mut types = ExtensionType::get_required_init_account_extensions(&mint_state.get_extension_types().unwrap());
    if immutable_owner {
        types.insert(0, ExtensionType::ImmutableOwner);
    }
    let len = ExtensionType::try_calculate_account_len::<TokenAccount>(&types).unwrap();
    svm.set_account(acc, Account { lamports: 10_000_000, data: vec![0; len], owner: SPL_TOKEN_2022_ID, ..Default::default() }).unwrap();
    let mut ixs = vec![];
    if immutable_owner {
        ixs.push(t22::initialize_immutable_owner(&SPL_TOKEN_2022_ID, &acc).unwrap());
    }
    ixs.push(t22::initialize_account3(&SPL_TOKEN_2022_ID, &acc, &mint, &owner).unwrap());
    send(svm, payer, &[], &ixs).expect("token account init failed");
    acc
}

fn mint_to(svm: &mut LiteSVM, payer: &Keypair, mint: Address, dest: Address, auth: &Keypair, amount: u64) {
    let ix = t22::mint_to(&SPL_TOKEN_2022_ID, &mint, &dest, &auth.pubkey(), &[], amount).unwrap();
    send(svm, payer, &[auth], &[ix]).expect("mint_to failed");
}

/// Offset of `TransferHookAccount.transferring` inside a Token-2022 token account.
fn transferring_offset(data: &[u8]) -> usize {
    let mut off = 166;
    while off + 4 <= data.len() {
        let t = u16::from_le_bytes([data[off], data[off + 1]]);
        let l = u16::from_le_bytes([data[off + 2], data[off + 3]]) as usize;
        if t == 15 {
            return off + 4;
        }
        off += 4 + l;
    }
    panic!("no TransferHookAccount extension")
}

fn set_transferring(svm: &mut LiteSVM, acc: &Address, on: bool) {
    let mut a = svm.get_account(acc).unwrap();
    let off = transferring_offset(&a.data);
    a.data[off] = on as u8;
    svm.set_account(*acc, a).unwrap();
}

// ---------------------------------------------------------------------------------
// Hook instructions
// ---------------------------------------------------------------------------------

struct Pdas { validation: Address, config: Address }

fn pdas(mint: &Address, hook: &Address) -> Pdas {
    Pdas {
        validation: Address::find_program_address(&[b"extra-account-metas", mint.as_ref()], hook).0,
        config: Address::find_program_address(&[b"config", mint.as_ref()], hook).0,
    }
}

fn entry_pda(mint: &Address, wallet: &Address, hook: &Address) -> (Address, u8) {
    Address::find_program_address(&[b"wallet", mint.as_ref(), wallet.as_ref()], hook)
}

fn init_ix(hook: Address, mint: Address, p: &Pdas, mint_auth: Address, payer: Address, shape: u8, paused: u8, max: u64, authority: Address) -> Instruction {
    let mut data = INIT_DISC.to_vec();
    data.extend_from_slice(&[shape, paused]);
    data.extend_from_slice(&max.to_le_bytes());
    data.extend_from_slice(authority.as_ref());
    Instruction {
        program_id: hook,
        accounts: vec![
            AccountMeta::new(p.validation, false),
            AccountMeta::new_readonly(mint, false),
            AccountMeta::new_readonly(mint_auth, true),
            AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
            AccountMeta::new(p.config, false),
            AccountMeta::new(payer, true),
        ],
        data,
    }
}

fn update_ix(hook: Address, mint: Address, p: &Pdas, authority: Address, payer: Address, shape: u8) -> Instruction {
    let mut data = UPDATE_DISC.to_vec();
    data.push(shape);
    Instruction {
        program_id: hook,
        accounts: vec![
            AccountMeta::new(p.validation, false),
            AccountMeta::new_readonly(mint, false),
            AccountMeta::new_readonly(authority, true),
            AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
            AccountMeta::new(p.config, false),
            AccountMeta::new(payer, true),
        ],
        data,
    }
}

#[derive(Clone, Copy, Debug)]
struct Cfg { paused: bool, s_mode: u8, r_mode: u8, limit: bool, max: u64, cap: u64 }

fn set_config_ix(hook: Address, config: Address, authority: Address, c: Cfg, new_auth: Address) -> Instruction {
    let mut data = SET_CONFIG_DISC.to_vec();
    data.extend_from_slice(&[c.paused as u8, c.s_mode, c.r_mode, c.limit as u8]);
    data.extend_from_slice(&c.max.to_le_bytes());
    data.extend_from_slice(&c.cap.to_le_bytes());
    data.extend_from_slice(new_auth.as_ref());
    Instruction {
        program_id: hook,
        accounts: vec![AccountMeta::new(config, false), AccountMeta::new_readonly(authority, true)],
        data,
    }
}

fn set_wallet_ix(hook: Address, config: Address, mint: Address, wallet: Address, flags: u8, authority: Address, payer: Address) -> Instruction {
    let mut data = SET_WALLET_DISC.to_vec();
    data.extend_from_slice(wallet.as_ref());
    data.push(flags);
    Instruction {
        program_id: hook,
        accounts: vec![
            AccountMeta::new_readonly(config, false),
            AccountMeta::new(entry_pda(&mint, &wallet, &hook).0, false),
            AccountMeta::new_readonly(authority, true),
            AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
            AccountMeta::new(payer, true),
        ],
        data,
    }
}

/// Direct `Execute` (only succeeds while the token accounts carry the `transferring` flag).
fn execute_ix(hook: Address, src: Address, mint: Address, dst: Address, owner: Address, validation: Address, config: Address, entries: Option<(Address, Address)>, amount: u64) -> Instruction {
    let mut data = EXECUTE_DISC.to_vec();
    data.extend_from_slice(&amount.to_le_bytes());
    let mut accounts = vec![
        AccountMeta::new_readonly(src, false),
        AccountMeta::new_readonly(mint, false),
        AccountMeta::new_readonly(dst, false),
        AccountMeta::new_readonly(owner, false),
        AccountMeta::new_readonly(validation, false),
        AccountMeta::new_readonly(config, false),
    ];
    if let Some((s, d)) = entries {
        accounts.push(AccountMeta::new(s, false));
        accounts.push(AccountMeta::new_readonly(d, false));
    }
    Instruction { program_id: hook, accounts, data }
}

/// Official off-chain resolution: appends the extra accounts exactly as wallets / CLIs do.
fn resolve(svm: &LiteSVM, ix: &mut Instruction, hook: Address, src: Address, mint: Address, dst: Address, auth: Address, amount: u64) {
    let fetch = |addr: Address| {
        let data = svm.get_account(&addr).map(|a| a.data);
        async move { Ok(data) }
    };
    block_on(spl_transfer_hook_interface::offchain::add_extra_account_metas_for_execute(
        ix, &hook, &src, &mint, &dst, &auth, amount, fetch,
    ))
    .expect("off-chain extra-account resolution failed");
}

/// `TransferChecked` with extra accounts resolved by the official off-chain helper.
fn transfer_ix(svm: &LiteSVM, hook: Address, src: Address, mint: Address, dst: Address, auth: Address, signers: &[&Address], amount: u64) -> Instruction {
    let mut ix = t22::transfer_checked(&SPL_TOKEN_2022_ID, &src, &mint, &dst, &auth, signers, amount, DEC).unwrap();
    resolve(svm, &mut ix, hook, src, mint, dst, auth, amount);
    ix
}

/// Official `ExtraAccountMetaList::init` bytes for list shape 0 / 1.
fn official_list(shape: u8) -> Vec<u8> {
    let config = ExtraAccountMeta::new_with_seeds(
        &[Seed::Literal { bytes: b"config".to_vec() }, Seed::AccountKey { index: 1 }], false, false).unwrap();
    let mut metas = vec![config];
    if shape == 1 {
        for (idx, writable) in [(0u8, true), (2u8, false)] {
            metas.push(ExtraAccountMeta::new_with_seeds(&[
                Seed::Literal { bytes: b"wallet".to_vec() },
                Seed::AccountKey { index: 1 },
                Seed::AccountData { account_index: idx, data_index: 32, length: 32 },
            ], false, writable).unwrap());
        }
    }
    let mut buf = vec![0u8; ExtraAccountMetaList::size_of(metas.len()).unwrap()];
    ExtraAccountMetaList::init::<ExecuteInstruction>(&mut buf, &metas).unwrap();
    buf
}

fn entry_bytes(mint: &Address, wallet: &Address, bump: u8, flags: u8, sent: u64) -> Vec<u8> {
    let mut d = vec![0u8; ENTRY_SIZE];
    d[0..4].copy_from_slice(b"THWE");
    d[4] = bump;
    d[5] = flags;
    d[8..40].copy_from_slice(mint.as_ref());
    d[40..72].copy_from_slice(wallet.as_ref());
    d[72..80].copy_from_slice(&sent.to_le_bytes());
    d
}

/// Rust mirror of the Lean `policy` (`Examples/TransferHook.lean`), plus `Execute`'s
/// "the limit needs a live sender entry" rule.
fn model(c: &Cfg, amount: u64, src_listed: bool, dst_listed: bool, src_sent: u64, src_exists: bool) -> bool {
    let list_ok = |mode: u8, listed: bool| match mode { 1 => listed, 2 => !listed, _ => true };
    let limit_ok = !c.limit || (src_exists && amount <= c.cap && src_sent <= c.cap - amount);
    !c.paused && amount <= c.max && list_ok(c.s_mode, src_listed) && list_ok(c.r_mode, dst_listed) && limit_ok
}

// ---------------------------------------------------------------------------------
// World: hook + caller deployed, one hooked mint with alice / bob accounts
// ---------------------------------------------------------------------------------

struct World {
    svm: LiteSVM,
    payer: Keypair,
    mint_auth: Keypair,
    cfg_auth: Keypair,
    alice: Keypair,
    bob: Keypair,
    hook: Address,
    caller: Address,
    mint: Address,
    p: Pdas,
    alice_ta: Address,
    bob_ta: Address,
}

fn world(exts: &[MintExt], shape: u8, max: u64) -> World {
    let mut svm = LiteSVM::new();
    let payer = kp();
    let mint_auth = kp();
    let cfg_auth = kp();
    let alice = kp();
    let bob = kp();
    let hook = uniq();
    let caller = uniq();
    svm.add_program(hook, &load_so(hook_so())).unwrap();
    svm.add_program(caller, &load_so("hooked_transfer.so")).unwrap();
    for k in [&payer, &mint_auth, &cfg_auth, &alice, &bob] {
        svm.airdrop(&k.pubkey(), 10_000_000_000).unwrap();
    }
    let mint = create_mint(&mut svm, &payer, &mint_auth, hook, exts);
    let p = pdas(&mint, &hook);
    let alice_ta = create_token_account(&mut svm, &payer, mint, alice.pubkey(), true);
    let bob_ta = create_token_account(&mut svm, &payer, mint, bob.pubkey(), false);
    mint_to(&mut svm, &payer, mint, alice_ta, &mint_auth, 1_000_000_000);
    let ix = init_ix(hook, mint, &p, mint_auth.pubkey(), payer.pubkey(), shape, 0, max, cfg_auth.pubkey());
    send(&mut svm, &payer, &[&mint_auth], &[ix]).expect("hook init failed");
    World { svm, payer, mint_auth, cfg_auth, alice, bob, hook, caller, mint, p, alice_ta, bob_ta }
}

impl World {
    fn xfer(&mut self, amount: u64) -> TxResult {
        let ix = transfer_ix(&self.svm, self.hook, self.alice_ta, self.mint, self.bob_ta, self.alice.pubkey(), &[], amount);
        let (payer, alice) = (self.payer.insecure_clone(), self.alice.insecure_clone());
        send(&mut self.svm, &payer, &[&alice], &[ix])
    }
    fn set_config(&mut self, c: Cfg) {
        let ix = set_config_ix(self.hook, self.p.config, self.cfg_auth.pubkey(), c, self.cfg_auth.pubkey());
        let (payer, auth) = (self.payer.insecure_clone(), self.cfg_auth.insecure_clone());
        send(&mut self.svm, &payer, &[&auth], &[ix]).expect("set_config failed");
    }
    fn set_wallet(&mut self, wallet: Address, flags: u8) {
        let ix = set_wallet_ix(self.hook, self.p.config, self.mint, wallet, flags, self.cfg_auth.pubkey(), self.payer.pubkey());
        let (payer, auth) = (self.payer.insecure_clone(), self.cfg_auth.insecure_clone());
        send(&mut self.svm, &payer, &[&auth], &[ix]).expect("set_wallet failed");
    }
    fn update(&mut self, shape: u8) -> TxResult {
        let ix = update_ix(self.hook, self.mint, &self.p, self.cfg_auth.pubkey(), self.payer.pubkey(), shape);
        let (payer, auth) = (self.payer.insecure_clone(), self.cfg_auth.insecure_clone());
        send(&mut self.svm, &payer, &[&auth], &[ix])
    }
    fn entries(&self) -> (Address, Address) {
        (entry_pda(&self.mint, &self.alice.pubkey(), &self.hook).0, entry_pda(&self.mint, &self.bob.pubkey(), &self.hook).0)
    }
    fn direct(&self, amount: u64, entries: bool) -> Instruction {
        execute_ix(self.hook, self.alice_ta, self.mint, self.bob_ta, self.alice.pubkey(), self.p.validation, self.p.config,
            entries.then(|| self.entries()), amount)
    }
}

const OFF: Cfg = Cfg { paused: false, s_mode: 0, r_mode: 0, limit: false, max: 1_000, cap: 0 };

// ---------------------------------------------------------------------------------
// 1. Core flow, interface bytes, init / update / config hardening
// ---------------------------------------------------------------------------------

fn test_core(cus: &mut Vec<(&'static str, u64)>) {
    let mut w = world(&[], 0, 1_000);
    let so_len = load_so(hook_so()).len();
    // Validation list: byte-identical to the official encoder; rent-exempt; canonical PDAs.
    let list = w.svm.get_account(&w.p.validation).unwrap();
    assert_eq!(list.owner, w.hook);
    assert_eq!(list.data, official_list(0), "shape-0 list != ExtraAccountMetaList::init");
    assert!(list.lamports >= w.svm.minimum_balance_for_rent_exemption(51));
    let cfg = w.svm.get_account(&w.p.config).unwrap();
    assert_eq!(cfg.data.len(), CONFIG_SIZE);
    assert!(cfg.lamports >= w.svm.minimum_balance_for_rent_exemption(CONFIG_SIZE));
    assert_eq!(&cfg.data[0..4], b"THCF");
    assert_eq!(cfg.data[4], Address::find_program_address(&[b"config", w.mint.as_ref()], &w.hook).1, "canonical config bump");
    assert_eq!(cfg.data[6], Address::find_program_address(&[b"extra-account-metas", w.mint.as_ref()], &w.hook).1, "canonical list bump");
    assert_eq!(&cfg.data[16..48], w.mint.as_ref());
    assert_eq!(&cfg.data[48..80], w.cfg_auth.pubkey().as_ref());
    assert!(cfg.data[11..16].iter().all(|&b| b == 0) && cfg.data[88..96].iter().all(|&b| b == 0), "reserved / cap bytes zeroed");

    // Transfers via the official resolver.
    let m_xfer = w.xfer(400).expect("transfer under cap");
    assert_eq!(balance(&w.svm, &w.bob_ta), 400);
    let src_off = transferring_offset(&w.svm.get_account(&w.alice_ta).unwrap().data);
    assert_eq!(w.svm.get_account(&w.alice_ta).unwrap().data[src_off], 0, "flag cleared after transfer");
    w.xfer(1_000).expect("transfer at cap");
    expect_custom(w.xfer(1_001), ERR_DENIED, "over cap");
    // (u64::MAX fails earlier in Token-2022 with InsufficientFunds; the policy fuzz covers it via Execute.)
    w.xfer(0).expect("zero transfer under an unpaused cap");
    let mut short = t22::transfer_checked(&SPL_TOKEN_2022_ID, &w.alice_ta, &w.mint, &w.bob_ta, &w.alice.pubkey(), &[], 10, DEC).unwrap();
    let (payer, alice) = (w.payer.insecure_clone(), w.alice.insecure_clone());
    err_text(send(&mut w.svm, &payer, &[&alice], &[short.clone()]), "transfer without extra accounts");
    resolve(&w.svm, &mut short, w.hook, w.alice_ta, w.mint, w.bob_ta, w.alice.pubkey(), 10);

    // Config authority rules.
    let mallory = kp();
    w.svm.airdrop(&mallory.pubkey(), 1_000_000_000).unwrap();
    for (signer, what) in [(&mallory, "non-authority"), (&w.mint_auth.insecure_clone(), "mint authority")] {
        let ix = set_config_ix(w.hook, w.p.config, signer.pubkey(), Cfg { paused: true, ..OFF }, signer.pubkey());
        err_text(send(&mut w.svm, &payer, &[signer], &[ix]), what);
    }
    let mut unsigned = set_config_ix(w.hook, w.p.config, w.cfg_auth.pubkey(), Cfg { paused: true, ..OFF }, w.cfg_auth.pubkey());
    unsigned.accounts[1].is_signer = false;
    err_text(send(&mut w.svm, &payer, &[], &[unsigned]), "unsigned set_config");
    for bad in [Cfg { s_mode: 3, ..OFF }, Cfg { r_mode: 9, ..OFF }] {
        let ix = set_config_ix(w.hook, w.p.config, w.cfg_auth.pubkey(), bad, w.cfg_auth.pubkey());
        err_text(send(&mut w.svm, &payer, &[&w.cfg_auth.insecure_clone()], &[ix]), "out-of-range mode");
    }
    // Shape-0 list cannot turn on rules that need wallet entries.
    let ix = set_config_ix(w.hook, w.p.config, w.cfg_auth.pubkey(), Cfg { s_mode: 1, ..OFF }, w.cfg_auth.pubkey());
    expect_custom(send(&mut w.svm, &payer, &[&w.cfg_auth.insecure_clone()], &[ix]), ERR_LIST_SHAPE, "lists on shape 0");
    let ix = set_config_ix(w.hook, w.p.config, w.cfg_auth.pubkey(), Cfg { paused: true, ..OFF }, w.cfg_auth.pubkey());
    let m_set = send(&mut w.svm, &payer, &[&w.cfg_auth.insecure_clone()], &[ix]).expect("pause");
    expect_custom(w.xfer(1), ERR_DENIED, "paused");
    expect_custom(w.xfer(0), ERR_DENIED, "paused zero transfer");
    w.set_config(Cfg { max: 2_000, ..OFF });
    w.xfer(1_500).expect("raised cap");

    // Direct Execute outside a transfer.
    let ix = w.direct(1, false);
    expect_custom(send(&mut w.svm, &payer, &[], &[ix]), ERR_OUTSIDE_TRANSFER, "direct execute");
    // Hook-only CU: the same Execute with the flags forced on (what Token-2022's CPI runs).
    set_transferring(&mut w.svm, &w.alice_ta, true);
    set_transferring(&mut w.svm, &w.bob_ta, true);
    let ix = w.direct(1, false);
    let m_exec = send(&mut w.svm, &payer, &[], &[ix]).expect("forced-flag execute");
    cus.push(("execute (shape 0)", m_exec.compute_units_consumed));
    set_transferring(&mut w.svm, &w.alice_ta, false);
    set_transferring(&mut w.svm, &w.bob_ta, false);

    // Initialize hardening.
    let mint2 = create_mint(&mut w.svm, &payer, &w.mint_auth.insecure_clone(), w.hook, &[]);
    let p2 = pdas(&mint2, &w.hook);
    let ix = init_ix(w.hook, mint2, &p2, mallory.pubkey(), payer.pubkey(), 0, 0, 10, mallory.pubkey());
    expect_custom(send(&mut w.svm, &payer, &[&mallory], &[ix]), ERR_INCORRECT_MINT_AUTH, "init by non-mint-authority");
    let swapped = Pdas { validation: p2.config, config: p2.validation };
    let ix = init_ix(w.hook, mint2, &swapped, w.mint_auth.pubkey(), payer.pubkey(), 0, 0, 10, mallory.pubkey());
    expect_custom(send(&mut w.svm, &payer, &[&w.mint_auth.insecure_clone()], &[ix]), ERR_INCORRECT_ACCOUNT, "swapped PDAs");
    // A non-canonical bump PDA (same seeds, lower bump) is rejected: bumps are derived on-chain.
    let bump = Address::find_program_address(&[b"config", mint2.as_ref()], &w.hook).1;
    if let Some(alt) = (0..bump).rev().find_map(|b| Address::create_program_address(&[b"config", mint2.as_ref(), &[b]], &w.hook).ok()) {
        let ix = init_ix(w.hook, mint2, &Pdas { validation: p2.validation, config: alt }, w.mint_auth.pubkey(), payer.pubkey(), 0, 0, 10, mallory.pubkey());
        expect_custom(send(&mut w.svm, &payer, &[&w.mint_auth.insecure_clone()], &[ix]), ERR_INCORRECT_ACCOUNT, "non-canonical config PDA");
    }
    let ix = init_ix(w.hook, mint2, &p2, w.mint_auth.pubkey(), payer.pubkey(), 2, 0, 10, mallory.pubkey());
    err_text(send(&mut w.svm, &payer, &[&w.mint_auth.insecure_clone()], &[ix]), "bad shape");
    // Pre-funded PDA (griefing) still initializes; payer == mint authority (duplicate slot) works.
    w.svm.set_account(p2.validation, Account { lamports: 1, owner: SYSTEM_PROGRAM_ID, ..Default::default() }).unwrap();
    let ma = w.mint_auth.insecure_clone();
    let ix = init_ix(w.hook, mint2, &p2, ma.pubkey(), ma.pubkey(), 0, 0, 10, w.cfg_auth.pubkey());
    let m_init = send(&mut w.svm, &payer, &[&ma], &[ix]).expect("init with pre-funded PDA and payer == mint authority");
    let ix = init_ix(w.hook, mint2, &p2, ma.pubkey(), payer.pubkey(), 0, 0, 10, mallory.pubkey());
    err_text(send(&mut w.svm, &payer, &[&ma], &[ix]), "re-init");
    // A mint whose TransferHook points at another program is refused.
    let other = create_mint(&mut w.svm, &payer, &ma, uniq(), &[]);
    let po = pdas(&other, &w.hook);
    let ix = init_ix(w.hook, other, &po, ma.pubkey(), payer.pubkey(), 0, 0, 10, mallory.pubkey());
    expect_custom(send(&mut w.svm, &payer, &[&ma], &[ix]), ERR_INCORRECT_ACCOUNT, "mint hooked to another program");

    cus.push(("init", m_init.compute_units_consumed));
    cus.push(("setConfig", m_set.compute_units_consumed));
    cus.push(("transfer (shape 0)", m_xfer.compute_units_consumed));
    let _ = so_len;
    say!("[PASS] HookCore     | Official ExtraAccountMetaList bytes, canonical bumps, cap/pause, direct-call, init & authority guards verified!");
}

// ---------------------------------------------------------------------------------
// 2. Wallet lists, cumulative limit, UpdateExtraAccountMetaList resize both ways
// ---------------------------------------------------------------------------------

fn test_lists_and_update(cus: &mut Vec<(&'static str, u64)>) {
    let mut w = world(&[], 0, 1_000_000);
    let (payer, auth) = (w.payer.insecure_clone(), w.cfg_auth.insecure_clone());
    // Update is authority-gated.
    let ix = update_ix(w.hook, w.mint, &w.p, w.mint_auth.pubkey(), payer.pubkey(), 1);
    err_text(send(&mut w.svm, &payer, &[&w.mint_auth.insecure_clone()], &[ix]), "update by mint authority");
    // Grow 51 -> 121 bytes; list equals the official encoder; rent topped up.
    let m_up = w.update(1).expect("update to shape 1");
    let list = w.svm.get_account(&w.p.validation).unwrap();
    assert_eq!(list.data, official_list(1), "shape-1 list != ExtraAccountMetaList::init");
    assert!(list.lamports >= w.svm.minimum_balance_for_rent_exemption(121));
    assert_eq!(w.svm.get_account(&w.p.config).unwrap().data[7], 1, "config mirrors list shape");
    let m_x1 = w.xfer(10).expect("transfer with entries resolved (none exist yet)");

    // Sender allowlist.
    w.set_config(Cfg { s_mode: 1, max: 1_000_000, ..OFF });
    expect_custom(w.xfer(1), ERR_DENIED, "unlisted sender on allowlist");
    let m_sw = {
        let ix = set_wallet_ix(w.hook, w.p.config, w.mint, w.alice.pubkey(), 1, auth.pubkey(), payer.pubkey());
        send(&mut w.svm, &payer, &[&auth], &[ix]).expect("add alice")
    };
    let (ea, eb) = w.entries();
    let e = w.svm.get_account(&ea).unwrap();
    assert_eq!(e.data, entry_bytes(&w.mint, &w.alice.pubkey(), entry_pda(&w.mint, &w.alice.pubkey(), &w.hook).1, 1, 0));
    let m_allow = w.xfer(5).expect("listed sender");
    // Receiver allowlist: bob is not on the receiver list.
    w.set_config(Cfg { r_mode: 1, max: 1_000_000, ..OFF });
    expect_custom(w.xfer(1), ERR_DENIED, "unlisted receiver");
    w.set_wallet(w.bob.pubkey(), 2);
    w.xfer(1).expect("listed receiver");
    // Sender flag alone does not list a receiver (and vice versa).
    w.set_wallet(w.bob.pubkey(), 1);
    expect_custom(w.xfer(1), ERR_DENIED, "sender flag is not a receiver flag");
    // Blocklists.
    w.set_wallet(w.bob.pubkey(), 2);
    w.set_config(Cfg { r_mode: 2, max: 1_000_000, ..OFF });
    expect_custom(w.xfer(1), ERR_DENIED, "blocked receiver");
    w.set_wallet(w.bob.pubkey(), 0); // remove
    let m_block = w.xfer(1).expect("removed from blocklist");
    w.set_config(Cfg { s_mode: 2, max: 1_000_000, ..OFF });
    expect_custom(w.xfer(1), ERR_DENIED, "blocked sender");
    w.set_wallet(w.alice.pubkey(), 0);
    // Blocklist with NO entry account at all for the receiver: needs the canonical-PDA proof.
    let carol = kp();
    let carol_ta = create_token_account(&mut w.svm, &payer, w.mint, carol.pubkey(), false);
    w.set_config(Cfg { r_mode: 2, max: 1_000_000, ..OFF });
    let ix = transfer_ix(&w.svm, w.hook, w.alice_ta, w.mint, carol_ta, w.alice.pubkey(), &[], 3);
    let m_proof = send(&mut w.svm, &payer, &[&w.alice.insecure_clone()], &[ix]).expect("absent receiver entry on blocklist");

    // Cumulative per-wallet send limit (writable hook state).
    w.set_config(Cfg { limit: true, cap: 100, max: 1_000_000, ..OFF });
    let e0 = u64::from_le_bytes(w.svm.get_account(&ea).unwrap().data[72..80].try_into().unwrap());
    assert_eq!(e0, 0);
    w.xfer(60).expect("first 60");
    let m_limit = w.xfer(40).expect("reaches cap exactly");
    assert_eq!(u64::from_le_bytes(w.svm.get_account(&ea).unwrap().data[72..80].try_into().unwrap()), 100);
    expect_custom(w.xfer(1), ERR_DENIED, "over cumulative cap");
    w.xfer(0).expect("zero still fits");
    // A wallet with no entry cannot send while the limit is on.
    let ix = transfer_ix(&w.svm, w.hook, carol_ta, w.mint, w.bob_ta, carol.pubkey(), &[], 0);
    w.svm.airdrop(&carol.pubkey(), 1_000_000_000).unwrap();
    expect_custom(send(&mut w.svm, &payer, &[&carol], &[ix]), ERR_DENIED, "limit without entry");
    // Self-wallet transfer (same owner both sides -> same entry, duplicate account slot).
    let alice2_ta = create_token_account(&mut w.svm, &payer, w.mint, w.alice.pubkey(), false);
    w.set_config(Cfg { limit: true, cap: 1_000, max: 1_000_000, ..OFF });
    let ix = transfer_ix(&w.svm, w.hook, w.alice_ta, w.mint, alice2_ta, w.alice.pubkey(), &[], 7);
    send(&mut w.svm, &payer, &[&w.alice.insecure_clone()], &[ix]).expect("same-owner transfer (entry aliased)");
    assert_eq!(u64::from_le_bytes(w.svm.get_account(&ea).unwrap().data[72..80].try_into().unwrap()), 107);

    // Shrinking back to shape 0 is refused while rules need entries, then allowed and refunds rent.
    expect_custom(w.update(0), ERR_LIST_SHAPE, "shrink with rules on");
    w.set_config(OFF);
    let before = w.svm.get_account(&payer.pubkey()).unwrap().lamports;
    let m_down = w.update(0).expect("shrink to shape 0");
    let list = w.svm.get_account(&w.p.validation).unwrap();
    assert_eq!(list.data, official_list(0));
    assert_eq!(list.lamports, w.svm.minimum_balance_for_rent_exemption(51), "excess rent refunded");
    let after = w.svm.get_account(&payer.pubkey()).unwrap().lamports;
    assert!(after + 5_000 > before, "payer got the refund back (minus fee)");
    w.xfer(1).expect("transfer after shrink");
    // Re-grow and confirm entries are honored again.
    w.update(1).expect("grow again");
    assert_eq!(w.svm.get_account(&w.p.validation).unwrap().data, official_list(1));
    let _ = eb;

    // HookedTransfer: a Lean program moves the hooked token through the N-extra CPI helper.
    let mut ix = t22::transfer_checked(&SPL_TOKEN_2022_ID, &w.alice_ta, &w.mint, &w.bob_ta, &w.alice.pubkey(), &[], 25, DEC).unwrap();
    resolve(&w.svm, &mut ix, w.hook, w.alice_ta, w.mint, w.bob_ta, w.alice.pubkey(), 25);
    let extras: Vec<AccountMeta> = ix.accounts[4..].to_vec();
    let (alice_pk, alice_ta, mint, bob_ta, caller) = (w.alice.pubkey(), w.alice_ta, w.mint, w.bob_ta, w.caller);
    let caller_ix = move |amount: u64, extras: &[AccountMeta], prog: Address, signed: bool| {
        let mut data = amount.to_le_bytes().to_vec();
        data.push(DEC);
        let mut accounts = vec![
            AccountMeta::new_readonly(alice_pk, signed),
            AccountMeta::new(alice_ta, false),
            AccountMeta::new_readonly(mint, false),
            AccountMeta::new(bob_ta, false),
            AccountMeta::new_readonly(prog, false),
        ];
        accounts.extend_from_slice(extras);
        Instruction { program_id: caller, accounts, data }
    };
    let alice = w.alice.insecure_clone();
    w.set_config(Cfg { limit: true, cap: 10_000, s_mode: 2, r_mode: 1, max: 1_000, ..OFF });
    w.set_wallet(w.bob.pubkey(), 2);
    for a in [w.alice_ta, w.bob_ta] { set_transferring(&mut w.svm, &a, true); }
    let ix = w.direct(25, true);
    let m_exec1 = send(&mut w.svm, &payer, &[], &[ix]).expect("forced-flag execute, all rules on");
    // undo the running-total write of that forced call
    let mut e = w.svm.get_account(&ea).unwrap();
    let sent = u64::from_le_bytes(e.data[72..80].try_into().unwrap()) - 25;
    e.data[72..80].copy_from_slice(&sent.to_le_bytes());
    w.svm.set_account(ea, e).unwrap();
    for a in [w.alice_ta, w.bob_ta] { set_transferring(&mut w.svm, &a, false); }
    let bob_before = balance(&w.svm, &w.bob_ta);
    let m_cpi = send(&mut w.svm, &payer, &[&alice], &[caller_ix(25, &extras, SPL_TOKEN_2022_ID, true)]).expect("Lean CPI transfer");
    assert_eq!(balance(&w.svm, &w.bob_ta) - bob_before, 25);
    expect_custom(send(&mut w.svm, &payer, &[&alice], &[caller_ix(1_001, &extras, SPL_TOKEN_2022_ID, true)]), ERR_DENIED, "CPI over cap");
    err_text(send(&mut w.svm, &payer, &[&alice], &[caller_ix(1, &extras[..2], SPL_TOKEN_2022_ID, true)]), "CPI missing extras");
    err_text(send(&mut w.svm, &payer, &[&alice], &[caller_ix(1, &extras, SPL_TOKEN_ID, true)]), "CPI classic token program");
    let fake = uniq();
    w.svm.add_program(fake, &load_so("noop.so")).unwrap();
    err_text(send(&mut w.svm, &payer, &[&alice], &[caller_ix(1, &extras, fake, true)]), "CPI noop token program");
    err_text(send(&mut w.svm, &payer, &[], &[caller_ix(1, &extras, SPL_TOKEN_2022_ID, false)]), "CPI unsigned");
    let nine: Vec<AccountMeta> = (0..9).map(|_| extras[0].clone()).collect();
    err_text(send(&mut w.svm, &payer, &[&alice], &[caller_ix(1, &nine, SPL_TOKEN_2022_ID, true)]), "CPI 9 extras");

    cus.push(("update 0->1 (grow)", m_up.compute_units_consumed));
    cus.push(("update 1->0 (shrink)", m_down.compute_units_consumed));
    cus.push(("setWallet (create)", m_sw.compute_units_consumed));
    cus.push(("transfer (shape 1, rules off)", m_x1.compute_units_consumed));
    cus.push(("transfer (sender allowlist)", m_allow.compute_units_consumed));
    cus.push(("transfer (receiver blocklist, entry)", m_block.compute_units_consumed));
    cus.push(("transfer (receiver blocklist, no entry)", m_proof.compute_units_consumed));
    cus.push(("transfer (cumulative limit)", m_limit.compute_units_consumed));
    cus.push(("execute (shape 1, all rules on)", m_exec1.compute_units_consumed));
    cus.push(("HookedTransfer CPI (all rules on)", m_cpi.compute_units_consumed));
    say!("[PASS] HookLists    | Allow/block lists x sender/receiver, cumulative send limit, Update grow+shrink+refund & Lean CPI verified!");
}

// ---------------------------------------------------------------------------------
// 3. Randomized policy differential (on-chain allow/deny == Rust mirror of the Lean policy)
// ---------------------------------------------------------------------------------

const POLICY_SEED: u64 = 0x5EED_0001_A11C_E5ED;
const POLICY_CASES: usize = 3_000;
const POLICY_REAL_TRANSFERS: usize = 300;

fn edge(r: &mut Rng, around: u64) -> u64 {
    match r.below(8) {
        0 => 0,
        1 => around,
        2 => around.saturating_add(1),
        3 => around.saturating_sub(1),
        4 => u64::MAX,
        5 => 1,
        _ => r.below(around.saturating_add(2).max(2)),
    }
}

fn write_config(svm: &mut LiteSVM, config: &Address, c: &Cfg) {
    let mut a = svm.get_account(config).unwrap();
    a.data[5] = c.paused as u8;
    a.data[8] = c.s_mode;
    a.data[9] = c.r_mode;
    a.data[10] = c.limit as u8;
    a.data[80..88].copy_from_slice(&c.max.to_le_bytes());
    a.data[88..96].copy_from_slice(&c.cap.to_le_bytes());
    svm.set_account(*config, a).unwrap();
}

fn write_entry(svm: &mut LiteSVM, mint: Address, hook: Address, wallet: &Address, state: Option<(u8, u64)>) {
    let (addr, bump) = entry_pda(&mint, wallet, &hook);
    match state {
        None => svm.set_account(addr, Account::default()).unwrap(),
        Some((flags, sent)) => svm.set_account(addr, Account {
            lamports: 10_000_000, data: entry_bytes(&mint, wallet, bump, flags, sent), owner: hook, ..Default::default()
        }).unwrap(),
    }
}

fn test_policy_fuzz() {
    let mut w = world(&[], 1, 0);
    let mut r = Rng(POLICY_SEED);
    let payer = w.payer.insecure_clone();
    let (mut allowed, mut denied) = (0usize, 0usize);
    for i in 0..POLICY_CASES + POLICY_REAL_TRANSFERS {
        let real = i >= POLICY_CASES;
        let max = edge(&mut r, 1_000_000);
        let cap = edge(&mut r, 1_000_000);
        let c = Cfg { paused: r.below(5) == 0, s_mode: r.below(3) as u8, r_mode: r.below(3) as u8, limit: r.coin(), max, cap };
        write_config(&mut w.svm, &w.p.config, &c);
        let src_state = if r.below(4) == 0 { None } else { Some((r.below(4) as u8, edge(&mut r, cap))) };
        let dst_state = if r.below(4) == 0 { None } else { Some((r.below(4) as u8, 0)) };
        let (alice, bob) = (w.alice.pubkey(), w.bob.pubkey());
        let (mint, hook) = (w.mint, w.hook);
        write_entry(&mut w.svm, mint, hook, &alice, src_state);
        write_entry(&mut w.svm, mint, hook, &bob, dst_state);
        let around = if r.coin() { max } else { cap };
        let amount = if real { r.below(2_000_000) } else { edge(&mut r, around) };
        let src_listed = src_state.map_or(false, |(f, _)| f & 1 != 0);
        let dst_listed = dst_state.map_or(false, |(f, _)| f & 2 != 0);
        let src_sent = src_state.map_or(0, |(_, s)| s);
        let want = model(&c, amount, src_listed, dst_listed, src_sent, src_state.is_some());
        let res = if real {
            w.xfer(amount)
        } else {
            set_transferring(&mut w.svm, &w.alice_ta, true);
            set_transferring(&mut w.svm, &w.bob_ta, true);
            let ix = w.direct(amount, true);
            let res = send(&mut w.svm, &payer, &[], &[ix]);
            set_transferring(&mut w.svm, &w.alice_ta, false);
            set_transferring(&mut w.svm, &w.bob_ta, false);
            res
        };
        let got = match res {
            Ok(_) => true,
            Err(e) => {
                let s = format!("{:?}", e.err);
                assert!(s.contains(&format!("Custom({ERR_DENIED})")), "case {i}: unexpected error {s} for {c:?} amount={amount}");
                false
            }
        };
        assert_eq!(got, want, "case {i}: on-chain={got} model={want} cfg={c:?} amount={amount} src={src_state:?} dst={dst_state:?}");
        if got {
            allowed += 1;
            if c.limit {
                let (ea, _) = w.entries();
                let sent = u64::from_le_bytes(w.svm.get_account(&ea).unwrap().data[72..80].try_into().unwrap());
                assert_eq!(sent, src_sent + amount, "case {i}: running total");
            }
        } else {
            denied += 1;
        }
    }
    say!("[PASS] HookPolicyFz | seed={POLICY_SEED:#x} | {} Execute + {} real T22 transfers (allow={allowed}, deny={denied}) == Rust mirror of Lean `policy`!",
        POLICY_CASES, POLICY_REAL_TRANSFERS);
}

// ---------------------------------------------------------------------------------
// 4. Account-substitution fuzz: every slot of every instruction x 5 forgeries
// ---------------------------------------------------------------------------------

#[derive(Clone, Copy, Debug)]
enum Forgery { WrongOwner, WrongSize, WrongMint, Duplicate, LookAlike }
const FORGERIES: [Forgery; 5] = [Forgery::WrongOwner, Forgery::WrongSize, Forgery::WrongMint, Forgery::Duplicate, Forgery::LookAlike];

/// Replace account slot `slot` of `ix` by a forgery and return the forged instruction.
fn forge(svm: &mut LiteSVM, ix: &Instruction, slot: usize, f: Forgery, twin: &Instruction, attacker: Address) -> Option<Instruction> {
    let mut out = ix.clone();
    // a forged signer slot is never signed (we hold no key for it)
    out.accounts[slot].is_signer = false;
    let key = ix.accounts[slot].pubkey;
    let orig = svm.get_account(&key);
    let fresh = uniq();
    match f {
        Forgery::Duplicate => {
            let other = ix.accounts.iter().enumerate().find(|(j, m)| *j != slot && m.pubkey != key)?.1.pubkey;
            out.accounts[slot].pubkey = other;
            return Some(out);
        }
        Forgery::WrongMint => {
            // the same slot taken from the equivalent instruction on a second hooked mint
            if twin.accounts[slot].pubkey == key { return None; }
            out.accounts[slot].pubkey = twin.accounts[slot].pubkey;
            return Some(out);
        }
        _ => {}
    }
    let mut acc = orig.unwrap_or(Account { lamports: 1_000_000, ..Default::default() });
    if acc.executable { return None; } // programs: covered by Duplicate / WrongMint
    match f {
        Forgery::WrongOwner => acc.owner = if acc.owner == SYSTEM_PROGRAM_ID { attacker } else { SYSTEM_PROGRAM_ID },
        Forgery::WrongSize => acc.data.extend_from_slice(&[0u8; 8]),
        Forgery::LookAlike => acc.owner = attacker,
        _ => unreachable!(),
    }
    if acc.lamports == 0 { acc.lamports = 1_000_000; }
    svm.set_account(fresh, acc).unwrap();
    out.accounts[slot].pubkey = fresh;
    Some(out)
}

/// `exempt`: (slot, forgery) pairs that are not attacker-reachable, with the reason in a comment at
/// the call site (e.g. resizing an account Token-2022 owns).
fn substitution_suite(label: &str, base: &LiteSVM, ix: &Instruction, twin: &Instruction, signers: &[&Keypair], payer: &Keypair, skip: &[usize], exempt: &[(usize, &str)], attacker: Address, total: &mut usize) {
    // baseline must succeed
    let mut svm = base.clone();
    send(&mut svm, payer, signers, &[ix.clone()]).unwrap_or_else(|e| panic!("{label}: baseline failed: {:?}", e.err));
    for slot in 0..ix.accounts.len() {
        if skip.contains(&slot) { continue; }
        for f in FORGERIES {
            if exempt.iter().any(|(sl, name)| *sl == slot && format!("{f:?}") == *name) { continue; }
            let mut svm = base.clone();
            let Some(bad) = forge(&mut svm, ix, slot, f, twin, attacker) else { continue };
            // a forged signer slot cannot be signed for: the runtime refuses the tx (also a failure)
            let res = send(&mut svm, payer, signers, &[bad]);
            assert!(res.is_err(), "{label}: slot {slot} {f:?} was accepted");
            *total += 1;
        }
    }
}

fn test_account_substitution() {
    let mut w = world(&[], 1, 1_000_000);
    w.set_wallet(w.alice.pubkey(), 3);
    w.set_wallet(w.bob.pubkey(), 1); // not on the receiver blocklist
    w.set_config(Cfg { s_mode: 1, r_mode: 2, limit: true, cap: 1_000_000, max: 1_000_000, paused: false });
    // twin mint with identical setup, for WrongMint forgeries
    let ma = w.mint_auth.insecure_clone();
    let payer = w.payer.insecure_clone();
    let auth = w.cfg_auth.insecure_clone();
    let auth2 = kp(); // the twin mint has its own config authority
    let mint2 = create_mint(&mut w.svm, &payer, &ma, w.hook, &[]);
    let p2 = pdas(&mint2, &w.hook);
    send(&mut w.svm, &payer, &[&ma], &[init_ix(w.hook, mint2, &p2, ma.pubkey(), payer.pubkey(), 1, 0, 1_000_000, auth2.pubkey())]).unwrap();
    for (wallet, flags) in [(w.alice.pubkey(), 3), (w.bob.pubkey(), 1)] {
        send(&mut w.svm, &payer, &[&auth2], &[set_wallet_ix(w.hook, p2.config, mint2, wallet, flags, auth2.pubkey(), payer.pubkey())]).unwrap();
    }
    send(&mut w.svm, &payer, &[&auth2], &[set_config_ix(w.hook, p2.config, auth2.pubkey(), Cfg { s_mode: 1, r_mode: 2, limit: true, cap: 1_000_000, max: 1_000_000, paused: false }, auth2.pubkey())]).unwrap();
    let alice2 = create_token_account(&mut w.svm, &payer, mint2, w.alice.pubkey(), false);
    let bob2 = create_token_account(&mut w.svm, &payer, mint2, w.bob.pubkey(), false);
    let attacker = uniq();
    w.svm.add_program(attacker, &load_so("noop.so")).unwrap();
    let mut total = 0usize;

    // Execute (forced flags on both mints' accounts).
    for a in [w.alice_ta, w.bob_ta, alice2, bob2] { set_transferring(&mut w.svm, &a, true); }
    let ex = w.direct(5, true);
    let (e2a, e2b) = (entry_pda(&mint2, &w.alice.pubkey(), &w.hook).0, entry_pda(&mint2, &w.bob.pubkey(), &w.hook).0);
    let ex2 = execute_ix(w.hook, alice2, mint2, bob2, w.alice.pubkey(), p2.validation, p2.config, Some((e2a, e2b)), 5);
    // slot 3 (owner/delegate) is checked by Token-2022, not by the hook
    // Token accounts / mint are Token-2022-owned: only Token-2022 can resize them, and their size
    // legitimately varies with extensions, so a resized copy is not an attacker-reachable forgery.
    substitution_suite("Execute", &w.svm, &ex, &ex2, &[], &payer, &[3],
        &[(0, "WrongSize"), (1, "WrongSize"), (2, "WrongSize")], attacker, &mut total);
    for a in [w.alice_ta, w.bob_ta, alice2, bob2] { set_transferring(&mut w.svm, &a, false); }

    // SetConfig / SetWallet (existing entry) / Update.
    let sc = set_config_ix(w.hook, w.p.config, auth.pubkey(), Cfg { s_mode: 1, r_mode: 2, limit: true, cap: 5, max: 5, paused: false }, auth.pubkey());
    let sc2 = set_config_ix(w.hook, p2.config, auth2.pubkey(), Cfg { s_mode: 1, r_mode: 2, limit: true, cap: 5, max: 5, paused: false }, auth2.pubkey());
    substitution_suite("SetConfig", &w.svm, &sc, &sc2, &[&auth], &payer, &[], &[], attacker, &mut total);
    let sw = set_wallet_ix(w.hook, w.p.config, w.mint, w.alice.pubkey(), 1, auth.pubkey(), payer.pubkey());
    let sw2 = set_wallet_ix(w.hook, p2.config, mint2, w.alice.pubkey(), 1, auth2.pubkey(), payer.pubkey());
    // slot 4 (payer) is unused when the entry already exists
    substitution_suite("SetWallet(update)", &w.svm, &sw, &sw2, &[&auth], &payer, &[4], &[], attacker, &mut total);
    let carol = uniq();
    let swc = set_wallet_ix(w.hook, w.p.config, w.mint, carol, 1, auth.pubkey(), payer.pubkey());
    let swc2 = set_wallet_ix(w.hook, p2.config, mint2, carol, 1, auth2.pubkey(), payer.pubkey());
    substitution_suite("SetWallet(create)", &w.svm, &swc, &swc2, &[&auth], &payer, &[], &[], attacker, &mut total);
    let mut svm_shape = w.svm.clone();
    send(&mut svm_shape, &payer, &[&auth], &[set_config_ix(w.hook, w.p.config, auth.pubkey(), OFF, auth.pubkey())]).unwrap();
    send(&mut svm_shape, &payer, &[&auth2], &[set_config_ix(w.hook, p2.config, auth2.pubkey(), OFF, auth2.pubkey())]).unwrap();
    let up = update_ix(w.hook, w.mint, &w.p, auth.pubkey(), payer.pubkey(), 0);
    let up2 = update_ix(w.hook, mint2, &p2, auth2.pubkey(), payer.pubkey(), 0);
    substitution_suite("Update", &svm_shape, &up, &up2, &[&auth], &payer, &[], &[], attacker, &mut total);

    // Initialize on two fresh mints.
    let mint3 = create_mint(&mut w.svm, &payer, &ma, w.hook, &[]);
    let mint4 = create_mint(&mut w.svm, &payer, &ma, w.hook, &[]);
    let in3 = init_ix(w.hook, mint3, &pdas(&mint3, &w.hook), ma.pubkey(), payer.pubkey(), 1, 0, 7, auth.pubkey());
    let in4 = init_ix(w.hook, mint4, &pdas(&mint4, &w.hook), ma.pubkey(), payer.pubkey(), 1, 0, 7, auth.pubkey());
    substitution_suite("Initialize", &w.svm, &in3, &in4, &[&ma], &payer, &[], &[], attacker, &mut total);
    say!("[PASS] HookSubst    | {total} forged accounts (wrong owner/size/mint, duplicate, attacker look-alike) x every slot of 6 instructions rejected!");
}

// ---------------------------------------------------------------------------------
// 5. Malformed Token-2022 TLV fuzz for the extension walk
// ---------------------------------------------------------------------------------

const TLV_SEED: u64 = 0x7E57_71F0_0BAD_CAFE;
const TLV_CASES: usize = 2_000;

fn test_tlv_fuzz() {
    let mut w = world(&[], 0, u64::MAX);
    let payer = w.payer.insecure_clone();
    let mut r = Rng(TLV_SEED);
    let good = w.svm.get_account(&w.alice_ta).unwrap();
    set_transferring(&mut w.svm, &w.bob_ta, true);
    let (mut ok, mut rejected) = (0usize, 0usize);
    for i in 0..TLV_CASES {
        let mut acc = good.clone();
        let base_len = 165 + 1;
        // random TLV body: truncated, huge lengths, zero-length loops, wrong account type, junk
        let body_len = match r.below(6) { 0 => r.below(4) as usize, 1 => 5, _ => r.below(300) as usize };
        acc.data.truncate(base_len);
        acc.data[165] = if r.below(10) == 0 { r.below(4) as u8 } else { 2 };
        let mut body = vec![0u8; body_len];
        let mut off = 0;
        while off + 4 <= body_len {
            let t: u16 = match r.below(6) { 0 => 15, 1 => 0, 2 => 0xFFFF, _ => r.below(30) as u16 };
            let l: u16 = match r.below(6) { 0 => 0, 1 => 0xFFFF, 2 => 1, _ => r.below(40) as u16 };
            body[off..off + 2].copy_from_slice(&t.to_le_bytes());
            body[off + 2..off + 4].copy_from_slice(&l.to_le_bytes());
            let v = 4 + (l as usize).min(64);
            for b in body.iter_mut().skip(off + 4).take(v - 4) { *b = r.next() as u8; }
            off += v;
        }
        acc.data.extend_from_slice(&body);
        if r.below(8) == 0 { acc.data.truncate(160 + r.below(10) as usize); } // shorter than the base state
        w.svm.set_account(w.alice_ta, acc.clone()).unwrap();
        let ix = w.direct(1, false);
        match send(&mut w.svm, &payer, &[], &[ix]) {
            Ok(_) => {
                // only legal if the walk really found TransferHookAccount with a nonzero flag
                ok += 1;
                let d = &acc.data;
                let mut o = 166;
                let mut found = false;
                while o + 4 <= d.len() {
                    let t = u16::from_le_bytes([d[o], d[o + 1]]);
                    let l = u16::from_le_bytes([d[o + 2], d[o + 3]]) as usize;
                    if o + 4 + l > d.len() { break; }
                    if t == 15 { found = l >= 1 && d[o + 4] != 0; break; }
                    if t == 0 { break; }
                    o += 4 + l;
                }
                assert!(found && d.len() > 166 && d[165] == 2, "case {i}: accepted malformed TLV {:?}", &d[165..]);
            }
            Err(e) => {
                let s = format!("{:?}", e.err);
                assert!(!s.contains("ProgramFailedToComplete"), "case {i}: VM abort (out-of-bounds?) {s}");
                rejected += 1;
            }
        }
    }
    w.svm.set_account(w.alice_ta, good).unwrap();
    // Same walk on the mint side (Initialize's `requireHookedMint`).
    let ma = w.mint_auth.insecure_clone();
    let mint2 = create_mint(&mut w.svm, &payer, &ma, w.hook, &[]);
    let good_mint = w.svm.get_account(&mint2).unwrap();
    let mut mint_cases = 0;
    for _ in 0..TLV_CASES / 4 {
        let mut m = good_mint.clone();
        let cut = 166 + r.below((m.data.len() - 166) as u64 + 1) as usize;
        m.data.truncate(cut);
        if r.coin() && m.data.len() >= 170 { let l = r.next() as u16; m.data[168..170].copy_from_slice(&l.to_le_bytes()); }
        w.svm.set_account(mint2, m).unwrap();
        let p2 = pdas(&mint2, &w.hook);
        let ix = init_ix(w.hook, mint2, &p2, ma.pubkey(), payer.pubkey(), 0, 0, 1, ma.pubkey());
        if let Err(e) = send(&mut w.svm, &payer, &[&ma], &[ix]) {
            let s = format!("{:?}", e.err);
            assert!(!s.contains("ProgramFailedToComplete"), "mint TLV: VM abort {s}");
        } else {
            // accepted only with an intact TransferHook extension -> undo for the next case
            let p2 = pdas(&mint2, &w.hook);
            w.svm.set_account(p2.validation, Account::default()).unwrap();
            w.svm.set_account(p2.config, Account::default()).unwrap();
        }
        mint_cases += 1;
    }
    say!("[PASS] HookTLVFuzz  | seed={TLV_SEED:#x} | {TLV_CASES} token-account + {mint_cases} mint TLV mutations (accepted={ok} well-formed, rejected={rejected}), 0 VM aborts!");
}

// ---------------------------------------------------------------------------------
// 6. Real-world shapes
// ---------------------------------------------------------------------------------

fn test_real_world() {
    // TransferFeeConfig (before TransferHook in the TLV) + transfer_checked_with_fee.
    {
        let mut w = world(&[MintExt::TransferFee], 0, 1_000_000);
        let mut ix = extension::transfer_fee::instruction::transfer_checked_with_fee(
            &SPL_TOKEN_2022_ID, &w.alice_ta, &w.mint, &w.bob_ta, &w.alice.pubkey(), &[], 10_000, DEC, 100).unwrap();
        resolve(&w.svm, &mut ix, w.hook, w.alice_ta, w.mint, w.bob_ta, w.alice.pubkey(), 10_000);
        let (payer, alice) = (w.payer.insecure_clone(), w.alice.insecure_clone());
        send(&mut w.svm, &payer, &[&alice], &[ix]).expect("transfer_checked_with_fee");
        assert_eq!(balance(&w.svm, &w.bob_ta), 9_900, "1% fee withheld");
        expect_custom(w.xfer(1_000_001), ERR_DENIED, "fee mint over cap");
    }
    // MetadataPointer + TokenMetadata (variable-length TLV after the hook extension).
    {
        let mut w = world(&[MintExt::Metadata], 0, 1_000);
        w.xfer(10).expect("metadata mint transfer");
        expect_custom(w.xfer(1_001), ERR_DENIED, "metadata mint over cap");
    }
    // DefaultAccountState(Initialized) + PermanentDelegate: the delegate moves funds, the hook still rules.
    {
        let mut w = world(&[MintExt::PermanentDelegate, MintExt::DefaultState], 0, 1_000);
        let ma = w.mint_auth.insecure_clone();
        let payer = w.payer.insecure_clone();
        let ix = transfer_ix(&w.svm, w.hook, w.alice_ta, w.mint, w.bob_ta, ma.pubkey(), &[], 50);
        send(&mut w.svm, &payer, &[&ma], &[ix]).expect("permanent delegate transfer");
        let ix = transfer_ix(&w.svm, w.hook, w.alice_ta, w.mint, w.bob_ta, ma.pubkey(), &[], 5_000);
        expect_custom(send(&mut w.svm, &payer, &[&ma], &[ix]), ERR_DENIED, "permanent delegate over cap");
    }
    // Delegate authority, multisig authority, self-transfer, two-mint isolation, frozen config.
    {
        let mut w = world(&[], 1, 1_000);
        let payer = w.payer.insecure_clone();
        let alice = w.alice.insecure_clone();
        let dele = kp();
        let ix = t22::approve_checked(&SPL_TOKEN_2022_ID, &w.alice_ta, &w.mint, &dele.pubkey(), &alice.pubkey(), &[], 500, DEC).unwrap();
        send(&mut w.svm, &payer, &[&alice], &[ix]).unwrap();
        let ix = transfer_ix(&w.svm, w.hook, w.alice_ta, w.mint, w.bob_ta, dele.pubkey(), &[], 300);
        send(&mut w.svm, &payer, &[&dele], &[ix]).expect("delegate transfer");
        // Limit is keyed on the source OWNER, not the signing delegate.
        w.set_wallet(alice.pubkey(), 0);
        w.set_config(Cfg { limit: true, cap: 100, max: 1_000, ..OFF });
        let ix = transfer_ix(&w.svm, w.hook, w.alice_ta, w.mint, w.bob_ta, dele.pubkey(), &[], 101);
        expect_custom(send(&mut w.svm, &payer, &[&dele], &[ix]), ERR_DENIED, "delegate over owner's cumulative cap");
        w.set_config(Cfg { max: 1_000, ..OFF });

        // 2-of-3 multisig owner.
        let (k1, k2, k3) = (kp(), kp(), kp());
        let ms = uniq();
        w.svm.set_account(ms, Account { lamports: 10_000_000, data: vec![0; 355], owner: SPL_TOKEN_2022_ID, ..Default::default() }).unwrap();
        let ix = t22::initialize_multisig2(&SPL_TOKEN_2022_ID, &ms, &[&k1.pubkey(), &k2.pubkey(), &k3.pubkey()], 2).unwrap();
        send(&mut w.svm, &payer, &[], &[ix]).unwrap();
        let ms_ta = create_token_account(&mut w.svm, &payer, w.mint, ms, false);
        mint_to(&mut w.svm, &payer, w.mint, ms_ta, &w.mint_auth.insecure_clone(), 10_000);
        let ix = transfer_ix(&w.svm, w.hook, ms_ta, w.mint, w.bob_ta, ms, &[&k1.pubkey(), &k3.pubkey()], 700);
        send(&mut w.svm, &payer, &[&k1, &k3], &[ix]).expect("multisig transfer");
        let ix = transfer_ix(&w.svm, w.hook, ms_ta, w.mint, w.bob_ta, ms, &[&k1.pubkey(), &k2.pubkey()], 1_001);
        expect_custom(send(&mut w.svm, &payer, &[&k1, &k2], &[ix]), ERR_DENIED, "multisig over cap");

        // Self-transfer (source == destination): Token-2022 returns early (after its owner /
        // amount checks) WITHOUT invoking the hook, so the policy never sees it and nothing moves.
        let before = balance(&w.svm, &w.alice_ta);
        let ix = transfer_ix(&w.svm, w.hook, w.alice_ta, w.mint, w.alice_ta, alice.pubkey(), &[], 1_001);
        let m = send(&mut w.svm, &payer, &[&alice], &[ix]).expect("self-transfer over cap (hook skipped)");
        assert_eq!(balance(&w.svm, &w.alice_ta), before, "self-transfer moves nothing");
        let hook_s = w.hook.to_string();
        assert!(!m.logs.iter().any(|l| l.contains(&hook_s)), "Token-2022 must not invoke the hook on a self-transfer");
        let ix = transfer_ix(&w.svm, w.hook, w.alice_ta, w.mint, w.alice_ta, alice.pubkey(), &[], before + 1);
        err_text(send(&mut w.svm, &payer, &[&alice], &[ix]), "self-transfer above balance");

        // Two hooked mints on one program: configs are isolated.
        let ma = w.mint_auth.insecure_clone();
        let mint2 = create_mint(&mut w.svm, &payer, &ma, w.hook, &[]);
        let p2 = pdas(&mint2, &w.hook);
        send(&mut w.svm, &payer, &[&ma], &[init_ix(w.hook, mint2, &p2, ma.pubkey(), payer.pubkey(), 0, 1, 5, Address::default())]).unwrap();
        let a2 = create_token_account(&mut w.svm, &payer, mint2, alice.pubkey(), false);
        let b2 = create_token_account(&mut w.svm, &payer, mint2, w.bob.pubkey(), false);
        mint_to(&mut w.svm, &payer, mint2, a2, &ma, 100);
        let ix = transfer_ix(&w.svm, w.hook, a2, mint2, b2, alice.pubkey(), &[], 1);
        expect_custom(send(&mut w.svm, &payer, &[&alice], &[ix]), ERR_DENIED, "mint2 is paused");
        w.xfer(1).expect("mint1 unaffected by mint2's pause");
        // mint2 was initialized with an all-zero authority: frozen forever.
        let zero = Address::default();
        let mut ix = set_config_ix(w.hook, p2.config, zero, OFF, zero);
        ix.accounts[1].is_signer = false; // nobody holds a key for the all-zero address
        err_text(send(&mut w.svm, &payer, &[], &[ix]), "frozen config (unsigned zero key)");
        for k in [&w.cfg_auth.insecure_clone(), &ma] {
            let ix = set_config_ix(w.hook, p2.config, k.pubkey(), OFF, k.pubkey());
            err_text(send(&mut w.svm, &payer, &[k], &[ix]), "frozen config (other signer)");
            let ix = update_ix(w.hook, mint2, &p2, k.pubkey(), payer.pubkey(), 1);
            err_text(send(&mut w.svm, &payer, &[k], &[ix]), "frozen list");
        }
        // Cross-mint: mint1's config cannot be used by mint2's transfer.
        set_transferring(&mut w.svm, &a2, true);
        set_transferring(&mut w.svm, &b2, true);
        let ix = execute_ix(w.hook, a2, mint2, b2, alice.pubkey(), p2.validation, w.p.config, None, 1);
        expect_custom(send(&mut w.svm, &payer, &[], &[ix]), ERR_INCORRECT_ACCOUNT, "foreign config");
        let ix = execute_ix(w.hook, a2, mint2, b2, alice.pubkey(), w.p.validation, p2.config, None, 1);
        expect_custom(send(&mut w.svm, &payer, &[], &[ix]), ERR_INCORRECT_ACCOUNT, "foreign validation");
    }
    say!("[PASS] HookShapes   | TransferFee, Metadata, PermanentDelegate, DefaultState, ImmutableOwner, delegate, 2-of-3 multisig, self-transfer, 2-mint isolation & frozen config verified!");
}

/// Runs every suite; returns the number of traced transactions per suite.
// ---------------------------------------------------------------------------------
// System-callee model check: payers Agave rejects
// ---------------------------------------------------------------------------------

/// Agave rejects a System `Transfer` whose `from` holds data or is not owned by the System
/// program. lean-svm's built-in CPI callee (`defaultCpiHandler`) makes the same checks
/// (Lean: `HookVerif.rej_transfer_from_has_data`, `rej_transfer_from_not_system`). The hook
/// checks neither for its payer, so these `Initialize`s fail. Nothing is written.
fn test_system_model_payer() {
    let mut w = world(&[], 0, 1_000);
    let ma = w.mint_auth.insecure_clone();
    let payer = w.payer.insecure_clone();
    let cases: [(&str, Vec<u8>, Address); 2] = [
        ("payer holds data", vec![0u8], SYSTEM_PROGRAM_ID),
        ("payer owned by another program", vec![], w.caller),
    ];
    for (label, data, owner) in cases {
        let mint = create_mint(&mut w.svm, &payer, &ma, w.hook, &[]);
        let p = pdas(&mint, &w.hook);
        let odd = kp();
        w.svm.set_account(odd.pubkey(), Account { lamports: 10_000_000_000, data, owner, ..Default::default() }).unwrap();
        let ix = init_ix(w.hook, mint, &p, ma.pubkey(), odd.pubkey(), 0, 0, 10, w.cfg_auth.pubkey());
        let e = expect_clean_err(send(&mut w.svm, &payer, &[&ma, &odd], &[ix]), label);
        assert!(w.svm.get_account(&p.config).map_or(true, |a| a.data.is_empty() && a.owner == SYSTEM_PROGRAM_ID), "{label}: config was created");
        say!("  {label}: Agave rejects Initialize ({e}), as lean-svm's built-in System callee does");
        // Control: the same mint initializes with a plain System payer.
        let ix = init_ix(w.hook, mint, &p, ma.pubkey(), payer.pubkey(), 0, 0, 10, w.cfg_auth.pubkey());
        send(&mut w.svm, &payer, &[&ma], &[ix]).expect("control: init with a plain payer");
    }
    say!("[PASS] SystemModel  | payer with data / foreign owner: Agave rejects the hook's top-up Transfer, like lean-svm's built-in callee");
}

fn run_suites(cus: &mut Vec<(&'static str, u64)>) -> Vec<(&'static str, usize)> {
    let mut counts = vec![];
    let mut mark = |name: &'static str, counts: &mut Vec<(&'static str, usize)>| {
        let total = TRACE.lock().unwrap().len();
        let before: usize = counts.iter().map(|(_, c)| *c).sum();
        counts.push((name, total - before));
    };
    test_core(cus); mark("core", &mut counts);
    test_lists_and_update(cus); mark("lists+update", &mut counts);
    test_policy_fuzz(); mark("policy-fuzz", &mut counts);
    test_account_substitution(); mark("substitution", &mut counts);
    test_tlv_fuzz(); mark("tlv-fuzz", &mut counts);
    test_real_world(); mark("real-world", &mut counts);
    test_system_model_payer(); mark("system-model", &mut counts);
    counts
}

/// Run every hook suite against `Examples.TransferHook` and again against its `#![no_std]` Rust
/// twin; both runs must produce the identical trace (outcomes, error codes, account bytes).
pub fn run() {
    let mut runs = vec![];
    for rust in [false, true] {
        RUST_RUN.store(rust, Ordering::Relaxed);
        KP_NEXT.store(1, Ordering::Relaxed);
        ADDR_NEXT.store(1, Ordering::Relaxed);
        TRACE.lock().unwrap().clear();
        let mut cus = vec![];
        let counts = run_suites(&mut cus);
        runs.push((cus, std::mem::take(&mut *TRACE.lock().unwrap()), counts));
    }
    RUST_RUN.store(false, Ordering::Relaxed);
    let (lean_t, rust_t) = (&runs[0].1, &runs[1].1);
    for (i, (l, r)) in lean_t.iter().zip(rust_t.iter()).enumerate() {
        assert_eq!(l, r, "Lean/Rust divergence at transaction #{i}\n--- Lean ---\n{l}\n--- Rust ---\n{r}");
    }
    assert_eq!(lean_t.len(), rust_t.len(), "Lean/Rust trace lengths differ");
    let (lc, rc) = (&runs[0].0, &runs[1].0);
    let get = |c: &Vec<(&str, u64)>, k: &str| c.iter().find(|(n, _)| *n == k).map(|(_, v)| *v).unwrap();
    let (lean_so, rust_so) = (load_so(lean_hook_so()).len(), load_so("rust/rust_transfer_hook.so").len());
    println!("[PASS] TransferHook | .so = {:>6} B | CUs: init={}, update={}/{}, setConfig={}, setWallet={}, execute={}/{} (T22 transfer incl. hook: {}/{})",
        lean_so, get(lc, "init"), get(lc, "update 0->1 (grow)"), get(lc, "update 1->0 (shrink)"),
        get(lc, "setConfig"), get(lc, "setWallet (create)"), get(lc, "execute (shape 0)"), get(lc, "execute (shape 1, all rules on)"),
        get(lc, "transfer (shape 0)"), get(lc, "transfer (cumulative limit)"));
    println!("[PASS] HookedXfer   | .so = {:>6} B | CUs = {:>5} (T22 TransferChecked + hook, all rules on, via Lean CPI)",
        load_so("hooked_transfer.so").len(), get(lc, "HookedTransfer CPI (all rules on)"));
    assert_eq!(runs[0].2, runs[1].2, "per-suite transaction counts differ");
    let per: Vec<String> = runs[0].2.iter().map(|(k, v)| format!("{k}={v}")).collect();
    println!("[PASS] HookLeanVsRust | {} transactions ({}): identical outcomes, error codes & account bytes for Lean and #![no_std] Rust!", lean_t.len(), per.join(", "));
    println!("  TransferHook: LeanSVM = {:>6} B ({} / {} CU) | Rust = {:>6} B ({} / {} CU) | {:.2}x size",
        lean_so, get(lc, "execute (shape 0)"), get(lc, "execute (shape 1, all rules on)"),
        rust_so, get(rc, "execute (shape 0)"), get(rc, "execute (shape 1, all rules on)"), rust_so as f64 / lean_so as f64);
    for (name, c) in [("Lean", lc), ("Rust", rc)] {
        let line: Vec<String> = c.iter().map(|(k, v)| format!("{k}={v}")).collect();
        println!("       HookCUs {name} | {}", line.join(", "));
    }
}
