#![no_std]
//! Hand-rolled zero-dep `#![no_std]` Rust twin of `Examples.TransferHook`, written from the
//! instruction / account-layout spec in that file's header and the `spl-transfer-hook-interface`
//! spec (not transliterated): same 5 instructions, same layouts, same error codes, same policy.
//! `svm-runner` runs every hook scenario and fuzz case against both binaries and requires
//! identical outcomes and byte-identical account data.

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    loop {}
}

// ---------------------------------------------------------------- C ABI

#[repr(C)]
struct SolInstruction { program_id: u64, accounts: u64, accounts_len: u64, data: u64, data_len: u64 }
#[repr(C)]
#[derive(Clone, Copy)]
struct SolAccountMeta { pubkey: u64, is_writable: bool, is_signer: bool }
#[repr(C)]
#[derive(Clone, Copy)]
struct SolAccountInfo {
    key: u64, lamports: u64, data_len: u64, data: u64, owner: u64, rent_epoch: u64,
    is_signer: bool, is_writable: bool, executable: bool,
}
#[repr(C)]
#[derive(Clone, Copy)]
struct SolBytes { addr: u64, len: u64 }

extern "C" {
    fn sol_invoke_signed_c(ix: *const SolInstruction, infos: *const SolAccountInfo, n: u64, signers: *const SolBytes, ns: u64) -> u64;
    fn sol_sha256(vals: *const SolBytes, n: u64, out: *mut u8) -> u64;
    fn sol_try_find_program_address(seeds: *const SolBytes, n: u64, prog: *const u8, out: *mut u8, bump: *mut u8) -> u64;
    fn sol_get_rent_sysvar(out: *mut u8) -> u64;
}

// ---------------------------------------------------------------- errors

const fn builtin(n: u64) -> u64 { n << 32 }
const E_INVALID_ARGUMENT: u64 = builtin(2);
const E_INVALID_IX: u64 = builtin(3);
const E_INVALID_DATA: u64 = builtin(4);
const E_MISSING_SIG: u64 = builtin(8);
const E_ALREADY_INIT: u64 = builtin(9);
const E_UNINIT: u64 = builtin(10);
const E_NOT_ENOUGH_KEYS: u64 = builtin(11);
const E_INVALID_SEEDS: u64 = builtin(14);
const E_INCORRECT_PROGRAM: u64 = builtin(7);
const E_UNSUPPORTED_SYSVAR: u64 = builtin(0x11);
const E_ILLEGAL_OWNER: u64 = builtin(0x12);
const E_INVALID_REALLOC: u64 = builtin(0x14);
const E_OVERFLOW: u64 = builtin(0x18);
// spl-transfer-hook-interface `TransferHookError`
const E_INCORRECT_ACCOUNT: u64 = 2_110_272_652;
const E_NO_MINT_AUTHORITY: u64 = 2_110_272_653;
const E_WRONG_MINT_AUTHORITY: u64 = 2_110_272_654;
const E_OUTSIDE_TRANSFER: u64 = 2_110_272_655;
// program errors
const E_DENIED: u64 = 0x7444;
const E_LIST_SHAPE: u64 = 0x7445;

type R = Result<(), u64>;
macro_rules! ensure { ($c:expr, $e:expr) => { if !($c) { return Err($e); } }; }

// ---------------------------------------------------------------- constants

const DISC_EXECUTE: u64 = u64::from_le_bytes([105, 37, 101, 197, 75, 251, 102, 26]);
const DISC_INIT: u64 = u64::from_le_bytes([43, 34, 13, 49, 167, 88, 235, 235]);
const DISC_UPDATE: u64 = u64::from_le_bytes([157, 105, 42, 146, 102, 85, 241, 174]);
const DISC_SET_CONFIG: u64 = u64::from_le_bytes([152, 193, 193, 15, 46, 216, 211, 175]);
const DISC_SET_WALLET: u64 = u64::from_le_bytes([127, 72, 10, 84, 190, 222, 213, 198]);

const TOKEN_2022: [u8; 32] = [
    6, 221, 246, 225, 238, 117, 143, 222, 24, 66, 93, 188, 228, 108, 205, 218,
    182, 26, 252, 77, 131, 185, 13, 39, 254, 189, 249, 40, 216, 161, 139, 252,
];
const SYSTEM: [u8; 32] = [0; 32];

const CONFIG_SIZE: usize = 96;
const ENTRY_SIZE: usize = 88;
// config fields
const C_BUMP: usize = 4; const C_PAUSED: usize = 5; const C_LIST_BUMP: usize = 6; const C_SHAPE: usize = 7;
const C_SMODE: usize = 8; const C_RMODE: usize = 9; const C_LIMIT: usize = 10;
const C_MINT: usize = 16; const C_AUTH: usize = 48; const C_MAX: usize = 80; const C_CAP: usize = 88;
// entry fields
const W_BUMP: usize = 4; const W_FLAGS: usize = 5; const W_MINT: usize = 8; const W_WALLET: usize = 40; const W_SENT: usize = 72;

// ---------------------------------------------------------------- account view

#[derive(Clone, Copy)]
struct Acc(*mut u8);
impl Acc {
    unsafe fn dup(self) -> u8 { *self.0 }
    unsafe fn signer(self) -> bool { *self.0.add(1) != 0 }
    unsafe fn writable(self) -> bool { *self.0.add(2) != 0 }
    fn key(self) -> *const u8 { unsafe { self.0.add(8) } }
    fn owner(self) -> *mut u8 { unsafe { self.0.add(40) } }
    unsafe fn lamports(self) -> u64 { *(self.0.add(72) as *const u64) }
    unsafe fn set_lamports(self, v: u64) { *(self.0.add(72) as *mut u64) = v }
    unsafe fn len(self) -> usize { *(self.0.add(80) as *const u64) as usize }
    fn data(self) -> *mut u8 { unsafe { self.0.add(88) } }
    unsafe fn u8_at(self, o: usize) -> u8 { *self.data().add(o) }
    unsafe fn u32_at(self, o: usize) -> u32 { core::ptr::read_unaligned(self.data().add(o) as *const u32) }
    unsafe fn u64_at(self, o: usize) -> u64 { core::ptr::read_unaligned(self.data().add(o) as *const u64) }
    unsafe fn next(self) -> Acc {
        if self.dup() == 0xFF { Acc(self.0.add((self.len() + 10343) & !7)) } else { Acc(self.0.add(8)) }
    }
    unsafe fn full(self, e: u64) -> R { ensure!(self.dup() == 0xFF, e); Ok(()) }
    /// A slot that may repeat account `idx` (`prev`).
    unsafe fn or_dup_of(self, idx: u8, prev: Acc, e: u64) -> Result<Acc, u64> {
        let d = self.dup();
        if d == 0xFF { return Ok(self); }
        ensure!(d == idx, e);
        Ok(prev)
    }
}

#[inline(never)]
unsafe fn key_eq(a: *const u8, b: *const u8) -> bool {
    let (a, b) = (a as *const [u8; 32], b as *const [u8; 32]);
    core::ptr::read_unaligned(a) == core::ptr::read_unaligned(b)
}
unsafe fn key_copy(dst: *mut u8, src: *const u8) { core::ptr::copy_nonoverlapping(src, dst, 32) }
unsafe fn rd64(p: *const u8) -> u64 { core::ptr::read_unaligned(p as *const u64) }

// ---------------------------------------------------------------- policy (pure)

#[derive(Clone, Copy)]
struct Policy { paused: bool, max: u64, smode: u8, rmode: u8, limit: bool, cap: u64 }

fn list_ok(mode: u8, listed: bool) -> bool {
    match mode { 1 => listed, 2 => !listed, _ => true }
}

fn allows(p: &Policy, amount: u64, src_listed: bool, dst_listed: bool, src_sent: u64) -> bool {
    !p.paused
        && amount <= p.max
        && list_ok(p.smode, src_listed)
        && list_ok(p.rmode, dst_listed)
        && (!p.limit || src_sent.checked_add(amount).map_or(false, |t| t <= p.cap))
}

fn needs_entries(p: &Policy) -> bool { p.smode != 0 || p.rmode != 0 || p.limit }

unsafe fn load_policy(c: Acc) -> Policy {
    Policy {
        paused: c.u8_at(C_PAUSED) != 0, max: c.u64_at(C_MAX), smode: c.u8_at(C_SMODE),
        rmode: c.u8_at(C_RMODE), limit: c.u8_at(C_LIMIT) != 0, cap: c.u64_at(C_CAP),
    }
}

// ---------------------------------------------------------------- Token-2022 views

/// Value offset of TLV extension `ty` (value ≥ `min` bytes) in a Token-2022 account of kind `kind`.
unsafe fn t22_extension(a: Acc, kind: u8, ty: u16, min: usize) -> Option<usize> {
    let len = a.len();
    if len <= 166 || a.u8_at(165) != kind { return None; }
    let d = a.data();
    let mut off = 166usize;
    for _ in 0..64 {
        if off + 4 > len { return None; }
        let t = u16::from_le_bytes([*d.add(off), *d.add(off + 1)]);
        let l = u16::from_le_bytes([*d.add(off + 2), *d.add(off + 3)]) as usize;
        if off + 4 + l > len { return None; }
        if t == ty { return if l >= min { Some(off + 4) } else { None }; }
        if t == 0 { return None; }
        off += 4 + l;
    }
    None
}

unsafe fn check_token_account(a: Acc, mint: *const u8) -> R {
    ensure!(key_eq(a.owner(), TOKEN_2022.as_ptr()), E_INCORRECT_ACCOUNT);
    ensure!(a.len() >= 165, E_INCORRECT_ACCOUNT);
    ensure!(key_eq(a.data(), mint), E_INCORRECT_ACCOUNT);
    Ok(())
}

unsafe fn check_transferring(a: Acc) -> R {
    match t22_extension(a, 2, 15, 1) {
        Some(o) if a.u8_at(o) != 0 => Ok(()),
        _ => Err(E_OUTSIDE_TRANSFER),
    }
}

// ---------------------------------------------------------------- PDAs, rent, CPIs

unsafe fn sha_pda_eq(expected: *const u8, seeds: &[SolBytes], prog: *const u8) -> Result<bool, u64> {
    const MARKER: &[u8; 21] = b"ProgramDerivedAddress";
    let mut v = [SolBytes { addr: 0, len: 0 }; 5];
    v[..3].copy_from_slice(seeds);
    v[3] = SolBytes { addr: prog as u64, len: 32 };
    v[4] = SolBytes { addr: MARKER.as_ptr() as u64, len: 21 };
    let mut out = [0u8; 32];
    ensure!(sol_sha256(v.as_ptr(), 5, out.as_mut_ptr()) == 0, E_INVALID_SEEDS);
    Ok(key_eq(out.as_ptr(), expected))
}

unsafe fn find_pda(seeds: &[SolBytes], prog: *const u8, out: &mut [u8; 32], bump: &mut u8) -> R {
    ensure!(sol_try_find_program_address(seeds.as_ptr(), seeds.len() as u64, prog, out.as_mut_ptr(), bump) == 0, E_INVALID_SEEDS);
    Ok(())
}

/// Rent-exempt minimum from the live Rent sysvar; exact for thresholds 2^0..2^7 only.
unsafe fn rent_minimum(space: u64) -> Result<u64, u64> {
    ensure!(space <= 10 * 1024 * 1024, E_INVALID_ARGUMENT);
    let mut buf = [0u64; 3];
    ensure!(sol_get_rent_sysvar(buf.as_mut_ptr() as *mut u8) == 0, E_UNSUPPORTED_SYSVAR);
    let (per_byte, thr) = (buf[0], buf[1]);
    ensure!(per_byte < 1 << 32, E_UNSUPPORTED_SYSVAR);
    ensure!(thr & 0x800F_FFFF_FFFF_FFFF == 0, E_UNSUPPORTED_SYSVAR);
    let exp = thr >> 52;
    ensure!((1023..=1030).contains(&exp), E_UNSUPPORTED_SYSVAR);
    Ok(((128 + space) * per_byte) << (exp - 1023))
}

unsafe fn info(a: Acc) -> SolAccountInfo {
    SolAccountInfo {
        key: a.key() as u64, lamports: a.0.add(72) as u64, data_len: a.len() as u64,
        data: a.data() as u64, owner: a.owner() as u64, rent_epoch: 0,
        is_signer: a.signer(), is_writable: a.writable(), executable: *a.0.add(3) != 0,
    }
}

unsafe fn system_call(sys: Acc, accs: &[(Acc, bool, bool)], data: &[u8], signer: Option<&SolBytes>) -> R {
    let mut metas = [SolAccountMeta { pubkey: 0, is_writable: false, is_signer: false }; 2];
    let mut infos = [info(accs[0].0); 2];
    for (i, (a, w, s)) in accs.iter().enumerate() {
        metas[i] = SolAccountMeta { pubkey: a.key() as u64, is_writable: *w, is_signer: *s };
        infos[i] = info(*a);
    }
    let ix = SolInstruction {
        program_id: sys.key() as u64, accounts: metas.as_ptr() as u64, accounts_len: accs.len() as u64,
        data: data.as_ptr() as u64, data_len: data.len() as u64,
    };
    let (sp, sn) = match signer { Some(s) => (s as *const SolBytes, 1), None => (core::ptr::null(), 0) };
    let rc = sol_invoke_signed_c(&ix, infos.as_ptr(), accs.len() as u64, sp, sn);
    ensure!(rc == 0, rc);
    Ok(())
}

/// Create a program-owned PDA: top up rent, then PDA-signed Allocate + Assign.
unsafe fn create_pda(sys: Acc, payer: Acc, pda: Acc, space: u64, prog: *const u8, seeds: &[SolBytes]) -> R {
    let rent = rent_minimum(space)?;
    let have = pda.lamports();
    if have < rent {
        let mut d = [0u8; 12];
        d[0] = 2;
        d[4..].copy_from_slice(&(rent - have).to_le_bytes());
        system_call(sys, &[(payer, true, true), (pda, true, false)], &d, None)?;
    }
    let signer = SolBytes { addr: seeds.as_ptr() as u64, len: seeds.len() as u64 };
    let mut d = [0u8; 12];
    d[0] = 8;
    d[4..].copy_from_slice(&space.to_le_bytes());
    system_call(sys, &[(pda, true, true)], &d, Some(&signer))?;
    let mut d = [0u8; 36];
    d[0] = 1;
    key_copy(d.as_mut_ptr().add(4), prog);
    system_call(sys, &[(pda, true, true)], &d, Some(&signer))
}

unsafe fn resize(a: Acc, new_len: usize) -> R {
    let orig = *(a.0.add(4) as *const u32) as usize;
    ensure!(new_len <= orig + 10240, E_INVALID_REALLOC);
    let cur = a.len();
    if new_len > cur { core::ptr::write_bytes(a.data().add(cur), 0, new_len - cur); }
    *(a.0.add(80) as *mut u64) = new_len as u64;
    Ok(())
}

// ---------------------------------------------------------------- state writers

fn list_len(shape: u8) -> usize { if shape == 0 { 51 } else { 121 } }

/// `ExtraAccountMetaList` for `Execute`: config PDA, then (shape 1) sender / receiver wallet entries.
unsafe fn write_list(d: *mut u8, shape: u8) {
    let n: u32 = if shape == 0 { 1 } else { 3 };
    let out = core::slice::from_raw_parts_mut(d, 16 + 35 * n as usize);
    out.fill(0);
    out[..8].copy_from_slice(&DISC_EXECUTE.to_le_bytes());
    out[8..12].copy_from_slice(&(4 + 35 * n).to_le_bytes());
    out[12..16].copy_from_slice(&n.to_le_bytes());
    let mut meta = |i: usize, seeds: &[u8], writable: bool| {
        let e = &mut out[16 + 35 * i..16 + 35 * (i + 1)];
        e[0] = 1; // PDA of the hook program
        e[1..1 + seeds.len()].copy_from_slice(seeds);
        e[34] = writable as u8;
    };
    meta(0, &[1, 6, b'c', b'o', b'n', b'f', b'i', b'g', 3, 1], false);
    if shape != 0 {
        meta(1, &[1, 6, b'w', b'a', b'l', b'l', b'e', b't', 3, 1, 4, 0, 32, 32], true);
        meta(2, &[1, 6, b'w', b'a', b'l', b'l', b'e', b't', 3, 1, 4, 2, 32, 32], false);
    }
}

// ---------------------------------------------------------------- checks

unsafe fn check_config(c: Acc, prog: *const u8) -> R {
    ensure!(key_eq(c.owner(), prog), E_ILLEGAL_OWNER);
    ensure!(c.len() == CONFIG_SIZE, E_INVALID_DATA);
    ensure!(c.u32_at(0) == u32::from_le_bytes(*b"THCF"), E_INVALID_DATA);
    Ok(())
}

unsafe fn check_authority(c: Acc, auth: Acc, prog: *const u8) -> R {
    check_config(c, prog)?;
    ensure!(auth.signer(), E_MISSING_SIG);
    ensure!(key_eq(c.data().add(C_AUTH), auth.key()), E_MISSING_SIG);
    Ok(())
}

unsafe fn check_empty_system(a: Acc) -> R {
    ensure!(key_eq(a.owner(), SYSTEM.as_ptr()), E_ALREADY_INIT);
    ensure!(a.len() == 0, E_ALREADY_INIT);
    Ok(())
}

unsafe fn check_system_program(a: Acc) -> R {
    ensure!(key_eq(a.key(), SYSTEM.as_ptr()), E_INCORRECT_PROGRAM);
    Ok(())
}

/// Validation list owned by us and well formed; returns the entry count.
unsafe fn check_list(l: Acc, prog: *const u8) -> Result<u64, u64> {
    ensure!(key_eq(l.owner(), prog), E_INCORRECT_ACCOUNT);
    let len = l.len();
    ensure!(len >= 16, E_INCORRECT_ACCOUNT);
    ensure!(l.u64_at(0) == DISC_EXECUTE, E_INCORRECT_ACCOUNT);
    let n = l.u32_at(12) as u64;
    ensure!(n <= 64, E_INCORRECT_ACCOUNT);
    ensure!(l.u32_at(8) as u64 == 4 + 35 * n, E_INCORRECT_ACCOUNT);
    ensure!(len as u64 == 16 + 35 * n, E_INCORRECT_ACCOUNT);
    Ok(n)
}

/// Validation PDA `["extra-account-metas", mint, listBump]` (bump from the config).
unsafe fn check_list_address(l: Acc, mint: *const u8, config: Acc, prog: *const u8) -> R {
    const SEED: &[u8; 19] = b"extra-account-metas";
    let seeds = [
        SolBytes { addr: SEED.as_ptr() as u64, len: 19 },
        SolBytes { addr: mint as u64, len: 32 },
        SolBytes { addr: config.data().add(C_LIST_BUMP) as u64, len: 1 },
    ];
    ensure!(sha_pda_eq(l.key(), &seeds, prog)?, E_INCORRECT_ACCOUNT);
    Ok(())
}

/// Wallet entry state: `Some(flags, sent)` for a live entry of (mint, wallet), `None` if absent.
unsafe fn read_entry(e: Acc, mint: *const u8, wallet: *const u8, prog: *const u8, prove_absent: bool) -> Result<Option<(u8, u64)>, u64> {
    if key_eq(e.owner(), prog) {
        ensure!(e.len() == ENTRY_SIZE, E_INCORRECT_ACCOUNT);
        ensure!(e.u32_at(0) == u32::from_le_bytes(*b"THWE"), E_INCORRECT_ACCOUNT);
        ensure!(key_eq(e.data().add(W_MINT), mint), E_INCORRECT_ACCOUNT);
        ensure!(key_eq(e.data().add(W_WALLET), wallet), E_INCORRECT_ACCOUNT);
        return Ok(Some((e.u8_at(W_FLAGS), e.u64_at(W_SENT))));
    }
    if prove_absent {
        let seeds = [
            SolBytes { addr: b"wallet".as_ptr() as u64, len: 6 },
            SolBytes { addr: mint as u64, len: 32 },
            SolBytes { addr: wallet as u64, len: 32 },
        ];
        let (mut key, mut bump) = ([0u8; 32], 0u8);
        find_pda(&seeds, prog, &mut key, &mut bump)?;
        ensure!(key_eq(key.as_ptr(), e.key()), E_INCORRECT_ACCOUNT);
    }
    Ok(None)
}

// ---------------------------------------------------------------- instructions

unsafe fn initialize(a: &[Acc; 6], n: u64, prog: *const u8, ix: &[u8]) -> R {
    ensure!(n >= 6, E_NOT_ENOUGH_KEYS);
    ensure!(ix.len() >= 50, E_INVALID_IX);
    let [list, mint, mint_auth, sys, config, payer] = *a;
    for x in [list, mint, mint_auth, sys, config] { x.full(E_INVALID_DATA)?; }
    let payer = payer.or_dup_of(2, mint_auth, E_INVALID_DATA)?;
    check_system_program(sys)?;
    ensure!(payer.signer(), E_MISSING_SIG);
    ensure!(payer.writable(), E_INVALID_DATA);
    ensure!(list.writable(), E_INVALID_DATA);
    ensure!(config.writable(), E_INVALID_DATA);
    // the mint uses this program as its hook
    ensure!(key_eq(mint.owner(), TOKEN_2022.as_ptr()), E_INCORRECT_ACCOUNT);
    let hook = t22_extension(mint, 1, 14, 64).ok_or(E_INCORRECT_ACCOUNT)?;
    ensure!(mint.u8_at(45) == 1, E_UNINIT);
    ensure!(key_eq(mint.data().add(hook + 32), prog), E_INCORRECT_ACCOUNT);
    // signed by its mint authority
    ensure!(mint_auth.signer(), E_MISSING_SIG);
    ensure!(mint.u32_at(0) == 1, E_NO_MINT_AUTHORITY);
    ensure!(key_eq(mint.data().add(4), mint_auth.key()), E_WRONG_MINT_AUTHORITY);
    check_empty_system(list)?;
    check_empty_system(config)?;
    let (shape, paused) = (ix[8], ix[9]);
    ensure!(shape <= 1 && paused <= 1, E_INVALID_ARGUMENT);
    let max = rd64(ix.as_ptr().add(10));
    // canonical PDAs
    let (mut list_key, mut list_bump, mut cfg_key, mut cfg_bump) = ([0u8; 32], 0u8, [0u8; 32], 0u8);
    let lseed = b"extra-account-metas";
    let mut lseeds = [
        SolBytes { addr: lseed.as_ptr() as u64, len: 19 },
        SolBytes { addr: mint.key() as u64, len: 32 },
        SolBytes { addr: 0, len: 1 },
    ];
    let mut cseeds = [
        SolBytes { addr: b"config".as_ptr() as u64, len: 6 },
        SolBytes { addr: mint.key() as u64, len: 32 },
        SolBytes { addr: 0, len: 1 },
    ];
    find_pda(&lseeds[..2], prog, &mut list_key, &mut list_bump)?;
    find_pda(&cseeds[..2], prog, &mut cfg_key, &mut cfg_bump)?;
    ensure!(key_eq(list_key.as_ptr(), list.key()), E_INCORRECT_ACCOUNT);
    ensure!(key_eq(cfg_key.as_ptr(), config.key()), E_INCORRECT_ACCOUNT);
    lseeds[2].addr = &list_bump as *const u8 as u64;
    cseeds[2].addr = &cfg_bump as *const u8 as u64;
    create_pda(sys, payer, list, list_len(shape) as u64, prog, &lseeds)?;
    write_list(list.data(), shape);
    create_pda(sys, payer, config, CONFIG_SIZE as u64, prog, &cseeds)?;
    let c = core::slice::from_raw_parts_mut(config.data(), CONFIG_SIZE);
    c.fill(0);
    c[..4].copy_from_slice(b"THCF");
    c[C_BUMP] = cfg_bump;
    c[C_PAUSED] = paused;
    c[C_LIST_BUMP] = list_bump;
    c[C_SHAPE] = shape;
    key_copy(c.as_mut_ptr().add(C_MINT), mint.key());
    key_copy(c.as_mut_ptr().add(C_AUTH), ix.as_ptr().add(18));
    c[C_MAX..C_MAX + 8].copy_from_slice(&max.to_le_bytes());
    Ok(())
}

unsafe fn update(a: &[Acc; 6], n: u64, prog: *const u8, ix: &[u8]) -> R {
    ensure!(n >= 6, E_NOT_ENOUGH_KEYS);
    ensure!(ix.len() >= 9, E_INVALID_IX);
    let [list, mint, auth, sys, config, payer] = *a;
    list.full(E_INVALID_DATA)?;
    mint.full(E_INVALID_DATA)?;
    auth.full(E_MISSING_SIG)?;
    sys.full(E_INVALID_DATA)?;
    config.full(E_INVALID_DATA)?;
    let payer = payer.or_dup_of(2, auth, E_INVALID_DATA)?;
    check_system_program(sys)?;
    ensure!(payer.signer(), E_MISSING_SIG);
    ensure!(payer.writable(), E_INVALID_DATA);
    ensure!(list.writable(), E_INVALID_DATA);
    ensure!(config.writable(), E_INVALID_DATA);
    check_authority(config, auth, prog)?;
    ensure!(key_eq(config.data().add(C_MINT), mint.key()), E_INCORRECT_ACCOUNT);
    check_list(list, prog)?;
    check_list_address(list, mint.key(), config, prog)?;
    let shape = ix[8];
    ensure!(shape <= 1, E_INVALID_ARGUMENT);
    if shape == 0 { ensure!(!needs_entries(&load_policy(config)), E_LIST_SHAPE); }
    let (new_len, old_len) = (list_len(shape), list.len());
    let rent = rent_minimum(new_len as u64)?;
    let have = list.lamports();
    if have < rent {
        let mut d = [0u8; 12];
        d[0] = 2;
        d[4..].copy_from_slice(&(rent - have).to_le_bytes());
        system_call(sys, &[(payer, true, true), (list, true, false)], &d, None)?;
    }
    resize(list, new_len)?;
    if new_len < old_len {
        let excess = list.lamports() - rent;
        let total = payer.lamports().checked_add(excess).ok_or(E_OVERFLOW)?;
        list.set_lamports(rent);
        payer.set_lamports(total);
    }
    write_list(list.data(), shape);
    *config.data().add(C_SHAPE) = shape;
    Ok(())
}

unsafe fn set_config(a0: Acc, n: u64, prog: *const u8, ix: &[u8]) -> R {
    ensure!(n >= 2, E_NOT_ENOUGH_KEYS);
    ensure!(ix.len() >= 60, E_INVALID_IX);
    let (config, auth) = (a0, a0.next());
    config.full(E_INVALID_DATA)?;
    auth.full(E_MISSING_SIG)?;
    ensure!(config.writable(), E_INVALID_DATA);
    check_authority(config, auth, prog)?;
    let (paused, smode, rmode, limit) = (ix[8], ix[9], ix[10], ix[11]);
    ensure!(paused <= 1 && smode <= 2 && rmode <= 2 && limit <= 1, E_INVALID_ARGUMENT);
    ensure!(config.u8_at(C_SHAPE) != 0 || (smode | rmode | limit) == 0, E_LIST_SHAPE);
    let c = config.data();
    *c.add(C_PAUSED) = paused;
    *c.add(C_SMODE) = smode;
    *c.add(C_RMODE) = rmode;
    *c.add(C_LIMIT) = limit;
    core::ptr::copy_nonoverlapping(ix.as_ptr().add(12), c.add(C_MAX), 16); // max, cap
    key_copy(c.add(C_AUTH), ix.as_ptr().add(28));
    Ok(())
}

unsafe fn set_wallet(a: &[Acc; 6], n: u64, prog: *const u8, ix: &[u8]) -> R {
    ensure!(n >= 5, E_NOT_ENOUGH_KEYS);
    ensure!(ix.len() >= 41, E_INVALID_IX);
    let [config, entry, auth, sys, payer, _] = *a;
    config.full(E_INVALID_DATA)?;
    entry.full(E_INVALID_DATA)?;
    auth.full(E_MISSING_SIG)?;
    sys.full(E_INVALID_DATA)?;
    let payer = payer.or_dup_of(2, auth, E_INVALID_DATA)?;
    check_system_program(sys)?;
    check_authority(config, auth, prog)?;
    ensure!(entry.writable(), E_INVALID_DATA);
    let flags = ix[40];
    ensure!(flags <= 3, E_INVALID_ARGUMENT);
    let mint = config.data().add(C_MINT) as *const u8;
    let wallet = ix.as_ptr().add(8);
    if key_eq(entry.owner(), prog) {
        ensure!(read_entry(entry, mint, wallet, prog, false)?.is_some(), E_INCORRECT_ACCOUNT);
        *entry.data().add(W_FLAGS) = flags;
        return Ok(());
    }
    ensure!(payer.signer(), E_MISSING_SIG);
    ensure!(payer.writable(), E_INVALID_DATA);
    check_empty_system(entry)?;
    let mut seeds = [
        SolBytes { addr: b"wallet".as_ptr() as u64, len: 6 },
        SolBytes { addr: mint as u64, len: 32 },
        SolBytes { addr: wallet as u64, len: 32 },
        SolBytes { addr: 0, len: 1 },
    ];
    let (mut key, mut bump) = ([0u8; 32], 0u8);
    find_pda(&seeds[..3], prog, &mut key, &mut bump)?;
    ensure!(key_eq(key.as_ptr(), entry.key()), E_INCORRECT_ACCOUNT);
    seeds[3].addr = &bump as *const u8 as u64;
    create_pda(sys, payer, entry, ENTRY_SIZE as u64, prog, &seeds)?;
    let e = core::slice::from_raw_parts_mut(entry.data(), ENTRY_SIZE);
    e.fill(0);
    e[..4].copy_from_slice(b"THWE");
    e[W_BUMP] = bump;
    e[W_FLAGS] = flags;
    key_copy(e.as_mut_ptr().add(W_MINT), mint);
    key_copy(e.as_mut_ptr().add(W_WALLET), wallet);
    Ok(())
}

unsafe fn execute(a: &[Acc; 8], n: u64, prog: *const u8, ix: &[u8]) -> R {
    ensure!(n >= 6, E_NOT_ENOUGH_KEYS);
    ensure!(ix.len() >= 16 && rd64(ix.as_ptr()) == DISC_EXECUTE, E_INVALID_IX);
    let amount = rd64(ix.as_ptr().add(8));
    let [source, mint, dest, _authority, list, config, ..] = *a;
    for x in [source, mint, list, config] { x.full(E_INCORRECT_ACCOUNT)?; }
    let dest = dest.or_dup_of(0, source, E_INCORRECT_ACCOUNT)?;
    check_token_account(source, mint.key())?;
    check_token_account(dest, mint.key())?;
    check_transferring(source)?;
    check_transferring(dest)?;
    check_config(config, prog)?;
    ensure!(key_eq(config.data().add(C_MINT), mint.key()), E_INCORRECT_ACCOUNT);
    let count = check_list(list, prog)?;
    check_list_address(list, mint.key(), config, prog)?;
    let p = load_policy(config);
    let src_owner = source.data().add(32) as *const u8;
    let dst_owner = dest.data().add(32) as *const u8;
    if count == 1 {
        ensure!(!needs_entries(&p), E_LIST_SHAPE);
        ensure!(allows(&p, amount, false, false, 0), E_DENIED);
        return Ok(());
    }
    ensure!(count == 3 && n >= 8, E_INCORRECT_ACCOUNT);
    let src_entry = a[6];
    src_entry.full(E_INCORRECT_ACCOUNT)?;
    let dst_entry = a[7].or_dup_of(6, src_entry, E_INCORRECT_ACCOUNT)?;
    let src = read_entry(src_entry, mint.key(), src_owner, prog, p.smode == 2)?;
    let dst = read_entry(dst_entry, mint.key(), dst_owner, prog, p.rmode == 2)?;
    let sent = if p.limit {
        let (_, sent) = src.ok_or(E_DENIED)?;
        ensure!(src_entry.writable(), E_INCORRECT_ACCOUNT);
        sent
    } else { 0 };
    let src_listed = src.map_or(false, |(f, _)| f & 1 != 0);
    let dst_listed = dst.map_or(false, |(f, _)| f & 2 != 0);
    ensure!(allows(&p, amount, src_listed, dst_listed, sent), E_DENIED);
    if p.limit {
        core::ptr::write_unaligned(src_entry.data().add(W_SENT) as *mut u64, sent + amount);
    }
    Ok(())
}

// ---------------------------------------------------------------- entrypoint

#[no_mangle]
pub unsafe extern "C" fn entrypoint(input: *mut u8) -> u64 {
    let n = *(input as *const u64);
    // up to 8 account views (later ones only valid when n is large enough)
    let mut accs = [Acc(input.add(8)); 8];
    let mut cur = Acc(input.add(8));
    for i in 0..n as usize {
        if i < 8 { accs[i] = cur; }
        cur = cur.next();
    }
    let ix_len = *(cur.0 as *const u64) as usize;
    let ix = core::slice::from_raw_parts(cur.0.add(8), ix_len);
    let prog = cur.0.add(8 + ix_len) as *const u8;
    if ix_len < 8 { return E_INVALID_IX; }
    let six = |a: &[Acc; 8]| [a[0], a[1], a[2], a[3], a[4], a[5]];
    let r = match rd64(ix.as_ptr()) {
        DISC_EXECUTE => execute(&accs, n, prog, ix),
        DISC_SET_WALLET => set_wallet(&six(&accs), n, prog, ix),
        DISC_SET_CONFIG => set_config(accs[0], n, prog, ix),
        DISC_INIT => initialize(&six(&accs), n, prog, ix),
        DISC_UPDATE => update(&six(&accs), n, prog, ix),
        _ => Err(E_INVALID_IX),
    };
    match r { Ok(()) => 0, Err(e) => e }
}
