//! `hook-raw-vm <program.so> <input.bin> <expected-r0> <expected.bin>`
//!
//! Runs the program in solana-sbpf 0.23 (interpreter, SBPF v3) with the input buffer at
//! `MM_INPUT_START`, then compares `r0` and the final input bytes with the expected ones (as
//! dumped by `hook-sbpf-diff`). Syscalls follow lean-svm's model: `sol_sha256`, `sol_memset_`,
//! `sol_get_rent_sysvar` (6960 lamports per byte, threshold 1.0, burn 50),
//! `sol_try_find_program_address` (bumps 255 down to 1, Ed25519 off-curve test as in lean-svm's
//! `Ed25519.isOnCurveNat`), `sol_invoke_signed_c` (lean-svm's `cpiPrivilegesValid`, PDA signers
//! checked against the program id = the last 32 input bytes; then a callee that accepts and
//! changes nothing).

use sha2::{Digest, Sha256};
use solana_sbpf::{
    aligned_memory::AlignedMemory,
    declare_builtin_function, ebpf,
    elf::Executable,
    error::ProgramResult,
    memory_region::{AccessType, HostBuffer, MemoryMapping, MemoryRegion},
    program::{BuiltinFunctionDefinition, BuiltinProgram},
    vm::{CallFrame, Config, ContextObject, EbpfVm, ExecutionMode},
};
use std::{ptr, sync::Arc};

struct Ctx {
    remaining: u64,
    mapping: MemoryMapping,
    prog_id: Vec<u8>,
}

impl ContextObject for Ctx {
    fn consume(&mut self, amount: u64) {
        self.remaining = self.remaining.saturating_sub(amount);
    }
    fn get_remaining(&self) -> u64 {
        self.remaining
    }
    fn active_mapping_ptr(&mut self) -> ptr::NonNull<MemoryMapping> {
        ptr::NonNull::from(&mut self.mapping)
    }
}

type E = Box<dyn std::error::Error>;

fn read(c: &Ctx, addr: u64, len: u64) -> Result<Vec<u8>, E> {
    if len == 0 {
        return Ok(vec![]);
    }
    let hb: Result<HostBuffer, _> = c.mapping.map(AccessType::Load, addr, len).into();
    let hb = hb.map_err(|e| -> E { format!("load {addr:#x}: {e:?}").into() })?;
    let p: *const [u8] = match hb {
        HostBuffer::Immutable(p) => p,
        HostBuffer::Mutable(p) => p as *const [u8],
    };
    Ok(unsafe { (*p).to_vec() })
}

fn write(c: &Ctx, addr: u64, bytes: &[u8]) -> Result<(), E> {
    if bytes.is_empty() {
        return Ok(());
    }
    let hb: Result<HostBuffer, _> = c.mapping.map(AccessType::Store, addr, bytes.len() as u64).into();
    let hb = hb.map_err(|e| -> E { format!("store {addr:#x}: {e:?}").into() })?;
    match hb {
        HostBuffer::Mutable(p) => unsafe { (*p).copy_from_slice(bytes) },
        HostBuffer::Immutable(_) => return Err("store to read-only".into()),
    }
    Ok(())
}

fn u64_at(c: &Ctx, addr: u64) -> Result<u64, E> {
    let b = read(c, addr, 8)?;
    Ok(u64::from_le_bytes(b.try_into().unwrap()))
}

fn slices(c: &Ctx, p: u64, n: u64) -> Result<Vec<u8>, E> {
    let mut out = vec![];
    for i in 0..n {
        let ptr = u64_at(c, p + 16 * i)?;
        let len = u64_at(c, p + 16 * i + 8)?;
        out.extend(read(c, ptr, len)?);
    }
    Ok(out)
}

declare_builtin_function!(
    SolSha256,
    fn rust(c: &mut Ctx, vals: u64, n: u64, out: u64, _d: u64, _e: u64,
    ) -> Result<u64, E> {
        let msg = slices(c, vals, n)?;
        write(c, out, &Sha256::digest(&msg))?;
        Ok(0)
    }
);

declare_builtin_function!(
    SolMemset,
    fn rust(c: &mut Ctx, dst: u64, v: u64, n: u64, _d: u64, _e: u64,
    ) -> Result<u64, E> {
        write(c, dst, &vec![v as u8; n as usize])?;
        Ok(0)
    }
);

declare_builtin_function!(
    SolGetRent,
    fn rust(c: &mut Ctx, out: u64, _b: u64, _c: u64, _d: u64, _e: u64,
    ) -> Result<u64, E> {
        let mut b = 6960u64.to_le_bytes().to_vec();
        b.extend(0x3FF0000000000000u64.to_le_bytes());
        b.push(50);
        write(c, out, &b)?;
        Ok(0)
    }
);

/* ---- GF(2^255 - 19) arithmetic on four little-endian u64 limbs (values kept < p). ---- */

type F = [u64; 4];
const P: F = [0xffff_ffff_ffff_ffed, 0xffff_ffff_ffff_ffff, 0xffff_ffff_ffff_ffff, 0x7fff_ffff_ffff_ffff];

fn ge(a: &F, b: &F) -> bool {
    for i in (0..4).rev() {
        if a[i] != b[i] {
            return a[i] > b[i];
        }
    }
    true
}

fn sub_raw(a: &F, b: &F) -> F {
    let mut r = [0u64; 4];
    let mut borrow = 0u64;
    for i in 0..4 {
        let (x, b1) = a[i].overflowing_sub(b[i]);
        let (y, b2) = x.overflowing_sub(borrow);
        r[i] = y;
        borrow = (b1 || b2) as u64;
    }
    r
}

/// Reduce a 512-bit product (eight limbs) mod p, using 2^256 = 38 (mod p).
fn reduce(t: &[u64; 8]) -> F {
    let mut r = [0u128; 5];
    for i in 0..4 {
        r[i] += t[i] as u128 + 38 * t[i + 4] as u128;
    }
    let mut x = [0u64; 5];
    let mut carry = 0u128;
    for i in 0..5 {
        let v = r[i] + carry;
        x[i] = v as u64;
        carry = v >> 64;
    }
    // fold limb 4 (and any carry) again: x4 * 2^256 = 38 * x4
    let mut out = [x[0], x[1], x[2], x[3]];
    let mut add = 38u128 * x[4] as u128;
    for limb in out.iter_mut() {
        let v = *limb as u128 + add;
        *limb = v as u64;
        add = v >> 64;
    }
    if add != 0 {
        // one more wrap of 2^256
        let mut a2 = 38u128 * add;
        for limb in out.iter_mut() {
            let v = *limb as u128 + a2;
            *limb = v as u64;
            a2 = v >> 64;
        }
    }
    while ge(&out, &P) {
        out = sub_raw(&out, &P);
    }
    out
}

fn mul(a: &F, b: &F) -> F {
    let mut t = [0u64; 8];
    for i in 0..4 {
        let mut carry = 0u128;
        for j in 0..4 {
            let v = t[i + j] as u128 + a[i] as u128 * b[j] as u128 + carry;
            t[i + j] = v as u64;
            carry = v >> 64;
        }
        t[i + 4] = carry as u64;
    }
    reduce(&t)
}

fn add(a: &F, b: &F) -> F {
    let mut t = [0u64; 8];
    let mut carry = 0u128;
    for i in 0..4 {
        let v = a[i] as u128 + b[i] as u128 + carry;
        t[i] = v as u64;
        carry = v >> 64;
    }
    t[4] = carry as u64;
    reduce(&t)
}

fn neg(a: &F) -> F {
    if *a == [0; 4] { [0; 4] } else { sub_raw(&P, a) }
}

fn from_u64(v: u64) -> F {
    [v, 0, 0, 0]
}

fn pow(base: &F, e: &F) -> F {
    let mut acc = from_u64(1);
    for i in (0..256).rev() {
        acc = mul(&acc, &acc);
        if (e[i / 64] >> (i % 64)) & 1 == 1 {
            acc = mul(&acc, base);
        }
    }
    acc
}

fn limbs(b: &[u8]) -> F {
    let mut r = [0u64; 4];
    for i in 0..4 {
        r[i] = u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().unwrap());
    }
    r
}

/// lean-svm's `Ed25519.isOnCurveBytes` on a 32-byte digest.
fn is_on_curve(bytes: &[u8]) -> bool {
    // d = -121665/121666 mod p, little-endian
    const D: F = [0x75eb_4dca_1359_78a3, 0x0070_0a4d_4141_d8ab, 0x8cc7_4079_7779_e898, 0x5203_6cee_2b6f_fe73];
    // (p - 5) / 8
    const EXP: F = [0xffff_ffff_ffff_fffd, 0xffff_ffff_ffff_ffff, 0xffff_ffff_ffff_ffff, 0x0fff_ffff_ffff_ffff];
    let mut y = limbs(bytes);
    y[3] &= 0x7fff_ffff_ffff_ffff;
    if ge(&y, &P) {
        y = sub_raw(&y, &P);
    }
    let y2 = mul(&y, &y);
    let u = add(&y2, &neg(&from_u64(1)));
    let v = add(&mul(&D, &y2), &from_u64(1));
    let v2 = mul(&v, &v);
    let v3 = mul(&v2, &v);
    let v4 = mul(&v2, &v2);
    let uv3 = mul(&u, &v3);
    let uv7 = mul(&uv3, &v4);
    let x = mul(&uv3, &pow(&uv7, &EXP));
    let vx2 = mul(&v, &mul(&x, &x));
    vx2 == u || vx2 == neg(&u)
}

fn pda_hash(seeds: &[u8], extra: &[u8], prog: &[u8]) -> Vec<u8> {
    let mut msg = seeds.to_vec();
    msg.extend(extra);
    msg.extend(prog);
    msg.extend(b"ProgramDerivedAddress");
    Sha256::digest(&msg).to_vec()
}

/// lean-svm's `decodeSignerSeedGroup`: `n` `(ptr, len)` seeds, each `len <= 32`, non-empty
/// seeds with a non-null pointer.
fn seed_group(c: &Ctx, p: u64, n: u64) -> Result<Option<Vec<u8>>, E> {
    let mut out = vec![];
    for i in 0..n {
        let ptr = u64_at(c, p + 16 * i)?;
        let len = u64_at(c, p + 16 * i + 8)?;
        if len > 32 || (len != 0 && ptr == 0) {
            return Ok(None);
        }
        out.extend(read(c, ptr, len)?);
    }
    Ok(Some(out))
}

declare_builtin_function!(
    SolTryFind,
    fn rust(c: &mut Ctx, seeds: u64, n: u64, prog: u64, out: u64, bump: u64,
    ) -> Result<u64, E> {
        if out == 0 || bump == 0 || prog == 0 || n >= 16 || (n != 0 && seeds == 0)
            || (out <= bump && bump < out + 32) {
            return Ok(1);
        }
        let Some(sb) = seed_group(c, seeds, n)? else { return Ok(1) };
        let pk = read(c, prog, 32)?;
        for b in (1..=255u8).rev() {
            let h = pda_hash(&sb, &[b], &pk);
            if !is_on_curve(&h) {
                write(c, bump, &[b])?;
                write(c, out, &h)?;
                return Ok(0);
            }
        }
        Ok(1)
    }
);

/// lean-svm's `cpiSignedBySeeds`: one of the signer seed groups derives `key` under the caller.
fn signed_by_seeds(c: &Ctx, key: u64, sp: u64, sl: u64) -> Result<bool, E> {
    if sl == 0 || sl > 16 || sp == 0 {
        return Ok(false);
    }
    let want = read(c, key, 32)?;
    for k in 0..sl {
        let arr = u64_at(c, sp + 16 * k)?;
        let num = u64_at(c, sp + 16 * k + 8)?;
        if num > 16 || (num != 0 && arr == 0) || c.prog_id.len() != 32 {
            continue;
        }
        if let Some(sb) = seed_group(c, arr, num)? {
            let h = pda_hash(&sb, &[], &c.prog_id);
            if h == want && !is_on_curve(&h) {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

declare_builtin_function!(
    SolInvoke,
    fn rust(c: &mut Ctx, ix: u64, infos: u64, n: u64, sp: u64, sl: u64,
    ) -> Result<u64, E> {
        if ix == 0 || (n != 0 && infos == 0) || n > 255 {
            return Ok(1);
        }
        // lean-svm's `cpiPrivilegesValid`
        let metas = u64_at(c, ix + 8)?;
        let metas_len = u64_at(c, ix + 16)?;
        if sl > 16 || (sl != 0 && sp == 0) || metas_len > 255 || (metas_len != 0 && metas == 0) {
            return Ok(1);
        }
        let mut accs = vec![];
        for i in 0..n {
            let b = infos + 56 * i;
            let key = u64_at(c, b)?;
            let fl = read(c, b + 48, 2)?;
            accs.push((key, read(c, key, 32)?, fl[0] != 0, fl[1] != 0));
        }
        for j in 0..metas_len {
            let m = metas + 16 * j;
            let pk = read(c, u64_at(c, m)?, 32)?;
            let fl = read(c, m + 8, 2)?;
            let (w, s) = (fl[0] != 0, fl[1] != 0);
            let Some(&(key, _, is, iw)) = accs.iter().find(|a| a.1 == pk) else { return Ok(1) };
            if (w && !iw) || (s && !is && !signed_by_seeds(c, key, sp, sl)?) {
                return Ok(1);
            }
        }
        // the callee accepts and changes nothing
        Ok(0)
    }
);

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let elf = std::fs::read(&args[1]).expect("program");
    let mut input = std::fs::read(&args[2]).expect("input");
    let want_r0: u64 = args[3].parse().expect("r0");
    let want = std::fs::read(&args[4]).expect("expected");

    let config = Config { enable_instruction_meter: true, ..Config::default() };
    let mut loader = BuiltinProgram::<Ctx>::new_loader(config);
    SolSha256::register(&mut loader, "sol_sha256").unwrap();
    SolMemset::register(&mut loader, "sol_memset_").unwrap();
    SolGetRent::register(&mut loader, "sol_get_rent_sysvar").unwrap();
    SolTryFind::register(&mut loader, "sol_try_find_program_address").unwrap();
    SolInvoke::register(&mut loader, "sol_invoke_signed_c").unwrap();
    let loader = Arc::new(loader);
    let exe = Executable::<Ctx>::load(&elf, loader.clone()).expect("load");
    let version = exe.get_sbpf_version();

    let mut stack = AlignedMemory::<{ ebpf::HOST_ALIGN }>::zero_filled(exe.get_config().stack_size());
    let stack_len = stack.len();
    let regions = vec![
        exe.get_ro_region(),
        MemoryRegion::new(stack.as_slice_mut() as *mut [u8], ebpf::MM_STACK_START),
        MemoryRegion::new(input.as_mut_slice() as *mut [u8], ebpf::MM_INPUT_START),
    ];
    let mapping = unsafe { MemoryMapping::new(regions, exe.get_config(), version).unwrap() };
    let prog_id = input[input.len().saturating_sub(32)..].to_vec();
    let mut ctx = Ctx { remaining: 1_400_000, mapping, prog_id };
    let mut vm = EbpfVm::new(loader, version, &mut ctx, stack_len);
    vm.registers[1] = ebpf::MM_INPUT_START;
    let mut frames = vec![CallFrame::default(); exe.get_config().max_call_depth];
    let (insns, res) = vm.execute_program(&exe, &mut ExecutionMode::Interpreted, &mut frames);
    drop(vm);
    let r0 = match res {
        ProgramResult::Ok(v) => v,
        ProgramResult::Err(e) => {
            println!("fault after {insns} insns: {e:?}");
            std::process::exit(1);
        }
    };
    let diff = input.iter().zip(want.iter()).filter(|(a, b)| a != b).count()
        + input.len().abs_diff(want.len());
    let same = r0 == want_r0 && diff == 0;
    println!(
        "[{}] solana-sbpf r0={r0:#x} ({insns} insns) expected r0={want_r0:#x} differing bytes={diff}",
        if same { "same" } else { "DIFF" }
    );
    std::process::exit(if same { 0 } else { 1 });
}
