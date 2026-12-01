//! `hook-raw-vm <program.so> <input.bin> <expected-r0> <expected.bin>`
//!
//! Runs the program in solana-sbpf 0.23 (interpreter, SBPF v3) with the input buffer at
//! `MM_INPUT_START`, then compares `r0` and the final input bytes with the expected ones (as
//! dumped by `hook-sbpf-diff`). Syscalls follow lean-svm's model: `sol_sha256`, `sol_memset_`,
//! `sol_get_rent_sysvar` (6960 lamports per byte, threshold 1.0, burn 50),
//! `sol_try_find_program_address` (curve oracle "never on curve": bump 255),
//! `sol_invoke_signed_c` (callee accepts and changes nothing).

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

declare_builtin_function!(
    SolTryFind,
    fn rust(c: &mut Ctx, seeds: u64, n: u64, prog: u64, out: u64, bump: u64,
    ) -> Result<u64, E> {
        let mut msg = slices(c, seeds, n)?;
        msg.push(255);
        msg.extend(read(c, prog, 32)?);
        msg.extend(b"ProgramDerivedAddress");
        write(c, out, &Sha256::digest(&msg))?;
        write(c, bump, &[255])?;
        Ok(0)
    }
);

declare_builtin_function!(
    SolInvoke,
    fn rust(_c: &mut Ctx, _a: u64, _b: u64, _cc: u64, _d: u64, _e: u64,
    ) -> Result<u64, E> {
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
    let mut ctx = Ctx { remaining: 1_400_000, mapping };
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
