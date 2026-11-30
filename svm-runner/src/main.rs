use {
    litesvm::LiteSVM,
    sha2::{Digest, Sha256},
    solana_account::Account,
    solana_address::{address, Address},
    solana_clock::Clock,
    solana_rent::Rent,
    solana_instruction::{account_meta::AccountMeta, Instruction},
    solana_keypair::Keypair,
    solana_message::Message,
    solana_signer::Signer,
    solana_transaction::Transaction,
    std::path::PathBuf,
};

const SPL_TOKEN_ID: Address = address!("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
const SPL_TOKEN_2022_ID: Address = address!("TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb");
const SYSTEM_PROGRAM_ID: Address = address!("11111111111111111111111111111111");

/// Enforce strict shipping sBPF v3 ELF64 header invariants (SIMD-0178 + SIMD-0189 + SIMD-0377 + SIMD-0500):
/// `e_machine == EM_BPF (247)`, `e_entry == 0x100000000`, `e_flags == 3 (SBPFVersion::V3)`,
/// `e_phnum ∈ 1..=2`, and every PHDR is `PT_LOAD (1)` (zero `PT_DYNAMIC`, zero relocations).
fn assert_sbpf_v3_elf(name: &str, elf: &[u8]) {
    assert!(elf.len() >= 64, "{name}: ELF truncated (< 64 bytes)");
    assert_eq!(&elf[0..4], b"\x7fELF", "{name}: bad ELF magic");
    assert_eq!(elf[4], 2, "{name}: must be ELFCLASS64");
    assert_eq!(elf[5], 1, "{name}: must be ELFDATA2LSB");
    assert_eq!(u16::from_le_bytes(elf[16..18].try_into().unwrap()), 3, "{name}: must be ET_DYN");
    assert_eq!(u16::from_le_bytes(elf[18..20].try_into().unwrap()), 247, "{name}: must be EM_BPF (247)");
    assert_eq!(u64::from_le_bytes(elf[24..32].try_into().unwrap()), 0x1_0000_0000, "{name}: e_entry must be MM_BYTECODE_START (0x100000000)");
    assert_eq!(u64::from_le_bytes(elf[32..40].try_into().unwrap()), 64, "{name}: e_phoff must be 64");
    assert_eq!(u32::from_le_bytes(elf[48..52].try_into().unwrap()), 3, "{name}: e_flags must be 3 (SBPFVersion::V3 / SIMD-0500)");
    let phnum = u16::from_le_bytes(elf[56..58].try_into().unwrap()) as usize;
    assert!((1..=2).contains(&phnum), "{name}: strict sBPF v3 must have 1 or 2 PHDRs, got {phnum}");
    for i in 0..phnum {
        let off = 64 + i * 56;
        let p_type = u32::from_le_bytes(elf[off..off + 4].try_into().unwrap());
        assert_eq!(p_type, 1, "{name}: PHDR[{i}] must be PT_LOAD (1), got {p_type} (no PT_DYNAMIC allowed)");
    }
}

fn load_so(name: &str) -> Vec<u8> {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("..")
        .join("build")
        .join(name);
    let bytes = std::fs::read(&path).unwrap_or_else(|e| panic!("failed to read {}: {e}", path.display()));
    if !name.starts_with("rust/") {
        assert_sbpf_v3_elf(name, &bytes);
    }
    bytes
}

fn send_ix(
    svm: &mut LiteSVM,
    payer: &Keypair,
    extra_signers: &[&Keypair],
    ix: Instruction,
) -> litesvm::types::TransactionResult {
    let blockhash = svm.latest_blockhash();
    let msg = Message::new(&[ix], Some(&payer.pubkey()));
    let mut signers: Vec<&Keypair> = vec![payer];
    signers.extend_from_slice(extra_signers);
    let tx = Transaction::new(&signers, msg, blockhash);
    svm.send_transaction(tx)
}

/// Create and initialize a real SPL Token or SPL Token-2022 Mint (zero extra crate deps!).
fn create_mint(
    svm: &mut LiteSVM,
    payer: &Keypair,
    token_prog: Address,
    mint_auth: Address,
    decimals: u8,
) -> Address {
    let mint_addr = Address::new_unique();
    svm.set_account(
        mint_addr,
        Account {
            lamports: 10_000_000,
            data: vec![0u8; 82],
            owner: token_prog,
            ..Default::default()
        },
    )
    .unwrap();
    let mut data = Vec::with_capacity(35);
    data.push(20u8); // InitializeMint2
    data.push(decimals);
    data.extend_from_slice(mint_auth.as_ref());
    data.push(0u8); // COption::None freeze authority
    let ix = Instruction {
        program_id: token_prog,
        accounts: vec![AccountMeta::new(mint_addr, false)],
        data,
    };
    send_ix(svm, payer, &[], ix).expect("InitializeMint2 failed");
    mint_addr
}

/// Create and initialize a real SPL Token or SPL Token-2022 TokenAccount.
fn create_token_account(
    svm: &mut LiteSVM,
    payer: &Keypair,
    token_prog: Address,
    mint: Address,
    owner: Address,
) -> Address {
    let acc_addr = Address::new_unique();
    svm.set_account(
        acc_addr,
        Account {
            lamports: 10_000_000,
            data: vec![0u8; 165],
            owner: token_prog,
            ..Default::default()
        },
    )
    .unwrap();
    let mut data = Vec::with_capacity(33);
    data.push(18u8); // InitializeAccount3
    data.extend_from_slice(owner.as_ref());
    let ix = Instruction {
        program_id: token_prog,
        accounts: vec![
            AccountMeta::new(acc_addr, false),
            AccountMeta::new_readonly(mint, false),
        ],
        data,
    };
    send_ix(svm, payer, &[], ix).expect("InitializeAccount3 failed");
    acc_addr
}

/// Mint SPL Token or Token-2022 tokens into `dest`.
fn mint_tokens(
    svm: &mut LiteSVM,
    payer: &Keypair,
    token_prog: Address,
    mint: Address,
    dest: Address,
    mint_auth: &Keypair,
    amount: u64,
) {
    let mut data = Vec::with_capacity(9);
    data.push(7u8); // MintTo
    data.extend_from_slice(&amount.to_le_bytes());
    let ix = Instruction {
        program_id: token_prog,
        accounts: vec![
            AccountMeta::new(mint, false),
            AccountMeta::new(dest, false),
            AccountMeta::new_readonly(mint_auth.pubkey(), true),
        ],
        data,
    };
    send_ix(svm, payer, &[mint_auth], ix).expect("MintTo failed");
}

fn token_balance(svm: &LiteSVM, acc: &Address) -> u64 {
    let d = &svm.get_account(acc).expect("token acc missing").data;
    u64::from_le_bytes(d[64..72].try_into().unwrap())
}

fn test_noop() {
    let so = load_so("noop.so");
    let mut svm = LiteSVM::new();
    let payer = Keypair::new();
    let program_id = Address::new_unique();
    svm.add_program(program_id, &so).unwrap();
    svm.airdrop(&payer.pubkey(), 1_000_000_000).unwrap();
    let ix = Instruction { program_id, accounts: vec![], data: vec![] };
    let meta = send_ix(&mut svm, &payer, &[], ix).expect("noop failed");
    println!(
        "[PASS] Noop         | .so = {:>6} B | CUs = {:>5}",
        so.len(), meta.compute_units_consumed
    );
}

fn test_counter() {
    let so = load_so("counter.so");
    let mut svm = LiteSVM::new();
    let payer = Keypair::new();
    let counter_kp = Keypair::new();
    let counter_addr = counter_kp.pubkey();
    let program_id = Address::new_unique();
    svm.add_program(program_id, &so).unwrap();
    svm.airdrop(&payer.pubkey(), 1_000_000_000).unwrap();
    svm.set_account(counter_addr, Account {
        lamports: 1_000_000, data: 999u64.to_le_bytes().to_vec(), owner: program_id, ..Default::default()
    }).unwrap();

    let m_init = send_ix(&mut svm, &payer, &[], Instruction {
        program_id, accounts: vec![AccountMeta::new(counter_addr, false)], data: vec![0u8],
    }).expect("init failed");
    assert_eq!(u64::from_le_bytes(svm.get_account(&counter_addr).unwrap().data[0..8].try_into().unwrap()), 0);

    let m_inc = send_ix(&mut svm, &payer, &[], Instruction {
        program_id, accounts: vec![AccountMeta::new(counter_addr, false)], data: vec![1u8],
    }).expect("inc failed");
    assert_eq!(u64::from_le_bytes(svm.get_account(&counter_addr).unwrap().data[0..8].try_into().unwrap()), 1);

    let mut add_data = vec![2u8];
    add_data.extend_from_slice(&41u64.to_le_bytes());
    let m_add = send_ix(&mut svm, &payer, &[], Instruction {
        program_id, accounts: vec![AccountMeta::new(counter_addr, false)], data: add_data,
    }).expect("add failed");
    assert_eq!(u64::from_le_bytes(svm.get_account(&counter_addr).unwrap().data[0..8].try_into().unwrap()), 42);

    // Overflow rejected
    let mut ovf = vec![2u8];
    ovf.extend_from_slice(&u64::MAX.to_le_bytes());
    assert!(send_ix(&mut svm, &payer, &[], Instruction {
        program_id, accounts: vec![AccountMeta::new(counter_addr, false)], data: ovf,
    }).is_err());

    // Unsigned reset rejected, signed reset accepted
    assert!(send_ix(&mut svm, &payer, &[], Instruction {
        program_id, accounts: vec![AccountMeta::new(counter_addr, false)], data: vec![3u8],
    }).is_err());
    send_ix(&mut svm, &payer, &[&counter_kp], Instruction {
        program_id, accounts: vec![AccountMeta::new(counter_addr, true)], data: vec![3u8],
    }).expect("reset failed");
    assert_eq!(u64::from_le_bytes(svm.get_account(&counter_addr).unwrap().data[0..8].try_into().unwrap()), 0);

    println!(
        "[PASS] Counter      | .so = {:>6} B | CUs: init={}, inc={}, add={}",
        so.len(), m_init.compute_units_consumed, m_inc.compute_units_consumed, m_add.compute_units_consumed
    );
}

fn test_vault() {
    let so = load_so("vault.so");
    let mut svm = LiteSVM::new();
    let payer = Keypair::new();
    let auth = Keypair::new();
    let vault_addr = Address::new_unique();
    let dest_addr = Address::new_unique();
    let program_id = Address::new_unique();
    svm.add_program(program_id, &so).unwrap();
    svm.airdrop(&payer.pubkey(), 1_000_000_000).unwrap();
    svm.set_account(vault_addr, Account {
        lamports: 10_000_000, data: auth.pubkey().to_bytes().to_vec(), owner: program_id, ..Default::default()
    }).unwrap();
    svm.set_account(dest_addr, Account {
        lamports: 2_000_000, data: vec![], owner: SYSTEM_PROGRAM_ID, ..Default::default()
    }).unwrap();

    let meta = send_ix(&mut svm, &payer, &[&auth], Instruction {
        program_id,
        accounts: vec![
            AccountMeta::new_readonly(auth.pubkey(), true),
            AccountMeta::new(vault_addr, false),
            AccountMeta::new(dest_addr, false),
        ],
        data: 3_500_000u64.to_le_bytes().to_vec(),
    }).expect("vault transfer failed");
    assert_eq!(svm.get_account(&vault_addr).unwrap().lamports, 6_500_000);
    assert_eq!(svm.get_account(&dest_addr).unwrap().lamports, 5_500_000);
    println!(
        "[PASS] Vault        | .so = {:>6} B | CUs = {:>5} (incl. 100 CU sol_log_)",
        so.len(), meta.compute_units_consumed
    );
}

fn test_hashcheck() {
    let so = load_so("hashcheck.so");
    let mut svm = LiteSVM::new();
    let payer = Keypair::new();
    let state_addr = Address::new_unique();
    let program_id = Address::new_unique();
    svm.add_program(program_id, &so).unwrap();
    svm.airdrop(&payer.pubkey(), 1_000_000_000).unwrap();
    let mut clk = svm.get_sysvar::<Clock>();
    clk.slot = 123_456_789;
    svm.set_sysvar::<Clock>(&clk);
    svm.set_account(state_addr, Account {
        lamports: 1_000_000, data: vec![0u8; 40], owner: program_id, ..Default::default()
    }).unwrap();

    let payload = b"hello from formally verified Lean 4 on Solana SVM!";
    let meta = send_ix(&mut svm, &payer, &[], Instruction {
        program_id, accounts: vec![AccountMeta::new(state_addr, false)], data: payload.to_vec(),
    }).expect("hashcheck failed");
    let acc_data = svm.get_account(&state_addr).unwrap().data;
    let expected: [u8; 32] = Sha256::digest(payload).into();
    assert_eq!(&acc_data[0..32], &expected[..]);
    assert_eq!(u64::from_le_bytes(acc_data[32..40].try_into().unwrap()), 123_456_789);

    // Differential check against LeanSVM.Sha256 kernel-checked FIPS 180-4 NIST vectors ("", "abc", 56B two-block)
    let nist_vectors: &[(&[u8], [u8; 32])] = &[
        (b"", [
            0xe3, 0xb0, 0xc4, 0x42, 0x98, 0xfc, 0x1c, 0x14, 0x9a, 0xfb, 0xf4, 0xc8, 0x99, 0x6f, 0xb9, 0x24,
            0x27, 0xae, 0x41, 0xe4, 0x64, 0x9b, 0x93, 0x4c, 0xa4, 0x95, 0x99, 0x1b, 0x78, 0x52, 0xb8, 0x55,
        ]),
        (b"abc", [
            0xba, 0x78, 0x16, 0xbf, 0x8f, 0x01, 0xcf, 0xea, 0x41, 0x41, 0x40, 0xde, 0x5d, 0xae, 0x22, 0x23,
            0xb0, 0x03, 0x61, 0xa3, 0x96, 0x17, 0x7a, 0x9c, 0xb4, 0x10, 0xff, 0x61, 0xf2, 0x00, 0x15, 0xad,
        ]),
        (b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq", [
            0x24, 0x8d, 0x6a, 0x61, 0xd2, 0x06, 0x38, 0xb8, 0xe5, 0xc0, 0x26, 0x93, 0x0c, 0x3e, 0x60, 0x39,
            0xa3, 0x3c, 0xe4, 0x59, 0x64, 0xff, 0x21, 0x67, 0xf6, 0xec, 0xed, 0xd4, 0x19, 0xdb, 0x06, 0xc1,
        ]),
    ];
    for (msg, want) in nist_vectors {
        send_ix(&mut svm, &payer, &[], Instruction {
            program_id, accounts: vec![AccountMeta::new(state_addr, false)], data: msg.to_vec(),
        }).expect("hashcheck NIST vector failed");
        let got = &svm.get_account(&state_addr).unwrap().data[0..32];
        assert_eq!(got, &want[..], "sol_sha256 NIST vector mismatch for len={}", msg.len());
    }
    println!(
        "[PASS] HashCheck    | .so = {:>6} B | CUs = {:>5} (sha256 + 3x NIST vectors + clock + log)",
        so.len(), meta.compute_units_consumed
    );
}

/// Test Multi-SPL Token (Token A) + SPL Token-2022 (Token B) Constant-Product AMM!
fn test_amm() {
    let so = load_so("amm.so");
    let mut svm = LiteSVM::new();
    let payer = Keypair::new();
    let user = Keypair::new();
    let program_id = Address::new_unique();
    svm.add_program(program_id, &so).expect("failed to load amm.so");
    svm.airdrop(&payer.pubkey(), 5_000_000_000).unwrap();
    svm.airdrop(&user.pubkey(), 1_000_000_000).unwrap();

    let pool_addr = Address::new_unique();
    let (pda_auth, bump) = Address::find_program_address(&[b"pool", pool_addr.as_ref()], &program_id);
    svm.set_account(pool_addr, Account {
        lamports: 10_000_000, data: vec![0u8; 120], owner: program_id, ..Default::default()
    }).unwrap();

    // Token A = classic SPL Token (6 decimals), Token B = SPL Token-2022 (9 decimals)!
    let mint_a = create_mint(&mut svm, &payer, SPL_TOKEN_ID, payer.pubkey(), 6);
    let mint_b = create_mint(&mut svm, &payer, SPL_TOKEN_2022_ID, payer.pubkey(), 9);
    let vault_a = create_token_account(&mut svm, &payer, SPL_TOKEN_ID, mint_a, pda_auth);
    let vault_b = create_token_account(&mut svm, &payer, SPL_TOKEN_2022_ID, mint_b, pda_auth);
    let user_a = create_token_account(&mut svm, &payer, SPL_TOKEN_ID, mint_a, user.pubkey());
    let user_b = create_token_account(&mut svm, &payer, SPL_TOKEN_2022_ID, mint_b, user.pubkey());
    mint_tokens(&mut svm, &payer, SPL_TOKEN_ID, mint_a, user_a, &payer, 2_000_000);
    mint_tokens(&mut svm, &payer, SPL_TOKEN_2022_ID, mint_b, user_b, &payer, 2_000_000);

    // 1. InitPool (fee = 30 bps = 0.30%)
    let mut init_data = vec![0u8, bump, 6, 9];
    init_data.extend_from_slice(&30u16.to_le_bytes());
    let m_init = send_ix(&mut svm, &payer, &[], Instruction {
        program_id,
        accounts: vec![
            AccountMeta::new(pool_addr, false),
            AccountMeta::new_readonly(vault_a, false),
            AccountMeta::new_readonly(vault_b, false),
        ],
        data: init_data,
    }).expect("AMM InitPool failed");

    // 2. AddLiquidity: 1_000_000 SPL Token A + 1_000_000 Token-2022 B -> LP = isqrt(10^12) = 1_000_000
    let mut add_data = vec![1u8];
    add_data.extend_from_slice(&1_000_000u64.to_le_bytes());
    add_data.extend_from_slice(&1_000_000u64.to_le_bytes());
    add_data.extend_from_slice(&999_999u64.to_le_bytes());
    let m_add = send_ix(&mut svm, &payer, &[&user], Instruction {
        program_id,
        accounts: vec![
            AccountMeta::new_readonly(user.pubkey(), true),
            AccountMeta::new(pool_addr, false),
            AccountMeta::new_readonly(mint_a, false),
            AccountMeta::new_readonly(mint_b, false),
            AccountMeta::new(vault_a, false),
            AccountMeta::new(vault_b, false),
            AccountMeta::new(user_a, false),
            AccountMeta::new(user_b, false),
            AccountMeta::new_readonly(SPL_TOKEN_ID, false),
            AccountMeta::new_readonly(SPL_TOKEN_2022_ID, false),
        ],
        data: add_data,
    }).expect("AMM AddLiquidity failed");
    assert_eq!(token_balance(&svm, &vault_a), 1_000_000);
    assert_eq!(token_balance(&svm, &vault_b), 1_000_000);

    // 3. SwapExactIn: 100_000 SPL Token A -> SPL Token-2022 B!
    // Expected: amtAfterFee = 100_000 * 9970 / 10000 = 99_700; out = 99_700 * 1_000_000 / 1_099_700 = 90_661
    let mut swap_data = vec![2u8, 0u8]; // dir 0 = A -> B
    swap_data.extend_from_slice(&100_000u64.to_le_bytes());
    swap_data.extend_from_slice(&90_000u64.to_le_bytes());
    let m_swap = send_ix(&mut svm, &payer, &[&user], Instruction {
        program_id,
        accounts: vec![
            AccountMeta::new_readonly(user.pubkey(), true),
            AccountMeta::new(pool_addr, false),
            AccountMeta::new_readonly(pda_auth, false),
            AccountMeta::new_readonly(mint_a, false),
            AccountMeta::new_readonly(mint_b, false),
            AccountMeta::new(vault_a, false),
            AccountMeta::new(vault_b, false),
            AccountMeta::new(user_a, false),
            AccountMeta::new(user_b, false),
            AccountMeta::new_readonly(SPL_TOKEN_ID, false),
            AccountMeta::new_readonly(SPL_TOKEN_2022_ID, false),
        ],
        data: swap_data,
    }).expect("AMM SwapExactIn failed");
    assert_eq!(token_balance(&svm, &vault_a), 1_100_000);
    assert_eq!(token_balance(&svm, &vault_b), 1_000_000 - 90_661);
    assert_eq!(token_balance(&svm, &user_b), 1_000_000 + 90_661);

    // 4. RemoveLiquidity: burn 500_000 LP (50% of pool)
    let mut rem_data = vec![3u8];
    rem_data.extend_from_slice(&500_000u64.to_le_bytes());
    rem_data.extend_from_slice(&500_000u64.to_le_bytes());
    rem_data.extend_from_slice(&450_000u64.to_le_bytes());
    let m_rem = send_ix(&mut svm, &payer, &[&user], Instruction {
        program_id,
        accounts: vec![
            AccountMeta::new_readonly(user.pubkey(), true),
            AccountMeta::new(pool_addr, false),
            AccountMeta::new_readonly(pda_auth, false),
            AccountMeta::new_readonly(mint_a, false),
            AccountMeta::new_readonly(mint_b, false),
            AccountMeta::new(vault_a, false),
            AccountMeta::new(vault_b, false),
            AccountMeta::new(user_a, false),
            AccountMeta::new(user_b, false),
            AccountMeta::new_readonly(SPL_TOKEN_ID, false),
            AccountMeta::new_readonly(SPL_TOKEN_2022_ID, false),
        ],
        data: rem_data,
    }).expect("AMM RemoveLiquidity failed");
    assert_eq!(token_balance(&svm, &vault_a), 550_000);

    println!(
        "[PASS] AMM (SPL+2022)| .so = {:>6} B | CUs: init={}, addLiq={}, swap={}, remLiq={}",
        so.len(),
        m_init.compute_units_consumed,
        m_add.compute_units_consumed,
        m_swap.compute_units_consumed,
        m_rem.compute_units_consumed
    );
}

/// Test Collateralized Lending Protocol (SPL Token Collateral + Token-2022 Debt + Clock Interest + Liquidation)!
fn test_lending() {
    let so = load_so("lending.so");
    let mut svm = LiteSVM::new();
    let payer = Keypair::new();
    let borrower = Keypair::new();
    let liquidator = Keypair::new();
    let program_id = Address::new_unique();
    svm.add_program(program_id, &so).expect("failed to load lending.so");
    svm.airdrop(&payer.pubkey(), 5_000_000_000).unwrap();

    let mut clk = svm.get_sysvar::<Clock>();
    clk.slot = 1000;
    svm.set_sysvar::<Clock>(&clk);

    let market_addr = Address::new_unique();
    let obl_addr = Address::new_unique();
    let (pda_auth, bump) = Address::find_program_address(&[b"lend", market_addr.as_ref()], &program_id);
    svm.set_account(market_addr, Account {
        lamports: 10_000_000, data: vec![0u8; 128], owner: program_id, ..Default::default()
    }).unwrap();
    svm.set_account(obl_addr, Account {
        lamports: 10_000_000, data: vec![0u8; 64], owner: program_id, ..Default::default()
    }).unwrap();

    // Collateral = SPL Token (6 dec), Debt = Token-2022 (6 dec)
    let col_mint = create_mint(&mut svm, &payer, SPL_TOKEN_ID, payer.pubkey(), 6);
    let debt_mint = create_mint(&mut svm, &payer, SPL_TOKEN_2022_ID, payer.pubkey(), 6);
    let col_vault = create_token_account(&mut svm, &payer, SPL_TOKEN_ID, col_mint, pda_auth);
    let debt_vault = create_token_account(&mut svm, &payer, SPL_TOKEN_2022_ID, debt_mint, pda_auth);
    let bor_col = create_token_account(&mut svm, &payer, SPL_TOKEN_ID, col_mint, borrower.pubkey());
    let bor_debt = create_token_account(&mut svm, &payer, SPL_TOKEN_2022_ID, debt_mint, borrower.pubkey());
    let liq_col = create_token_account(&mut svm, &payer, SPL_TOKEN_ID, col_mint, liquidator.pubkey());
    let liq_debt = create_token_account(&mut svm, &payer, SPL_TOKEN_2022_ID, debt_mint, liquidator.pubkey());

    mint_tokens(&mut svm, &payer, SPL_TOKEN_ID, col_mint, bor_col, &payer, 1_000_000);
    mint_tokens(&mut svm, &payer, SPL_TOKEN_2022_ID, debt_mint, debt_vault, &payer, 5_000_000);
    mint_tokens(&mut svm, &payer, SPL_TOKEN_2022_ID, debt_mint, liq_debt, &payer, 1_000_000);

    // 1. InitMarket: maxLTV = 7500 (75%), liqBonus = 500 (5%), rate = 1_000_000/slot (0.1%/slot for fast test), price = 2_000_000 (2.0 debt/col)
    let mut init_data = vec![0u8, bump, 6, 6];
    init_data.extend_from_slice(&7500u16.to_le_bytes());
    init_data.extend_from_slice(&500u16.to_le_bytes());
    init_data.extend_from_slice(&1_000_000u64.to_le_bytes()); // 0.1% per slot
    init_data.extend_from_slice(&2_000_000u64.to_le_bytes()); // price = 2.0
    let m_init = send_ix(&mut svm, &payer, &[], Instruction {
        program_id,
        accounts: vec![
            AccountMeta::new(market_addr, false),
            AccountMeta::new_readonly(col_vault, false),
            AccountMeta::new_readonly(debt_vault, false),
        ],
        data: init_data,
    }).expect("Lending InitMarket failed");

    // 2. Deposit 100_000 collateral (value = 200_000 debt, max borrow @ 75% LTV = 150_000)
    let mut dep_data = vec![1u8];
    dep_data.extend_from_slice(&100_000u64.to_le_bytes());
    let m_dep = send_ix(&mut svm, &payer, &[&borrower], Instruction {
        program_id,
        accounts: vec![
            AccountMeta::new_readonly(borrower.pubkey(), true),
            AccountMeta::new(market_addr, false),
            AccountMeta::new(obl_addr, false),
            AccountMeta::new_readonly(col_mint, false),
            AccountMeta::new(col_vault, false),
            AccountMeta::new(bor_col, false),
            AccountMeta::new_readonly(SPL_TOKEN_ID, false),
        ],
        data: dep_data,
    }).expect("Lending Deposit failed");

    // 3. Over-borrow (160_000 > 150_000 max LTV) MUST FAIL!
    let mut bad_bor = vec![2u8];
    bad_bor.extend_from_slice(&160_000u64.to_le_bytes());
    assert!(send_ix(&mut svm, &payer, &[&borrower], Instruction {
        program_id,
        accounts: vec![
            AccountMeta::new_readonly(borrower.pubkey(), true),
            AccountMeta::new(market_addr, false),
            AccountMeta::new_readonly(pda_auth, false),
            AccountMeta::new(obl_addr, false),
            AccountMeta::new_readonly(debt_mint, false),
            AccountMeta::new(debt_vault, false),
            AccountMeta::new(bor_debt, false),
            AccountMeta::new_readonly(SPL_TOKEN_2022_ID, false),
        ],
        data: bad_bor,
    }).is_err(), "borrow exceeding max LTV must be rejected");

    // 4. Valid Borrow 140_000 Token-2022 debt
    let mut bor_data = vec![2u8];
    bor_data.extend_from_slice(&140_000u64.to_le_bytes());
    let m_bor = send_ix(&mut svm, &payer, &[&borrower], Instruction {
        program_id,
        accounts: vec![
            AccountMeta::new_readonly(borrower.pubkey(), true),
            AccountMeta::new(market_addr, false),
            AccountMeta::new_readonly(pda_auth, false),
            AccountMeta::new(obl_addr, false),
            AccountMeta::new_readonly(debt_mint, false),
            AccountMeta::new(debt_vault, false),
            AccountMeta::new(bor_debt, false),
            AccountMeta::new_readonly(SPL_TOKEN_2022_ID, false),
        ],
        data: bor_data,
    }).expect("Lending Borrow failed");
    assert_eq!(token_balance(&svm, &bor_debt), 140_000);

    // 5. Advance Clock by 100 slots -> +10% interest -> debt accrues to 154_000 (> 150_000 max LTV -> liquidatable!)
    clk.slot = 1100;
    svm.set_sysvar::<Clock>(&clk);
    let mut liq_data = vec![4u8];
    liq_data.extend_from_slice(&50_000u64.to_le_bytes());
    let m_liq = send_ix(&mut svm, &payer, &[&liquidator], Instruction {
        program_id,
        accounts: vec![
            AccountMeta::new_readonly(liquidator.pubkey(), true),
            AccountMeta::new(market_addr, false),
            AccountMeta::new_readonly(pda_auth, false),
            AccountMeta::new(obl_addr, false),
            AccountMeta::new_readonly(debt_mint, false),
            AccountMeta::new_readonly(col_mint, false),
            AccountMeta::new(debt_vault, false),
            AccountMeta::new(col_vault, false),
            AccountMeta::new(liq_debt, false),
            AccountMeta::new(liq_col, false),
            AccountMeta::new_readonly(SPL_TOKEN_2022_ID, false),
            AccountMeta::new_readonly(SPL_TOKEN_ID, false),
        ],
        data: liq_data,
    }).expect("Lending Liquidate failed");
    // 50_000 debt * 1.05 bonus / 2.0 price = 26_250 collateral seized!
    assert_eq!(token_balance(&svm, &liq_col), 26_250);

    // 6. Repay remaining 104_000 debt
    let mut rep_data = vec![3u8];
    rep_data.extend_from_slice(&104_000u64.to_le_bytes());
    let m_rep = send_ix(&mut svm, &payer, &[&borrower], Instruction {
        program_id,
        accounts: vec![
            AccountMeta::new_readonly(borrower.pubkey(), true),
            AccountMeta::new(market_addr, false),
            AccountMeta::new(obl_addr, false),
            AccountMeta::new_readonly(debt_mint, false),
            AccountMeta::new(debt_vault, false),
            AccountMeta::new(bor_debt, false),
            AccountMeta::new_readonly(SPL_TOKEN_2022_ID, false),
        ],
        data: rep_data,
    }).expect("Lending Repay failed");
    assert_eq!(u64::from_le_bytes(svm.get_account(&obl_addr).unwrap().data[40..48].try_into().unwrap()), 0);

    println!(
        "[PASS] Lending      | .so = {:>6} B | CUs: init={}, dep={}, bor={}, liq={}, rep={}",
        so.len(),
        m_init.compute_units_consumed,
        m_dep.compute_units_consumed,
        m_bor.compute_units_consumed,
        m_liq.compute_units_consumed,
        m_rep.compute_units_consumed
    );
}

/// Test NFT Dutch Auction (Token-2022 1-of-1 NFT + Clock linear decay + System SOL CPI)!
fn test_dutch_auction() {
    let so = load_so("dutch_auction.so");
    let mut svm = LiteSVM::new();
    let payer = Keypair::new();
    let seller = Keypair::new();
    let buyer = Keypair::new();
    let program_id = Address::new_unique();
    svm.add_program(program_id, &so).expect("failed to load dutch_auction.so");
    svm.airdrop(&payer.pubkey(), 5_000_000_000).unwrap();
    svm.airdrop(&seller.pubkey(), 1_000_000_000).unwrap();
    svm.airdrop(&buyer.pubkey(), 5_000_000_000).unwrap();

    let auction_addr = Address::new_unique();
    let (pda_auth, bump) = Address::find_program_address(&[b"auct", auction_addr.as_ref()], &program_id);
    svm.set_account(auction_addr, Account {
        lamports: 10_000_000, data: vec![0u8; 144], owner: program_id, ..Default::default()
    }).unwrap();

    // Create 1-of-1 Token-2022 NFT (decimals = 0, supply = 1)
    let nft_mint = create_mint(&mut svm, &payer, SPL_TOKEN_2022_ID, payer.pubkey(), 0);
    let seller_nft = create_token_account(&mut svm, &payer, SPL_TOKEN_2022_ID, nft_mint, seller.pubkey());
    let escrow_nft = create_token_account(&mut svm, &payer, SPL_TOKEN_2022_ID, nft_mint, pda_auth);
    let buyer_nft = create_token_account(&mut svm, &payer, SPL_TOKEN_2022_ID, nft_mint, buyer.pubkey());
    mint_tokens(&mut svm, &payer, SPL_TOKEN_2022_ID, nft_mint, seller_nft, &payer, 1);

    // 1. CreateAuction: startPrice = 1_000_000_000 (1 SOL), reservePrice = 200_000_000 (0.2 SOL), slots [100, 500]
    let mut create_data = vec![0u8, bump, 0];
    create_data.extend_from_slice(&1_000_000_000u64.to_le_bytes());
    create_data.extend_from_slice(&200_000_000u64.to_le_bytes());
    create_data.extend_from_slice(&100u64.to_le_bytes());
    create_data.extend_from_slice(&500u64.to_le_bytes());
    let m_create = send_ix(&mut svm, &payer, &[&seller], Instruction {
        program_id,
        accounts: vec![
            AccountMeta::new_readonly(seller.pubkey(), true),
            AccountMeta::new(auction_addr, false),
            AccountMeta::new_readonly(nft_mint, false),
            AccountMeta::new(seller_nft, false),
            AccountMeta::new(escrow_nft, false),
            AccountMeta::new_readonly(SPL_TOKEN_2022_ID, false),
        ],
        data: create_data,
    }).expect("Auction Create failed");
    assert_eq!(token_balance(&svm, &escrow_nft), 1);

    // 2. Advance Clock to slot 300 (exact midpoint of [100, 500] -> price = 600_000_000 lamports!)
    let mut clk = svm.get_sysvar::<Clock>();
    clk.slot = 300;
    svm.set_sysvar::<Clock>(&clk);

    let seller_before = svm.get_account(&seller.pubkey()).unwrap().lamports;
    let mut buy_data = vec![1u8];
    buy_data.extend_from_slice(&650_000_000u64.to_le_bytes()); // maxPrice >= 600M
    let m_buy = send_ix(&mut svm, &payer, &[&buyer], Instruction {
        program_id,
        accounts: vec![
            AccountMeta::new(buyer.pubkey(), true),
            AccountMeta::new(seller.pubkey(), false),
            AccountMeta::new(auction_addr, false),
            AccountMeta::new_readonly(pda_auth, false),
            AccountMeta::new_readonly(nft_mint, false),
            AccountMeta::new(escrow_nft, false),
            AccountMeta::new(buyer_nft, false),
            AccountMeta::new_readonly(SPL_TOKEN_2022_ID, false),
            AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
        ],
        data: buy_data,
    }).expect("Auction BuyNow failed");

    assert_eq!(token_balance(&svm, &buyer_nft), 1, "buyer must receive NFT");
    assert_eq!(token_balance(&svm, &escrow_nft), 0);
    assert_eq!(svm.get_account(&seller.pubkey()).unwrap().lamports - seller_before, 600_000_000);
    let settled = u64::from_le_bytes(svm.get_account(&auction_addr).unwrap().data[136..144].try_into().unwrap());
    assert_eq!(settled, 600_000_000);

    println!(
        "[PASS] DutchAuction | .so = {:>6} B | CUs: create={}, buyNow={}",
        so.len(), m_create.compute_units_consumed, m_buy.compute_units_consumed
    );
}

/// Test Bonding Curve Token Mint (Token-2022 MintTo + Burn + Zero-CPI SOL refund)!
fn test_bonding_curve() {
    let so = load_so("bonding_curve.so");
    let mut svm = LiteSVM::new();
    let payer = Keypair::new();
    let trader = Keypair::new();
    let program_id = Address::new_unique();
    svm.add_program(program_id, &so).expect("failed to load bonding_curve.so");
    svm.airdrop(&payer.pubkey(), 5_000_000_000).unwrap();
    svm.airdrop(&trader.pubkey(), 5_000_000_000).unwrap();

    let curve_addr = Address::new_unique();
    let (pda_auth, bump) = Address::find_program_address(&[b"curv", curve_addr.as_ref()], &program_id);
    svm.set_account(curve_addr, Account {
        lamports: 10_000_000, data: vec![0u8; 96], owner: program_id, ..Default::default()
    }).unwrap();

    // Token-2022 mint whose mint_authority IS the bonding curve PDA!
    let mint = create_mint(&mut svm, &payer, SPL_TOKEN_2022_ID, pda_auth, 6);
    let trader_ata = create_token_account(&mut svm, &payer, SPL_TOKEN_2022_ID, mint, trader.pubkey());

    // 1. InitCurve: vSol = 30 SOL, vTok = 1_000_000_000_000, maxSupply = 800_000_000_000, fee = 100 bps (1%)
    let mut init_data = vec![0u8, bump, 6];
    init_data.extend_from_slice(&30_000_000_000u64.to_le_bytes());
    init_data.extend_from_slice(&1_000_000_000_000u64.to_le_bytes());
    init_data.extend_from_slice(&800_000_000_000u64.to_le_bytes());
    init_data.extend_from_slice(&100u64.to_le_bytes());
    let m_init = send_ix(&mut svm, &payer, &[], Instruction {
        program_id,
        accounts: vec![
            AccountMeta::new(curve_addr, false),
            AccountMeta::new_readonly(mint, false),
        ],
        data: init_data,
    }).expect("Curve Init failed");

    // 2. Buy with 1_000_000_000 lamports (1 SOL -> 1% fee = 10M, net = 990M)
    // Expected tokensOut = 990_000_000 * 1_000_000_000_000 / 30_990_000_000 = 31_945_788_964 (uses 128-bit mulDiv64!)
    let mut buy_data = vec![1u8];
    buy_data.extend_from_slice(&1_000_000_000u64.to_le_bytes());
    buy_data.extend_from_slice(&30_000_000_000u64.to_le_bytes());
    let m_buy = send_ix(&mut svm, &payer, &[&trader], Instruction {
        program_id,
        accounts: vec![
            AccountMeta::new(trader.pubkey(), true),
            AccountMeta::new(curve_addr, false),
            AccountMeta::new_readonly(pda_auth, false),
            AccountMeta::new(mint, false),
            AccountMeta::new(trader_ata, false),
            AccountMeta::new_readonly(SPL_TOKEN_2022_ID, false),
            AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
        ],
        data: buy_data,
    }).expect("Curve Buy failed");
    let bought = token_balance(&svm, &trader_ata);
    assert_eq!(bought, 31_945_788_964, "exact 128-bit bonding curve mint amount mismatch");

    // 3. Sell half the tokens back (burns Token-2022 + zero-CPI direct lamport payout!)
    let sell_amt = bought / 2;
    let trader_sol_before = svm.get_account(&trader.pubkey()).unwrap().lamports;
    let mut sell_data = vec![2u8];
    sell_data.extend_from_slice(&sell_amt.to_le_bytes());
    sell_data.extend_from_slice(&400_000_000u64.to_le_bytes());
    let m_sell = send_ix(&mut svm, &payer, &[&trader], Instruction {
        program_id,
        accounts: vec![
            AccountMeta::new(trader.pubkey(), true),
            AccountMeta::new(curve_addr, false),
            AccountMeta::new(mint, false),
            AccountMeta::new(trader_ata, false),
            AccountMeta::new_readonly(SPL_TOKEN_2022_ID, false),
        ],
        data: sell_data,
    }).expect("Curve Sell failed");
    let sol_received = svm.get_account(&trader.pubkey()).unwrap().lamports - trader_sol_before;
    assert!(sol_received > 480_000_000 && sol_received < 510_000_000, "unexpected sol refund: {sol_received}");
    assert_eq!(token_balance(&svm, &trader_ata), bought - sell_amt);

    println!(
        "[PASS] BondingCurve | .so = {:>6} B | CUs: init={}, buy={}, sell={}",
        so.len(),
        m_init.compute_units_consumed,
        m_buy.compute_units_consumed,
        m_sell.compute_units_consumed
    );
}

/// Security regression tests across hardened examples:
/// dirty-buffer init zeroing, wrong-owner rejection, exact dataLen enforcement,
/// aliased/self-transfer rejection, and spoofed `noop.so` token/system program rejection!
fn test_security_regressions() {
    let noop_so = load_so("noop.so");
    let lending_so = load_so("lending.so");
    let vault_so = load_so("vault.so");
    let counter_so = load_so("counter.so");

    // 1. Lending: dirty obligation buffer (`oCol = 999_999_999`, `oDebt = 123_456`, `oMagic = 0`)
    //    MUST be cleanly zeroed on first deposit, NOT added onto dirty `oCol`!
    {
        let mut svm = LiteSVM::new();
        let payer = Keypair::new();
        let borrower = Keypair::new();
        let program_id = Address::new_unique();
        let fake_tok_prog = Address::new_unique();
        svm.add_program(program_id, &lending_so).unwrap();
        svm.add_program(fake_tok_prog, &noop_so).unwrap();
        svm.airdrop(&payer.pubkey(), 5_000_000_000).unwrap();

        let market_addr = Address::new_unique();
        let obl_addr = Address::new_unique();
        let (pda_auth, bump) = Address::find_program_address(&[b"lend", market_addr.as_ref()], &program_id);
        svm.set_account(market_addr, Account {
            lamports: 10_000_000, data: vec![0u8; 128], owner: program_id, ..Default::default()
        }).unwrap();
        // Dirty 64-byte obligation buffer with huge residual oCol & oDebt (oMagic[56] == 0)
        let mut dirty_obl = vec![0u8; 64];
        dirty_obl[32..40].copy_from_slice(&999_999_999u64.to_le_bytes());
        dirty_obl[40..48].copy_from_slice(&123_456u64.to_le_bytes());
        svm.set_account(obl_addr, Account {
            lamports: 10_000_000, data: dirty_obl, owner: program_id, ..Default::default()
        }).unwrap();

        let col_mint = create_mint(&mut svm, &payer, SPL_TOKEN_ID, payer.pubkey(), 6);
        let debt_mint = create_mint(&mut svm, &payer, SPL_TOKEN_2022_ID, payer.pubkey(), 6);
        let col_vault = create_token_account(&mut svm, &payer, SPL_TOKEN_ID, col_mint, pda_auth);
        let debt_vault = create_token_account(&mut svm, &payer, SPL_TOKEN_2022_ID, debt_mint, pda_auth);
        let bor_col = create_token_account(&mut svm, &payer, SPL_TOKEN_ID, col_mint, borrower.pubkey());
        let bor_debt = create_token_account(&mut svm, &payer, SPL_TOKEN_2022_ID, debt_mint, borrower.pubkey());
        mint_tokens(&mut svm, &payer, SPL_TOKEN_ID, col_mint, bor_col, &payer, 1_000_000);
        mint_tokens(&mut svm, &payer, SPL_TOKEN_2022_ID, debt_mint, debt_vault, &payer, 5_000_000);

        let mut init_data = vec![0u8, bump, 6, 6];
        init_data.extend_from_slice(&7500u16.to_le_bytes());
        init_data.extend_from_slice(&500u16.to_le_bytes());
        init_data.extend_from_slice(&1_000_000u64.to_le_bytes());
        init_data.extend_from_slice(&2_000_000u64.to_le_bytes());
        send_ix(&mut svm, &payer, &[], Instruction {
            program_id,
            accounts: vec![
                AccountMeta::new(market_addr, false),
                AccountMeta::new_readonly(col_vault, false),
                AccountMeta::new_readonly(debt_vault, false),
            ],
            data: init_data,
        }).expect("InitMarket failed");

        // Spoofed executable `noop.so` as token program MUST be rejected!
        let mut dep_data = vec![1u8];
        dep_data.extend_from_slice(&100_000u64.to_le_bytes());
        assert!(send_ix(&mut svm, &payer, &[&borrower], Instruction {
            program_id,
            accounts: vec![
                AccountMeta::new_readonly(borrower.pubkey(), true),
                AccountMeta::new(market_addr, false),
                AccountMeta::new(obl_addr, false),
                AccountMeta::new_readonly(col_mint, false),
                AccountMeta::new(col_vault, false),
                AccountMeta::new(bor_col, false),
                AccountMeta::new_readonly(fake_tok_prog, false),
            ],
            data: dep_data.clone(),
        }).is_err(), "Lending must reject spoofed noop.so token program");

        // Deposit onto dirty 64B obligation MUST zero residual oCol & oDebt first!
        send_ix(&mut svm, &payer, &[&borrower], Instruction {
            program_id,
            accounts: vec![
                AccountMeta::new_readonly(borrower.pubkey(), true),
                AccountMeta::new(market_addr, false),
                AccountMeta::new(obl_addr, false),
                AccountMeta::new_readonly(col_mint, false),
                AccountMeta::new(col_vault, false),
                AccountMeta::new(bor_col, false),
                AccountMeta::new_readonly(SPL_TOKEN_ID, false),
            ],
            data: dep_data,
        }).expect("Deposit onto dirty obligation failed");
        let od = svm.get_account(&obl_addr).unwrap().data;
        assert_eq!(u64::from_le_bytes(od[32..40].try_into().unwrap()), 100_000, "dirty oCol must be zeroed");
        assert_eq!(u64::from_le_bytes(od[40..48].try_into().unwrap()), 0, "dirty oDebt must be zeroed");
        assert_eq!(od[56], 2, "oMagic must be set to MAGIC_OBL (2)");

        // Fake non-program-owned obligation passed to Borrow MUST be rejected!
        let fake_obl = Address::new_unique();
        let mut fake_data = vec![0u8; 64];
        fake_data[0..32].copy_from_slice(borrower.pubkey().as_ref());
        fake_data[32..40].copy_from_slice(&999_999_999u64.to_le_bytes());
        fake_data[56] = 2;
        svm.set_account(fake_obl, Account {
            lamports: 10_000_000, data: fake_data, owner: SYSTEM_PROGRAM_ID, ..Default::default()
        }).unwrap();
        let mut bor_data = vec![2u8];
        bor_data.extend_from_slice(&50_000u64.to_le_bytes());
        assert!(send_ix(&mut svm, &payer, &[&borrower], Instruction {
            program_id,
            accounts: vec![
                AccountMeta::new_readonly(borrower.pubkey(), true),
                AccountMeta::new(market_addr, false),
                AccountMeta::new_readonly(pda_auth, false),
                AccountMeta::new(fake_obl, false),
                AccountMeta::new_readonly(debt_mint, false),
                AccountMeta::new(debt_vault, false),
                AccountMeta::new(bor_debt, false),
                AccountMeta::new_readonly(SPL_TOKEN_2022_ID, false),
            ],
            data: bor_data,
        }).is_err(), "Lending Borrow must reject non-program-owned obligation");
    }

    // 2. Vault: self-transfer (fromVault == toDest) and wrong-owner vault MUST fail!
    {
        let mut svm = LiteSVM::new();
        let payer = Keypair::new();
        let auth = Keypair::new();
        let vault_addr = Address::new_unique();
        let wrong_owner_vault = Address::new_unique();
        let dest_addr = Address::new_unique();
        let program_id = Address::new_unique();
        svm.add_program(program_id, &vault_so).unwrap();
        svm.airdrop(&payer.pubkey(), 1_000_000_000).unwrap();
        svm.set_account(vault_addr, Account {
            lamports: 10_000_000, data: auth.pubkey().to_bytes().to_vec(), owner: program_id, ..Default::default()
        }).unwrap();
        svm.set_account(wrong_owner_vault, Account {
            lamports: 10_000_000, data: auth.pubkey().to_bytes().to_vec(), owner: SYSTEM_PROGRAM_ID, ..Default::default()
        }).unwrap();
        svm.set_account(dest_addr, Account {
            lamports: 1_000_000, data: vec![], owner: SYSTEM_PROGRAM_ID, ..Default::default()
        }).unwrap();

        assert!(send_ix(&mut svm, &payer, &[&auth], Instruction {
            program_id,
            accounts: vec![
                AccountMeta::new_readonly(auth.pubkey(), true),
                AccountMeta::new(vault_addr, false),
                AccountMeta::new(vault_addr, false),
            ],
            data: 1_000_000u64.to_le_bytes().to_vec(),
        }).is_err(), "Vault must reject self-transfer");

        assert!(send_ix(&mut svm, &payer, &[&auth], Instruction {
            program_id,
            accounts: vec![
                AccountMeta::new_readonly(auth.pubkey(), true),
                AccountMeta::new(wrong_owner_vault, false),
                AccountMeta::new(dest_addr, false),
            ],
            data: 1_000_000u64.to_le_bytes().to_vec(),
        }).is_err(), "Vault must reject non-program-owned vault");
    }

    // 3. Counter: wrong owner and oversized account MUST fail!
    {
        let mut svm = LiteSVM::new();
        let payer = Keypair::new();
        let program_id = Address::new_unique();
        let wrong_owner = Address::new_unique();
        let oversized = Address::new_unique();
        svm.add_program(program_id, &counter_so).unwrap();
        svm.airdrop(&payer.pubkey(), 1_000_000_000).unwrap();
        svm.set_account(wrong_owner, Account {
            lamports: 1_000_000, data: vec![0u8; 8], owner: SYSTEM_PROGRAM_ID, ..Default::default()
        }).unwrap();
        svm.set_account(oversized, Account {
            lamports: 1_000_000, data: vec![0u8; 16], owner: program_id, ..Default::default()
        }).unwrap();
        assert!(send_ix(&mut svm, &payer, &[], Instruction {
            program_id, accounts: vec![AccountMeta::new(wrong_owner, false)], data: vec![1u8],
        }).is_err(), "Counter must reject wrong owner");
        assert!(send_ix(&mut svm, &payer, &[], Instruction {
            program_id, accounts: vec![AccountMeta::new(oversized, false)], data: vec![1u8],
        }).is_err(), "Counter must reject oversized dataLen != 8");
    }

    println!("[PASS] Security     | Dirty-init zeroing, owner pinning, exact-size, self-transfer & noop.so CPI guards verified!");
}

fn test_compiler_optimizations() {
    let so = load_so("compiler_regression.so");
    // Verify constant-length `sol_memset_` calls were fully expanded inline (zero dynamic relocation!)
    assert!(
        !so.windows(b"sol_memset_".len()).any(|w| w == b"sol_memset_"),
        "compiler_regression.so must expand all <=40B memsets inline with 0 sol_memset_ relocs"
    );

    let mut svm = LiteSVM::new();
    let payer = Keypair::new();
    let out_addr = Address::new_unique();
    let program_id = Address::new_unique();
    svm.add_program(program_id, &so).unwrap();
    svm.airdrop(&payer.pubkey(), 1_000_000_000).unwrap();

    // Pre-fill account with 0x55 so we verify both written bytes AND untouched sentinel bytes [124..128]
    svm.set_account(out_addr, Account {
        lamports: 1_000_000,
        data: vec![0x55u8; 256],
        owner: program_id,
        ..Default::default()
    }).unwrap();
    let mut clk = svm.get_sysvar::<Clock>();
    clk.slot = 111_222;
    clk.epoch_start_timestamp = 1_700_000_000;
    clk.epoch = 42;
    clk.leader_schedule_epoch = 43;
    clk.unix_timestamp = 1_700_000_999;
    svm.set_sysvar::<Clock>(&clk);

    // Bit-31 sign-extension edge cases + total Nat.sub / div0 / mod0 / shift32 masking:
    //   add32: 0x7FFF_FFFF + 1        = 0x0000_0000_8000_0000
    //   sub32: 0 - 1                  = 0x0000_0000_FFFF_FFFF
    //   mul32: 0x0001_0000 * 0x8000   = 0x0000_0000_8000_0000
    //   u8 range: 200 + 150 + (200 & 0xFF) = 550
    //   Nat.sub: (0 : Nat) - 1 = 0 (saturates, does not wrap!)
    //   UInt64/UInt32 div/mod by 0: 1000 / 0 = 0, 1000 % 0 = 1000 (total, never traps!)
    //   UInt32 shift32 by 33: 3 <<< (33 % 32) = 6 (passes Agave verifier!)
    let mut ix_data = Vec::with_capacity(42);
    ix_data.extend_from_slice(&0x7FFF_FFFFu32.to_le_bytes());
    ix_data.extend_from_slice(&1u32.to_le_bytes());
    ix_data.extend_from_slice(&0u32.to_le_bytes());
    ix_data.extend_from_slice(&1u32.to_le_bytes());
    ix_data.extend_from_slice(&0x0001_0000u32.to_le_bytes());
    ix_data.extend_from_slice(&0x0000_8000u32.to_le_bytes());
    ix_data.push(200u8);
    ix_data.push(150u8);
    ix_data.extend_from_slice(&0u64.to_le_bytes()); // natSeed = 0 -> Nat.sub = 0
    ix_data.extend_from_slice(&0u64.to_le_bytes()); // div64In = 0 -> div/mod by 0!

    let meta = send_ix(&mut svm, &payer, &[], Instruction {
        program_id,
        accounts: vec![AccountMeta::new(out_addr, false)],
        data: ix_data,
    }).expect("compiler_regression failed");

    let d = &svm.get_account(&out_addr).unwrap().data;
    assert_eq!(u64::from_le_bytes(d[0..8].try_into().unwrap()), 0x0000_0000_8000_0000, "add32 bit-31 sign-ext bug!");
    assert_eq!(u64::from_le_bytes(d[8..16].try_into().unwrap()), 0x0000_0000_FFFF_FFFF, "sub32 bit-31 sign-ext bug!");
    assert_eq!(u64::from_le_bytes(d[16..24].try_into().unwrap()), 0x0000_0000_8000_0000, "mul32 bit-31 sign-ext bug!");
    assert_eq!(u64::from_le_bytes(d[24..32].try_into().unwrap()), 550, "VRange promoted add/mask mismatch!");
    assert_eq!(u64::from_le_bytes(d[32..40].try_into().unwrap()), 0, "Nat.sub(0, 1) must saturate to 0!");
    assert_eq!(u64::from_le_bytes(d[40..48].try_into().unwrap()), 1000, "UInt64 1000/0 ^ 1000%0 must equal 1000!");
    assert_eq!(u64::from_le_bytes(d[48..56].try_into().unwrap()), 1000, "UInt32 1000/0 ^ 1000%0 must equal 1000!");
    assert_eq!(u64::from_le_bytes(d[56..64].try_into().unwrap()), 6, "UInt32 3 <<< 33 must mask shift to 1 -> 6!");
    assert!(d[64..72].iter().all(|&b| b == 0x00), "inline memset 40B x 0x00 tail mismatch!");
    assert!(d[72..104].iter().all(|&b| b == 0xFF), "inline memset 32B x 0xFF mismatch!");
    assert!(d[104..124].iter().all(|&b| b == 0xAB), "inline memset 20B x 0xAB mismatch!");
    assert!(d[124..128].iter().all(|&b| b == 0x55), "inline memset overwrote sentinel bytes!");
    // 5. Positive LiteSVM checks matching Runtime.lean syscall models (sol_memcmp_ + 40B Clock):
    assert_eq!(u64::from_le_bytes(d[128..136].try_into().unwrap()), 0, "sol_memcmp_ equal 32B must return 0");
    assert_eq!(u64::from_le_bytes(d[136..144].try_into().unwrap()), 0xFFFF_FFFD, "sol_memcmp_ byte 31 (5 - 8) must return -3i32 as u32");
    assert_eq!(u64::from_le_bytes(d[144..152].try_into().unwrap()), 111_222, "Clock.slot mismatch");
    assert_eq!(u64::from_le_bytes(d[152..160].try_into().unwrap()), 1_700_000_000, "Clock.epoch_start_timestamp mismatch");
    assert_eq!(u64::from_le_bytes(d[160..168].try_into().unwrap()), 42, "Clock.epoch mismatch");
    assert_eq!(u64::from_le_bytes(d[168..176].try_into().unwrap()), 43, "Clock.leader_schedule_epoch mismatch");
    assert_eq!(u64::from_le_bytes(d[176..184].try_into().unwrap()), 1_700_000_999, "Clock.unix_timestamp mismatch");
    // 6. Multi-slice sol_sha256(["ab", "c"]) must match LeanSVM.Sha256.nist_abc across all 32 bytes!
    let nist_abc: [u8; 32] = [
        0xba, 0x78, 0x16, 0xbf, 0x8f, 0x01, 0xcf, 0xea, 0x41, 0x41, 0x40, 0xde, 0x5d, 0xae, 0x22, 0x23,
        0xb0, 0x03, 0x61, 0xa3, 0x96, 0x17, 0x7a, 0x9c, 0xb4, 0x10, 0xff, 0x61, 0xf2, 0x00, 0x15, 0xad,
    ];
    assert_eq!(&d[184..216], &nist_abc[..], "multi-slice sol_sha256([\"ab\", \"c\"]) 32B digest mismatch!");
    // 7. Non-scalar register boundaries (`natSeed = 0` -> `none`, `.error 42`, `⟨3, 4, false⟩`, `sumOptLoop 0 none`)
    assert_eq!(u64::from_le_bytes(d[216..224].try_into().unwrap()), 77, "useOpt(none) must return 77");
    assert_eq!(u64::from_le_bytes(d[224..232].try_into().unwrap()), 1042, "useExc(.error 42) must return 1042");
    assert_eq!(u64::from_le_bytes(d[232..240].try_into().unwrap()), 7, "useTriplet(⟨3,4,false⟩) must return 7");
    assert_eq!(u64::from_le_bytes(d[240..248].try_into().unwrap()), 999, "sumOptLoop 0 none must return none -> 999");
    assert_eq!(u64::from_le_bytes(d[248..256].try_into().unwrap()), 33, "useRedArg 0 0 must return 33");
    assert!(meta.compute_units_consumed < 650, "expected inline memsets + scalar guards + syscalls + non-scalar helpers < 650 CUs, got {}", meta.compute_units_consumed);

    // Also test positive non-zero Nat.sub (5 - 1 = 4) and positive non-zero div/mod (1000 / 7 = 142, 1000 % 7 = 6, 142 ^ 6 = 136)
    let mut ix_pos = Vec::with_capacity(42);
    ix_pos.extend_from_slice(&10u32.to_le_bytes());
    ix_pos.extend_from_slice(&20u32.to_le_bytes());
    ix_pos.extend_from_slice(&50u32.to_le_bytes());
    ix_pos.extend_from_slice(&8u32.to_le_bytes());
    ix_pos.extend_from_slice(&6u32.to_le_bytes());
    ix_pos.extend_from_slice(&7u32.to_le_bytes());
    ix_pos.push(10u8);
    ix_pos.push(20u8);
    ix_pos.extend_from_slice(&5u64.to_le_bytes());
    ix_pos.extend_from_slice(&7u64.to_le_bytes());
    send_ix(&mut svm, &payer, &[], Instruction {
        program_id,
        accounts: vec![AccountMeta::new(out_addr, false)],
        data: ix_pos,
    }).expect("compiler_regression positive scalar case failed");
    let dp = &svm.get_account(&out_addr).unwrap().data;
    assert_eq!(u64::from_le_bytes(dp[0..8].try_into().unwrap()), 30);
    assert_eq!(u64::from_le_bytes(dp[8..16].try_into().unwrap()), 42);
    assert_eq!(u64::from_le_bytes(dp[16..24].try_into().unwrap()), 42);
    assert_eq!(u64::from_le_bytes(dp[32..40].try_into().unwrap()), 4, "Nat.sub(5, 1) = 4");
    assert_eq!(u64::from_le_bytes(dp[40..48].try_into().unwrap()), 142 ^ 6, "UInt64 1000/7 ^ 1000%7");
    assert_eq!(u64::from_le_bytes(dp[48..56].try_into().unwrap()), 142 ^ 6, "UInt32 1000/7 ^ 1000%7");
    // 7. Non-scalar register boundaries (`natSeed = 5, div64In = 7` -> `some 7`, `.ok (5, 7)`, `⟨5, 7, true⟩`, `sumOptLoop 5 none`)
    assert_eq!(u64::from_le_bytes(dp[216..224].try_into().unwrap()), 107, "useOpt(some 7) must return 107 (not 100!)");
    assert_eq!(u64::from_le_bytes(dp[224..232].try_into().unwrap()), 57, "useExc(.ok (5, 7)) must return 57");
    assert_eq!(u64::from_le_bytes(dp[232..240].try_into().unwrap()), 13, "useTriplet(⟨5,7,true⟩) must return 13");
    assert_eq!(u64::from_le_bytes(dp[240..248].try_into().unwrap()), 15, "sumOptLoop 5 none must return some 15");
    assert_eq!(u64::from_le_bytes(dp[248..256].try_into().unwrap()), 40, "useRedArg 5 7 must return 40");

    // And test UInt32 divisor = 0x1_0000_0000 (low 32 bits == 0, high 32 bits != 0 -> UInt32 div/mod by 0!)
    let mut ix_data2 = Vec::with_capacity(42);
    ix_data2.extend_from_slice(&0x7FFF_FFFFu32.to_le_bytes());
    ix_data2.extend_from_slice(&1u32.to_le_bytes());
    ix_data2.extend_from_slice(&0u32.to_le_bytes());
    ix_data2.extend_from_slice(&1u32.to_le_bytes());
    ix_data2.extend_from_slice(&0x0001_0000u32.to_le_bytes());
    ix_data2.extend_from_slice(&0x0000_8000u32.to_le_bytes());
    ix_data2.push(200u8);
    ix_data2.push(150u8);
    ix_data2.extend_from_slice(&5u64.to_le_bytes());
    ix_data2.extend_from_slice(&0x1_0000_0000u64.to_le_bytes()); // UInt64 div by 2^32 (=0, rem=1000), UInt32 div by 0!
    send_ix(&mut svm, &payer, &[], Instruction {
        program_id,
        accounts: vec![AccountMeta::new(out_addr, false)],
        data: ix_data2,
    }).expect("compiler_regression high-bit div32=0 failed");
    let d2 = &svm.get_account(&out_addr).unwrap().data;
    assert_eq!(u64::from_le_bytes(d2[32..40].try_into().unwrap()), 4, "Nat.sub(5, 1) must equal 4!");
    assert_eq!(u64::from_le_bytes(d2[40..48].try_into().unwrap()), 1000, "UInt64 1000 / 2^32 ^ 1000 % 2^32 = 1000");
    assert_eq!(u64::from_le_bytes(d2[48..56].try_into().unwrap()), 1000, "UInt32 div/mod with low32==0 must NOT trap!");

    println!(
        "[PASS] CompilerOpt  | .so = {:>6} B | CUs = {:>5} (ALU32 bit-31 + VRange + 3x memset + Nat.sub + total div/mod0 + shift32 + validator!)",
        so.len(), meta.compute_units_consumed
    );
}

fn bench_vs_rust() {
    println!("\n==================================================================================");
    println!("  HEAD-TO-HEAD BENCHMARK: LeanSVM (Lean 4) vs Hand-Rolled `#![no_std]` Rust (LLVM 22 -O3)");
    println!("==================================================================================");

    // 1. Noop
    let lean_noop = load_so("noop.so");
    let rust_noop = load_so("rust/rust_noop.so");
    let run_noop = |so: &[u8]| -> u64 {
        let mut svm = LiteSVM::new();
        let payer = Keypair::new();
        let pid = Address::new_unique();
        svm.add_program(pid, so).unwrap();
        svm.airdrop(&payer.pubkey(), 1_000_000_000).unwrap();
        send_ix(&mut svm, &payer, &[], Instruction { program_id: pid, accounts: vec![], data: vec![] })
            .unwrap()
            .compute_units_consumed
    };
    let (ln_cu, rn_cu) = (run_noop(&lean_noop), run_noop(&rust_noop));
    println!(
        "  Noop         | Lean: {:>5} B, {:>4} CU | Rust: {:>5} B, {:>4} CU | Size: {:.2}x",
        lean_noop.len(), ln_cu, rust_noop.len(), rn_cu,
        rust_noop.len() as f64 / lean_noop.len() as f64
    );

    // 2. Counter (init, inc, add)
    let lean_cnt = load_so("counter.so");
    let rust_cnt = load_so("rust/rust_counter.so");
    let run_cnt = |so: &[u8]| -> (u64, u64, u64) {
        let mut svm = LiteSVM::new();
        let payer = Keypair::new();
        let acc = Address::new_unique();
        let pid = Address::new_unique();
        svm.add_program(pid, so).unwrap();
        svm.airdrop(&payer.pubkey(), 1_000_000_000).unwrap();
        svm.set_account(acc, Account { lamports: 1_000_000, data: vec![0u8; 8], owner: pid, ..Default::default() }).unwrap();
        let c0 = send_ix(&mut svm, &payer, &[], Instruction { program_id: pid, accounts: vec![AccountMeta::new(acc, false)], data: vec![0u8] }).unwrap().compute_units_consumed;
        let c1 = send_ix(&mut svm, &payer, &[], Instruction { program_id: pid, accounts: vec![AccountMeta::new(acc, false)], data: vec![1u8] }).unwrap().compute_units_consumed;
        let mut ad = vec![2u8]; ad.extend_from_slice(&41u64.to_le_bytes());
        let c2 = send_ix(&mut svm, &payer, &[], Instruction { program_id: pid, accounts: vec![AccountMeta::new(acc, false)], data: ad }).unwrap().compute_units_consumed;
        assert_eq!(u64::from_le_bytes(svm.get_account(&acc).unwrap().data[0..8].try_into().unwrap()), 42);
        (c0, c1, c2)
    };
    let (lc0, lc1, lc2) = run_cnt(&lean_cnt);
    let (rc0, rc1, rc2) = run_cnt(&rust_cnt);
    println!(
        "  Counter      | Lean: {:>5} B, {}/{}/{} CU | Rust: {:>5} B, {}/{}/{} CU | Size: {:.2}x",
        lean_cnt.len(), lc0, lc1, lc2, rust_cnt.len(), rc0, rc1, rc2,
        rust_cnt.len() as f64 / lean_cnt.len() as f64
    );

    // 3. Vault (3 accounts + 32B pubkey eq + lamport transfer + sol_log_)
    let lean_vlt = load_so("vault.so");
    let rust_vlt = load_so("rust/rust_vault.so");
    let run_vlt = |so: &[u8]| -> u64 {
        let mut svm = LiteSVM::new();
        let payer = Keypair::new();
        let auth = Keypair::new();
        let vlt = Address::new_unique();
        let dst = Address::new_unique();
        let pid = Address::new_unique();
        svm.add_program(pid, so).unwrap();
        svm.airdrop(&payer.pubkey(), 1_000_000_000).unwrap();
        svm.set_account(vlt, Account { lamports: 10_000_000, data: auth.pubkey().to_bytes().to_vec(), owner: pid, ..Default::default() }).unwrap();
        svm.set_account(dst, Account { lamports: 2_000_000, data: vec![], owner: SYSTEM_PROGRAM_ID, ..Default::default() }).unwrap();
        let cu = send_ix(&mut svm, &payer, &[&auth], Instruction {
            program_id: pid,
            accounts: vec![
                AccountMeta::new_readonly(auth.pubkey(), true),
                AccountMeta::new(vlt, false),
                AccountMeta::new(dst, false),
            ],
            data: 3_500_000u64.to_le_bytes().to_vec(),
        }).unwrap().compute_units_consumed;
        assert_eq!(svm.get_account(&dst).unwrap().lamports, 5_500_000);
        cu
    };
    let (lv_cu, rv_cu) = (run_vlt(&lean_vlt), run_vlt(&rust_vlt));
    println!(
        "  Vault        | Lean: {:>5} B, {:>4} CU | Rust: {:>5} B, {:>4} CU | Size: {:.2}x",
        lean_vlt.len(), lv_cu, rust_vlt.len(), rv_cu,
        rust_vlt.len() as f64 / lean_vlt.len() as f64
    );

    // 4. DutchAuction (Token-2022 NFT + Clock + System CPI + PDA CPI)
    let lean_auc = load_so("dutch_auction.so");
    let rust_auc = load_so("rust/rust_dutch_auction.so");
    let run_auc = |so: &[u8]| -> (u64, u64) {
        let mut svm = LiteSVM::new();
        let payer = Keypair::new();
        let seller = Keypair::new();
        let buyer = Keypair::new();
        let pid = Address::new_unique();
        svm.add_program(pid, so).unwrap();
        svm.airdrop(&payer.pubkey(), 5_000_000_000).unwrap();
        svm.airdrop(&seller.pubkey(), 1_000_000_000).unwrap();
        svm.airdrop(&buyer.pubkey(), 5_000_000_000).unwrap();
        let auction = Address::new_unique();
        let (pda, bump) = Address::find_program_address(&[b"auct", auction.as_ref()], &pid);
        svm.set_account(auction, Account { lamports: 10_000_000, data: vec![0u8; 144], owner: pid, ..Default::default() }).unwrap();
        let mint = create_mint(&mut svm, &payer, SPL_TOKEN_2022_ID, payer.pubkey(), 0);
        let s_nft = create_token_account(&mut svm, &payer, SPL_TOKEN_2022_ID, mint, seller.pubkey());
        let e_nft = create_token_account(&mut svm, &payer, SPL_TOKEN_2022_ID, mint, pda);
        let b_nft = create_token_account(&mut svm, &payer, SPL_TOKEN_2022_ID, mint, buyer.pubkey());
        mint_tokens(&mut svm, &payer, SPL_TOKEN_2022_ID, mint, s_nft, &payer, 1);
        let mut cd = vec![0u8, bump, 0];
        cd.extend_from_slice(&1_000_000_000u64.to_le_bytes());
        cd.extend_from_slice(&200_000_000u64.to_le_bytes());
        cd.extend_from_slice(&100u64.to_le_bytes());
        cd.extend_from_slice(&500u64.to_le_bytes());
        let c_create = send_ix(&mut svm, &payer, &[&seller], Instruction {
            program_id: pid,
            accounts: vec![
                AccountMeta::new_readonly(seller.pubkey(), true),
                AccountMeta::new(auction, false),
                AccountMeta::new_readonly(mint, false),
                AccountMeta::new(s_nft, false),
                AccountMeta::new(e_nft, false),
                AccountMeta::new_readonly(SPL_TOKEN_2022_ID, false),
            ],
            data: cd,
        }).unwrap().compute_units_consumed;
        let mut clk = svm.get_sysvar::<Clock>(); clk.slot = 300; svm.set_sysvar::<Clock>(&clk);
        let mut bd = vec![1u8]; bd.extend_from_slice(&650_000_000u64.to_le_bytes());
        let c_buy = send_ix(&mut svm, &payer, &[&buyer], Instruction {
            program_id: pid,
            accounts: vec![
                AccountMeta::new(buyer.pubkey(), true),
                AccountMeta::new(seller.pubkey(), false),
                AccountMeta::new(auction, false),
                AccountMeta::new_readonly(pda, false),
                AccountMeta::new_readonly(mint, false),
                AccountMeta::new(e_nft, false),
                AccountMeta::new(b_nft, false),
                AccountMeta::new_readonly(SPL_TOKEN_2022_ID, false),
                AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
            ],
            data: bd,
        }).unwrap().compute_units_consumed;
        assert_eq!(token_balance(&svm, &b_nft), 1);
        (c_create, c_buy)
    };
    let (la0, la1) = run_auc(&lean_auc);
    let (ra0, ra1) = run_auc(&rust_auc);
    println!(
        "  DutchAuction | Lean: {:>5} B, {}/{} CU | Rust: {:>5} B, {}/{} CU | Size: {:.2}x",
        lean_auc.len(), la0, la1, rust_auc.len(), ra0, ra1,
        rust_auc.len() as f64 / lean_auc.len() as f64
    );
    println!("==================================================================================");
}

// ---------------------------------------------------------------------------------
// Token-2022 transfer hook (Examples.TransferHook) + hooked CPI (Examples.HookedTransfer)
// ---------------------------------------------------------------------------------

const HOOK_EXECUTE_DISC: [u8; 8] = [105, 37, 101, 197, 75, 251, 102, 26];
const HOOK_INIT_DISC: [u8; 8] = [43, 34, 13, 49, 167, 88, 235, 235];
const HOOK_SET_CONFIG_DISC: [u8; 8] = [152, 193, 193, 15, 46, 216, 211, 175];
const HOOK_ERR_OUTSIDE_TRANSFER: u32 = 2_110_272_655;
const HOOK_ERR_INCORRECT_ACCOUNT: u32 = 2_110_272_652;
const HOOK_ERR_INCORRECT_MINT_AUTH: u32 = 2_110_272_654;
const HOOK_ERR_DENIED: u32 = 0x7444;
/// Token-2022 account with the `TransferHookAccount` extension: 165 base + 1 type + 4 TLV + 1.
const HOOKED_TOKEN_ACCOUNT_LEN: usize = 171;
/// Offset of `TransferHookAccount.transferring` in such an account.
const TRANSFERRING_OFFSET: usize = 170;

fn expect_custom(res: litesvm::types::TransactionResult, code: u32, what: &str) {
    let err = match res {
        Ok(_) => panic!("{what}: expected Custom({code}) but the transaction succeeded"),
        Err(e) => format!("{:?}", e.err),
    };
    assert!(err.contains(&format!("Custom({code})")), "{what}: expected Custom({code}), got {err}");
}

fn expect_err(res: litesvm::types::TransactionResult, what: &str) -> String {
    match res {
        Ok(_) => panic!("{what}: expected failure but the transaction succeeded"),
        Err(e) => format!("{:?}", e.err),
    }
}

/// Token-2022 mint with the `TransferHook` extension pointing at `hook_prog`.
fn create_hooked_mint(svm: &mut LiteSVM, payer: &Keypair, mint_auth: Address, hook_prog: Address, decimals: u8) -> Address {
    let mint = Address::new_unique();
    // 165 (base, padded) + 1 (AccountType) + 4 (TLV header) + 64 (TransferHook)
    svm.set_account(mint, Account {
        lamports: 10_000_000, data: vec![0u8; 234], owner: SPL_TOKEN_2022_ID, ..Default::default()
    }).unwrap();
    let mut data = vec![36u8, 0u8]; // TransferHookExtension::Initialize
    data.extend_from_slice(mint_auth.as_ref());
    data.extend_from_slice(hook_prog.as_ref());
    send_ix(svm, payer, &[], Instruction {
        program_id: SPL_TOKEN_2022_ID, accounts: vec![AccountMeta::new(mint, false)], data,
    }).expect("InitializeTransferHook failed");
    let mut data = vec![20u8, decimals]; // InitializeMint2
    data.extend_from_slice(mint_auth.as_ref());
    data.push(0);
    send_ix(svm, payer, &[], Instruction {
        program_id: SPL_TOKEN_2022_ID, accounts: vec![AccountMeta::new(mint, false)], data,
    }).expect("InitializeMint2 (hooked) failed");
    mint
}

fn create_hooked_token_account(svm: &mut LiteSVM, payer: &Keypair, mint: Address, owner: Address) -> Address {
    let acc = Address::new_unique();
    svm.set_account(acc, Account {
        lamports: 10_000_000, data: vec![0u8; HOOKED_TOKEN_ACCOUNT_LEN], owner: SPL_TOKEN_2022_ID, ..Default::default()
    }).unwrap();
    let mut data = vec![18u8];
    data.extend_from_slice(owner.as_ref());
    send_ix(svm, payer, &[], Instruction {
        program_id: SPL_TOKEN_2022_ID,
        accounts: vec![AccountMeta::new(acc, false), AccountMeta::new_readonly(mint, false)],
        data,
    }).expect("InitializeAccount3 (hooked) failed");
    acc
}

struct HookPdas { validation: Address, validation_bump: u8, config: Address, config_bump: u8 }

fn hook_pdas(mint: &Address, hook: &Address) -> HookPdas {
    let (validation, validation_bump) = Address::find_program_address(&[b"extra-account-metas", mint.as_ref()], hook);
    let (config, config_bump) = Address::find_program_address(&[b"config", mint.as_ref()], hook);
    HookPdas { validation, validation_bump, config, config_bump }
}

fn hook_init_ix(hook: Address, mint: Address, pdas: &HookPdas, mint_auth: Address, payer: Address,
                paused: u8, max_amount: u64, authority: Address) -> Instruction {
    let mut data = HOOK_INIT_DISC.to_vec();
    data.push(pdas.validation_bump);
    data.push(pdas.config_bump);
    data.push(paused);
    data.extend_from_slice(&max_amount.to_le_bytes());
    data.extend_from_slice(authority.as_ref());
    Instruction {
        program_id: hook,
        accounts: vec![
            AccountMeta::new(pdas.validation, false),
            AccountMeta::new_readonly(mint, false),
            AccountMeta::new_readonly(mint_auth, true),
            AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
            AccountMeta::new(pdas.config, false),
            AccountMeta::new(payer, true),
        ],
        data,
    }
}

fn hook_set_config_ix(hook: Address, config: Address, authority: Address, paused: u8, max_amount: u64, new_auth: Address) -> Instruction {
    let mut data = HOOK_SET_CONFIG_DISC.to_vec();
    data.push(paused);
    data.extend_from_slice(&max_amount.to_le_bytes());
    data.extend_from_slice(new_auth.as_ref());
    Instruction {
        program_id: hook,
        accounts: vec![AccountMeta::new(config, false), AccountMeta::new_readonly(authority, true)],
        data,
    }
}

/// Token-2022 `TransferChecked` with the hook's extra accounts appended.
fn hooked_transfer_ix(hook: Address, pdas: &HookPdas, src: Address, mint: Address, dst: Address, owner: Address, amount: u64, decimals: u8) -> Instruction {
    let mut data = vec![12u8];
    data.extend_from_slice(&amount.to_le_bytes());
    data.push(decimals);
    Instruction {
        program_id: SPL_TOKEN_2022_ID,
        accounts: vec![
            AccountMeta::new(src, false),
            AccountMeta::new_readonly(mint, false),
            AccountMeta::new(dst, false),
            AccountMeta::new_readonly(owner, true),
            AccountMeta::new_readonly(pdas.config, false),
            AccountMeta::new_readonly(hook, false),
            AccountMeta::new_readonly(pdas.validation, false),
        ],
        data,
    }
}

fn hook_execute_ix(hook: Address, src: Address, mint: Address, dst: Address, owner: Address, validation: Address, config: Address, amount: u64) -> Instruction {
    let mut data = HOOK_EXECUTE_DISC.to_vec();
    data.extend_from_slice(&amount.to_le_bytes());
    Instruction {
        program_id: hook,
        accounts: vec![
            AccountMeta::new_readonly(src, false),
            AccountMeta::new_readonly(mint, false),
            AccountMeta::new_readonly(dst, false),
            AccountMeta::new_readonly(owner, false),
            AccountMeta::new_readonly(validation, false),
            AccountMeta::new_readonly(config, false),
        ],
        data,
    }
}

fn set_transferring(svm: &mut LiteSVM, acc: &Address, on: bool) {
    let mut a = svm.get_account(acc).unwrap();
    a.data[TRANSFERRING_OFFSET] = on as u8;
    svm.set_account(*acc, a).unwrap();
}

/// PDA syscall intrinsics (`sol_try_find_program_address` + `sol_create_program_address`)
/// checked byte-for-byte against `Address::find_program_address` / `create_program_address`.
fn test_syscall_regression() {
    let so = load_so("syscall_regression.so");
    let mut svm = LiteSVM::new();
    let payer = Keypair::new();
    let program_id = Address::new_unique();
    svm.add_program(program_id, &so).unwrap();
    svm.airdrop(&payer.pubkey(), 1_000_000_000).unwrap();
    let mut cus = Vec::new();
    for _ in 0..8 {
        let out = Address::new_unique();
        svm.set_account(out, Account { lamports: 10_000_000, data: vec![0x55u8; 128], owner: program_id, ..Default::default() }).unwrap();
        let key = Address::new_unique();
        let m = send_ix(&mut svm, &payer, &[], Instruction {
            program_id, accounts: vec![AccountMeta::new(out, false)], data: key.as_ref().to_vec(),
        }).expect("syscall regression failed");
        cus.push(m.compute_units_consumed);
        let (want, bump) = Address::find_program_address(&[b"pda", key.as_ref()], &program_id);
        let d = svm.get_account(&out).unwrap().data;
        assert_eq!(&d[32..64], want.as_ref(), "try_find_program_address address");
        assert_eq!(d[64], bump, "try_find_program_address bump");
        assert_eq!(&d[0..32], want.as_ref(), "create_program_address address");
        let rent = svm.get_sysvar::<Rent>();
        #[allow(deprecated)]
        {
            assert_eq!(u64::from_le_bytes(d[72..80].try_into().unwrap()), rent.lamports_per_byte);
            assert_eq!(&d[80..88], &rent.exemption_threshold);
            assert_eq!(d[88], rent.burn_percent);
        }
        assert_eq!(u64::from_le_bytes(d[96..104].try_into().unwrap()), svm.minimum_balance_for_rent_exemption(165));
        assert!(d[104..].iter().all(|&b| b == 0x55), "bytes past the outputs must be untouched");
    }
    // Non-default Rent sysvars: thresholds 2.0 and 4.0 are exact; 1.5 is rejected, not guessed.
    // (pre-SIMD-0194 rent was 3480 lamports/byte-year x 2.0 years.)
    for (lpby, thr, ok) in [(3480u64, 2.0f64, true), (1000, 4.0, true), (3480, 1.5, false)] {
        let mut rent = svm.get_sysvar::<Rent>();
        rent.lamports_per_byte = lpby;
        #[allow(deprecated)]
        { rent.exemption_threshold = thr.to_le_bytes(); }
        svm.set_sysvar::<Rent>(&rent);
        svm.expire_blockhash();
        let out = Address::new_unique();
        svm.set_account(out, Account { lamports: 10_000_000, data: vec![0x55u8; 128], owner: program_id, ..Default::default() }).unwrap();
        let res = send_ix(&mut svm, &payer, &[], Instruction {
            program_id, accounts: vec![AccountMeta::new(out, false)], data: Address::new_unique().as_ref().to_vec(),
        });
        if ok {
            res.expect("custom rent failed");
            let d = svm.get_account(&out).unwrap().data;
            assert_eq!(u64::from_le_bytes(d[96..104].try_into().unwrap()), ((128 + 165) as f64 * lpby as f64 * thr) as u64);
        } else {
            assert!(res.is_err(), "non power-of-two threshold must be rejected");
        }
    }
    println!(
        "[PASS] SyscallReg   | .so = {:>6} B | CUs = {:>5} (try_find + create_program_address + rent sysvar, 8 random keys)",
        so.len(), cus.iter().max().unwrap()
    );
}

fn test_transfer_hook() {
    let hook_so = load_so("transfer_hook.so");
    let caller_so = load_so("hooked_transfer.so");
    let mut svm = LiteSVM::new();
    let payer = Keypair::new();
    let mint_auth = Keypair::new();
    let cfg_auth = Keypair::new();
    let alice = Keypair::new();
    let bob = Keypair::new();
    let mallory = Keypair::new();
    let hook = Address::new_unique();
    let caller = Address::new_unique();
    svm.add_program(hook, &hook_so).unwrap();
    svm.add_program(caller, &caller_so).unwrap();
    for k in [&payer, &mint_auth, &cfg_auth, &alice, &bob, &mallory] {
        svm.airdrop(&k.pubkey(), 5_000_000_000).unwrap();
    }
    let dec = 6u8;

    let mint = create_hooked_mint(&mut svm, &payer, mint_auth.pubkey(), hook, dec);
    let pdas = hook_pdas(&mint, &hook);
    let alice_ta = create_hooked_token_account(&mut svm, &payer, mint, alice.pubkey());
    let bob_ta = create_hooked_token_account(&mut svm, &payer, mint, bob.pubkey());
    mint_tokens(&mut svm, &payer, SPL_TOKEN_2022_ID, mint, alice_ta, &mint_auth, 1_000_000);

    // Init by someone who is not the mint authority -> rejected.
    expect_custom(send_ix(&mut svm, &payer, &[&mallory], hook_init_ix(hook, mint, &pdas, mallory.pubkey(), payer.pubkey(), 0, 1_000, cfg_auth.pubkey())),
        HOOK_ERR_INCORRECT_MINT_AUTH, "init by non-mint-authority");
    // Wrong bump -> invoke_signed seed check rejects it.
    let bad = HookPdas { validation: pdas.validation, validation_bump: pdas.validation_bump.wrapping_sub(1), config: pdas.config, config_bump: pdas.config_bump };
    expect_err(send_ix(&mut svm, &payer, &[&mint_auth], hook_init_ix(hook, mint, &bad, mint_auth.pubkey(), payer.pubkey(), 0, 1_000, cfg_auth.pubkey())), "init with wrong bump");

    // Pre-fund the validation PDA (griefing attempt); init must still succeed.
    svm.set_account(pdas.validation, Account { lamports: 1, owner: SYSTEM_PROGRAM_ID, ..Default::default() }).unwrap();
    let m_init = send_ix(&mut svm, &payer, &[&mint_auth], hook_init_ix(hook, mint, &pdas, mint_auth.pubkey(), payer.pubkey(), 0, 1_000, cfg_auth.pubkey()))
        .expect("hook init failed");
    let list = svm.get_account(&pdas.validation).unwrap();
    assert_eq!(list.owner, hook);
    assert!(list.lamports >= svm.minimum_balance_for_rent_exemption(51), "validation not rent-exempt");
    let mut want = HOOK_EXECUTE_DISC.to_vec();
    want.extend_from_slice(&39u32.to_le_bytes());
    want.extend_from_slice(&1u32.to_le_bytes());
    want.push(1);
    let mut seeds = [0u8; 32];
    seeds[..10].copy_from_slice(&[1, 6, b'c', b'o', b'n', b'f', b'i', b'g', 3, 1]);
    want.extend_from_slice(&seeds);
    want.extend_from_slice(&[0, 0]);
    assert_eq!(list.data, want, "ExtraAccountMetaList bytes");
    let cfg = svm.get_account(&pdas.config).unwrap();
    assert_eq!(cfg.owner, hook);
    assert!(cfg.lamports >= svm.minimum_balance_for_rent_exemption(80), "config not rent-exempt");
    assert_eq!(&cfg.data[0..4], b"THCF");
    assert_eq!(&cfg.data[8..40], mint.as_ref());
    assert_eq!(&cfg.data[40..72], cfg_auth.pubkey().as_ref());
    assert_eq!(u64::from_le_bytes(cfg.data[72..80].try_into().unwrap()), 1_000);

    // Re-init rejected.
    expect_err(send_ix(&mut svm, &payer, &[&mint_auth], hook_init_ix(hook, mint, &pdas, mint_auth.pubkey(), payer.pubkey(), 0, 5, mallory.pubkey())), "re-init");

    // 1. Transfer under the cap goes through Token-2022 -> hook.
    let m_xfer = send_ix(&mut svm, &payer, &[&alice], hooked_transfer_ix(hook, &pdas, alice_ta, mint, bob_ta, alice.pubkey(), 400, dec))
        .expect("transfer under cap failed");
    assert_eq!(token_balance(&svm, &bob_ta), 400);
    assert_eq!(svm.get_account(&alice_ta).unwrap().data[TRANSFERRING_OFFSET], 0, "flag must be cleared after transfer");
    // Exactly at the cap is allowed.
    send_ix(&mut svm, &payer, &[&alice], hooked_transfer_ix(hook, &pdas, alice_ta, mint, bob_ta, alice.pubkey(), 1_000, dec))
        .expect("transfer at cap failed");
    // 2. Over the cap -> denied by the hook.
    expect_custom(send_ix(&mut svm, &payer, &[&alice], hooked_transfer_ix(hook, &pdas, alice_ta, mint, bob_ta, alice.pubkey(), 1_001, dec)),
        HOOK_ERR_DENIED, "over cap");
    // Missing hook accounts -> Token-2022 cannot run the hook.
    let mut short = hooked_transfer_ix(hook, &pdas, alice_ta, mint, bob_ta, alice.pubkey(), 10, dec);
    short.accounts.truncate(4);
    expect_err(send_ix(&mut svm, &payer, &[&alice], short), "transfer without extra accounts");

    // 3. Config updates: non-authority rejected (even the mint authority), bad flag rejected.
    expect_err(send_ix(&mut svm, &payer, &[&mallory], hook_set_config_ix(hook, pdas.config, mallory.pubkey(), 1, 1_000, mallory.pubkey())), "set_config by non-authority");
    expect_err(send_ix(&mut svm, &payer, &[&mint_auth], hook_set_config_ix(hook, pdas.config, mint_auth.pubkey(), 1, 1_000, mint_auth.pubkey())), "set_config by mint authority");
    let mut unsigned = hook_set_config_ix(hook, pdas.config, cfg_auth.pubkey(), 1, 1_000, cfg_auth.pubkey());
    unsigned.accounts[1].is_signer = false;
    expect_err(send_ix(&mut svm, &payer, &[], unsigned), "set_config unsigned");
    expect_err(send_ix(&mut svm, &payer, &[&cfg_auth], hook_set_config_ix(hook, pdas.config, cfg_auth.pubkey(), 2, 1_000, cfg_auth.pubkey())), "set_config paused=2");
    let m_set = send_ix(&mut svm, &payer, &[&cfg_auth], hook_set_config_ix(hook, pdas.config, cfg_auth.pubkey(), 1, 1_000, cfg_auth.pubkey()))
        .expect("pause failed");
    // 4. Paused -> even a tiny transfer is denied.
    expect_custom(send_ix(&mut svm, &payer, &[&alice], hooked_transfer_ix(hook, &pdas, alice_ta, mint, bob_ta, alice.pubkey(), 1, dec)),
        HOOK_ERR_DENIED, "paused");
    send_ix(&mut svm, &payer, &[&cfg_auth], hook_set_config_ix(hook, pdas.config, cfg_auth.pubkey(), 0, 2_000, cfg_auth.pubkey()))
        .expect("unpause failed");
    send_ix(&mut svm, &payer, &[&alice], hooked_transfer_ix(hook, &pdas, alice_ta, mint, bob_ta, alice.pubkey(), 1_500, dec))
        .expect("transfer under raised cap failed");

    // 5. Calling Execute directly (not inside a transfer) -> rejected.
    expect_custom(send_ix(&mut svm, &payer, &[], hook_execute_ix(hook, alice_ta, mint, bob_ta, alice.pubkey(), pdas.validation, pdas.config, 1)),
        HOOK_ERR_OUTSIDE_TRANSFER, "direct execute");

    // 6. Wrong validation / config accounts. Force the transferring flag so the account checks are
    //    what is tested (in a real transfer Token-2022 resolves these itself).
    let mint2 = create_hooked_mint(&mut svm, &payer, mint_auth.pubkey(), hook, dec);
    let pdas2 = hook_pdas(&mint2, &hook);
    send_ix(&mut svm, &payer, &[&mint_auth], hook_init_ix(hook, mint2, &pdas2, mint_auth.pubkey(), payer.pubkey(), 0, u64::MAX, cfg_auth.pubkey()))
        .expect("init mint2 failed");
    set_transferring(&mut svm, &alice_ta, true);
    set_transferring(&mut svm, &bob_ta, true);
    let m_exec = send_ix(&mut svm, &payer, &[], hook_execute_ix(hook, alice_ta, mint, bob_ta, alice.pubkey(), pdas.validation, pdas.config, 7))
        .expect("forced-flag execute with correct accounts must pass");
    expect_custom(send_ix(&mut svm, &payer, &[], hook_execute_ix(hook, alice_ta, mint, bob_ta, alice.pubkey(), pdas.validation, pdas2.config, 7)),
        HOOK_ERR_INCORRECT_ACCOUNT, "config of another mint");
    expect_custom(send_ix(&mut svm, &payer, &[], hook_execute_ix(hook, alice_ta, mint, bob_ta, alice.pubkey(), pdas2.validation, pdas.config, 7)),
        HOOK_ERR_INCORRECT_ACCOUNT, "validation of another mint");
    let fake_cfg = Address::new_unique();
    let fake_list = Address::new_unique();
    let real_cfg = svm.get_account(&pdas.config).unwrap();
    let real_list = svm.get_account(&pdas.validation).unwrap();
    svm.set_account(fake_cfg, Account { owner: SYSTEM_PROGRAM_ID, ..real_cfg.clone() }).unwrap();
    svm.set_account(fake_list, real_list.clone()).unwrap(); // owned by the hook, but not the PDA
    expect_err(send_ix(&mut svm, &payer, &[], hook_execute_ix(hook, alice_ta, mint, bob_ta, alice.pubkey(), pdas.validation, fake_cfg, 7)), "config not owned by hook");
    expect_custom(send_ix(&mut svm, &payer, &[], hook_execute_ix(hook, alice_ta, mint, bob_ta, alice.pubkey(), fake_list, pdas.config, 7)),
        HOOK_ERR_INCORRECT_ACCOUNT, "validation at a non-PDA address");
    svm.set_account(fake_list, Account { owner: SYSTEM_PROGRAM_ID, ..real_list }).unwrap();
    svm.expire_blockhash(); // same tx bytes as the previous case
    expect_custom(send_ix(&mut svm, &payer, &[], hook_execute_ix(hook, alice_ta, mint, bob_ta, alice.pubkey(), fake_list, pdas.config, 7)),
        HOOK_ERR_INCORRECT_ACCOUNT, "validation not owned by hook");
    // Token accounts of another mint / dup slot / over cap with forced flag.
    expect_custom(send_ix(&mut svm, &payer, &[], hook_execute_ix(hook, alice_ta, mint2, bob_ta, alice.pubkey(), pdas2.validation, pdas2.config, 7)),
        HOOK_ERR_INCORRECT_ACCOUNT, "token accounts of another mint");
    expect_err(send_ix(&mut svm, &payer, &[], hook_execute_ix(hook, alice_ta, mint, alice_ta, alice.pubkey(), pdas.validation, pdas.config, 7)), "duplicate token account");
    expect_custom(send_ix(&mut svm, &payer, &[], hook_execute_ix(hook, alice_ta, mint, bob_ta, alice.pubkey(), pdas.validation, pdas.config, 2_001)),
        HOOK_ERR_DENIED, "forced-flag execute over cap");
    set_transferring(&mut svm, &bob_ta, false);
    expect_custom(send_ix(&mut svm, &payer, &[], hook_execute_ix(hook, alice_ta, mint, bob_ta, alice.pubkey(), pdas.validation, pdas.config, 7)),
        HOOK_ERR_OUTSIDE_TRANSFER, "destination not transferring");
    set_transferring(&mut svm, &alice_ta, false);

    // 7. A Lean program moves the hooked token through tokenTransferCheckedWithExtras.
    let caller_ix = |amount: u64, extras: &[Address], prog: Address| {
        let mut data = amount.to_le_bytes().to_vec();
        data.push(dec);
        let mut accounts = vec![
            AccountMeta::new_readonly(alice.pubkey(), true),
            AccountMeta::new(alice_ta, false),
            AccountMeta::new_readonly(mint, false),
            AccountMeta::new(bob_ta, false),
            AccountMeta::new_readonly(prog, false),
        ];
        accounts.extend(extras.iter().map(|a| AccountMeta::new_readonly(*a, false)));
        Instruction { program_id: caller, accounts, data }
    };
    let extras = [pdas.config, hook, pdas.validation];
    let bob_before = token_balance(&svm, &bob_ta);
    let m_cpi = send_ix(&mut svm, &payer, &[&alice], caller_ix(250, &extras, SPL_TOKEN_2022_ID))
        .expect("hooked transfer via Lean CPI failed");
    assert_eq!(token_balance(&svm, &bob_ta) - bob_before, 250);
    expect_custom(send_ix(&mut svm, &payer, &[&alice], caller_ix(2_001, &extras, SPL_TOKEN_2022_ID)),
        HOOK_ERR_DENIED, "CPI over cap");
    expect_err(send_ix(&mut svm, &payer, &[&alice], caller_ix(10, &extras[..1], SPL_TOKEN_2022_ID)), "CPI missing hook accounts");
    expect_err(send_ix(&mut svm, &payer, &[&alice], caller_ix(10, &extras, SPL_TOKEN_ID)), "CPI with classic token program");
    let fake_tok = Address::new_unique();
    svm.add_program(fake_tok, &load_so("noop.so")).unwrap();
    expect_err(send_ix(&mut svm, &payer, &[&alice], caller_ix(10, &extras, fake_tok)), "CPI with spoofed token program");
    let mut unsigned = caller_ix(10, &extras, SPL_TOKEN_2022_ID);
    unsigned.accounts[0].is_signer = false;
    expect_err(send_ix(&mut svm, &payer, &[], unsigned), "CPI without authority signature");
    let nine: Vec<Address> = (0..9).map(|_| pdas.config).collect();
    expect_err(send_ix(&mut svm, &payer, &[&alice], caller_ix(10, &nine, SPL_TOKEN_2022_ID)), "CPI with 9 extras");

    println!(
        "[PASS] TransferHook | .so = {:>6} B | CUs: init={}, setConfig={}, execute={}, transfer(T22+hook)={}",
        hook_so.len(), m_init.compute_units_consumed, m_set.compute_units_consumed,
        m_exec.compute_units_consumed, m_xfer.compute_units_consumed
    );
    println!(
        "[PASS] HookedXfer   | .so = {:>6} B | CUs: transfer via Lean CPI (T22+hook)={}",
        caller_so.len(), m_cpi.compute_units_consumed
    );
}

fn main() {
    println!("==================================================================================");
    println!("  lean-svm Full LiteSVM Verification & CU Benchmarks (SPL Token + Token-2022)");
    println!("==================================================================================");
    test_noop();
    test_counter();
    test_vault();
    test_hashcheck();
    test_amm();
    test_lending();
    test_dutch_auction();
    test_bonding_curve();
    test_transfer_hook();
    test_security_regressions();
    test_compiler_optimizations();
    test_syscall_regression();
    bench_vs_rust();
    println!("  ALL 10 FORMALLY VERIFIED LEAN 4 PROGRAMS + HEAD-TO-HEAD RUST BENCHMARKS PASSED!");
    println!("==================================================================================");
}
