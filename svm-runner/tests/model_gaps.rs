// What Solana does with the programs of `Examples.ModelGaps` (lean-svm#181, #182, #193, #194,
// #220, #234, #256).
// The Lean guards omit sha256NullWithLog because the model lacks ELF mappings (#304).
use {
    litesvm::LiteSVM,
    solana_account::Account,
    solana_address::Address,
    solana_clock::Clock,
    solana_instruction::{account_meta::AccountMeta, error::InstructionError, Instruction},
    solana_keypair::Keypair,
    solana_message::Message,
    solana_rent::Rent,
    solana_signer::Signer,
    solana_transaction::Transaction,
    solana_transaction_error::TransactionError,
    std::{path::PathBuf, process::Command},
};

/// `spl_token`'s address.
const TOKEN: Address = Address::from_str_const("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
/// Mainnet's rent sysvar, read 2026-12-25: 754475 lamports for 165 bytes.
const LAMPORTS_PER_BYTE: u64 = 2575;
const TOKEN_ACCOUNT_MINIMUM: u64 = 754_475;

fn compile(entry: &str) -> Vec<u8> {
    build(entry, &["--certify"])
}

fn compile_unchecked(entry: &str) -> Vec<u8> {
    build(entry, &[])
}

fn build(entry: &str, flags: &[&str]) -> Vec<u8> {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("..");
    static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let n = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let out = std::env::temp_dir().join(format!("model_gaps_{}_{n}_{entry}.so", std::process::id()));
    let status = Command::new(root.join(".lake/build/bin/lean-svm"))
        .args(["build", "Examples.ModelGaps", &format!("Examples.ModelGaps.{entry}"), "-o"])
        .arg(&out)
        .args(flags)
        .env("LEAN_PATH", root.join(".lake/build/lib/lean"))
        .current_dir(&root)
        .status()
        .expect("invoke compiler");
    assert!(status.success(), "{entry} must compile");
    let elf = std::fs::read(&out).unwrap();
    let _ = std::fs::remove_file(out);
    elf
}

fn svm() -> (LiteSVM, Keypair) {
    let mut svm = LiteSVM::new();
    let mut rent = Rent::default();
    rent.lamports_per_byte = LAMPORTS_PER_BYTE;
    #[allow(deprecated)]
    let threshold = &mut rent.exemption_threshold;
    *threshold = 1.0f64.to_le_bytes();
    svm.set_sysvar(&rent);
    let payer = Keypair::new();
    svm.airdrop(&payer.pubkey(), 10_000_000_000).unwrap();
    (svm, payer)
}

fn send(svm: &mut LiteSVM, payer: &Keypair, ix: Instruction) -> Result<Vec<u8>, TransactionError> {
    let message = Message::new(&[ix], Some(&payer.pubkey()));
    let tx = Transaction::new(&[payer], message, svm.latest_blockhash());
    svm.send_transaction(tx)
        .map(|meta| meta.return_data.data)
        .map_err(|e| e.err)
}

fn put(svm: &mut LiteSVM, key: Address, owner: Address, lamports: u64, data: Vec<u8>) {
    svm.set_account(
        key,
        Account {
            lamports,
            data,
            owner,
            executable: false,
            rent_epoch: u64::MAX,
        },
    )
    .unwrap();
}

#[test]
fn a_hash_over_a_null_slice_aborts() {
    let program = Address::new_from_array([9; 32]);
    let other = Address::new_from_array([1; 32]);
    for entry in ["sha256Null", "keccak256Null", "blake3Null"] {
        // Not certified: `--certify` rejects keccak256 and BLAKE3 calls, also over readable slices.
        let elf = build(entry, &[]);
        let (mut svm, payer) = svm();
        svm.add_program(program, &elf).unwrap();
        put(&mut svm, other, program, 1_000_000_000, vec![0; 32]);
        let ix = Instruction {
            program_id: program,
            data: vec![],
            accounts: vec![AccountMeta::new(other, false)],
        };
        let result = send(&mut svm, &payer, ix);
        assert!(
            result == Err(TransactionError::InstructionError(0, InstructionError::ProgramFailedToComplete)),
            "{entry}: {result:?}"
        );
    }
}

// #304: unlike sha256Null above, this program has a read-only segment at zero.
// The four bytes read by the syscall are part of the emitter's eight zero bytes.
#[test]
fn sha256_reads_the_zero_prefix_of_rodata() {
    use sha2::{Digest, Sha256};

    let program = Address::new_from_array([9; 32]);
    let other = Address::new_from_array([1; 32]);
    let (mut svm, payer) = svm();
    svm.add_program(program, &compile_unchecked("sha256NullWithLog")).unwrap();
    put(&mut svm, other, program, 1_000_000_000, vec![0; 32]);
    let ix = Instruction {
        program_id: program,
        data: vec![],
        accounts: vec![AccountMeta::new(other, false)],
    };
    send(&mut svm, &payer, ix).unwrap();
    assert_eq!(svm.get_account(&other).unwrap().data, Sha256::digest([0; 4]).to_vec());
}

/// `TokenError::NotRentExempt`.
fn not_rent_exempt() -> Result<(), TransactionError> {
    Err(TransactionError::InstructionError(0, InstructionError::Custom(0)))
}

#[test]
fn initialize_account3_asks_for_the_rent_minimum_of_the_sysvar() {
    let program = Address::new_from_array([9; 32]);
    let account = Address::new_from_array([1; 32]);
    let mint = Address::new_from_array([2; 32]);
    let authority = Address::new_from_array([3; 32]);
    let elf = compile("initToken");
    let run = |lamports: u64| {
        let (mut svm, payer) = svm();
        svm.add_program(program, &elf).unwrap();
        let mut mint_data = vec![0u8; 82];
        mint_data[45] = 1;
        put(&mut svm, account, TOKEN, lamports, vec![0; 165]);
        put(&mut svm, mint, TOKEN, 1_000_000_000, mint_data);
        let ix = Instruction {
            program_id: program,
            data: vec![],
            accounts: vec![
                AccountMeta::new(account, false),
                AccountMeta::new_readonly(mint, false),
                AccountMeta::new_readonly(TOKEN, false),
                AccountMeta::new_readonly(authority, false),
            ],
        };
        send(&mut svm, &payer, ix).map(|_| ())
    };
    assert_eq!(run(1_000_000_000), Ok(()));
    assert_eq!(run(1000), not_rent_exempt());
    // lean-svm#194: with mainnet's sysvar the boundary is where the model's default rent puts it.
    assert_eq!(run(TOKEN_ACCOUNT_MINIMUM), Ok(()));
    assert_eq!(run(TOKEN_ACCOUNT_MINIMUM - 1), not_rent_exempt());
}

#[test]
fn the_caller_sees_what_the_callee_grew() {
    let program = Address::new_from_array([9; 32]);
    let callee = Address::new_from_array([8; 32]);
    let account = Address::new_from_array([1; 32]);
    let (mut svm, payer) = svm();
    svm.add_program(program, &compile("growCaller")).unwrap();
    svm.add_program(callee, &compile("growCallee")).unwrap();
    put(&mut svm, account, callee, 1_000_000_000, vec![0; 8]);
    let ix = Instruction {
        program_id: program,
        data: vec![],
        accounts: vec![
            AccountMeta::new(account, false),
            AccountMeta::new_readonly(callee, false),
        ],
    };
    assert_eq!(send(&mut svm, &payer, ix), Ok(vec![0xAA]));
    let after = svm.get_account(&account).unwrap().data;
    assert_eq!((after.len(), after[12]), (16, 0xAA));
}

#[test]
fn a_callee_reads_the_callers_clock() {
    let program = Address::new_from_array([9; 32]);
    let callee = Address::new_from_array([8; 32]);
    let account = Address::new_from_array([1; 32]);
    let (mut svm, payer) = svm();
    svm.set_sysvar(&Clock {
        slot: 300,
        unix_timestamp: 1_700_000_000,
        ..Clock::default()
    });
    svm.add_program(program, &compile("clockCaller")).unwrap();
    svm.add_program(callee, &compile("clockCallee")).unwrap();
    put(&mut svm, account, callee, 1_000_000_000, vec![0; 16]);
    let ix = Instruction {
        program_id: program,
        data: vec![],
        accounts: vec![
            AccountMeta::new(account, false),
            AccountMeta::new_readonly(callee, false),
        ],
    };
    let expected = [300u64.to_le_bytes(), 1_700_000_000u64.to_le_bytes()].concat();
    assert_eq!(send(&mut svm, &payer, ix), Ok(expected));
}

/// Runs `entry` on one account of `owner` holding `data`, with the second program at `[8; 32]`.
fn on_account(entry: &str, callee_entry: &str, owner: [u8; 32], data: Vec<u8>) -> Result<usize, InstructionError> {
    let program = Address::new_from_array([9; 32]);
    let callee = Address::new_from_array([8; 32]);
    let account = Address::new_from_array([1; 32]);
    let (mut svm, payer) = svm();
    svm.add_program(program, &compile_unchecked(entry)).unwrap();
    svm.add_program(callee, &compile_unchecked(callee_entry)).unwrap();
    put(&mut svm, account, Address::new_from_array(owner), 1_000_000_000, data);
    let ix = Instruction {
        program_id: program,
        data: vec![],
        accounts: vec![
            AccountMeta::new(account, false),
            AccountMeta::new_readonly(callee, false),
        ],
    };
    match send(&mut svm, &payer, ix) {
        Ok(_) => Ok(svm.get_account(&account).unwrap().data.len()),
        Err(TransactionError::InstructionError(0, err)) => Err(err),
        Err(other) => panic!("{other:?}"),
    }
}

const PROGRAM: [u8; 32] = [9; 32];
const CALLEE: [u8; 32] = [8; 32];

#[test]
fn growth_counts_from_the_start_of_the_instruction() {
    assert_eq!(on_account("growTwice", "growBy5000", CALLEE, vec![0; 8]), Ok(10008));
    assert_eq!(
        on_account("growTwice", "growBy10240", CALLEE, vec![0; 8]),
        Err(InstructionError::InvalidRealloc)
    );
    assert_eq!(
        on_account("growAroundCall", "idle", PROGRAM, vec![0; 8]),
        Err(InstructionError::InvalidRealloc)
    );
}

#[test]
fn an_owner_change_needs_all_data_zero() {
    assert_eq!(
        on_account("disown", "idle", PROGRAM, vec![0x12, 0x34]),
        Err(InstructionError::ModifiedProgramId)
    );
    assert_eq!(on_account("disown", "idle", PROGRAM, vec![0, 0]), Ok(2));
    assert_eq!(
        on_account("disownThenCall", "idle", PROGRAM, vec![0x12, 0x34]),
        Err(InstructionError::ModifiedProgramId)
    );
    assert_eq!(
        on_account("disownByCall", "disown", CALLEE, vec![0x12, 0x34]),
        Err(InstructionError::ModifiedProgramId)
    );
}

#[test]
fn a_program_makes_no_lamports_and_writes_no_account_of_another() {
    assert_eq!(
        on_account("mintLamport", "idle", PROGRAM, vec![0x12, 0x34]),
        Err(InstructionError::UnbalancedInstruction)
    );
    assert_eq!(
        on_account("writeByte", "idle", CALLEE, vec![0x12, 0x34]),
        Err(InstructionError::ExternalAccountDataModified)
    );
    assert_eq!(on_account("writeByte", "idle", PROGRAM, vec![0x12, 0x34]), Ok(2));
}

#[test]
fn a_nested_call_gives_an_account_to_a_third_program() {
    let program = Address::new_from_array([9; 32]);
    let callee = Address::new_from_array([8; 32]);
    let account = Keypair::new();
    let system = Address::new_from_array([0; 32]);
    let (mut svm, payer) = svm();
    svm.add_program(program, &compile_unchecked("assignByCall")).unwrap();
    svm.add_program(callee, &compile_unchecked("assignAway")).unwrap();
    put(&mut svm, account.pubkey(), system, 1_000_000_000, vec![0; 8]);
    let ix = Instruction {
        program_id: program,
        data: vec![],
        accounts: vec![
            AccountMeta::new(account.pubkey(), true),
            AccountMeta::new_readonly(system, false),
            AccountMeta::new_readonly(callee, false),
        ],
    };
    let message = Message::new(&[ix], Some(&payer.pubkey()));
    let tx = Transaction::new(&[&payer, &account], message, svm.latest_blockhash());
    svm.send_transaction(tx).map_err(|e| e.err).unwrap();
    let after = svm.get_account(&account.pubkey()).unwrap();
    assert_eq!(after.owner, Address::new_from_array([7; 32]));
    assert_eq!(after.data, vec![0; 8]);
}

#[test]
fn a_nested_call_takes_lamports_from_an_account_the_callee_does_not_own() {
    let program = Address::new_from_array([9; 32]);
    let callee = Address::new_from_array([8; 32]);
    let source = Keypair::new();
    let target = Address::new_from_array([2; 32]);
    let system = Address::new_from_array([0; 32]);
    // The second caller lists the receiver twice in the call.
    for caller in ["payByCall", "payByCallListedTwice"] {
        let (mut svm, payer) = svm();
        svm.add_program(program, &compile_unchecked(caller)).unwrap();
        svm.add_program(callee, &compile_unchecked("payAway")).unwrap();
        put(&mut svm, source.pubkey(), system, 1_000_000_000, vec![]);
        put(&mut svm, target, system, 1_000_000_000, vec![]);
        let ix = Instruction {
            program_id: program,
            data: vec![],
            accounts: vec![
                AccountMeta::new(source.pubkey(), true),
                AccountMeta::new(target, false),
                AccountMeta::new_readonly(system, false),
                AccountMeta::new_readonly(callee, false),
            ],
        };
        let message = Message::new(&[ix], Some(&payer.pubkey()));
        let tx = Transaction::new(&[&payer, &source], message, svm.latest_blockhash());
        svm.send_transaction(tx).map_err(|e| e.err).unwrap();
        assert_eq!(svm.get_account(&source.pubkey()).unwrap().lamports, 999_000_000);
        assert_eq!(svm.get_account(&target).unwrap().lamports, 1_001_000_000);
    }
}

// lean-svm#173: the runtime's rules at a call, on an input that the caller has changed. Each case states what LiteSVM
// does; the `#guard`s of `Examples.ModelGaps` state what the model does, and mark with OPEN where the two differ.

/// Runs `entry` on writable accounts of 8 bytes that the program owns, with `callee_entry` at `[8; 32]`, listed last.
/// Returns the return data and the length of the last of the accounts.
fn after_tampering(entry: &str, callee_entry: &str, accounts: u8) -> Result<(Vec<u8>, usize), InstructionError> {
    let program = Address::new_from_array(PROGRAM);
    let callee = Address::new_from_array(CALLEE);
    let (mut svm, payer) = svm();
    svm.add_program(program, &compile_unchecked(entry)).unwrap();
    svm.add_program(callee, &compile_unchecked(callee_entry)).unwrap();
    let keys: Vec<Address> = (1..=accounts).map(|i| Address::new_from_array([i; 32])).collect();
    let mut metas = Vec::new();
    for key in &keys {
        put(&mut svm, *key, program, 1_000_000_000, vec![0; 8]);
        metas.push(AccountMeta::new(*key, false));
    }
    metas.push(AccountMeta::new_readonly(callee, false));
    let ix = Instruction {
        program_id: program,
        data: vec![],
        accounts: metas,
    };
    match send(&mut svm, &payer, ix) {
        Ok(data) => Ok((data, svm.get_account(keys.last().unwrap()).unwrap().data.len())),
        Err(TransactionError::InstructionError(0, err)) => Err(err),
        Err(other) => panic!("{other:?}"),
    }
}

/// Runs `entry` with one account: the callee, a program, listed writable.
fn with_a_writable_program(entry: &str) -> Result<(), InstructionError> {
    let program = Address::new_from_array(PROGRAM);
    let callee = Address::new_from_array(CALLEE);
    let (mut svm, payer) = svm();
    svm.add_program(program, &compile_unchecked(entry)).unwrap();
    svm.add_program(callee, &compile_unchecked("idle")).unwrap();
    assert!(svm.get_account(&callee).unwrap().executable);
    let ix = Instruction {
        program_id: program,
        data: vec![],
        accounts: vec![AccountMeta::new(callee, false)],
    };
    match send(&mut svm, &payer, ix) {
        Ok(_) => Ok(()),
        Err(TransactionError::InstructionError(0, err)) => Err(err),
        Err(other) => panic!("{other:?}"),
    }
}

#[test]
fn a_call_may_name_an_executable_account_writable() {
    assert_eq!(with_a_writable_program("writableExecutable"), Ok(()));
}

/// Solana would run the call and ignore what it writes to the program account; the SDK refuses it.
#[test]
fn the_sdk_refuses_to_pass_a_program_account_writable() {
    assert_eq!(with_a_writable_program("writableExecutableBySdk"), Err(InstructionError::InvalidAccountData));
}

#[test]
fn the_callee_gets_the_length_that_the_info_says() {
    // The length word of the input still says 8, so the account keeps 8 bytes.
    let length = |n: u64| n.to_le_bytes().to_vec();
    assert_eq!(after_tampering("sendShorter", "reportLength", 1), Ok((length(4), 8)));
    assert_eq!(after_tampering("sendLonger", "reportLength", 1), Ok((length(16), 8)));
}

#[test]
fn a_length_raised_before_a_call_has_the_same_limit() {
    assert_eq!(after_tampering("raiseToLimit", "idle", 1), Ok((vec![], 8)));
    assert_eq!(after_tampering("raiseOverLimit", "idle", 1), Err(InstructionError::InvalidRealloc));
    assert_eq!(after_tampering("growAndPassOn", "idle", 1), Ok((vec![], 5000)));
}

#[test]
fn a_length_over_the_limit_is_refused_before_the_callee() {
    assert_eq!(after_tampering("raiseToLimit", "refuse", 1), Err(InstructionError::Custom(7)));
    assert_eq!(after_tampering("raiseOverLimit", "refuse", 1), Err(InstructionError::InvalidRealloc));
}

/// The model refuses this one (`lean-svm#267`): the info is of an account that no meta names.
#[test]
fn a_length_beside_the_metas_is_not_checked_by_solana() {
    assert_eq!(after_tampering("lieBesideMetas", "idle", 2), Ok((vec![], 8)));
}

#[test]
fn a_call_knows_accounts_by_the_runtimes_record() {
    assert_eq!(after_tampering("renameKey", "idle", 1), Err(InstructionError::MissingAccount));
    assert_eq!(after_tampering("overwriteMarker", "idle", 3), Ok((vec![], 8)));
    assert_eq!(after_tampering("overwriteCount", "idle", 2), Ok((vec![], 8)));
    assert_eq!(after_tampering("markExecutable", "idle", 1), Err(InstructionError::MissingAccount));
}

#[test]
fn a_call_takes_the_first_info_of_a_key() {
    assert_eq!(after_tampering("trueInfoFirst", "idle", 1), Ok((vec![], 8)));
    assert_eq!(
        after_tampering("copiedInfoFirst", "idle", 1),
        Err(InstructionError::ProgramFailedToComplete)
    );
}

#[test]
fn a_program_account_stays_writable_unless_the_transaction_runs_it() {
    let program = Address::new_from_array(PROGRAM);
    let callee = Address::new_from_array(CALLEE);
    let loader = Address::from_str_const("BPFLoaderUpgradeab1e11111111111111111111111");
    let (mut svm, payer) = svm();
    svm.add_program(program, &compile_unchecked("reportWritable")).unwrap();
    svm.add_program(callee, &compile_unchecked("idle")).unwrap();
    let mut run = |first: Address, second: Address| {
        let ix = Instruction {
            program_id: program,
            data: vec![],
            accounts: vec![AccountMeta::new(first, false), AccountMeta::new_readonly(second, false)],
        };
        svm.expire_blockhash();
        send(&mut svm, &payer, ix)
    };
    // Another program, listed writable.
    assert_eq!(run(callee, program), Ok(vec![1]));
    // The program that the transaction runs: write access is taken away before the instruction.
    assert_eq!(run(program, callee), Ok(vec![0]));
    // Unless the upgradeable loader is listed too.
    assert_eq!(run(program, loader), Ok(vec![1]));
}

#[test]
fn a_renamed_signer_does_not_sign_for_another_key() {
    let program = Address::new_from_array(PROGRAM);
    let callee = Address::new_from_array(CALLEE);
    let signer = Keypair::new();
    let other = Address::new_from_array([2; 32]);
    let (mut svm, payer) = svm();
    svm.add_program(program, &compile_unchecked("renameSigner")).unwrap();
    svm.add_program(callee, &compile_unchecked("idle")).unwrap();
    put(&mut svm, signer.pubkey(), program, 1_000_000_000, vec![0; 8]);
    put(&mut svm, other, program, 1_000_000_000, vec![0; 8]);
    let ix = Instruction {
        program_id: program,
        data: vec![],
        accounts: vec![
            AccountMeta::new(signer.pubkey(), true),
            AccountMeta::new(other, false),
            AccountMeta::new_readonly(callee, false),
        ],
    };
    let message = Message::new(&[ix], Some(&payer.pubkey()));
    let tx = Transaction::new(&[&payer, &signer], message, svm.latest_blockhash());
    let result = svm.send_transaction(tx).map(|_| ()).map_err(|e| e.err);
    assert_eq!(
        result,
        Err(TransactionError::InstructionError(0, InstructionError::PrivilegeEscalation))
    );
}

#[test]
fn a_length_in_the_info_is_the_callers_resize() {
    let length = |n: u64| n.to_le_bytes().to_vec();
    // Also for an account that the call only reads: the caller resizes it, by its own rights.
    assert_eq!(after_tampering("sendShorterReadonly", "reportLength", 1), Ok((length(4), 8)));
    // The callee gets the account and resizes it: then both length words say what it left. The caller's right to
    // resize is by its owner before the call, though it wrote the new owner itself.
    assert_eq!(after_tampering("sendShorterAndGive", "growCallee", 1), Ok((vec![], 16)));
    // A caller that does not own the account may not.
    assert_eq!(
        on_account("sendShorter", "reportLength", CALLEE, vec![0; 8]),
        Err(InstructionError::ExternalAccountDataModified)
    );
}

/// `scripts/emit_account_info.lean`: the compiler does not produce this program.
fn account_info_program(place: &str, count: &str) -> Vec<u8> {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("..");
    let out = std::env::temp_dir().join(format!("account_info_{}_{place}.so", std::process::id()));
    let status = Command::new("lake")
        .args(["env", "lean", "--run", "scripts/emit_account_info.lean", place, count])
        .arg(&out)
        .current_dir(&root)
        .status()
        .expect("run lake");
    assert!(status.success(), "{place} must be written");
    let elf = std::fs::read(&out).unwrap();
    let _ = std::fs::remove_file(out);
    elf
}

/// lean-svm#267: an account info may not lie in the input region, where a called program could write it. The model
/// refuses it too (`infoInData` in `Examples.ModelGaps`).
#[test]
fn an_account_info_in_account_data_is_refused() {
    let program = Address::new_from_array([9; 32]);
    let callee = Address::new_from_array([8; 32]);
    let account = Address::new_from_array([1; 32]);
    let idle = compile_unchecked("idle");
    let run = |place: &str, count: &str| {
        let (mut svm, payer) = svm();
        svm.add_program(program, &account_info_program(place, count)).unwrap();
        svm.add_program(callee, &idle).unwrap();
        put(&mut svm, account, program, 1_000_000_000, vec![0; 64]);
        let ix = Instruction {
            program_id: program,
            data: vec![],
            accounts: vec![
                AccountMeta::new(account, false),
                AccountMeta::new_readonly(callee, false),
            ],
        };
        send(&mut svm, &payer, ix).map(|_| ())
    };
    let invalid_pointer =
        Err(TransactionError::InstructionError(0, InstructionError::ProgramFailedToComplete));
    assert_eq!(run("stack", "1"), Ok(()));
    assert_eq!(run("data", "1"), invalid_pointer);
    // Where the array starts is checked also when it has no entry: on the stack, the call gets as far as the account.
    assert_eq!(run("stack", "0"), Err(TransactionError::InstructionError(0, InstructionError::MissingAccount)));
    assert_eq!(run("data", "0"), invalid_pointer);
}

#[test]
fn a_transfer_of_nothing_does_not_ask_who_owns_the_source() {
    let program = Address::new_from_array(PROGRAM);
    let source = Keypair::new();
    let target = Address::new_from_array([2; 32]);
    let system = Address::new_from_array([0; 32]);
    let run = |entry: &str| {
        let (mut svm, payer) = svm();
        svm.add_program(program, &compile(entry)).unwrap();
        put(&mut svm, source.pubkey(), program, 1_000_000_000, vec![]);
        put(&mut svm, target, system, 1_000_000_000, vec![]);
        let ix = Instruction {
            program_id: program,
            data: vec![],
            accounts: vec![
                AccountMeta::new(source.pubkey(), true),
                AccountMeta::new(target, false),
                AccountMeta::new_readonly(system, false),
            ],
        };
        let message = Message::new(&[ix], Some(&payer.pubkey()));
        let tx = Transaction::new(&[&payer, &source], message, svm.latest_blockhash());
        svm.send_transaction(tx).map(|_| ()).map_err(|e| e.err)
    };
    assert_eq!(run("transferNothing"), Ok(()));
    assert_eq!(
        run("transferOne"),
        Err(TransactionError::InstructionError(0, InstructionError::ExternalAccountLamportSpend))
    );
}

/// A token account of `mint` that `owner` owns.
fn token_data(mint: Address, owner: Address, amount: u64) -> Vec<u8> {
    let mut data = vec![0u8; 165];
    data[..32].copy_from_slice(mint.as_ref());
    data[32..64].copy_from_slice(owner.as_ref());
    data[64..72].copy_from_slice(&amount.to_le_bytes());
    data[108] = 1;
    data
}

#[test]
fn spl_token_takes_extra_bytes_behind_set_authority() {
    let program = Address::new_from_array(PROGRAM);
    let account = Address::new_from_array([1; 32]);
    let mint = Address::new_from_array([2; 32]);
    let owner = Keypair::new();
    let (mut svm, payer) = svm();
    svm.add_program(program, &compile("setAuthorityTrailing")).unwrap();
    put(&mut svm, account, TOKEN, 1_000_000_000, token_data(mint, owner.pubkey(), 5));
    let ix = Instruction {
        program_id: program,
        data: vec![],
        accounts: vec![
            AccountMeta::new(account, false),
            AccountMeta::new_readonly(owner.pubkey(), true),
            AccountMeta::new_readonly(TOKEN, false),
        ],
    };
    let message = Message::new(&[ix], Some(&payer.pubkey()));
    let tx = Transaction::new(&[&payer, &owner], message, svm.latest_blockhash());
    assert_eq!(svm.send_transaction(tx).map(|_| ()).map_err(|e| e.err), Ok(()));
}

#[test]
fn anyone_burns_tokens_of_the_incinerator_and_the_system_program() {
    let program = Address::new_from_array(PROGRAM);
    let account = Address::new_from_array([1; 32]);
    let mint = Address::new_from_array([2; 32]);
    let other = Address::new_from_array([3; 32]);
    let incinerator = Address::from_str_const("1nc1nerator11111111111111111111111111111111");
    let system = Address::new_from_array([0; 32]);
    let elf = compile("burnUnsigned");
    let run = |owner: Address| {
        let (mut svm, payer) = svm();
        svm.add_program(program, &elf).unwrap();
        let mut mint_data = vec![0u8; 82];
        mint_data[36..44].copy_from_slice(&5u64.to_le_bytes());
        mint_data[45] = 1;
        put(&mut svm, account, TOKEN, 1_000_000_000, token_data(mint, owner, 5));
        put(&mut svm, mint, TOKEN, 1_000_000_000, mint_data);
        let ix = Instruction {
            program_id: program,
            data: vec![],
            accounts: vec![
                AccountMeta::new(account, false),
                AccountMeta::new(mint, false),
                AccountMeta::new_readonly(other, false),
                AccountMeta::new_readonly(TOKEN, false),
            ],
        };
        send(&mut svm, &payer, ix).map(|_| ())
    };
    assert_eq!(run(system), Ok(()));
    assert_eq!(run(incinerator), Ok(()));
    assert!(run(other).is_err());
}
