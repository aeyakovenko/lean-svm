use {
    litesvm::LiteSVM,
    solana_account::Account,
    solana_address::Address,
    solana_instruction::{account_meta::AccountMeta, Instruction},
    solana_keypair::Keypair,
    solana_message::Message,
    solana_signer::Signer,
    solana_transaction::Transaction,
    std::{path::PathBuf, process::Command},
};

/// The ELF of `entry`, or what the compiler said when it refused the program.
fn build(entry: &str, certify: bool) -> Result<Vec<u8>, String> {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("..");
    let out = std::env::temp_dir().join(format!("compiler_audit_{}_{entry}_{certify}.so", std::process::id()));
    let compiler = std::env::var_os("AUDIT_COMPILER")
        .map(PathBuf::from)
        .unwrap_or_else(|| root.join(".lake/build/bin/lean-svm"));
    let output = Command::new(compiler)
        .args([
            "build",
            "Examples.Issue60Regression",
            &format!("Examples.Issue60Regression.{entry}"),
            "-o",
            out.to_str().unwrap(),
        ])
        .args(certify.then_some("--certify"))
        .env("LEAN_PATH", root.join(".lake/build/lib/lean"))
        .current_dir(&root)
        .output()
        .expect("invoke compiler");
    if !output.status.success() {
        return Err(String::from_utf8_lossy(&output.stderr).into_owned());
    }
    let elf = std::fs::read(&out).unwrap();
    let _ = std::fs::remove_file(out);
    Ok(elf)
}

fn compile(entry: &str) -> Vec<u8> {
    build(entry, true).unwrap_or_else(|said| panic!("{entry} must certify: {said}"))
}

/// A program that `--certify` refuses for `reason`. Without `--certify` it builds, and must still run as written.
fn compile_refused(entry: &str, reason: &str) -> Vec<u8> {
    let said = build(entry, true).expect_err("--certify must refuse the program");
    assert!(said.contains(reason), "{entry} is refused for another reason: {said}");
    build(entry, false).unwrap_or_else(|said| panic!("{entry} must build without --certify: {said}"))
}

/// lean-svm#260
const STEP_TO_HELPER: &str = "a step (tag and payload) passed to an out-of-line helper is not supported";
/// lean-svm#255
const NAT: &str = "Nat arithmetic in compiled code is not supported; use UInt64";

fn execute(elf: &[u8], data: Vec<u8>) -> Result<Vec<u8>, ()> {
    let mut svm = LiteSVM::new();
    let program = Address::new_unique();
    svm.add_program(program, elf).expect("load certified sBPF v3");
    let payer = Keypair::new();
    svm.airdrop(&payer.pubkey(), 10_000_000_000).unwrap();
    let output = Address::new_unique();
    svm.set_account(output, Account {
        lamports: 10_000_000,
        data: vec![0; 24],
        owner: program,
        ..Default::default()
    }).unwrap();
    let ix = Instruction {
        program_id: program,
        accounts: vec![AccountMeta::new(output, false)],
        data,
    };
    let message = Message::new(&[ix], Some(&payer.pubkey()));
    let tx = Transaction::new(&[&payer], message, svm.latest_blockhash());
    svm.send_transaction(tx).map_err(|_| ())?;
    Ok(svm.get_account(&output).unwrap().data)
}

fn inputs(a: u64, b: u64) -> Vec<u8> {
    [a.to_le_bytes(), b.to_le_bytes()].concat()
}

fn word(data: &[u8], offset: usize) -> u64 {
    u64::from_le_bytes(data[offset..offset + 8].try_into().unwrap())
}

#[test]
fn outlined_errors_preserve_tag_and_payload() {
    for entry in ["entryErrorPayload", "entryErrorPacked", "entryUnitErrorPayload"] {
        let elf = compile_refused(entry, STEP_TO_HELPER);
        for n in [0, 1u64 << 32, 7, u64::MAX] {
            let result = execute(&elf, inputs(n, 0)).expect("caller recovers successfully");
            assert_eq!(word(&result, 0), if n == 0 { 11 } else { 22 });
            if entry != "entryUnitErrorPayload" {
                assert_eq!(word(&result, 8), n);
            }
        }
    }
}

#[test]
fn successful_pointer_summary_excludes_error_payloads() {
    let elf = compile("entryPtrResult");
    for n in [0, 1, u64::MAX] {
        let result = execute(&elf, inputs(n, 0)).expect("caller-owned stack pointer stays valid");
        assert_eq!(word(&result, 0), if n == 0 { 11 } else { 777 });
    }
}

#[test]
fn fin_arithmetic_is_modular() {
    for (entry, bound) in [("entryFin", 1u128 << 64), ("entryFinOdd", u64::MAX as u128)] {
        let elf = compile_refused(entry, NAT);
        for (a, b) in [(u64::MAX, 2), (u64::MAX - 1, u64::MAX - 2), (0, 1), (1, 0)] {
            let result = execute(&elf, inputs(a, b)).expect("Fin arithmetic succeeds");
            let x = a as u128 % bound;
            let y = b as u128 % bound;
            assert_eq!(word(&result, 0), ((x + y) % bound) as u64);
            assert_eq!(word(&result, 8), ((x * y) % bound) as u64);
            assert_eq!(word(&result, 16), ((x + bound - y) % bound) as u64);
        }
    }
}

#[test]
fn helper_nat_overflow_faults_before_recovery() {
    for (entry, expected) in [("entryNatOverflow", 14), ("entryNatMulOverflow", 49)] {
        let elf = compile_refused(entry, NAT);
        assert!(execute(&elf, inputs(u64::MAX, 0)).is_err());
        let result = execute(&elf, inputs(7, 0)).expect("representable Nat arithmetic succeeds");
        assert_eq!(word(&result, 0), expected);
    }
}

#[test]
fn entry_errors_and_raw_exits_agree() {
    for entry in ["entryExit", "entryRunExit", "entryRawExit", "entryRunOk"] {
        let elf = compile(entry);
        for code in [0, 1, 7, 1u64 << 32, u64::MAX] {
            let result = execute(&elf, inputs(code, 0));
            let success = entry == "entryRunOk" || (entry == "entryRawExit" && code == 0);
            assert_eq!(result.is_ok(), success, "{entry}, code {code}");
        }
    }
}

#[test]
fn oversized_return_data_traps() {
    let elf = compile("entryReturnLength");
    for len in [0, 8, 1024] {
        assert!(execute(&elf, inputs(len, 0)).is_ok(), "length {len} must succeed");
    }
    assert!(execute(&elf, inputs(1025, 0)).is_err());
}
