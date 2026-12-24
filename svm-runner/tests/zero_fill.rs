//! lean-svm#203: an outlined helper must see zeroed `stackAlloc` memory, also when a read is
//! bounded only by a branch. Set `AUDIT_COMPILER` to run against another compiler binary.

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

fn compile(entry: &str) -> Vec<u8> {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("..");
    let out = std::env::temp_dir().join(format!("zero_fill_{}_{entry}.so", std::process::id()));
    let compiler = std::env::var_os("AUDIT_COMPILER")
        .map(PathBuf::from)
        .unwrap_or_else(|| root.join(".lake/build/bin/lean-svm"));
    let status = Command::new(compiler)
        .args([
            "build",
            "Examples.ZeroFillRepro",
            &format!("Examples.ZeroFillRepro.{entry}"),
            "-o",
            out.to_str().unwrap(),
        ])
        .env("LEAN_PATH", root.join(".lake/build/lib/lean"))
        .current_dir(&root)
        .status()
        .expect("invoke compiler");
    assert!(status.success(), "{entry} must compile");
    let elf = std::fs::read(&out).unwrap();
    let _ = std::fs::remove_file(out);
    elf
}

/// Returns the return data and the output account.
fn execute(elf: &[u8], n: u64) -> (Vec<u8>, Vec<u8>) {
    let mut svm = LiteSVM::new();
    let program = Address::new_unique();
    svm.add_program(program, elf).expect("load sBPF program");
    let payer = Keypair::new();
    svm.airdrop(&payer.pubkey(), 10_000_000_000).unwrap();
    let output = Address::new_unique();
    let account = Account { lamports: 10_000_000, data: vec![0; 64], owner: program, ..Default::default() };
    svm.set_account(output, account).unwrap();
    let ix = Instruction {
        program_id: program,
        accounts: vec![AccountMeta::new(output, false)],
        data: n.to_le_bytes().to_vec(),
    };
    let message = Message::new(&[ix], Some(&payer.pubkey()));
    let tx = Transaction::new(&[&payer], message, svm.latest_blockhash());
    let meta = svm.send_transaction(tx).expect("transaction succeeds");
    (meta.return_data.data, svm.get_account(&output).unwrap().data)
}

fn check_return_data(entry: &str) {
    let elf = compile(entry);
    for n in [1, 8, 16, 32] {
        let (data, _) = execute(&elf, n);
        assert!(data.iter().all(|b| *b == 0), "{entry}, n = {n}: {data:02x?}");
    }
}

fn check_output(entry: &str, args: &[u64]) {
    let elf = compile(entry);
    for &n in args {
        let (_, out) = execute(&elf, n);
        assert!(out[8..].iter().all(|b| *b == 0), "{entry}, n = {n}: {:02x?}", &out[8..]);
    }
}

#[test]
fn return_data_after_require() {
    check_return_data("entryRetRequired");
}

#[test]
fn return_data_under_if() {
    check_return_data("entryRetIf");
}

#[test]
fn return_data_in_callee() {
    check_return_data("entryRetViaCallee");
}

#[test]
fn return_data_through_local_struct() {
    check_return_data("entryRetViaStruct");
}

#[test]
fn return_data_through_struct_of_parameter() {
    check_return_data("entryRetViaParamStruct");
}

#[test]
fn guarded_memcpy() {
    check_output("entryCopy", &[1, 8, 16, 32]);
}

#[test]
fn guarded_memcmp() {
    check_output("entryCmp", &[1, 8, 16, 32]);
}

#[test]
fn guarded_load() {
    check_output("entryLoad", &[0, 8, 16, 24]);
}
