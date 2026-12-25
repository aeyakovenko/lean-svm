// What Solana does with the programs of `Examples.ModelGaps` (lean-svm#181, #182, #194, #234).
// The `#guard`s of that module state the same outcomes for the runtime model.
use {
    litesvm::LiteSVM,
    solana_account::Account,
    solana_address::Address,
    solana_instruction::{account_meta::AccountMeta, error::InstructionError, Instruction},
    solana_keypair::Keypair,
    solana_message::Message,
    solana_rent::Rent,
    solana_signer::Signer,
    solana_transaction::Transaction,
    solana_transaction_error::TransactionError,
    std::{path::PathBuf, process::Command},
};

/// Mainnet's rent sysvar, read 2026-12-25.
const LAMPORTS_PER_BYTE: u64 = 2575;

fn build(entry: &str, flags: &[&str]) -> Vec<u8> {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("..");
    let out = std::env::temp_dir().join(format!("model_gaps_{}_{entry}.so", std::process::id()));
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
        // Not certified: the certificate asks for readable slices, and these are not.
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
