// `dsl_entry exactly`: a handler that declares two accounts refuses a third (`LeanSVM.Verify.ExactAccountsTest`).
use {
    litesvm::LiteSVM,
    solana_account::Account,
    solana_address::Address,
    solana_instruction::{account_meta::AccountMeta, error::InstructionError, Instruction},
    solana_keypair::Keypair,
    solana_message::Message,
    solana_signer::Signer,
    solana_transaction::Transaction,
    solana_transaction_error::TransactionError,
    std::{path::PathBuf, process::Command},
};

fn compile() -> Vec<u8> {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("..");
    let out = std::env::temp_dir().join(format!("exact_accounts_{}.so", std::process::id()));
    let status = Command::new(root.join(".lake/build/bin/lean-svm"))
        .args(["build", "LeanSVM.Verify.ExactAccountsTest", "LeanSVM.Verify.ExactAccountsTest.table", "-o"])
        .arg(&out)
        .arg("--certify")
        .env("LEAN_PATH", root.join(".lake/build/lib/lean"))
        .current_dir(&root)
        .status()
        .expect("invoke compiler");
    assert!(status.success(), "table must certify");
    let elf = std::fs::read(&out).unwrap();
    std::fs::remove_file(&out).unwrap();
    elf
}

/// Run opcode `op` with the payer, then the record if `record`, then `extra`. Returns the count stored afterwards.
fn run(elf: &[u8], op: u8, record: bool, extra: Option<AccountMeta>) -> (Result<(), InstructionError>, u64) {
    let mut svm = LiteSVM::new();
    let program = Address::new_from_array([7; 32]);
    svm.add_program(program, elf).unwrap();
    let payer = Keypair::new();
    svm.airdrop(&payer.pubkey(), 10_000_000_000).unwrap();
    let data = 41u64.to_le_bytes().to_vec();
    svm.set_account(RECORD, Account { lamports: 10_000_000, data, owner: program, executable: false, rent_epoch: 0 })
        .unwrap();
    let mut accounts = vec![AccountMeta::new(payer.pubkey(), true)];
    if record {
        accounts.push(AccountMeta::new(RECORD, false));
    }
    accounts.extend(extra);
    let message = Message::new(&[Instruction { program_id: program, accounts, data: vec![op] }], Some(&payer.pubkey()));
    let result = match svm.send_transaction(Transaction::new(&[&payer], message, svm.latest_blockhash())) {
        Ok(_) => Ok(()),
        Err(failed) => match failed.err {
            TransactionError::InstructionError(_, error) => Err(error),
            other => panic!("unexpected failure {other:?}: {:?}", failed.meta.logs),
        },
    };
    (result, u64::from_le_bytes(svm.get_account(&RECORD).unwrap().data[..8].try_into().unwrap()))
}

const RECORD: Address = Address::new_from_array([11; 32]);

#[test]
fn a_third_account_is_refused() {
    let elf = compile();
    let other = || Some(AccountMeta::new_readonly(Address::new_from_array([12; 32]), false));
    assert_eq!(run(&elf, 0, true, None), (Ok(()), 42));
    assert_eq!(run(&elf, 0, true, other()), (Err(InstructionError::InvalidArgument), 41));
    // An account that is already there counts again.
    let again = Some(AccountMeta::new(RECORD, false));
    assert_eq!(run(&elf, 0, true, again), (Err(InstructionError::InvalidArgument), 41));
    // Too few keeps its own error.
    assert_eq!(run(&elf, 0, false, None).0, Err(InstructionError::NotEnoughAccountKeys));
    // The same handler without `exactly` takes the third account.
    assert_eq!(run(&elf, 1, true, other()), (Ok(()), 42));
}
