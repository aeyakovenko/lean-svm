// lean-svm#216: a signed call that passes on the accounts after the declared ones (`LeanSVM.Verify.DslPassedTest.entry`).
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

fn compile(module: &str, entry: &str, name: &str) -> Vec<u8> {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("..");
    let out = std::env::temp_dir().join(name);
    let status = Command::new(root.join(".lake/build/bin/lean-svm"))
        .args(["build", module, entry, "-o", out.to_str().unwrap(), "--certify"])
        .env("LEAN_PATH", root.join(".lake/build/lib/lean"))
        .current_dir(&root)
        .status()
        .expect("invoke compiler");
    assert!(status.success(), "{entry} must certify");
    std::fs::read(out).unwrap()
}

enum Extra {
    None,
    /// The destination of the close, declared, a second time.
    Declared,
    /// The first passed account a second time.
    Passed,
}

/// Run with `passed` accounts after the four declared ones.
fn run(elf: &[u8], noop: &[u8], passed: usize, extra: Extra) -> Result<u64, InstructionError> {
    let mut svm = LiteSVM::new();
    let program = Address::new_from_array([7; 32]);
    let callee = Address::new_from_array([8; 32]);
    svm.add_program(program, elf).unwrap();
    svm.add_program(callee, noop).unwrap();
    let payer = Keypair::new();
    svm.airdrop(&payer.pubkey(), 10_000_000_000).unwrap();
    let system = Address::new_from_array([0; 32]);
    let put = |svm: &mut LiteSVM, key: Address, owner: Address, len: usize| {
        let account = Account { lamports: 10_000_000, data: vec![0; len], owner, executable: false, rent_epoch: 0 };
        svm.set_account(key, account).unwrap();
    };
    let record = Address::new_from_array([11; 32]);
    let (authority, _) = Address::find_program_address(&[b"vult", record.as_ref()], &program);
    let dest = Address::new_from_array([12; 32]);
    put(&mut svm, record, program, 32);
    put(&mut svm, dest, system, 0);
    let mut metas = vec![
        AccountMeta::new(record, false),
        AccountMeta::new_readonly(authority, false),
        AccountMeta::new(dest, false),
        AccountMeta::new_readonly(callee, false),
    ];
    for i in 0..passed {
        let key = Address::new_from_array([100 + i as u8; 32]);
        put(&mut svm, key, program, i * 9);
        // Writable to this instruction; the call gets it read-only.
        metas.push(AccountMeta::new(key, false));
    }
    match extra {
        Extra::None => {}
        Extra::Declared => metas.push(AccountMeta::new(dest, false)),
        Extra::Passed => metas.push(AccountMeta::new(Address::new_from_array([100; 32]), false)),
    }
    let ix = Instruction { program_id: program, accounts: metas, data: 5u64.to_le_bytes().to_vec() };
    let message = Message::new(&[ix], Some(&payer.pubkey()));
    let tx = Transaction::new(&[&payer], message, svm.latest_blockhash());
    match svm.send_transaction(tx) {
        Ok(meta) => {
            // The record is closed into the destination.
            assert_eq!(svm.get_account(&dest).unwrap().lamports, 20_000_000);
            assert!(svm.get_account(&record).is_none_or(|a| a.lamports == 0));
            Ok(meta.compute_units_consumed)
        }
        Err(failed) => match failed.err {
            TransactionError::InstructionError(_, error) => Err(error),
            other => panic!("unexpected failure {other:?}: {:?}", failed.meta.logs),
        },
    }
}

#[test]
fn signed_call_with_passed_accounts() {
    let elf = compile("LeanSVM.Verify.DslPassedTest", "LeanSVM.Verify.DslPassedTest.entry", "passed_accounts.so");
    let noop = compile("Examples.Noop", "Examples.Noop.entrypoint", "passed_accounts_noop.so");
    for n in [0, 1, 8, 16] {
        let cu = run(&elf, &noop, n, Extra::None).unwrap();
        println!("{n} passed accounts: {cu} CU");
    }
    assert_eq!(run(&elf, &noop, 17, Extra::None), Err(InstructionError::InvalidArgument));
    // A declared maximum above 16 does not pass 17 on either.
    let big = compile("LeanSVM.Verify.DslPassedTest", "LeanSVM.Verify.DslPassedTest.entry20", "passed_accounts_20.so");
    run(&big, &noop, 16, Extra::None).unwrap();
    assert_eq!(run(&big, &noop, 17, Extra::None), Err(InstructionError::InvalidArgument));
    assert_eq!(run(&big, &noop, 20, Extra::None), Err(InstructionError::InvalidArgument));
    assert_eq!(run(&elf, &noop, 1, Extra::Declared), Err(InstructionError::InvalidAccountData));
    assert_eq!(run(&elf, &noop, 2, Extra::Passed), Err(InstructionError::InvalidAccountData));
}
