// lean-svm#188: the compiled lookup among trailing accounts (`LeanSVM.Verify.QueryTrailingTest.recordEntry`).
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
    let out = std::env::temp_dir().join("trailing_accounts.so");
    let status = Command::new(root.join(".lake/build/bin/lean-svm"))
        .args([
            "build",
            "LeanSVM.Verify.QueryTrailingTest",
            "LeanSVM.Verify.QueryTrailingTest.recordEntry",
            "-o",
            out.to_str().unwrap(),
            "--certify",
        ])
        .env("LEAN_PATH", root.join(".lake/build/lib/lean"))
        .current_dir(&root)
        .status()
        .expect("invoke compiler");
    assert!(status.success(), "recordEntry must certify");
    std::fs::read(out).unwrap()
}

const FLOOR: u64 = 1000;

#[derive(PartialEq)]
enum Repeat {
    Ahead,
    Behind,
}

struct Market {
    owner_is_program: bool,
    lamports: u64,
    price: u64,
    len: usize,
}

/// Run with `before` unrelated accounts of the given data lengths, then the named market, if any.
/// `repeat` passes the first unrelated account a second time, ahead of the market or behind it.
fn run(elf: &[u8], before: &[usize], market: Option<Market>, repeat: Option<Repeat>) -> (Result<u64, u32>, u64) {
    let mut svm = LiteSVM::new();
    let program = Address::new_from_array([7; 32]);
    svm.add_program(program, elf).unwrap();
    let payer = Keypair::new();
    svm.airdrop(&payer.pubkey(), 10_000_000_000).unwrap();
    let put = |svm: &mut LiteSVM, key: Address, owner: Address, data: Vec<u8>| {
        let account = Account { lamports: 10_000_000, data, owner, executable: false, rent_epoch: 0 };
        svm.set_account(key, account).unwrap();
    };
    let table = Address::new_from_array([11; 32]);
    let other = Address::new_from_array([12; 32]);
    let named = Address::new_from_array([13; 32]);
    let mut data = vec![0u8; 80];
    data[0..32].copy_from_slice(named.as_ref());
    data[64..72].copy_from_slice(&FLOOR.to_le_bytes());
    put(&mut svm, table, program, data);
    put(&mut svm, other, Address::new_from_array([0; 32]), vec![]);
    let mut metas = vec![AccountMeta::new(table, false), AccountMeta::new_readonly(other, false)];
    for (i, len) in before.iter().enumerate() {
        let key = Address::new_from_array([100 + i as u8; 32]);
        // Program-owned and carrying a price, so that only the key tells them from the named one.
        let mut data = vec![0xAB; *len];
        if *len >= 16 {
            data[8..16].copy_from_slice(&u64::MAX.to_le_bytes());
        }
        put(&mut svm, key, program, data);
        metas.push(AccountMeta::new_readonly(key, false));
    }
    let again = AccountMeta::new_readonly(Address::new_from_array([100; 32]), false);
    if repeat == Some(Repeat::Ahead) {
        metas.push(again.clone());
    }
    if let Some(market) = market {
        let mut data = vec![0u8; market.len];
        if market.len >= 16 {
            data[8..16].copy_from_slice(&market.price.to_le_bytes());
        }
        let owner = if market.owner_is_program { program } else { Address::new_from_array([9; 32]) };
        let account = Account { lamports: market.lamports, data, owner, executable: false, rent_epoch: 0 };
        svm.set_account(named, account).unwrap();
        metas.push(AccountMeta::new_readonly(named, false));
    }
    if repeat == Some(Repeat::Behind) {
        metas.push(again);
    }
    let ix = Instruction { program_id: program, accounts: metas, data: vec![] };
    let message = Message::new(&[ix], Some(&payer.pubkey()));
    let tx = Transaction::new(&[&payer], message, svm.latest_blockhash());
    match svm.send_transaction(tx) {
        Ok(meta) => {
            let written = svm.get_account(&table).unwrap().data[72..80].try_into().unwrap();
            (Ok(u64::from_le_bytes(written)), meta.compute_units_consumed)
        }
        Err(failed) => match failed.err {
            TransactionError::InstructionError(_, InstructionError::Custom(code)) => {
                (Err(code), failed.meta.compute_units_consumed)
            }
            other => panic!("unexpected failure {other:?}: {:?}", failed.meta.logs),
        },
    }
}

fn good(price: u64, len: usize) -> Option<Market> {
    Some(Market { owner_is_program: true, lamports: 10_000_000, price, len })
}

#[test]
fn lookup_among_trailing_accounts() {
    let elf = compile();
    // The named market alone, and last after many accounts, with data lengths of every alignment.
    let lengths: Vec<usize> = (0..24).map(|i| i % 8 + [0, 8, 160][i / 8]).collect();
    let mut units = Vec::new();
    for n in [0, 1, 8, 24] {
        let (result, cu) = run(&elf, &lengths[..n], good(1234, 19), None);
        assert_eq!(result, Ok(1234), "{n} accounts before the market");
        println!("{n} accounts before the named one: {cu} CU");
        units.push(cu);
    }
    println!("per account walked past: {:.1} CU", (units[3] - units[1]) as f64 / 23.0);
    // Exactly at the floor passes, one below fails.
    assert_eq!(run(&elf, &[], good(FLOOR, 16), None).0, Ok(FLOOR));
    assert_eq!(run(&elf, &[], good(FLOOR - 1, 16), None).0, Err(11));
    // No trailing account at all, and only other accounts.
    assert_eq!(run(&elf, &[], None, None).0, Err(7));
    assert_eq!(run(&elf, &lengths[..8], None, None).0, Err(7));
    // A repeated account is refused ahead of the market; behind it the walk has already stopped.
    assert_eq!(run(&elf, &[24], good(1234, 16), Some(Repeat::Ahead)).0, Err(8));
    assert_eq!(run(&elf, &[24], good(1234, 16), Some(Repeat::Behind)).0, Ok(1234));
    // The account check on the one found: owner, then size.
    let foreign = Some(Market { owner_is_program: false, lamports: 10_000_000, price: 1234, len: 16 });
    assert_eq!(run(&elf, &[24], foreign, None).0, Err(9));
    assert_eq!(run(&elf, &[24], good(1234, 15), None).0, Err(10));
    // Without lamports an account does not exist when a transaction starts: whatever was stored for it, the
    // program sees an empty account of the system program. The lamports check itself (error 12) matters only
    // for an account emptied earlier in the same transaction; `record_refused_empty` runs it.
    let empty = Some(Market { owner_is_program: true, lamports: 0, price: 1234, len: 16 });
    assert_eq!(run(&elf, &[24], empty, None).0, Err(9));
}
