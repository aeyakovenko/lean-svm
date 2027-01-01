// lean-svm#301: a handler behind two derived addresses. The first signs a token transfer, the second is checked only
// (`LeanSVM.Verify.DslPdaAlsoTest.payOutEntry`).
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
    std::{path::PathBuf, process::Command, sync::OnceLock},
};

const PROGRAM: Address = Address::new_from_array([7; 32]);
const TOKEN: Address = Address::from_str_const("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
const POSITION: Address = Address::new_from_array([11; 32]);
const VAULT: Address = Address::new_from_array([12; 32]);
const TRADER: Address = Address::new_from_array([13; 32]);
const MINT: Address = Address::new_from_array([14; 32]);
const OTHER_MINT: Address = Address::new_from_array([15; 32]);

fn elf() -> &'static [u8] {
    static ELF: OnceLock<Vec<u8>> = OnceLock::new();
    ELF.get_or_init(|| {
        let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("..");
        let out = std::env::temp_dir().join(format!("two_addresses_{}.so", std::process::id()));
        let module = "LeanSVM.Verify.DslPdaAlsoTest";
        let status = Command::new(root.join(".lake/build/bin/lean-svm"))
            .args(["build", module, &format!("{module}.payOutEntry"), "-o"])
            .arg(&out)
            .arg("--certify")
            .env("LEAN_PATH", root.join(".lake/build/lib/lean"))
            .current_dir(&root)
            .status()
            .expect("invoke compiler");
        assert!(status.success(), "the program must certify");
        let elf = std::fs::read(&out).unwrap();
        std::fs::remove_file(&out).unwrap();
        elf
    })
}

/// The one market of a mint, and the address that signs for its vault, each with its bump.
fn market_of(mint: &Address) -> (Address, u8) {
    Address::find_program_address(&[b"mrkt", mint.as_ref()], &PROGRAM)
}

fn authority_of(market: &Address) -> (Address, u8) {
    Address::find_program_address(&[b"vult", market.as_ref()], &PROGRAM)
}

fn token_account(owner: &Address, amount: u64) -> Vec<u8> {
    let mut data = vec![0; 165];
    data[..32].copy_from_slice(MINT.as_ref());
    data[32..64].copy_from_slice(owner.as_ref());
    data[64..72].copy_from_slice(&amount.to_le_bytes());
    data[108] = 1;
    data
}

fn amount(svm: &LiteSVM, key: &Address) -> u64 {
    u64::from_le_bytes(svm.get_account(key).unwrap().data[64..72].try_into().unwrap())
}

/// Pay out `due` from a vault with 100 tokens that belongs to `signs`. The position names `market`. The result is the
/// compute units used, with the error if there is one. A refused payment changes nothing.
fn pay(signs: Address, market: Address, due: u64) -> (u64, Option<InstructionError>) {
    let mut svm = LiteSVM::new();
    svm.add_program(PROGRAM, elf()).unwrap();
    let payer = Keypair::new();
    svm.airdrop(&payer.pubkey(), 10_000_000_000).unwrap();
    let mut put = |key: Address, owner: Address, data: Vec<u8>| {
        svm.set_account(key, Account { lamports: 10_000_000, data, owner, executable: false, rent_epoch: 0 }).unwrap();
    };
    let mut mint = vec![0; 82];
    mint[36..44].copy_from_slice(&100u64.to_le_bytes());
    mint[44..46].copy_from_slice(&[6, 1]);
    put(MINT, TOKEN, mint);
    put(VAULT, TOKEN, token_account(&signs, 100));
    put(TRADER, TOKEN, token_account(&Address::new_from_array([16; 32]), 0));
    put(POSITION, PROGRAM, [market.as_ref(), TRADER.as_ref(), &due.to_le_bytes()].concat());
    let accounts = vec![
        AccountMeta::new(POSITION, false),
        AccountMeta::new_readonly(signs, false),
        AccountMeta::new_readonly(market, false),
        AccountMeta::new(VAULT, false),
        AccountMeta::new(TRADER, false),
        AccountMeta::new_readonly(MINT, false),
        AccountMeta::new_readonly(TOKEN, false),
    ];
    let instruction = Instruction { program_id: PROGRAM, accounts, data: vec![0] };
    let message = Message::new(&[instruction], Some(&payer.pubkey()));
    let transaction = Transaction::new(&[&payer], message, svm.latest_blockhash());
    let (units, error, paid) = match svm.send_transaction(transaction) {
        Ok(meta) => (meta.compute_units_consumed, None, due),
        Err(failed) => match failed.err {
            TransactionError::InstructionError(0, error) => (failed.meta.compute_units_consumed, Some(error), 0),
            other => panic!("unexpected failure {other:?}: {:?}", failed.meta.logs),
        },
    };
    assert_eq!((amount(&svm, &VAULT), amount(&svm, &TRADER)), (100 - paid, paid));
    assert_eq!(svm.get_account(&POSITION).unwrap().data[64..72], (due - paid).to_le_bytes());
    (units, error)
}

#[test]
fn the_first_address_signs() {
    let (market, market_bump) = market_of(&MINT);
    let (authority, authority_bump) = authority_of(&market);
    for due in [0, 40] {
        let (units, error) = pay(authority, market, due);
        assert_eq!(error, None);
        println!("{due} paid out, bumps {authority_bump} and {market_bump}: {units} CU");
    }
}

#[test]
fn a_wrong_address_is_refused() {
    let market = market_of(&MINT).0;
    let authority = authority_of(&market).0;
    let other_market = market_of(&OTHER_MINT).0;
    let other_authority = authority_of(&other_market).0;
    for (name, signs, market, error) in [
        ("wrong first", other_authority, market, InstructionError::InvalidSeeds),
        // The right address to sign for this market. Only the second check sees that the market is of another mint.
        ("wrong second", other_authority, other_market, InstructionError::InvalidSeeds),
        ("swapped", market, authority, InstructionError::InvalidSeeds),
        ("the same twice", market, market, InstructionError::InvalidAccountData),
    ] {
        let (units, found) = pay(signs, market, 40);
        assert_eq!(found, Some(error), "{name}");
        println!("{name}: refused after {units} CU");
    }
}
