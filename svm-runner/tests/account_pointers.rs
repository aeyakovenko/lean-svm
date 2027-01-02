// The program of `Examples.AccountPointers` reaches its accounts through the pointers after the program id
// (SIMD-0449). The `#guard` of that module states the same outcome for the runtime model.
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

fn compile() -> Vec<u8> {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("..");
    let out = std::env::temp_dir().join(format!("account_pointers_{}.so", std::process::id()));
    let status = Command::new("lake")
        .args(["exe", "lean-svm", "build", "Examples.AccountPointers"])
        .args(["Examples.AccountPointers.reportThroughPointers", "--certify", "-o"])
        .arg(&out)
        .current_dir(&root)
        .status()
        .expect("invoke compiler");
    assert!(status.success());
    let elf = std::fs::read(&out).unwrap();
    let _ = std::fs::remove_file(out);
    elf
}

/// `testPubkey tag` of the model's harness.
fn key(tag: u8) -> Address {
    let mut k = [0; 32];
    (k[0], k[24]) = (tag, 1);
    Address::new_from_array(k)
}

#[test]
fn accounts_are_reached_through_their_pointers() {
    let elf = compile();
    let (program, a, b) = (key(9), key(1), key(2));
    // Every padding between the program id and the pointers; `a` without data and with a length that needs padding.
    for a_len in [0, 8, 13] {
        for ix_len in 0..9 {
            let case = format!("a_len {a_len}, ix_len {ix_len}");
            let mut svm = LiteSVM::new();
            svm.add_program(program, &elf).expect("load program");
            let payer = Keypair::new();
            svm.airdrop(&payer.pubkey(), 10_000_000_000).unwrap();
            for (address, len) in [(a, a_len), (b, 27)] {
                let data = vec![0; len];
                let account = Account { lamports: 10_000_000, data, owner: program, ..Default::default() };
                svm.set_account(address, account).unwrap();
            }
            let metas = [a, b, a].map(|k| AccountMeta::new(k, false)).to_vec();
            let ix = Instruction { program_id: program, accounts: metas, data: vec![0; ix_len] };
            let message = Message::new(&[ix], Some(&payer.pubkey()));
            let tx = Transaction::new(&[&payer], message, svm.latest_blockhash());
            svm.send_transaction(tx).unwrap_or_else(|e| panic!("{case}: {:?}", e.err));
            let data = svm.get_account(&b).unwrap().data;
            let words: Vec<u64> =
                data[..24].chunks(8).map(|w| u64::from_le_bytes(w.try_into().unwrap())).collect();
            assert_eq!(words, [a_len as u64, 1, 2], "{case}");
        }
    }
}
