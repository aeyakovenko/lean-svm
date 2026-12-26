//! lean-svm#173: calls with six, seven and nine argument words, certified and run on the VM.
use litesvm::LiteSVM;
use solana_account::Account;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_message::Message;
use solana_signer::Signer;
use solana_transaction::Transaction;
use std::{path::PathBuf, process::Command};

fn compile() -> Vec<u8> {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("..");
    let out = std::env::temp_dir().join(format!("call_seven_{}.so", std::process::id()));
    assert!(Command::new("lake")
        .args(["build", "Examples.CallSeven"])
        .current_dir(&root)
        .status()
        .expect("run lake")
        .success());
    let status = Command::new("lake")
        .args(["exe", "lean-svm", "build", "Examples.CallSeven", "Examples.CallSeven.entry", "-o"])
        .args([out.to_str().unwrap(), "--certify"])
        .current_dir(&root)
        .status()
        .expect("invoke compiler");
    assert!(status.success(), "CallSeven must certify");
    std::fs::read(out).unwrap()
}

fn mix(mul: u64, words: &[u64]) -> u64 {
    words.iter().fold(0, |acc, w| acc.wrapping_mul(mul).wrapping_add(*w))
}

#[test]
fn argument_words_arrive_in_order_and_a_packed_call_can_fail() {
    let elf = compile();
    let mut svm = LiteSVM::new();
    let program = Address::new_unique();
    svm.add_program(program, &elf).expect("load certified sBPF v3");
    let payer = Keypair::new();
    svm.airdrop(&payer.pubkey(), 10_000_000_000).unwrap();
    let output = Address::new_unique();
    svm.set_account(output, Account {
        lamports: 10_000_000,
        data: vec![0; 32],
        owner: program,
        ..Default::default()
    })
    .unwrap();
    let w: [u64; 7] = [0x0101, 0x2002, 0x30003, 0x400004, 0x5000005, 0x60000006, 0x700000007];
    let ix = Instruction {
        program_id: program,
        accounts: vec![AccountMeta::new(output, false)],
        data: w.iter().flat_map(|w| w.to_le_bytes()).collect(),
    };
    let message = Message::new(&[ix], Some(&payer.pubkey()));
    svm.send_transaction(Transaction::new(&[&payer], message, svm.latest_blockhash()))
        .expect("the program succeeds");
    let data = svm.get_account(&output).unwrap().data;
    let read = |at: usize| u64::from_le_bytes(data[at..at + 8].try_into().unwrap());
    assert_eq!(read(0), mix(31, &w[..6]).wrapping_add(w[0]));
    assert_eq!(read(8), mix(37, &w).wrapping_add(w[6]));
    assert_eq!(read(16), mix(41, &[w[6], w[5], w[4], w[3], w[2], w[1]]).wrapping_add(w[0]));
    let nine = [w[6], w[5], w[4], w[3], w[2], w[1], w[0], w[6], w[0]];
    assert_eq!(read(24), mix(43, &nine).wrapping_add(w[0]));

    // The nine-argument helper refuses: its error word is the program's error.
    let mut bad = w;
    bad[0] = 1;
    let ix = Instruction {
        program_id: program,
        accounts: vec![AccountMeta::new(output, false)],
        data: bad.iter().flat_map(|w| w.to_le_bytes()).collect(),
    };
    let message = Message::new(&[ix], Some(&payer.pubkey()));
    let failed = svm
        .send_transaction(Transaction::new(&[&payer], message, svm.latest_blockhash()))
        .expect_err("the helper refuses");
    assert!(format!("{:?}", failed.err).contains("Custom(11)"), "{:?}", failed.err);
}
