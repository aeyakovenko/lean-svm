//! Does a caller read what its callee left in r1..r5 (sBPF v3)? Runs the ELF of `Ret2.lean`.
use litesvm::LiteSVM;
use solana_address::Address;
use solana_instruction::Instruction;
use solana_keypair::Keypair;
use solana_message::Message;
use solana_signer::Signer;
use solana_transaction::Transaction;

#[test]
fn ret2() {
    let so = std::fs::read(std::env::var("RET2_SO").unwrap()).unwrap();
    let id = Address::from([11u8; 32]);
    let mut svm = LiteSVM::new();
    svm.add_program(id, &so).unwrap();
    let payer = Keypair::new();
    svm.airdrop(&payer.pubkey(), 1_000_000_000).unwrap();
    let msg = Message::new(&[Instruction { program_id: id, accounts: vec![], data: vec![] }], Some(&payer.pubkey()));
    let tx = Transaction::new(&[&payer], msg, svm.latest_blockhash());
    let meta = svm.send_transaction(tx).expect("the caller read what the callee left");
    println!("== ret2 ok cu={}", meta.compute_units_consumed);
}
