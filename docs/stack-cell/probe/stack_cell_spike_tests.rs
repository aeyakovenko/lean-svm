//! The fixture `Examples.StackCellSpike` of lean-svm: buffers taken from the stack cell (spike).
use litesvm::LiteSVM;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_message::Message;
use solana_signer::Signer;
use solana_transaction::Transaction;

#[test]
fn stack_cell_spike() {
    let so = std::fs::read(std::env::var("SPIKE_SO").unwrap()).unwrap();
    let id = Address::from([9u8; 32]);
    let system = Address::from([0u8; 32]);
    let mut svm = LiteSVM::new();
    svm.add_program(id, &so).unwrap();
    let (payer, from, payee) = (Keypair::new(), Keypair::new(), Keypair::new());
    svm.airdrop(&payer.pubkey(), 1_000_000_000).unwrap();
    svm.airdrop(&from.pubkey(), 1_000_000_000).unwrap();
    svm.airdrop(&payee.pubkey(), 1_000_000_000).unwrap();
    for tags in [&[0u8][..], &[1], &[1, 1], &[0, 1, 0], &[2]] {
        let ixs: Vec<Instruction> = tags
            .iter()
            .map(|&t| Instruction {
                program_id: id,
                accounts: vec![
                    AccountMeta::new_readonly(system, false),
                    AccountMeta::new(from.pubkey(), true),
                    AccountMeta::new(payee.pubkey(), false),
                ],
                data: vec![t],
            })
            .collect();
        svm.expire_blockhash();
        let msg = Message::new(&ixs, Some(&payer.pubkey()));
        let tx = Transaction::new(&[&payer, &from], msg, svm.latest_blockhash());
        let before = svm.get_balance(&payee.pubkey()).unwrap();
        let (res, meta) = match svm.send_transaction(tx) {
            Ok(m) => ("ok".to_string(), m),
            Err(f) => (format!("{:?}", f.err), f.meta),
        };
        let paid = svm.get_balance(&payee.pubkey()).unwrap() - before;
        println!("== tags {tags:?}: {res} cu={} paid={paid}", meta.compute_units_consumed);
        if tags.len() == 1 {
            for l in &meta.logs {
                println!("   {l}");
            }
        }
        match tags {
            [2] => assert!(res.contains("Custom(102)"), "{res}"),
            _ => assert_eq!(res, "ok"),
        }
        let transfers = if tags == [2] { 0 } else { tags.iter().filter(|&&t| t == 1).count() as u64 };
        assert_eq!(paid, 1000 * transfers);
    }
}
