//! What the VM does with the stack region above the call frames (scratch probe, sBPF v3).
use litesvm::LiteSVM;
use solana_address::Address;
use solana_instruction::Instruction;
use solana_keypair::Keypair;
use solana_message::Message;
use solana_signer::Signer;
use solana_transaction::Transaction;

#[test]
fn stack_region() {
    let so = std::fs::read(std::env::var("STACK_SO").unwrap()).unwrap();
    let id = Address::from([7u8; 32]);
    let budget = Address::from_str_const("ComputeBudget111111111111111111111111111111");
    let mut svm = LiteSVM::new();
    svm.add_program(id, &so).unwrap();
    let payer = Keypair::new();
    svm.airdrop(&payer.pubkey(), 1_000_000_000).unwrap();
    let mut run = |name: &str, modes: &[u8]| {
        let mut data = vec![2u8];
        data.extend_from_slice(&1_400_000u32.to_le_bytes());
        let mut ixs = vec![Instruction { program_id: budget, accounts: vec![], data }];
        for &m in modes {
            let accounts = if m == 6 { vec![solana_instruction::AccountMeta::new_readonly(id, false)] } else { vec![] };
            ixs.push(Instruction { program_id: id, accounts, data: vec![m, 0, 0, 0, 0, 0, 0, 0] });
        }
        svm.expire_blockhash();
        let msg = Message::new(&ixs, Some(&payer.pubkey()));
        let tx = Transaction::new(&[&payer], msg, svm.latest_blockhash());
        let (res, meta) = match svm.send_transaction(tx) {
            Ok(m) => ("ok".to_string(), m),
            Err(f) => (format!("{:?}", f.err), f.meta),
        };
        println!("== {name} {modes:?}: {res} cu={}", meta.compute_units_consumed);
        for l in &meta.logs {
            if !l.starts_with("Program Comp") {
                println!("   {l}");
            }
        }
    };
    run("full, then full again in the same transaction", &[0, 0]);
    run("full again, next transaction", &[0]);
    run("depth 63", &[1]);
    run("depth 64", &[2]);
    run("store crossing the top", &[3]);
    run("load below the bottom", &[4]);
    run("control: the scan sees a dirty word", &[5]);
    run("CPI into itself", &[6]);
    run("one byte at the top address", &[7]);
}
