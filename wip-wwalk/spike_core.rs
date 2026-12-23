// cp to svm-runner/tests/; SPIKE_DIR holds core.so and quoter.so
use {
    litesvm::LiteSVM, solana_account::Account, solana_address::Address,
    solana_instruction::{account_meta::AccountMeta, Instruction}, solana_keypair::Keypair,
    solana_message::Message, solana_signer::Signer, solana_transaction::Transaction,
};
fn word(d: &[u8], at: usize) -> u64 { u64::from_le_bytes(d[at..at + 8].try_into().unwrap()) }
fn put_word(d: &mut [u8], at: usize, v: u64) { d[at..at + 8].copy_from_slice(&v.to_le_bytes()) }
#[test]
fn spike_core() {
    let dir = std::env::var("SPIKE_DIR").unwrap();
    let elf = std::fs::read(format!("{dir}/core.so")).unwrap();
    let quoter_elf = std::fs::read(format!("{dir}/quoter.so")).unwrap();
    for (k, cap) in [(1usize, 1_000_000u64), (2, 1_000_000), (8, 1_000_000), (8, 1)] {
        let mut svm = LiteSVM::new();
        let program = Address::new_from_array([7; 32]);
        let quoter = Address::new_from_array([8; 32]);
        svm.add_program(program, &elf).unwrap();
        svm.add_program(quoter, &quoter_elf).unwrap();
        let payer = Keypair::new();
        let user = Keypair::new();
        svm.airdrop(&payer.pubkey(), 10_000_000_000).unwrap();
        let mut put = |key: Address, owner: Address, data: Vec<u8>| {
            svm.set_account(key, Account { lamports: 100_000_000, data, owner, executable: false, rent_epoch: 0 })
                .unwrap();
        };
        let markets: Vec<Address> = (0..k).map(|i| Address::new_from_array([100 + i as u8; 32])).collect();
        let (mine, theirs, answers) = (Address::new_from_array([1; 32]), Address::new_from_array([2; 32]),
            Address::new_from_array([3; 32]));
        let mut portfolio = vec![0u8; 872];
        put_word(&mut portfolio, 0, cap);
        put(mine, program, portfolio.clone());
        put_word(&mut portfolio, 0, 1_000_000);
        put(theirs, program, portfolio);
        put(answers, quoter, vec![0; 72]);
        let mut metas = vec![AccountMeta::new(mine, false), AccountMeta::new(theirs, false),
            AccountMeta::new_readonly(quoter, false), AccountMeta::new(answers, false),
            AccountMeta::new_readonly(user.pubkey(), true)];
        for (i, a) in markets.iter().enumerate() {
            let mut data = vec![0u8; 240];
            put_word(&mut data, 0, 100 + i as u64);
            // terms: mark, imBps, mmBps, minMargin, lendBps, active, feeBps, maxContracts, maxMoveBps, premium
            for (j, v) in [1000u64, 1000, 500, 0, 0, 1, 10, 1_000_000_000, 1000, 0].iter().enumerate() {
                put_word(&mut data, 160 + 8 * j, *v);
            }
            put(*a, program, data);
            metas.push(AccountMeta::new(*a, false));
        }
        let data: Vec<u8> = (0..k).flat_map(|_| 3u64.to_le_bytes()).collect();
        let ix = Instruction { program_id: program, accounts: metas, data };
        let message = Message::new(&[ix], Some(&payer.pubkey()));
        let tx = Transaction::new(&[&payer, &user], message, svm.latest_blockhash());
        match svm.send_transaction(tx) {
            Ok(meta) => {
                println!("k={k} cap={cap}: {} CU", meta.compute_units_consumed);
                let a = svm.get_account(&mine).unwrap().data;
                let b = svm.get_account(&theirs).unwrap().data;
                for (name, t) in [("taker", &a), ("maker", &b)] {
                    let r: Vec<u64> = (0..7).map(|j| word(t, 40 + 48 + 8 * j)).collect();
                    println!("  {name}: cap {} used {} id {} position {:?}", word(t, 0), t[40], word(t, 48), r);
                }
                assert!(cap > 1);
                for i in 0..k {
                    let r = 40 + i * 104;
                    assert_eq!((a[r], word(&a, r + 8), word(&a, r + 56)), (1, 100 + i as u64, 0));
                    assert_eq!((b[r], word(&b, r + 8), word(&b, r + 48)), (1, 100 + i as u64, 0));
                    assert_eq!((word(&a, r + 48), word(&b, r + 56)), (3, 3));
                }
            }
            Err(e) => {
                println!("k={k} cap={cap}: {:?}", e.err);
                assert!(cap == 1, "{:?}", e.meta.logs);
            }
        }
    }
}
