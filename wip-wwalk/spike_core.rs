// cp to svm-runner/tests/; SPIKE_DIR holds core.so and quoter.so
use {
    litesvm::LiteSVM, solana_account::Account, solana_address::Address,
    solana_instruction::{account_meta::AccountMeta, Instruction}, solana_keypair::Keypair,
    solana_message::Message, solana_signer::Signer, solana_transaction::Transaction,
};
fn word(d: &[u8], at: usize) -> u64 { u64::from_le_bytes(d[at..at + 8].try_into().unwrap()) }
fn put_word(d: &mut [u8], at: usize, v: u64) { d[at..at + 8].copy_from_slice(&v.to_le_bytes()) }
const POS_SCALE: u64 = 1_000_000;
fn cdiv(a: u64, b: u64) -> u64 { ((a as u128 + b as u128 - 1) / b as u128) as u64 }
const MARK: u64 = 2_000_000;
/// The margin of `units` on a side of `contracts` contracts and `side` units.
fn margin(units: u64, contracts: u64, side: u64, bps: u64) -> u64 {
    let c = if side <= contracts { units } else { cdiv((units as u128 * contracts as u128) as u64, side) };
    let value = cdiv((c as u128 * MARK as u128) as u64, POS_SCALE);
    let extra = if side <= contracts || c == 0 { 0 } else { (c - 1) / 2_000_000 + 1 };
    if units == 0 { 0 } else { cdiv(value * bps, 10_000) + extra }
}
#[test]
fn spike_core() {
    let dir = std::env::var("SPIKE_DIR").unwrap();
    let elf = std::fs::read(format!("{dir}/core.so")).unwrap();
    let quoter_elf = std::fs::read(format!("{dir}/quoter.so")).unwrap();
    for k in [1usize, 2, 8] {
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
        let (mine, theirs, answers, sysvar) = (Address::new_from_array([1; 32]), Address::new_from_array([2; 32]),
            Address::new_from_array([3; 32]), Address::new_from_array([4; 32]));
        let (qty, big) = (3_000_000u64, 1_000_000_000u64);
        let mut taker = vec![0u8; 872];
        let mut maker = vec![0u8; 872];
        put_word(&mut taker, 0, 1_000_000_000);
        put_word(&mut maker, 0, 1_000_000_000);
        let mut market_data = vec![];
        for i in 0..k {
            // even markets close (the taker is short, the maker long), odd ones add to open positions;
            // every third one has its long side cut by a liquidation
            let closing = i % 2 == 0;
            let (lc, lu) = if i % 3 == 0 { (900_000_000u64, big) } else { (big, big) };
            let (sc, su) = (big, big);
            let (lk, sk) = (5_000 + i as u64, 7_000 + i as u64);
            let mut m = vec![0u8; 240];
            let words: [(usize, u64); 20] = [(0, 100 + i as u64), (8, lk), (16, lc), (24, lu), (32, sk), (40, sc),
                (48, su), (88, 500_000_000), (96, 100_000_000), (104, 50_000_000), (136, 4), (160, MARK), (168, 1000),
                (176, 500), (184, 1000), (200, 1), (208, 10), (216, 10_000_000_000), (224, 1000), (232, 1)];
            for (at, v) in words { put_word(&mut m, at, v) }
            market_data.push(m);
            // the taker is short when closing, long when adding; the maker is the other side
            for (t, long, unpaid) in [(&mut taker, !closing, 40_000u64), (&mut maker, closing, 70_000u64)] {
                let r = 40 + i * 104;
                let units = 5_000_000u64;
                let (c, side, kk) = if long { (lc, lu, lk) } else { (sc, su, sk) };
                t[r] = 1;
                put_word(t, r + 8, 100 + i as u64);
                t[r + 16..r + 48].copy_from_slice(markets[i].as_ref());
                put_word(t, r + if long { 48 } else { 56 }, units);
                put_word(t, r + 64, kk);
                put_word(t, r + 72, unpaid);
                let mm = margin(units, c, side, 500);
                put_word(t, r + 80, mm);
                put_word(t, r + 88, margin(units, c, side, 1000));
                put_word(t, r + 96, mm);
            }
        }
        put(mine, program, taker.clone());
        put(theirs, program, maker.clone());
        put(answers, quoter, vec![0; 72]);
        put(sysvar, program, vec![0; 8]);
        let mut metas = vec![AccountMeta::new(mine, false), AccountMeta::new(theirs, false),
            AccountMeta::new_readonly(quoter, false), AccountMeta::new(answers, false),
            AccountMeta::new_readonly(user.pubkey(), true), AccountMeta::new_readonly(sysvar, false)];
        for (i, a) in markets.iter().enumerate() {
            put(*a, program, market_data[i].clone());
            metas.push(AccountMeta::new(*a, false));
        }
        let data: Vec<u8> = (0..k).flat_map(|_| qty.to_le_bytes()).collect();
        let ix = Instruction { program_id: program, accounts: metas, data };
        let message = Message::new(&[ix], Some(&payer.pubkey()));
        let tx = Transaction::new(&[&payer, &user], message, svm.latest_blockhash());
        match svm.send_transaction(tx) {
            Ok(meta) => {
                println!("k={k}: {} CU", meta.compute_units_consumed);
                let after_t = svm.get_account(&mine).unwrap().data;
                let after_m = svm.get_account(&theirs).unwrap().data;
                for i in 0..k {
                    let after = svm.get_account(&markets[i]).unwrap().data;
                    let r = 40 + i * 104 + 48;
                    let words = |d: &[u8], at: usize, n: usize| (0..n).map(|j| word(d, at + 8 * j).to_string())
                        .collect::<Vec<_>>().join(" ");
                    println!("IN {k} {i} {MARK} {qty} {} {} {} {}", words(&market_data[i], 0, 30),
                        words(&taker, r, 7), words(&maker, r, 7), 0);
                    println!("OUT {k} {i} {} {} {}", words(&after, 0, 30), words(&after_t, r, 7),
                        words(&after_m, r, 7));
                }
                println!("CAP {k} {} {}", word(&after_t, 0), word(&after_m, 0));
            }
            Err(e) => panic!("k={k}: {:?} {:?}", e.err, e.meta.logs),
        }
    }
}
