// cp to svm-runner/tests/ ; OP11_SO is the certified program
use {
    litesvm::LiteSVM, solana_account::Account, solana_address::Address,
    solana_instruction::{account_meta::AccountMeta, Instruction}, solana_keypair::Keypair,
    solana_message::Message, solana_signer::Signer, solana_transaction::Transaction,
};
fn word(d: &[u8], at: usize) -> u64 { u64::from_le_bytes(d[at..at + 8].try_into().unwrap()) }
fn put_word(d: &mut [u8], at: usize, v: u64) { d[at..at + 8].copy_from_slice(&v.to_le_bytes()) }
const MARK: u64 = 2_000_000;
const UNITS: u64 = 5_000_000;
const BIG: u64 = 1_000_000_000;
const QTY: u64 = 3_000_000;

/// `held`: both already hold a position in the traded market (otherwise both get a new record).
fn run(k: usize, held: bool) {
    let elf = std::fs::read(std::env::var("OP11_SO").unwrap()).unwrap();
    let mut svm = LiteSVM::new();
    let program = Address::new_from_array([7; 32]);
    svm.add_program(program, &elf).unwrap();
    let (payer, a_owner, b_owner) = (Keypair::new(), Keypair::new(), Keypair::new());
    svm.airdrop(&payer.pubkey(), 10_000_000_000).unwrap();
    let put = |svm: &mut LiteSVM, key: Address, data: Vec<u8>| {
        svm.set_account(key, Account { lamports: 100_000_000, data, owner: program, executable: false,
            rent_epoch: 0 }).unwrap();
    };
    let (dex_key, a_key, b_key) = (Address::new_from_array([1; 32]), Address::new_from_array([2; 32]),
        Address::new_from_array([3; 32]));
    let markets: Vec<Address> = (0..k).map(|i| Address::new_from_array([100 + i as u8; 32])).collect();
    let mut dex = vec![0u8; 80];
    dex[0..4].copy_from_slice(b"PDEX");
    put(&mut svm, dex_key, dex);
    for (i, key) in markets.iter().enumerate() {
        let mut m = vec![0u8; 424];
        m[0..4].copy_from_slice(b"MKTP");
        put_word(&mut m, 8, 1 + i as u64);
        m[16..48].copy_from_slice(dex_key.as_ref());
        for (at, v) in [(208, 1000), (216, 500), (232, 10), (240, 100), (248, 10_000_000_000u64), (256, 100),
            (264, 1000), (280, MARK), (288, 459_648_000), (296, 0), (304, 5000), (312, 7000), (320, BIG), (328, BIG), (336, BIG),
            (344, BIG), (352, 2), (360, 500_000_000), (368, 100_000_000)] {
            put_word(&mut m, at, v)
        }
        put(&mut svm, *key, m);
    }
    let mm = UNITS * MARK / 1_000_000 * 500 / 10_000;
    let im = 2 * mm;
    let records = if held { k } else { k - 1 };
    for (key, owner, long) in [(a_key, &a_owner, true), (b_key, &b_owner, false)] {
        let mut p = vec![0u8; 904];
        p[0..4].copy_from_slice(b"PFLO");
        p[8..40].copy_from_slice(dex_key.as_ref());
        p[40..72].copy_from_slice(owner.pubkey().as_ref());
        put_word(&mut p, 104, BIG);
        put_word(&mut p, 112, records as u64 * mm);
        put_word(&mut p, 120, records as u64 * mm);
        put_word(&mut p, 128, records as u64 * im);
        // market 0 is the traded one
        for (j, i) in (if held { 0..k } else { 1..k }).enumerate() {
            let r = 136 + j * 96;
            p[r] = 1;
            p[r + 1] = if long { 1 } else { 2 };
            put_word(&mut p, r + 8, 1 + i as u64);
            p[r + 16..r + 48].copy_from_slice(markets[i].as_ref());
            put_word(&mut p, r + 48, UNITS);
            put_word(&mut p, r + 56, if long { 5000 } else { 7000 });
            put_word(&mut p, r + 72, mm);
            put_word(&mut p, r + 80, im);
            put_word(&mut p, r + 88, mm);
        }
        put(&mut svm, key, p);
    }
    let mut metas = vec![AccountMeta::new_readonly(dex_key, false), AccountMeta::new(a_key, false),
        AccountMeta::new(b_key, false), AccountMeta::new_readonly(a_owner.pubkey(), true),
        AccountMeta::new_readonly(b_owner.pubkey(), true)];
    for key in &markets {
        metas.push(AccountMeta::new(*key, false));
    }
    // one leg per passed market; quantity 0: only looked at
    let mut data = vec![11u8, 0];
    for i in 0..k {
        let (qty, price) = if i == 0 { (QTY, MARK + MARK / 200) } else { (0, 0) };
        data.extend([0u8, 0]);
        data.extend(qty.to_le_bytes());
        data.extend(price.to_le_bytes());
    }
    let ix = Instruction { program_id: program, accounts: metas, data };
    let message = Message::new(&[ix], Some(&payer.pubkey()));
    let tx = Transaction::new(&[&payer, &a_owner, &b_owner], message, svm.latest_blockhash());
    let meta = svm.send_transaction(tx).unwrap_or_else(|e| panic!("k={k}: {:?} {:?}", e.err, e.meta.logs));
    println!("k={k} held={held}: {} CU", meta.compute_units_consumed);
    let units = if held { UNITS + QTY } else { QTY };
    let after_m = svm.get_account(&markets[0]).unwrap().data;
    assert_eq!(word(&after_m, 320), BIG + QTY);
    assert_eq!(word(&after_m, 328), BIG + QTY);
    let slot = 136 + if held { 0 } else { (k - 1) * 96 };
    for (key, side) in [(a_key, 1u8), (b_key, 2u8)] {
        let p = svm.get_account(&key).unwrap().data;
        assert_eq!((p[slot], p[slot + 1]), (1, side));
        assert_eq!(word(&p, slot + 48), units);
        assert_eq!(word(&p, 112), word(&p, 120));
        assert!(word(&p, 104) < BIG);
    }
}

#[test]
fn op11_direct() {
    for k in [1usize, 2, 8] {
        run(k, true);
        run(k, false);
    }
}
