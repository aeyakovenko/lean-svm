// cp to svm-runner/tests/ ; TAKEOVER_SO is the certified program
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

/// The loser is long in `k` markets with no free money; the lock of market 0 is half full. The taker is long in the
/// other markets and holds nothing in market 0.
fn run(k: usize, asks: u64, full_lock: bool) -> Result<(u64, u64), String> {
    let elf = std::fs::read(std::env::var("TAKEOVER_SO").unwrap()).unwrap();
    let mut svm = LiteSVM::new();
    let program = Address::new_from_array([7; 32]);
    svm.add_program(program, &elf).unwrap();
    let (payer, taker_owner, loser_owner) = (Keypair::new(), Keypair::new(), Keypair::new());
    svm.airdrop(&payer.pubkey(), 10_000_000_000).unwrap();
    let put = |svm: &mut LiteSVM, key: Address, data: Vec<u8>| {
        svm.set_account(key, Account { lamports: 100_000_000, data, owner: program, executable: false,
            rent_epoch: 0 }).unwrap();
    };
    let (dex_key, t_key, l_key) = (Address::new_from_array([1; 32]), Address::new_from_array([2; 32]),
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
        for (at, v) in [(208, 1000), (216, 500), (224, 50), (232, 10), (240, 100), (248, 10_000_000_000u64), (256, 100),
            (264, 1000), (280, MARK), (288, 459_648_000), (296, 0), (304, 5000), (312, 7000), (320, BIG), (328, BIG), (336, BIG),
            (344, BIG), (352, 2), (360, 500_000_000), (368, 100_000_000)] {
            put_word(&mut m, at, v)
        }
        put(&mut svm, *key, m);
    }
    let mm = UNITS * MARK / 1_000_000 * 500 / 10_000;
    let im = 2 * mm;
    let locks = |i: usize| if i == 0 && !full_lock { mm / 2 } else { mm };
    for (key, owner, loser) in [(t_key, &taker_owner, false), (l_key, &loser_owner, true)] {
        let held: Vec<usize> = (if loser { 0 } else { 1 }..k).collect();
        let mut p = vec![0u8; 904];
        p[0..4].copy_from_slice(b"PFLO");
        p[8..40].copy_from_slice(dex_key.as_ref());
        p[40..72].copy_from_slice(owner.pubkey().as_ref());
        put_word(&mut p, 104, if loser { 0 } else { BIG });
        put_word(&mut p, 112, held.iter().map(|&i| if loser { locks(i) } else { mm }).sum());
        put_word(&mut p, 120, held.len() as u64 * mm);
        put_word(&mut p, 128, held.len() as u64 * im);
        for (j, &i) in held.iter().enumerate() {
            let r = 136 + j * 96;
            p[r] = 1;
            p[r + 1] = 1;
            put_word(&mut p, r + 8, 1 + i as u64);
            p[r + 16..r + 48].copy_from_slice(markets[i].as_ref());
            put_word(&mut p, r + 48, UNITS);
            put_word(&mut p, r + 56, 5000);
            put_word(&mut p, r + 72, mm);
            put_word(&mut p, r + 80, im);
            put_word(&mut p, r + 88, if loser { locks(i) } else { mm });
        }
        put(&mut svm, key, p);
    }
    let mut metas = vec![AccountMeta::new_readonly(dex_key, false), AccountMeta::new(t_key, false),
        AccountMeta::new(l_key, false), AccountMeta::new_readonly(taker_owner.pubkey(), true)];
    for key in &markets {
        metas.push(AccountMeta::new(*key, false));
    }
    let mut data = vec![12u8, 1];
    for i in 0..k {
        data.extend([(i == 0) as u8, 0]);
        data.extend((if i == 0 { asks } else { 0 }).to_le_bytes());
        data.extend([0u8; 8]);
    }
    let ix = Instruction { program_id: program, accounts: metas, data };
    let message = Message::new(&[ix], Some(&payer.pubkey()));
    let tx = Transaction::new(&[&payer, &taker_owner], message, svm.latest_blockhash());
    let meta = svm.send_transaction(tx).map_err(|e| format!("{:?} {:?}", e.err, e.meta.logs))?;
    let l = svm.get_account(&l_key).unwrap().data;
    let t = svm.get_account(&t_key).unwrap().data;
    let m = svm.get_account(&markets[0]).unwrap().data;
    let slot = 136 + (k - 1) * 96;
    let qty = word(&t, slot + 48);
    assert_eq!((t[slot], t[slot + 1]), (1, 1));
    assert_eq!(word(&l, 136 + 48) + qty, UNITS, "the contracts went from the loser to the taker");
    assert_eq!(word(&m, 320), BIG, "a takeover does not change the open interest");
    // fee out of the loser's lock into the taker's money; nothing appears or vanishes
    let money = |p: &[u8]| word(p, 104) + word(p, 112);
    assert_eq!(money(&t) + money(&l), BIG + (k as u64 - 1) * mm * 2 + mm / 2);
    assert!(word(&l, 136 + 88) >= word(&l, 136 + 72), "the loser's lock is full again");
    Ok((qty, meta.compute_units_consumed))
}

#[test]
fn takeover_direct() {
    for k in [1usize, 2, 8] {
        let (qty, cu) = run(k, 0, false).unwrap_or_else(|e| panic!("k={k}: {e}"));
        println!("k={k}: taken {qty}, {cu} CU");
        assert!(run(k, 0, true).is_err(), "a position with a full lock cannot be taken");
    }
}
