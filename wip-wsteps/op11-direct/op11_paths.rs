// cp to svm-runner/tests/ ; OP11_SO is the certified program of Op11Direct.lean. One run per path.
use {
    litesvm::LiteSVM, solana_account::Account, solana_address::Address,
    solana_instruction::{account_meta::AccountMeta, Instruction}, solana_keypair::Keypair,
    solana_message::Message, solana_signer::Signer, solana_transaction::Transaction,
};
fn word(d: &[u8], at: usize) -> u64 { u64::from_le_bytes(d[at..at + 8].try_into().unwrap()) }
fn put_word(d: &mut [u8], at: usize, v: u64) { d[at..at + 8].copy_from_slice(&v.to_le_bytes()) }
const MARK: u64 = 2_000_000;
const BIG: u64 = 1_000_000_000;

/// A market's sides: (contracts, units) long and short, and the money it has for gains and owes.
#[derive(Clone, Copy)]
struct Mkt { long: (u64, u64), short: (u64, u64), owed: u64, cash: u64 }
const FULL: Mkt = Mkt { long: (BIG, BIG), short: (BIG, BIG), owed: 0, cash: 500_000_000 };
/// A position: market, side (1 long, 2 short), units, unpaid gain.
#[derive(Clone, Copy)]
struct Pos { market: usize, side: u8, units: u64, unpaid: u64 }

fn margin(m: &Mkt, p: &Pos, bps: u64) -> u64 {
    let (c, u) = if p.side == 1 { m.long } else { m.short };
    let held = if u <= c { p.units } else { (p.units as u128 * c as u128).div_ceil(u as u128) as u64 };
    let value = (held as u128 * MARK as u128).div_ceil(1_000_000) as u64;
    let extra = if u <= c || held == 0 { 0 } else { (held - 1) / 2_000_000 + 1 };
    (value * bps).div_ceil(10_000) + extra
}

/// One trade of `qty` in market 0; `flags` are "only reduces" of buyer and seller. Returns the CU and the accounts
/// afterwards (markets, buyer, seller), or the error.
fn run(markets: &[Mkt], holds: [&[Pos]; 2], capital: [u64; 2], qty: u64, flags: [u8; 2])
    -> Result<(u64, Vec<Vec<u8>>, Vec<u8>, Vec<u8>), String> {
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
    let keys: Vec<Address> = (0..markets.len()).map(|i| Address::new_from_array([100 + i as u8; 32])).collect();
    let mut dex = vec![0u8; 80];
    dex[0..4].copy_from_slice(b"PDEX");
    put(&mut svm, dex_key, dex);
    for (i, s) in markets.iter().enumerate() {
        let mut m = vec![0u8; 424];
        m[0..4].copy_from_slice(b"MKTP");
        put_word(&mut m, 8, 1 + i as u64);
        m[16..48].copy_from_slice(dex_key.as_ref());
        for (at, v) in [(208, 1000), (216, 500), (232, 10), (240, 100), (248, 10_000_000_000u64), (256, 100),
            (264, 1000), (280, MARK), (288, 459_648_000), (304, 5000), (312, 7000), (320, s.long.0),
            (328, s.short.0), (336, s.long.1), (344, s.short.1), (352, 2), (360, s.cash), (376, s.owed)] {
            put_word(&mut m, at, v)
        }
        put(&mut svm, keys[i], m);
    }
    for (side, (key, owner)) in [(a_key, &a_owner), (b_key, &b_owner)].into_iter().enumerate() {
        let mut p = vec![0u8; 904];
        p[0..4].copy_from_slice(b"PFLO");
        p[8..40].copy_from_slice(dex_key.as_ref());
        p[40..72].copy_from_slice(owner.pubkey().as_ref());
        put_word(&mut p, 104, capital[side]);
        let (mut mms, mut ims) = (0, 0);
        for (j, pos) in holds[side].iter().enumerate() {
            let r = 136 + j * 96;
            let (mm, im) = (margin(&markets[pos.market], pos, 500), margin(&markets[pos.market], pos, 1000));
            (mms, ims) = (mms + mm, ims + im);
            p[r] = 1;
            p[r + 1] = pos.side;
            put_word(&mut p, r + 8, 1 + pos.market as u64);
            p[r + 16..r + 48].copy_from_slice(keys[pos.market].as_ref());
            put_word(&mut p, r + 48, pos.units);
            put_word(&mut p, r + 56, if pos.side == 1 { 5000 } else { 7000 });
            put_word(&mut p, r + 64, pos.unpaid);
            put_word(&mut p, r + 72, mm);
            put_word(&mut p, r + 80, im);
            put_word(&mut p, r + 88, mm);
        }
        put_word(&mut p, 112, mms);
        put_word(&mut p, 120, mms);
        put_word(&mut p, 128, ims);
        put(&mut svm, key, p);
    }
    let mut metas = vec![AccountMeta::new_readonly(dex_key, false), AccountMeta::new(a_key, false),
        AccountMeta::new(b_key, false), AccountMeta::new_readonly(a_owner.pubkey(), true),
        AccountMeta::new_readonly(b_owner.pubkey(), true)];
    metas.extend(keys.iter().map(|k| AccountMeta::new(*k, false)));
    let mut data = vec![11u8, 0];
    for i in 0..markets.len() {
        let (f, q, price) = if i == 0 { (flags, qty, MARK) } else { ([0, 0], 0, 0) };
        data.extend(f);
        data.extend(q.to_le_bytes());
        data.extend(price.to_le_bytes());
    }
    let ix = Instruction { program_id: program, accounts: metas, data };
    let message = Message::new(&[ix], Some(&payer.pubkey()));
    let tx = Transaction::new(&[&payer, &a_owner, &b_owner], message, svm.latest_blockhash());
    let meta = svm.send_transaction(tx).map_err(|e| format!("{:?}", e.err))?;
    let data = |k: &Address| svm.get_account(k).unwrap().data;
    Ok((meta.compute_units_consumed, keys.iter().map(data).collect(), data(&a_key), data(&b_key)))
}

/// Side, units and unpaid gain of record `j`.
fn record(p: &[u8], j: usize) -> (u8, u8, u64) { let r = 136 + j * 96; (p[r], p[r + 1], word(p, r + 48)) }

#[test]
fn closing() {
    let a = [Pos { market: 0, side: 2, units: 5_000_000, unpaid: 0 }];
    let b = [Pos { market: 0, side: 1, units: 5_000_000, unpaid: 0 }];
    let (cu, m, pa, pb) = run(&[FULL], [&a, &b], [BIG, BIG], 3_000_000, [1, 1]).unwrap();
    println!("closing, part: {cu} CU");
    assert_eq!((word(&m[0], 320), word(&m[0], 328)), (BIG - 3_000_000, BIG - 3_000_000));
    assert_eq!((record(&pa, 0), record(&pb, 0)), ((1, 2, 2_000_000), (1, 1, 2_000_000)));
    let (cu, m, pa, pb) = run(&[FULL], [&a, &b], [BIG, BIG], 5_000_000, [1, 1]).unwrap();
    println!("closing, all: {cu} CU");
    assert_eq!(word(&m[0], 320), BIG - 5_000_000);
    assert!(pa[136..232].iter().all(|x| *x == 0) && pb[136..232].iter().all(|x| *x == 0));
    assert_eq!((word(&pa, 112), word(&pa, 128), word(&pb, 112), word(&pb, 128)), (0, 0, 0, 0));
}

#[test]
fn first_position_in_an_empty_market() {
    let empty = Mkt { long: (0, 0), short: (0, 0), owed: 0, cash: 0 };
    let (cu, m, pa, pb) = run(&[empty], [&[], &[]], [BIG, BIG], 3_000_000, [0, 0]).unwrap();
    println!("empty market: {cu} CU");
    for at in [320, 328, 336, 344] {
        assert_eq!(word(&m[0], at), 3_000_000);
    }
    assert_eq!((record(&pa, 0), record(&pb, 0)), ((1, 1, 3_000_000), (1, 2, 3_000_000)));
}

#[test]
fn cut_side() {
    // the long side of both markets was cut: 1.0e9 units stand for 0.9e9 contracts
    let cut = Mkt { long: (900_000_000, BIG), ..FULL };
    let a = [Pos { market: 0, side: 1, units: 5_000_000, unpaid: 0 },
        Pos { market: 1, side: 1, units: 5_000_000, unpaid: 0 }];
    let b = [Pos { market: 0, side: 2, units: 5_000_000, unpaid: 0 }];
    let (cu, m, pa, pb) = run(&[cut, cut], [&a, &b], [BIG, BIG], 3_000_000, [0, 0]).unwrap();
    println!("cut side, 2 markets: {cu} CU");
    assert_eq!((word(&m[0], 320), word(&m[0], 336)), (903_000_000, BIG + 3_333_333));
    assert_eq!((word(&pa, 184), word(&pb, 184)), (8_333_333, 8_000_000));
}

#[test]
fn credit_from_an_unpaid_gain() {
    let gains = |owed| Mkt { owed, ..FULL };
    let held = |unpaid| [Pos { market: 1, side: 1, units: 5_000_000, unpaid }];
    let other = [Pos { market: 1, side: 2, units: 5_000_000, unpaid: 0 }];
    // the buyer's own money is 706 000 short of the initial margins
    let capital = [400_000, BIG];
    let (cu, _, pa, _) =
        run(&[FULL, gains(800_000)], [&held(800_000), &other], capital, 3_000_000, [0, 0]).unwrap();
    println!("credit, 2 markets: {cu} CU");
    assert_eq!(record(&pa, 1), (1, 1, 3_000_000));
    let less = run(&[FULL, gains(600_000)], [&held(600_000), &other], capital, 3_000_000, [0, 0]);
    let none = run(&[FULL, gains(0)], [&held(0), &other], capital, 3_000_000, [0, 0]);
    assert_eq!(less.unwrap_err(), "InstructionError(0, Custom(107))");
    assert_eq!(none.unwrap_err(), "InstructionError(0, Custom(107))");
}
