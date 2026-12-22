//! Runs the lean-svm#191 spike ELFs (`build/spike/*.so`, built from `LeanSVM/Verify/StepSpike.lean`)
//! and checks which calls were made and what changed.
use {
    litesvm::{types::TransactionMetadata, LiteSVM},
    solana_account::Account,
    solana_address::Address,
    solana_instruction::{account_meta::AccountMeta, Instruction},
    solana_keypair::Keypair,
    solana_message::Message,
    solana_signer::Signer,
    solana_transaction::Transaction,
    std::path::PathBuf,
};

const TAG: u32 = 0x6477_6172;

fn so(name: &str) -> Vec<u8> {
    let p = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../build/spike").join(name);
    std::fs::read(&p).unwrap_or_else(|e| panic!("{}: {e}", p.display()))
}

struct World {
    svm: LiteSVM,
    payer: Keypair,
    prog: Address,
    callee: Address,
    state: Address,
    boxed: Address,
    auth: Address,
}

fn world(handler: &str) -> World {
    let mut svm = LiteSVM::new();
    let payer = Keypair::new();
    svm.airdrop(&payer.pubkey(), 1_000_000_000).unwrap();
    let (prog, callee) = (Address::new_unique(), Address::new_unique());
    svm.add_program(prog, &so(handler)).unwrap();
    svm.add_program(callee, &so("calleeEntry.so")).unwrap();
    let (auth, bump) = Address::find_program_address(&[&TAG.to_le_bytes()], &prog);
    let (state, boxed) = (Address::new_unique(), Address::new_unique());
    let mut s = vec![0u8; 56];
    s[16..48].copy_from_slice(callee.as_ref());
    s[48] = bump;
    let set = |svm: &mut LiteSVM, k, data, owner| {
        svm.set_account(k, Account { lamports: 10_000_000, data, owner, executable: false, rent_epoch: 0 })
            .unwrap()
    };
    set(&mut svm, state, s, prog);
    set(&mut svm, boxed, vec![0u8; 8], callee);
    World { svm, payer, prog, callee, state, boxed, auth }
}

fn word(w: &World, k: &Address) -> u64 {
    u64::from_le_bytes(w.svm.get_account(k).unwrap().data[0..8].try_into().unwrap())
}

fn run(w: &mut World, a: u64, b: u64, state_writable: bool) -> Result<TransactionMetadata, String> {
    let state = if state_writable {
        AccountMeta::new(w.state, false)
    } else {
        AccountMeta::new_readonly(w.state, false)
    };
    let metas = vec![
        state,
        AccountMeta::new(w.boxed, false),
        AccountMeta::new_readonly(w.callee, false),
        AccountMeta::new_readonly(w.auth, false),
    ];
    send(w, metas, a, b)
}

fn send(w: &mut World, metas: Vec<AccountMeta>, a: u64, b: u64) -> Result<TransactionMetadata, String> {
    let mut data = a.to_le_bytes().to_vec();
    data.extend_from_slice(&b.to_le_bytes());
    let ix = Instruction { program_id: w.prog, accounts: metas, data };
    let msg = Message::new(&[ix], Some(&w.payer.pubkey()));
    let tx = Transaction::new(&[&w.payer], msg, w.svm.latest_blockhash());
    let out = w.svm.send_transaction(tx).map_err(|e| format!("{:?} {:?}", e.err, e.meta.logs));
    w.svm.expire_blockhash();
    out
}

/// Each call made: (instruction data, number of accounts).
fn calls(m: &TransactionMetadata) -> Vec<(u64, u64, usize)> {
    m.inner_instructions
        .iter()
        .flatten()
        .map(|i| {
            let d = &i.instruction.data;
            (
                u64::from_le_bytes(d[0..8].try_into().unwrap()),
                u64::from_le_bytes(d[8..16].try_into().unwrap()),
                i.instruction.accounts.len(),
            )
        })
        .collect()
}

/// Handler A in either stack layout: an optional call, then an optional signed call.
fn check_a(handler: &str) {
    let mut w = world(handler);
    let both = run(&mut w, 5, 5, true).expect("both calls");
    assert_eq!(calls(&both), vec![(0, 5, 2), (1, 5, 2)]);
    assert_eq!((word(&w, &w.boxed), word(&w, &w.state)), (10, 5));
    println!("{handler}: both calls, write: {} CU", both.compute_units_consumed);

    let mut w = world(handler);
    let none = run(&mut w, 0, 0, true).expect("no calls");
    assert_eq!(calls(&none), vec![]);
    assert_eq!((word(&w, &w.boxed), word(&w, &w.state)), (0, 0));
    println!("{handler}: no calls: {} CU", none.compute_units_consumed);

    let mut w = world(handler);
    let ro = run(&mut w, 5, 5, false).expect("state read-only");
    assert_eq!(calls(&ro), vec![(0, 5, 2), (1, 5, 2)]);
    assert_eq!((word(&w, &w.boxed), word(&w, &w.state)), (10, 0));
    println!("{handler}: both calls, no write: {} CU", ro.compute_units_consumed);

    // A refusal after the first call undoes it.
    let mut w = world(handler);
    let err = run(&mut w, 5, 6, true).unwrap_err();
    assert!(err.contains("InvalidArgument"), "{err}");
    assert_eq!((word(&w, &w.boxed), word(&w, &w.state)), (0, 0));
}

#[test]
fn handler_a_shared_buffer() {
    check_a("entryA.so");
}

#[test]
fn handler_a_noinline_frames() {
    check_a("entryN.so");
}

#[test]
fn handler_b_three_optional_calls() {
    let cases: [(u64, u64, Vec<(u64, u64, usize)>); 4] = [
        (0, 0, vec![]),
        (1, 1, vec![(0, 1, 1), (0, 1, 2)]),
        (2, 1, vec![(0, 2, 1), (0, 1, 2), (0, 7, 3)]),
        (3, 0, vec![(0, 3, 1), (0, 7, 3)]),
    ];
    for (x, y, want) in cases {
        let mut w = world("entryB3.so");
        let m = run(&mut w, x, y, true).expect("handler B");
        assert_eq!(calls(&m), want, "x={x} y={y}");
        assert_eq!(word(&w, &w.boxed), want.iter().map(|c| c.1).sum::<u64>());
        println!("entryB3 x={x} y={y}: {} calls, {} CU", want.len(), m.compute_units_consumed);
    }
}

fn word_at(w: &World, k: &Address, off: usize) -> u64 {
    u64::from_le_bytes(w.svm.get_account(k).unwrap().data[off..off + 8].try_into().unwrap())
}

#[test]
fn choose_three_cases() {
    // (kind, target writable) -> outcome
    for (kind, target_writable) in [(0, true), (1, true), (2, false), (0, false), (3, true)] {
        let mut w = world("entryC.so");
        let target = Address::new_unique();
        w.svm
            .set_account(target, Account {
                lamports: 10_000_000,
                data: vec![1u8; 16],
                owner: w.prog,
                executable: false,
                rent_epoch: 0,
            })
            .unwrap();
        let t = if target_writable { AccountMeta::new(target, false) } else { AccountMeta::new_readonly(target, false) };
        let metas = vec![
            AccountMeta::new(w.state, false),
            AccountMeta::new(w.boxed, false),
            AccountMeta::new_readonly(w.callee, false),
            AccountMeta::new_readonly(w.auth, false),
            t,
        ];
        let out = send(&mut w, metas, kind, 7);
        let old = u64::from_le_bytes([1u8; 8]);
        let got = (
            word_at(&w, &w.state, 0),
            word_at(&w, &w.state, 8),
            word_at(&w, &target, 0),
            word_at(&w, &target, 8),
            word(&w, &w.boxed),
        );
        match (kind, target_writable) {
            (0, true) => assert_eq!(got, (7, 0, 7, 0, 0)),
            (1, true) => assert_eq!(got, (0, 0, old, 7, 7)),
            (2, false) => assert_eq!(got, (0, 7, old, old, 0)),
            _ => {
                assert!(out.is_err());
                assert_eq!(got, (0, 0, old, old, 0));
            }
        }
        match out {
            Ok(m) => println!("entryC kind {kind}: {} calls, {} CU", calls(&m).len(), m.compute_units_consumed),
            Err(e) => println!("entryC kind {kind}, target writable {target_writable}: {e}"),
        }
    }
}

/// The keys each call was given, in order.
fn call_keys(m: &TransactionMetadata, metas: &[AccountMeta], w: &World) -> Vec<Vec<Address>> {
    // message account order, rebuilt the way `send` builds it
    let ix = Instruction { program_id: w.prog, accounts: metas.to_vec(), data: vec![0; 16] };
    let keys = Message::new(&[ix], Some(&w.payer.pubkey())).account_keys;
    m.inner_instructions
        .iter()
        .flatten()
        .map(|i| i.instruction.accounts.iter().map(|&a| keys[a as usize]).collect())
        .collect()
}

/// 13 parsed accounts, then `n` trailing ones. Account 2 is the box, 10 the signing address, 11 the callee.
fn vault_metas(w: &World, n: usize) -> Vec<AccountMeta> {
    let mut metas: Vec<AccountMeta> = (0..13).map(|_| AccountMeta::new(Address::new_unique(), false)).collect();
    metas[0] = AccountMeta::new(w.state, false);
    metas[2] = AccountMeta::new(w.boxed, false);
    metas[10] = AccountMeta::new_readonly(w.auth, false);
    metas[11] = AccountMeta::new_readonly(w.callee, false);
    metas.extend((0..n).map(|_| AccountMeta::new_readonly(Address::new_unique(), false)));
    metas
}

#[test]
fn two_large_calls_and_forwarding() {
    for n in [0usize, 1, 5, 16] {
        let mut w = world("entryV.so");
        let metas = vault_metas(&w, n);
        let m = send(&mut w, metas.clone(), 5, 0).expect("entryV");
        assert_eq!(calls(&m), vec![(0, 5, 9 + n), (0, 5, 7)]);
        let got = call_keys(&m, &metas, &w);
        let want: Vec<Address> = (2..11).chain(13..13 + n).map(|i| metas[i].pubkey).collect();
        assert_eq!(got[0], want, "first call, n={n}");
        assert_eq!((word(&w, &w.boxed), word(&w, &w.state)), (10, 5));
        println!("entryV {n} trailing: {} CU", m.compute_units_consumed);
    }
    let mut w = world("entryV.so");
    let metas = vault_metas(&w, 17);
    let err = send(&mut w, metas, 5, 0).unwrap_err();
    assert!(err.contains("InvalidArgument"), "{err}");

    let mut w = world("entryW.so");
    let metas = vault_metas(&w, 0);
    let m = send(&mut w, metas, 5, 0).expect("entryW");
    assert_eq!(calls(&m), vec![(0, 5, 25), (0, 5, 7)]);
    println!("entryW (25 + 7 accounts): {} CU", m.compute_units_consumed);
}

#[test]
fn forwarding_alone() {
    for (handler, most) in [("entryR2.so", 2usize), ("entryR4.so", 4), ("entryR8.so", 8), ("entryR.so", 16)] {
        for n in [0, 1, most] {
            let mut w = world(handler);
            let mut metas = vec![
                AccountMeta::new(w.state, false),
                AccountMeta::new(w.boxed, false),
                AccountMeta::new_readonly(w.callee, false),
                AccountMeta::new_readonly(w.auth, false),
            ];
            metas.extend((0..n).map(|_| AccountMeta::new_readonly(Address::new_unique(), false)));
            let m = send(&mut w, metas.clone(), 5, 0).unwrap_or_else(|e| panic!("{handler} n={n}: {e}"));
            let want: Vec<Address> = [1].into_iter().chain(4..4 + n).map(|i| metas[i].pubkey).collect();
            assert_eq!(call_keys(&m, &metas, &w), vec![want], "{handler} n={n}");
            println!("{handler} {n} trailing: {} CU", m.compute_units_consumed);
        }
    }
}

#[test]
fn plain_if_and_require_after_call() {
    for (x, y, want) in [(5, 3, Some((5, 0))), (5, 0, Some((5, 5))), (3, 3, Some((0, 3))), (2, 3, None)] {
        let mut w = world("entryI.so");
        let out = run(&mut w, x, y, true);
        match want {
            Some((a, b)) => {
                let m = out.expect("entryI");
                assert_eq!((word_at(&w, &w.state, 0), word_at(&w, &w.state, 8)), (a, b), "x={x} y={y}");
                println!("entryI x={x} y={y}: {} CU", m.compute_units_consumed);
            }
            None => {
                assert!(out.unwrap_err().contains("InvalidArgument"));
                assert_eq!(word(&w, &w.boxed), 0);
            }
        }
    }
}

#[test]
fn key_and_number_signer_seeds() {
    let mut w = world("entryS.so");
    let num: u64 = 42;
    let (auth, bump) = Address::find_program_address(
        &[&TAG.to_le_bytes(), w.state.as_ref(), &num.to_le_bytes()],
        &w.prog,
    );
    let mut acc = w.svm.get_account(&w.state).unwrap();
    acc.data[8..16].copy_from_slice(&num.to_le_bytes());
    acc.data[48] = bump;
    w.svm.set_account(w.state, acc).unwrap();
    w.auth = auth;
    let m = run(&mut w, 5, 0, true).expect("entryS");
    assert_eq!(calls(&m), vec![(1, 5, 2)]);
    assert_eq!(word(&w, &w.boxed), 5);
    println!("entryS: {} CU", m.compute_units_consumed);
}

#[test]
fn two_forwarding_calls_share_the_infos() {
    for n in [0usize, 1, 5, 8, 9, 16] {
        let mut w = world("entryT.so");
        let metas = vault_metas(&w, n);
        let m = send(&mut w, metas.clone(), 5, 0).expect("entryT");
        assert_eq!(calls(&m), vec![(0, 5, 9 + n), (0, 5, 7 + n.min(8))]);
        let got = call_keys(&m, &metas, &w);
        let keys = |range: Vec<usize>| range.into_iter().map(|i| metas[i].pubkey).collect::<Vec<_>>();
        assert_eq!(got[0], keys((2..11).chain(13..13 + n).collect()), "first call, n={n}");
        assert_eq!(got[1], keys([2, 9, 10, 5, 6, 7, 8].into_iter().chain(13..13 + n.min(8)).collect()), "n={n}");
        assert_eq!((word(&w, &w.boxed), word(&w, &w.state)), (10, 5));
        println!("entryT {n} trailing: {} CU", m.compute_units_consumed);
    }
}

/// The first call changes the box's length; the second, given the same infos, sees the new length.
#[test]
fn second_call_sees_the_new_length() {
    for (before, after) in [(8usize, 40usize), (40, 8), (8, 8)] {
        let mut w = world("entryL.so");
        w.svm.add_program(w.callee, &so("resizeEntry.so")).unwrap();
        let mut acc = w.svm.get_account(&w.boxed).unwrap();
        acc.data = vec![0u8; before];
        w.svm.set_account(w.boxed, acc).unwrap();
        let m = run(&mut w, after as u64, 0, true).expect("entryL");
        assert_eq!(w.svm.get_account(&w.boxed).unwrap().data.len(), after);
        assert_eq!(word(&w, &w.boxed), after as u64);
        println!("entryL {before} -> {after}: {} CU", m.compute_units_consumed);
    }
}

/// `StepSoundTest.entryP`, the handler with `total_within_cap`.
#[test]
fn proved_handler_holds_the_total_at_the_cap() {
    // (amount, total left)
    for (amount, total) in [(5u64, 15u64), (500, 100)] {
        let mut w = world("entryP.so");
        let keys: [Address; 4] = std::array::from_fn(|_| Address::new_unique());
        for (k, first, second) in [(keys[0], 10u64, 0u64), (keys[1], 100, 7), (keys[2], 0, 0), (keys[3], 0, 0)] {
            let mut data = first.to_le_bytes().to_vec();
            data.extend_from_slice(&second.to_le_bytes());
            let a = Account { lamports: 10_000_000, data, owner: w.prog, executable: false, rent_epoch: 0 };
            w.svm.set_account(k, a).unwrap();
        }
        let mut metas = vec![AccountMeta::new(keys[0], false)];
        metas.extend(keys[1..].iter().map(|k| AccountMeta::new_readonly(*k, false)));
        send(&mut w, metas, amount, 0).expect("entryP");
        assert_eq!((word_at(&w, &keys[0], 0), word_at(&w, &keys[0], 8)), (total, 7), "amount={amount}");
    }
}

/// A maximum of 0 trailing accounts (`entryZ0`), and a call over shared infos forwarding none.
#[test]
fn forwarding_zero_accounts() {
    for handler in ["entryZ0.so", "entryF0.so"] {
        let mut w = world(handler);
        run(&mut w, 7, 0, true).expect(handler);
        run(&mut w, 5, 0, true).expect(handler);
        assert_eq!(word(&w, &w.boxed), 12, "{handler}");
    }
}
