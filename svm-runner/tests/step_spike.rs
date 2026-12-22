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
    let mut data = a.to_le_bytes().to_vec();
    data.extend_from_slice(&b.to_le_bytes());
    let ix = Instruction { program_id: w.prog, accounts: metas, data };
    let msg = Message::new(&[ix], Some(&w.payer.pubkey()));
    let tx = Transaction::new(&[&w.payer], msg, w.svm.latest_blockhash());
    let out = w.svm.send_transaction(tx).map_err(|e| format!("{:?}", e.err));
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
