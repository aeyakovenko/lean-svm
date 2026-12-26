//! What the certified bytes of the helper-walk, clock and rent examples do on the VM.
use litesvm::LiteSVM;
use solana_account::Account;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_message::Message;
use solana_signer::Signer;
use solana_transaction::Transaction;
use std::{path::PathBuf, process::Command};

const PROGRAM: [u8; 32] = [9; 32];
const MAGIC: u32 = 0x4C52_5647;

fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("..")
}

fn lake(args: &[&str]) {
    let status = Command::new("lake").args(args).current_dir(root()).status().expect("run lake");
    assert!(status.success(), "lake {args:?}");
}

fn compile(module: &str, entry: &str) -> Vec<u8> {
    lake(&["build", module]);
    let out = std::env::temp_dir().join(format!("{entry}_{}.so", std::process::id()));
    let decl = format!("{module}.{entry}");
    lake(&["exe", "lean-svm", "build", module, &decl, "-o", out.to_str().unwrap(), "--certify"]);
    std::fs::read(out).unwrap()
}

/// An account passed to the program: its key byte, owner byte and data. `Dup` repeats the first.
#[derive(Clone)]
enum Acc {
    New(u8, u8, Vec<u8>),
    Dup,
}

fn words(magic: u32, tag: u32, len: usize) -> Vec<u8> {
    let mut d = [magic.to_le_bytes(), tag.to_le_bytes()].concat();
    d.resize(len, 0);
    d
}

/// Runs the program; the result is `Ok` or the text of the transaction error.
fn run(elf: &[u8], accounts: &[Acc], data: Vec<u8>) -> Result<(), String> {
    let mut svm = LiteSVM::new();
    let program = Address::new_from_array(PROGRAM);
    svm.add_program(program, elf).expect("load certified sBPF v3");
    let payer = Keypair::new();
    svm.airdrop(&payer.pubkey(), 10_000_000_000).unwrap();
    let mut metas: Vec<AccountMeta> = Vec::new();
    for account in accounts {
        match account {
            Acc::Dup => metas.push(metas[0].clone()),
            Acc::New(key, owner, data) => {
                let address = Address::new_from_array([*key; 32]);
                svm.set_account(address, Account {
                    lamports: 10_000_000,
                    data: data.clone(),
                    owner: Address::new_from_array([*owner; 32]),
                    ..Default::default()
                })
                .unwrap();
                metas.push(AccountMeta::new(address, false));
            }
        }
    }
    let ix = Instruction { program_id: program, accounts: metas, data };
    let message = Message::new(&[ix], Some(&payer.pubkey()));
    svm.send_transaction(Transaction::new(&[&payer], message, svm.latest_blockhash()))
        .map(|_| ())
        .map_err(|e| format!("{:?}", e.err))
}

/// `code` is the program's return value: 0, a custom code, or `4 << 32` (invalid account data).
fn check(name: &str, elf: &[u8], accounts: &[Acc], data: &[u8], code: u64) {
    let result = run(elf, accounts, data.to_vec());
    match code {
        0 => assert!(result.is_ok(), "{name}: {result:?}"),
        c => {
            let want = if c == 4 << 32 { "InvalidAccountData".to_string() } else { format!("Custom({c})") };
            let err = result.expect_err(name);
            assert!(err.contains(&want), "{name}: {err}, expected {want}");
        }
    }
}

/// The 80-byte instruction of the walk shapes: 32 bytes of head, two flag bytes, three words at 48.
fn ix80(head: [u8; 32]) -> Vec<u8> {
    let mut d = head.to_vec();
    d.extend([0u8, 1]);
    d.resize(48, 0);
    for w in [10u64, 500, 505] {
        d.extend(w.to_le_bytes());
    }
    d.resize(80, 0);
    d
}

/// The head of the instruction that matches no account key: a 42 in its last word.
fn plain_head() -> [u8; 32] {
    let mut head = [0; 32];
    head[24] = 42;
    head
}

fn counter_accounts(count: u64) -> Vec<Acc> {
    vec![Acc::New(3, 9, count.to_le_bytes().to_vec())]
}

#[test]
fn clock_rent_and_stack_examples_succeed() {
    let regression = "Examples.CompilerRegression";
    for (module, entry) in [
        (regression, "inlinedStackHelper"),
        (regression, "rentEntrypoint"),
        ("Examples.ClockReplay", "clockEntrypoint"),
        ("Examples.ClockReplay", "slotEntrypoint"),
        ("Examples.ClockReplay", "bufferEntrypoint"),
    ] {
        let elf = compile(module, entry);
        check(entry, &elf, &counter_accounts(99), &[1], 0);
    }
    let elf = compile("Examples.ClockReplay", "clockEntrypoint");
    check("clockEntrypoint without accounts", &elf, &[], &[], 0);
}

#[test]
fn walk_shapes_take_one_two_or_no_accounts() {
    let two = [counter_accounts(99), vec![Acc::Dup]].concat();
    for entry in ["shapeADirectEntrypoint", "shapeAEntrypoint", "shapeBEntrypoint", "shapeBClockEntrypoint"] {
        let elf = compile("Examples.HelperWalkReplay", entry);
        check(entry, &elf, &counter_accounts(99), &[1], 0);
        check(entry, &elf, &two, &[1], 0);
        check(entry, &elf, &[], &[], 0);
    }
}

#[test]
fn walk_shapes_read_the_instruction_and_the_accounts() {
    let module = "Examples.HelperWalkReplay";
    let ix = ix80(plain_head());
    let matching = ix80([4; 32]);
    let elf = compile(module, "parseIxReadEntrypoint");
    check("parseIxRead", &elf, &[Acc::New(3, 9, vec![0; 24])], &ix, 0);

    let mut first = vec![0; 64];
    first[48] = 7;
    let second = Acc::New(4, 9, vec![0; 8]);
    let pair = [Acc::New(3, 9, first), second];
    for entry in ["parseIxNextAccWriteEntrypoint", "matcherShapeEntrypoint"] {
        check(entry, &compile(module, entry), &pair, &ix, 0);
    }
    let elf = compile(module, "pubkeyEqShapeEntrypoint");
    check("pubkeyEq match", &elf, &pair, &matching, 0);
    check("pubkeyEq mismatch", &elf, &pair, &ix, 4 << 32);

    // A record offset read from the second account's data.
    let elf = compile(module, "dynamicAccOffsetShapeEntrypoint");
    for (tag, code) in [(23u8, 0u64), (22, 4 << 32)] {
        let mut d = vec![0u8; 400];
        d[0..6].copy_from_slice(&[2, 0, 8, 0, 4, 1]);
        d[260] = 2;
        d[328..360].copy_from_slice(&[4; 32]);
        d[362] = tag;
        d[398] = 1;
        check("dynamicAccOffset", &elf, &[pair[0].clone(), Acc::New(4, 9, d)], &matching, code);
    }

    // Each of the three checks refuses with its own code.
    let elf = compile(module, "callerBoxShapeEntrypoint");
    check("callerBox", &elf, &pair, &matching, 0);
    check("callerBox 101", &elf, &pair, &ix, 101);
    check("callerBox 102", &elf, &[pair[0].clone(), Acc::New(5, 9, vec![0; 8])], &matching, 102);
    check("callerBox 103", &elf, &[Acc::New(6, 9, pair_data(&pair[0])), pair[1].clone()], &matching, 103);
}

fn pair_data(a: &Acc) -> Vec<u8> {
    match a {
        Acc::New(_, _, d) => d.clone(),
        Acc::Dup => unreachable!(),
    }
}

#[test]
fn walk_shapes_refuse_duplicates_owners_and_magics() {
    let module = "Examples.HelperWalkReplay";
    let ix = ix80([4; 32]);
    let d0 = Acc::New(3, 9, words(MAGIC, 0, 64));
    let d1 = Acc::New(4, 9, words(MAGIC, 0, 8));
    let ok2 = [d0.clone(), d1.clone()];
    let bad_owner = Acc::New(4, 8, words(MAGIC, 0, 8));
    let bad_magic = Acc::New(4, 9, words(0xDEAD_BEEF, 0, 8));
    for entry in ["cleanPresShapeEntrypoint", "callerBoxSretShapeEntrypoint", "cleanHeaderSyscallShapeEntrypoint"] {
        let elf = compile(module, entry);
        check(entry, &elf, &ok2, &ix, 0);
        check(entry, &elf, &[d0.clone(), Acc::Dup], &ix, 200);
        check(entry, &elf, &[d0.clone(), bad_owner.clone()], &ix, 201);
        check(entry, &elf, &[d0.clone(), bad_magic.clone()], &ix, 203);
    }
    let third = Acc::New(5, 9, words(MAGIC, 0, 8));
    let three = |second: &Acc, last: Acc| [d0.clone(), second.clone(), last];
    let elf = compile(module, "multiAccShapeEntrypoint");
    check("multiAcc", &elf, &three(&d1, third.clone()), &ix, 0);
    check("multiAcc dup", &elf, &three(&d1, Acc::Dup), &ix, 200);
    check("multiAcc pair", &elf, &three(&d1, Acc::New(5, 9, words(MAGIC, 99, 8))), &ix, 206);

    let bad0_owner = Acc::New(3, 8, words(MAGIC, 0, 64));
    let bad0_magic = Acc::New(3, 9, words(0xDEAD_BEEF, 0, 64));
    let third_owner = Acc::New(5, 8, words(MAGIC, 0, 8));
    let third_magic = Acc::New(5, 9, words(0xDEAD_BEEF, 0, 8));
    let elf = compile(module, "callerBoxSlotsShapeEntrypoint");
    check("callerBoxSlots", &elf, &three(&d1, third.clone()), &ix, 0);
    check("callerBoxSlots dup", &elf, &three(&d1, Acc::Dup), &ix, 200);
    check("callerBoxSlots owner0", &elf, &[bad0_owner, d1.clone(), third.clone()], &ix, 201);
    check("callerBoxSlots magic0", &elf, &[bad0_magic, d1.clone(), third.clone()], &ix, 203);
    check("callerBoxSlots owner2", &elf, &three(&d1, third_owner.clone()), &ix, 201);
    check("callerBoxSlots magic2", &elf, &three(&d1, third_magic.clone()), &ix, 203);

    let elf = compile(module, "dataWriteHelperWalkShapeEntrypoint");
    check("dataWrite", &elf, &three(&d1, third.clone()), &ix, 0);
    check("dataWrite dup", &elf, &three(&d1, Acc::Dup), &ix, 200);
    check("dataWrite owner2", &elf, &three(&d1, third_owner.clone()), &ix, 201);
    check("dataWrite magic2", &elf, &three(&d1, third_magic.clone()), &ix, 203);

    // The second account needs 40 bytes of data.
    let long = Acc::New(4, 9, words(MAGIC, 0, 40));
    let elf = compile(module, "zeroWordsWalkShapeEntrypoint");
    check("zeroWords", &elf, &three(&long, third.clone()), &ix, 0);
    check("zeroWords dup", &elf, &three(&long, Acc::Dup), &ix, 200);
    check("zeroWords owner2", &elf, &three(&long, third_owner), &ix, 201);
    check("zeroWords magic2", &elf, &three(&long, third_magic), &ix, 203);
}
