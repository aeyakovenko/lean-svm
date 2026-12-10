//! `Examples.PqKeyRegistry` on LiteSVM: the root check of Anza's post-quantum key registry
//! (`solana-program/pq-key-registry`, `docs/PROTOCOL.md` v1) against upstream's vectors in
//! `tests/fixtures/pq_key_registry.txt`.
//!
//! The registry account holds upstream's `mnemonic_to_root_vector` root (default key set
//! `0x0101=1,0x0201=1,0x0301=1`). Every committed key must be accepted; a key outside the root,
//! a tampered sibling, a wrong scheme ID and a truncated proof must each fail with their error.

use {
    litesvm::{types::TransactionResult, LiteSVM},
    sha2::{Digest, Sha256},
    solana_account::Account,
    solana_address::Address,
    solana_instruction::{account_meta::AccountMeta, Instruction},
    solana_keypair::Keypair,
    solana_message::Message,
    solana_signer::Signer,
    solana_transaction::Transaction,
    std::{
        path::PathBuf,
        process::Command,
        sync::{Mutex, OnceLock},
    },
};

const TREE_HEIGHT: usize = 5;
const NUM_LEAVES: usize = 1 << TREE_HEIGHT;
const LEAF_TAG: &[u8] = b"solana-pq-key-registry/v1/leaf";
const NODE_TAG: &[u8] = b"solana-pq-key-registry/v1/node";
const ROOT_TAG: &[u8] = b"solana-pq-key-registry/v1/root";

const ML_DSA_44: u16 = 0x0101;
const FN_DSA_R3_512: u16 = 0x0201;
const SLH_DSA_SHA2_128S: u16 = 0x0301;

const ERR_SCHEME_NOT_ACCEPTED: &str = "Custom(1)";
const ERR_BAD_KEY_SET: &str = "Custom(2)";
const ERR_KEY_NOT_LISTED: &str = "Custom(3)";
const ERR_ROOT_MISMATCH: &str = "Custom(4)";

type Hash32 = [u8; 32];

// ── Reference implementation of the spec's hashes, checked against upstream's vectors ──────────

fn tagged(tag: &[u8], parts: &[&[u8]]) -> Hash32 {
    let mut h = Sha256::new();
    h.update([tag.len() as u8]);
    h.update(tag);
    for p in parts {
        h.update(p);
    }
    h.finalize().into()
}

fn sha256(data: &[u8]) -> Hash32 {
    Sha256::digest(data).into()
}

fn leaf_hash(scheme: u16, key_index: u16, pk_hash: &Hash32) -> Hash32 {
    tagged(LEAF_TAG, &[&scheme.to_le_bytes(), &key_index.to_le_bytes(), pk_hash])
}

fn node_hash(left: &Hash32, right: &Hash32) -> Hash32 {
    tagged(NODE_TAG, &[left, right])
}

fn registered_root(wallet: &Hash32, key_set: &[u8], tree_root: &Hash32) -> Hash32 {
    tagged(ROOT_TAG, &[wallet, key_set, tree_root])
}

/// All six levels of the tree over 32 leaves: `levels[0]` the leaves, `levels[5][0]` the tree root.
fn build_tree(leaves: &[Hash32; NUM_LEAVES]) -> Vec<Vec<Hash32>> {
    let mut levels = vec![leaves.to_vec()];
    for level in 0..TREE_HEIGHT {
        let next = levels[level].chunks(2).map(|p| node_hash(&p[0], &p[1])).collect();
        levels.push(next);
    }
    levels
}

fn merkle_proof(levels: &[Vec<Hash32>], leaf_index: usize) -> [Hash32; TREE_HEIGHT] {
    let mut idx = leaf_index;
    std::array::from_fn(|level| {
        let sibling = levels[level][idx ^ 1];
        idx >>= 1;
        sibling
    })
}

// ── Fixture ─────────────────────────────────────────────────────────────────────────────────────

struct Key {
    scheme: u16,
    key_index: u16,
    pk: Vec<u8>,
}

struct Fixture {
    wallet: Hash32,
    key_set: Vec<u8>,
    root: Hash32,
    keys: Vec<Key>,
    thief: Key,
    node: (Hash32, Hash32, Hash32),
    leaf: (u16, u16, Hash32, Hash32),
    root_vector: (Hash32, Vec<u8>, Hash32, Hash32),
}

fn hex(s: &str) -> Vec<u8> {
    assert!(s.len() % 2 == 0, "odd-length hex");
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).expect("bad hex"))
        .collect()
}

fn hex32(s: &str) -> Hash32 {
    hex(s).try_into().expect("expected 32 bytes")
}

fn parse_key(fields: &[&str]) -> Key {
    Key {
        scheme: u16::from_str_radix(fields[0], 16).unwrap(),
        key_index: fields[1].parse().unwrap(),
        pk: hex(fields[2]),
    }
}

fn fixture() -> &'static Fixture {
    static FIXTURE: OnceLock<Fixture> = OnceLock::new();
    FIXTURE.get_or_init(|| {
        let path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/pq_key_registry.txt");
        let text = std::fs::read_to_string(&path).expect("failed to read the fixture");
        let (mut wallet, mut key_set, mut root, mut thief) = (None, None, None, None);
        let (mut node, mut leaf, mut root_vector) = (None, None, None);
        let mut keys = Vec::new();
        for line in text.lines().filter(|l| !l.starts_with('#') && !l.is_empty()) {
            let (name, value) = line.split_once('=').expect("name=value");
            let f: Vec<&str> = value.split(' ').collect();
            match name {
                "wallet" => wallet = Some(hex32(value)),
                "key_set" => key_set = Some(hex(value)),
                "root" => root = Some(hex32(value)),
                "key" => keys.push(parse_key(&f)),
                "thief" => thief = Some(parse_key(&f)),
                "node" => node = Some((hex32(f[0]), hex32(f[1]), hex32(f[2]))),
                "leaf" => {
                    leaf = Some((u16::from_str_radix(f[0], 16).unwrap(), f[1].parse().unwrap(), hex32(f[2]), hex32(f[3])))
                }
                "rootvec" => root_vector = Some((hex32(f[0]), hex(f[1]), hex32(f[2]), hex32(f[3]))),
                other => panic!("unknown fixture line {other}"),
            }
        }
        Fixture {
            wallet: wallet.unwrap(),
            key_set: key_set.unwrap(),
            root: root.unwrap(),
            keys,
            thief: thief.unwrap(),
            node: node.unwrap(),
            leaf: leaf.unwrap(),
            root_vector: root_vector.unwrap(),
        }
    })
}

/// The committed keys' leaves, in leaf order (the default key set places key `i` at leaf `i`),
/// and the tree over them.
fn committed_tree(f: &Fixture) -> Vec<Vec<Hash32>> {
    let mut leaves = [[0u8; 32]; NUM_LEAVES];
    for (i, k) in f.keys.iter().enumerate() {
        leaves[i] = leaf_hash(k.scheme, k.key_index, &sha256(&k.pk));
    }
    build_tree(&leaves)
}

// ── Program and transactions ────────────────────────────────────────────────────────────────────

fn assert_sbpf_v3_elf(elf: &[u8]) {
    assert!(elf.len() >= 64, "ELF truncated");
    assert_eq!(&elf[0..4], b"\x7fELF", "bad ELF magic");
    assert_eq!(u16::from_le_bytes(elf[18..20].try_into().unwrap()), 247, "must be EM_BPF (247)");
    assert_eq!(u32::from_le_bytes(elf[48..52].try_into().unwrap()), 3, "must be sBPF v3");
}

fn load_so() -> &'static [u8] {
    static SO: OnceLock<Vec<u8>> = OnceLock::new();
    static BUILD_LOCK: Mutex<()> = Mutex::new(());
    SO.get_or_init(|| {
        let _guard = BUILD_LOCK.lock().unwrap();
        let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("..");
        let so_path = root.join("build/pq_key_registry.so");
        let lean_path = root.join("Examples/PqKeyRegistry.lean");

        let needs_build = match (std::fs::metadata(&so_path), std::fs::metadata(&lean_path)) {
            (Ok(so_m), Ok(lean_m)) => so_m.modified().ok() < lean_m.modified().ok(),
            _ => true,
        };

        if needs_build {
            let mut paths: Vec<PathBuf> = std::env::var_os("PATH")
                .map(|p| std::env::split_paths(&p).collect())
                .unwrap_or_default();
            if let Some(home) = std::env::var_os("HOME").or_else(|| std::env::var_os("USERPROFILE")) {
                paths.insert(0, PathBuf::from(home).join(".elan/bin"));
            }
            let path_env = std::env::join_paths(paths).expect("PATH");
            for args in [
                &["build", "Examples.PqKeyRegistry"][..],
                &[
                    "exe",
                    "lean-svm",
                    "build",
                    "Examples.PqKeyRegistry",
                    "Examples.PqKeyRegistry.entrypoint",
                    "-o",
                    "build/pq_key_registry.so",
                    "--certify",
                ][..],
            ] {
                let status = Command::new("lake")
                    .args(args)
                    .current_dir(&root)
                    .env("PATH", &path_env)
                    .status()
                    .expect("failed to invoke lake");
                assert!(status.success(), "lake {args:?} failed");
            }
        }

        let bytes = std::fs::read(&so_path).expect("failed to read build/pq_key_registry.so");
        assert_sbpf_v3_elf(&bytes);
        bytes
    })
}

struct Env {
    svm: LiteSVM,
    payer: Keypair,
    program_id: Address,
    registry: Address,
}

/// The 114-byte registry account of PROTOCOL.md v1:
/// `account_version ‖ bump ‖ wallet ‖ root ‖ lock_nonce ‖ lock`.
fn registry_data(wallet: &Hash32, root: &Hash32) -> Vec<u8> {
    let mut d = Vec::with_capacity(114);
    d.push(1);
    d.push(254);
    d.extend_from_slice(wallet);
    d.extend_from_slice(root);
    d.extend_from_slice(&[0x11; 16]);
    d.extend_from_slice(&[0x22; 32]);
    assert_eq!(d.len(), 114);
    d
}

fn setup() -> Env {
    let mut svm = LiteSVM::new();
    let program_id = Address::new_unique();
    svm.add_program(program_id, load_so()).expect("failed to load pq_key_registry.so");
    let payer = Keypair::new();
    svm.airdrop(&payer.pubkey(), 10_000_000_000).unwrap();
    let registry = Address::new_unique();
    let f = fixture();
    let mut env = Env { svm, payer, program_id, registry };
    set_registry(&mut env, registry_data(&f.wallet, &f.root), None);
    env
}

fn set_registry(env: &mut Env, data: Vec<u8>, owner: Option<Address>) {
    env.svm
        .set_account(
            env.registry,
            Account {
                lamports: 1_684_320,
                data,
                owner: owner.unwrap_or(env.program_id),
                ..Default::default()
            },
        )
        .unwrap();
}

/// `scheme_id:u16 ‖ key_index:u16 ‖ key_set ‖ proof:[5 × 32] ‖ pk`
fn spend_data(scheme: u16, key_index: u16, key_set: &[u8], proof: &[Hash32], pk: &[u8]) -> Vec<u8> {
    let mut d = Vec::new();
    d.extend_from_slice(&scheme.to_le_bytes());
    d.extend_from_slice(&key_index.to_le_bytes());
    d.extend_from_slice(key_set);
    for sibling in proof {
        d.extend_from_slice(sibling);
    }
    d.extend_from_slice(pk);
    d
}

fn send(env: &mut Env, data: Vec<u8>) -> TransactionResult {
    let ix = Instruction {
        program_id: env.program_id,
        accounts: vec![AccountMeta::new_readonly(env.registry, false)],
        data,
    };
    let msg = Message::new(&[ix], Some(&env.payer.pubkey()));
    let tx = Transaction::new(&[&env.payer], msg, env.svm.latest_blockhash());
    let result = env.svm.send_transaction(tx);
    env.svm.expire_blockhash();
    result
}

/// Sends a spend that must be accepted, and returns its compute units.
fn accept(env: &mut Env, data: Vec<u8>, what: &str) -> u64 {
    match send(env, data) {
        Ok(meta) => meta.compute_units_consumed,
        Err(e) => panic!("{what}: expected acceptance, got {:?}\n{:#?}", e.err, e.meta.logs),
    }
}

/// Sends a spend that must fail with `want` (the `InstructionError` debug name), and returns its
/// compute units.
fn reject(env: &mut Env, data: Vec<u8>, want: &str, what: &str) -> u64 {
    match send(env, data) {
        Ok(_) => panic!("{what}: expected {want}, but the spend was accepted"),
        Err(e) => {
            let got = format!("{:?}", e.err);
            assert_eq!(got, format!("InstructionError(0, {want})"), "{what}");
            e.meta.compute_units_consumed
        }
    }
}

fn spend_of(f: &Fixture, levels: &[Vec<Hash32>], i: usize) -> Vec<u8> {
    let k = &f.keys[i];
    spend_data(k.scheme, k.key_index, &f.key_set, &merkle_proof(levels, i), &k.pk)
}

// ── Tests ───────────────────────────────────────────────────────────────────────────────────────

#[test]
fn reference_hashes_match_upstream_vectors() {
    let f = fixture();
    let (l, r, want) = &f.node;
    assert_eq!(&node_hash(l, r), want, "node vector");
    let (scheme, key_index, pk_hash, want) = &f.leaf;
    assert_eq!(&leaf_hash(*scheme, *key_index, pk_hash), want, "leaf vector");
    let (wallet, key_set, tree_root, want) = &f.root_vector;
    assert_eq!(&registered_root(wallet, key_set, tree_root), want, "root vector");
    // The three committed public keys rebuild upstream's mnemonic_to_root_vector root.
    assert_eq!(f.key_set, [3, 0x01, 0x01, 1, 0x01, 0x02, 1, 0x01, 0x03, 1]);
    let levels = committed_tree(f);
    assert_eq!(registered_root(&f.wallet, &f.key_set, &levels[TREE_HEIGHT][0]), f.root);
}

#[test]
fn accepts_every_committed_key() {
    let f = fixture();
    let levels = committed_tree(f);
    let mut env = setup();
    let so_len = load_so().len();
    let names = ["ML-DSA-44", "FN-DSA-R3-512", "SLH-DSA-SHA2-128s"];
    assert_eq!(
        f.keys.iter().map(|k| (k.scheme, k.key_index, k.pk.len())).collect::<Vec<_>>(),
        [(ML_DSA_44, 0, 1312), (FN_DSA_R3_512, 0, 897), (SLH_DSA_SHA2_128S, 0, 32)]
    );
    for (i, name) in names.iter().enumerate() {
        let data = spend_of(f, &levels, i);
        let len = data.len();
        let cu = accept(&mut env, data, name);
        println!("[PASS] PqKeyRegistry | .so = {so_len:>5} B | accept {name:<17} (leaf {i}, ix {len:>4} B) | CUs = {cu:>5}");
    }
}

#[test]
fn rejects_a_key_outside_the_root() {
    let f = fixture();
    let levels = committed_tree(f);
    let mut env = setup();
    // The thief has the victim's key set and the proof of leaf 0, and substitutes its own ML-DSA-44 key.
    let t = &f.thief;
    assert_eq!((t.scheme, t.key_index, t.pk.len()), (ML_DSA_44, 0, 1312));
    assert_ne!(t.pk, f.keys[0].pk);
    let data = spend_data(t.scheme, t.key_index, &f.key_set, &merkle_proof(&levels, 0), &t.pk);
    let cu = reject(&mut env, data, ERR_ROOT_MISMATCH, "thief key");
    println!("[PASS] PqKeyRegistry | reject thief ML-DSA-44 key      | RootMismatch          | CUs = {cu:>5}");
    // A root registered for another wallet: the root binds the wallet, so the same spend fails.
    let mut other = f.wallet;
    other[0] ^= 1;
    set_registry(&mut env, registry_data(&other, &f.root), None);
    let cu = reject(&mut env, spend_of(f, &levels, 0), ERR_ROOT_MISMATCH, "root under another wallet");
    println!("[PASS] PqKeyRegistry | reject root under another wallet | RootMismatch          | CUs = {cu:>5}");
}

#[test]
fn rejects_a_tampered_sibling() {
    let f = fixture();
    let levels = committed_tree(f);
    let mut env = setup();
    for (i, k) in f.keys.iter().enumerate() {
        for level in 0..TREE_HEIGHT {
            let mut proof = merkle_proof(&levels, i);
            proof[level][31] ^= 0x01;
            let data = spend_data(k.scheme, k.key_index, &f.key_set, &proof, &k.pk);
            let cu = reject(&mut env, data, ERR_ROOT_MISMATCH, &format!("leaf {i}, sibling {level} tampered"));
            if i == 0 && level == 0 {
                println!("[PASS] PqKeyRegistry | reject tampered sibling (15 cases) | RootMismatch        | CUs = {cu:>5}");
            }
        }
    }
    // A proof that is right for another leaf.
    let k = &f.keys[0];
    let data = spend_data(k.scheme, k.key_index, &f.key_set, &merkle_proof(&levels, 1), &k.pk);
    reject(&mut env, data, ERR_ROOT_MISMATCH, "proof of leaf 1 for leaf 0");
}

#[test]
fn rejects_a_wrong_scheme_id() {
    let f = fixture();
    let levels = committed_tree(f);
    let mut env = setup();
    let (mldsa, slh) = (&f.keys[0], &f.keys[2]);
    // 0x0104 is not a v1 scheme ID.
    let data = spend_data(0x0104, 0, &f.key_set, &merkle_proof(&levels, 0), &mldsa.pk);
    let cu = reject(&mut env, data, ERR_SCHEME_NOT_ACCEPTED, "unknown scheme 0x0104");
    println!("[PASS] PqKeyRegistry | reject unknown scheme 0x0104       | SchemeNotAccepted   | CUs = {cu:>5}");
    // The SLH-DSA-SHA2-128s key relabeled SLH-DSA-SHAKE-128s (same key length, not in the key set).
    let data = spend_data(0x0302, 0, &f.key_set, &merkle_proof(&levels, 2), &slh.pk);
    let cu = reject(&mut env, data, ERR_KEY_NOT_LISTED, "relabeled 0x0302");
    println!("[PASS] PqKeyRegistry | reject 0x0301 key labeled 0x0302   | KeyNotListed        | CUs = {cu:>5}");
    // The ML-DSA-44 key labeled FN-DSA-R3-512: listed, but an 897-byte key is expected.
    let data = spend_data(FN_DSA_R3_512, 0, &f.key_set, &merkle_proof(&levels, 1), &mldsa.pk);
    reject(&mut env, data, "InvalidInstructionData", "ML-DSA-44 key labeled FN-DSA-R3-512");
    // A key index the key set does not commit to.
    let data = spend_data(ML_DSA_44, 1, &f.key_set, &merkle_proof(&levels, 1), &mldsa.pk);
    reject(&mut env, data, ERR_KEY_NOT_LISTED, "key index 1");
}

#[test]
fn rejects_a_truncated_proof() {
    let f = fixture();
    let levels = committed_tree(f);
    let mut env = setup();
    for (i, k) in f.keys.iter().enumerate() {
        let proof = merkle_proof(&levels, i);
        for kept in 0..TREE_HEIGHT {
            let data = spend_data(k.scheme, k.key_index, &f.key_set, &proof[..kept], &k.pk);
            let cu = reject(&mut env, data, "InvalidInstructionData", &format!("leaf {i}, {kept} of 5 siblings"));
            if i == 0 && kept == 4 {
                println!("[PASS] PqKeyRegistry | reject 4-sibling proof (15 cases)  | InvalidInstructionData | CUs = {cu:>5}");
            }
        }
    }
    // Shorter than the fixed head, and a public key cut short.
    reject(&mut env, vec![0x01, 0x01, 0x00, 0x00], "InvalidInstructionData", "4-byte instruction");
    let mut data = spend_of(f, &levels, 0);
    data.pop();
    reject(&mut env, data, "InvalidInstructionData", "public key one byte short");
}

#[test]
fn rejects_bad_key_sets_and_registry_accounts() {
    let f = fixture();
    let levels = committed_tree(f);
    let mut env = setup();
    let k = &f.keys[0];
    let proof = merkle_proof(&levels, 0);
    for (key_set, what) in [
        (&[0u8][..], "empty key set"),
        (&[2, 0x01, 0x02, 1, 0x01, 0x01, 1][..], "entries out of order"),
        (&[2, 0x01, 0x01, 1, 0x01, 0x01, 1][..], "scheme listed twice"),
        (&[1, 0x01, 0x01, 0][..], "zero count"),
        (&[2, 0x01, 0x01, 32, 0x01, 0x03, 1][..], "33 keys"),
        (&[2, 0x01, 0x01, 1, 0x04, 0x01, 1][..], "unknown scheme 0x0104 in the key set"),
    ] {
        reject(&mut env, spend_data(k.scheme, k.key_index, key_set, &proof, &k.pk), ERR_BAD_KEY_SET, what);
    }
    let good = spend_of(f, &levels, 0);
    set_registry(&mut env, registry_data(&f.wallet, &f.root), Some(Address::new_unique()));
    reject(&mut env, good.clone(), "IllegalOwner", "registry owned by another program");
    let mut data = registry_data(&f.wallet, &f.root);
    data[0] = 0;
    set_registry(&mut env, data, None);
    reject(&mut env, good.clone(), "InvalidAccountData", "uninitialized registry");
    let mut data = registry_data(&f.wallet, &f.root);
    data.push(0);
    set_registry(&mut env, data, None);
    reject(&mut env, good.clone(), "InvalidAccountData", "115-byte registry");
    set_registry(&mut env, registry_data(&f.wallet, &f.root), None);
    accept(&mut env, good, "restored registry");
}
