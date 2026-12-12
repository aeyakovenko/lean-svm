//! FN-DSA-512 on-chain verifier (`Examples.FnDsa512Verify`) against the reference crates
//! `fn-dsa` / `fn-dsa-vrfy` 0.4.0 (raw message mode, domain context).
//!
//! * `svm-runner fndsa512-gen [out.json]` writes `tests/fndsa512/vectors.json` from a fixed
//!   seed. Every `expect` is the verdict of `fn-dsa-vrfy` itself
//!   (`VerifyingKeyStandard::decode(pk)` then `verify(sig, &DomainContext(ctx), &HASH_ID_RAW, msg)`).
//!   Besides real signatures and mutations it forges signatures under weak keys `h = λ`
//!   (a constant polynomial: every NTT-domain field is `λ`, a valid encoding that
//!   `fn-dsa-vrfy` accepts as a key) to hit the
//!   exact acceptance boundaries: `|s₁ᵢ| = 840 / 841`, `|s₂ᵢ| = 840`, and
//!   `‖s₁‖² + ‖s₂‖² = ⌊β²⌋ / ⌊β²⌋ + 1`.
//! * `svm-runner fndsa512` runs every vector through `build/fndsa512_verify.so` in LiteSVM,
//!   then a seeded differential fuzz loop (`FNDSA_FUZZ` iterations, default 300; `FNDSA_SEED`
//!   picks another seed) of fresh
//!   `fn-dsa` signatures with random mutations, comparing the program's success / failure with
//!   `fn-dsa-vrfy` on every input. Every failure must be one of the program's custom errors.

use {
    crate::load_so,
    fn_dsa::{
        compute_mu, hashed_vrfykey_from_vrfykey, sign_key_size, signature_size, vrfy_key_size, DomainContext,
        KeyPairGenerator, KeyPairGeneratorStandard, SigningKey, SigningKeyStandard, VerifyingKey,
        VerifyingKeyStandard, FN_DSA_LOGN_512, HASH_ID_RAW,
    },
    fn_dsa_comm::{codec, hash_to_point},
    litesvm::LiteSVM,
    rand_chacha::{
        rand_core::{RngCore, SeedableRng},
        ChaCha20Rng,
    },
    serde_json::{json, Value},
    sha2::{Digest, Sha256},
    solana_address::{address, Address},
    solana_instruction::Instruction,
    solana_keypair::Keypair,
    solana_message::Message,
    solana_signer::Signer,
    solana_transaction::Transaction,
    std::{collections::HashMap, path::PathBuf},
};

const Q: i64 = 12289;
const N: usize = 512;
const B_INF: i64 = 840;
const SQBETA: i64 = 34_034_726;
const PK_LEN: usize = 897;
const SIG_LEN: usize = 666;
const BODY_LEN: usize = 625;
/// The context bunker-mode binds every approval to (`bunker_pqc::BUNKER_CTX`).
const BUNKER_CTX: &[u8] = b"ZOLANA-BUNKER-MODE-V1";
/// Custom errors `Examples.FnDsa512Verify` may fail with.
const PROGRAM_ERRORS: [u32; 5] = [2, 3, 4, 5, 7];

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap()).collect()
}

fn seeded(label: &str) -> ChaCha20Rng {
    ChaCha20Rng::from_seed(Sha256::digest(label.as_bytes()).into())
}

fn rand_bytes(rng: &mut ChaCha20Rng, n: usize) -> Vec<u8> {
    let mut v = vec![0u8; n];
    rng.fill_bytes(&mut v);
    v
}

/// The reference verdict (bunker-pqc's `verify` for FN-DSA-512 with fixed lengths).
pub fn ref_verify(pk: &[u8], sig: &[u8], ctx: &[u8], msg: &[u8]) -> bool {
    if pk.len() != PK_LEN || sig.len() != SIG_LEN || ctx.len() > 255 {
        return false;
    }
    match VerifyingKeyStandard::decode(pk) {
        Some(vk) => vk.verify(sig, &DomainContext(ctx), &HASH_ID_RAW, msg),
        None => false,
    }
}

/// Instruction data of `Examples.FnDsa512Verify`: `pk ‖ sig ‖ ctxLen ‖ ctx ‖ msg`.
pub fn ix_data(pk: &[u8], sig: &[u8], ctx: &[u8], msg: &[u8]) -> Vec<u8> {
    assert!(pk.len() == PK_LEN && sig.len() == SIG_LEN && ctx.len() <= 255);
    let mut d = Vec::with_capacity(PK_LEN + SIG_LEN + 1 + ctx.len() + msg.len());
    d.extend_from_slice(pk);
    d.extend_from_slice(sig);
    d.push(ctx.len() as u8);
    d.extend_from_slice(ctx);
    d.extend_from_slice(msg);
    d
}

struct KeyPair {
    sk: Vec<u8>,
    pk: Vec<u8>,
}

fn keygen(rng: &mut ChaCha20Rng) -> KeyPair {
    let mut sk = vec![0u8; sign_key_size(FN_DSA_LOGN_512)];
    let mut pk = vec![0u8; vrfy_key_size(FN_DSA_LOGN_512)];
    KeyPairGeneratorStandard::default().keygen(FN_DSA_LOGN_512, rng, &mut sk, &mut pk);
    KeyPair { sk, pk }
}

fn sign(kp: &KeyPair, rng: &mut ChaCha20Rng, ctx: &[u8], msg: &[u8]) -> Vec<u8> {
    let mut sk = SigningKeyStandard::decode(&kp.sk).expect("signing key");
    let mut sig = vec![0u8; signature_size(FN_DSA_LOGN_512)];
    sk.sign(rng, &DomainContext(ctx), &HASH_ID_RAW, msg, &mut sig).expect("sign");
    sig
}

/// Least-significant-bit-first writer (the layout of `comp_encode`).
struct BitW {
    out: Vec<u8>,
    acc: u64,
    n: u32,
}

impl BitW {
    fn new() -> Self {
        BitW { out: Vec::new(), acc: 0, n: 0 }
    }
    fn put(&mut self, v: u64, bits: u32) {
        self.acc |= v << self.n;
        self.n += bits;
        while self.n >= 8 {
            self.out.push(self.acc as u8);
            self.acc >>= 8;
            self.n -= 8;
        }
    }
    /// Sign bit, 7 low bits, `mag >> 7` zeros, a one. No range checks.
    fn coeff(&mut self, neg: bool, mag: u64) {
        self.put(neg as u64 | ((mag & 0x7F) << 1), 8);
        let hi = (mag >> 7) as u32;
        self.put(1u64 << hi, hi + 1);
    }
    fn bit_len(&self) -> usize {
        self.out.len() * 8 + self.n as usize
    }
    /// Zero-pad (or truncate) to `len` bytes.
    fn finish(mut self, len: usize) -> Vec<u8> {
        if self.n > 0 {
            self.out.push(self.acc as u8);
        }
        self.out.resize(len, 0);
        self.out
    }
}

/// Encode `s2` (no range checks); returns the 625-byte body and its bit length.
fn encode_s2(s2: &[i64]) -> (Vec<u8>, usize) {
    let mut w = BitW::new();
    for &x in s2 {
        w.coeff(x < 0, x.unsigned_abs());
    }
    let bits = w.bit_len();
    (w.finish(BODY_LEN), bits)
}

fn decode_s2(sig: &[u8]) -> Vec<i64> {
    let mut v = [0i16; N];
    assert!(codec::comp_decode(&sig[41..], &mut v), "comp_decode of a fresh signature");
    v.iter().map(|&x| x as i64).collect()
}

fn make_sig(nonce: &[u8], s2: &[i64]) -> (Vec<u8>, usize) {
    let (body, bits) = encode_s2(s2);
    let mut sig = vec![0x39u8];
    sig.extend_from_slice(nonce);
    sig.extend_from_slice(&body);
    (sig, bits)
}

fn center(x: i64) -> i64 {
    let r = x.rem_euclid(Q);
    if r > Q / 2 {
        r - Q
    } else {
        r
    }
}

/// `c = HashToPoint(nonce, μ(pk, ctx, msg))`, centred.
fn hash_c(pk: &[u8], ctx: &[u8], msg: &[u8], nonce: &[u8]) -> Vec<i64> {
    let hk = hashed_vrfykey_from_vrfykey(pk);
    let mu = compute_mu(&hk, &DomainContext(ctx), &HASH_ID_RAW, msg);
    let mut c = [0u16; N];
    hash_to_point(nonce, &mu, &mut c);
    c.iter().map(|&x| center(x as i64)).collect()
}

/// Weak public key `h = λ` (constant polynomial). Keys hold `h` in NTT representation, and a
/// constant evaluates to `λ` at every point, so every field is `λ`.
fn weak_pk(lambda: u16) -> Vec<u8> {
    let h = [lambda; N];
    let mut pk = vec![0u8; PK_LEN];
    pk[0] = 0x09;
    codec::modq_encode(&h, &mut pk[1..]);
    pk
}

/// `s₁ = c − λ·s₂` (mod q, centred) for a weak key `h = λ`.
fn weak_s1(c: &[i64], lambda: i64, s2: &[i64]) -> Vec<i64> {
    c.iter().zip(s2).map(|(&ci, &t)| center(ci - lambda * t)).collect()
}

fn round_div(a: i64, b: i64) -> i64 {
    (2 * a + b).div_euclid(2 * b)
}

/// Grind nonces until `pick(c)` returns an `s₂`; return `(nonce, s₂)`.
fn forge(
    pk: &[u8],
    ctx: &[u8],
    msg: &[u8],
    rng: &mut ChaCha20Rng,
    mut pick: impl FnMut(&[i64], &mut ChaCha20Rng) -> Option<Vec<i64>>,
) -> (Vec<u8>, Vec<i64>) {
    for _ in 0..100_000 {
        let nonce = rand_bytes(rng, 40);
        let c = hash_c(pk, ctx, msg, &nonce);
        if let Some(s2) = pick(&c, rng) {
            return (nonce, s2);
        }
    }
    panic!("forge: no nonce found");
}

fn norm(v: &[i64]) -> i64 {
    v.iter().map(|x| x * x).sum()
}

/// Weak-key `s₂` with `‖s₁‖² + ‖s₂‖² == target` exactly, `|s₁ᵢ| ≤ 840`, `|s₂ᵢ| ≤ 127`.
fn norm_target(c: &[i64], lambda: i64, target: i64, rng: &mut ChaCha20Rng) -> Option<Vec<i64>> {
    let opts: Vec<Vec<(i64, i64)>> = c
        .iter()
        .map(|&ci| {
            (-127i64..=127)
                .filter_map(|t| {
                    let s1 = center(ci - lambda * t);
                    (s1.abs() <= B_INF).then_some((t, s1 * s1 + t * t))
                })
                .collect()
        })
        .collect();
    let mut choice: Vec<usize> =
        opts.iter().map(|o| (0..o.len()).min_by_key(|&j| o[j].1).unwrap()).collect();
    let mut total: i64 = (0..N).map(|i| opts[i][choice[i]].1).sum();
    let margin = 20_000;
    let mut order: Vec<usize> = (0..N).collect();
    for i in (1..N).rev() {
        order.swap(i, (rng.next_u32() as usize) % (i + 1));
    }
    for &i in &order {
        if total >= target - margin {
            break;
        }
        let cur = opts[i][choice[i]].1;
        if let Some(j) = (0..opts[i].len())
            .filter(|&j| total - cur + opts[i][j].1 <= target - margin / 2)
            .max_by_key(|&j| opts[i][j].1)
        {
            total += opts[i][j].1 - cur;
            choice[i] = j;
        }
    }
    let r = target - total;
    if r < 0 || r > 4 * margin {
        return None;
    }
    let mut deltas: HashMap<i64, (usize, usize)> = HashMap::new();
    for i in 0..N {
        for j in 0..opts[i].len() {
            let d = opts[i][j].1 - opts[i][choice[i]].1;
            if d != 0 {
                deltas.entry(d).or_insert((i, j));
            }
        }
    }
    if let Some(&(i, j)) = deltas.get(&r) {
        choice[i] = j;
    } else {
        let mut found = None;
        'outer: for i in 0..N {
            for j in 0..opts[i].len() {
                let d = opts[i][j].1 - opts[i][choice[i]].1;
                if d == 0 {
                    continue;
                }
                if let Some(&(i2, j2)) = deltas.get(&(r - d)) {
                    if i2 != i {
                        found = Some((i, j, i2, j2));
                        break 'outer;
                    }
                }
            }
        }
        let (i, j, i2, j2) = found?;
        choice[i] = j;
        choice[i2] = j2;
    }
    let s2: Vec<i64> = (0..N).map(|i| opts[i][choice[i]].0).collect();
    let s1 = weak_s1(c, lambda, &s2);
    assert_eq!(norm(&s1) + norm(&s2), target);
    Some(s2)
}

/// Re-encode the public key `0x09 ‖ h` with 14-bit fields (no range check on `h`).
fn pk_with(pk: &[u8], f: impl FnOnce(&mut [u16; N])) -> Vec<u8> {
    let mut h = [0u16; N];
    // decode the raw 14-bit fields (modq_decode would reject values >= q)
    for (i, hi) in h.iter_mut().enumerate() {
        let bit = 14 * i;
        let mut v = 0u32;
        for k in 0..3 {
            if bit / 8 + k < PK_LEN - 1 {
                v |= (pk[1 + bit / 8 + k] as u32) << (8 * k);
            }
        }
        *hi = ((v >> (bit % 8)) & 0x3FFF) as u16;
    }
    f(&mut h);
    let mut out = vec![pk[0]; PK_LEN];
    codec::modq_encode(&h, &mut out[1..]);
    out
}

/// A plausible bunker-mode intent preimage (`ZOLANA-BUNKER-INTENT-V2 ‖ chain ‖ vault ‖ …`).
fn intent_like(rng: &mut ChaCha20Rng) -> Vec<u8> {
    let mut m = b"ZOLANA-BUNKER-INTENT-V2".to_vec();
    m.extend_from_slice(&[7u8; 32]);
    m.extend_from_slice(&rand_bytes(rng, 32));
    m.extend_from_slice(&3u64.to_le_bytes());
    m.extend_from_slice(&41u64.to_le_bytes());
    m.extend_from_slice(&1_800_000_600i64.to_le_bytes());
    m.push(1); // Withdraw
    m.extend_from_slice(&2_500_000_000u64.to_le_bytes());
    m.extend_from_slice(&rand_bytes(rng, 32));
    m
}

struct Gen {
    vectors: Vec<Value>,
    stages: Vec<Value>,
}

impl Gen {
    fn add(&mut self, name: &str, pk: &[u8], sig: &[u8], ctx: &[u8], msg: &[u8]) -> bool {
        let expect = ref_verify(pk, sig, ctx, msg);
        self.vectors.push(json!({
            "name": name, "expect": expect,
            "pk": hex(pk), "sig": hex(sig), "ctx": hex(ctx), "msg": hex(msg),
        }));
        expect
    }
    fn must(&mut self, name: &str, want: bool, pk: &[u8], sig: &[u8], ctx: &[u8], msg: &[u8]) {
        let got = self.add(name, pk, sig, ctx, msg);
        assert_eq!(got, want, "generator: {name} should be {want} under fn-dsa-vrfy");
    }
    fn stage(&mut self, pk: &[u8], ctx: &[u8], msg: &[u8], sig: &[u8]) {
        let hk = hashed_vrfykey_from_vrfykey(pk);
        let mu = compute_mu(&hk, &DomainContext(ctx), &HASH_ID_RAW, msg);
        let mut c = [0u16; N];
        hash_to_point(&sig[1..41], &mu, &mut c);
        self.stages.push(json!({
            "pk": hex(pk), "ctx": hex(ctx), "msg": hex(msg), "nonce": hex(&sig[1..41]),
            "hk": hex(&hk), "mu": hex(&mu), "c": c.to_vec(),
        }));
    }
}

/// Build the vector set (deterministic).
pub fn generate() -> Value {
    let mut rng = seeded("lean-svm fndsa512 vectors v1");
    let mut g = Gen { vectors: vec![], stages: vec![] };
    let keys: Vec<KeyPair> = (0..3).map(|_| keygen(&mut rng)).collect();
    let k0 = &keys[0];

    // -- real signatures: bunker-shaped message and context
    let intent = intent_like(&mut rng);
    let sig0 = sign(k0, &mut rng, BUNKER_CTX, &intent);
    g.must("bunker-intent", true, &k0.pk, &sig0, BUNKER_CTX, &intent);
    g.stage(&k0.pk, BUNKER_CTX, &intent, &sig0);
    // re-encoding a real s₂ with our writer reproduces the reference bytes
    assert_eq!(make_sig(&sig0[1..41], &decode_s2(&sig0)).0, sig0, "encoder matches comp_encode");

    // message / context lengths around the SHAKE256 rate (μ input = 66 + |ctx| + |msg| bytes)
    let shapes: [(usize, usize); 12] = [
        (0, 0), (0, 1), (0, 69), (0, 70), (0, 71), (0, 205), (0, 206), (0, 1000),
        (21, 48), (70, 0), (255, 0), (255, 300),
    ];
    for (n, &(cl, ml)) in shapes.iter().enumerate() {
        let kp = &keys[n % 3];
        let ctx = rand_bytes(&mut rng, cl);
        let msg = rand_bytes(&mut rng, ml);
        let sig = sign(kp, &mut rng, &ctx, &msg);
        g.must(&format!("valid-ctx{cl}-msg{ml}"), true, &kp.pk, &sig, &ctx, &msg);
        if n % 4 == 0 {
            g.stage(&kp.pk, &ctx, &msg, &sig);
        }
    }

    // -- mutations of the bunker vector (expectations from fn-dsa-vrfy)
    let (pk, sig, ctx, msg) = (&k0.pk, &sig0, BUNKER_CTX, &intent);
    let mut m = msg.clone();
    *m.last_mut().unwrap() ^= 1;
    g.must("msg-last-byte-flipped", false, pk, sig, ctx, &m);
    g.must("msg-truncated", false, pk, sig, ctx, &msg[..msg.len() - 1]);
    let mut m = msg.clone();
    m.push(0);
    g.must("msg-extended", false, pk, sig, ctx, &m);
    let mut c2 = ctx.to_vec();
    c2[0] ^= 0x20;
    g.must("ctx-flipped", false, pk, sig, &c2, msg);
    g.must("ctx-empty", false, pk, sig, b"", msg);
    // the context is length-prefixed: moving a byte from ctx to msg changes μ
    let mut m = vec![*ctx.last().unwrap()];
    m.extend_from_slice(msg);
    g.must("ctx-msg-boundary-shift", false, pk, sig, &ctx[..ctx.len() - 1], &m);
    g.must("other-key", false, &keys[1].pk, sig, ctx, msg);
    for (name, hdr) in [("pk-header-0a", 0x0Au8), ("pk-header-19", 0x19), ("pk-header-89", 0x89)] {
        let mut p = pk.clone();
        p[0] = hdr;
        g.must(name, false, &p, sig, ctx, msg);
    }
    g.must("pk-coeff0-eq-q", false, &pk_with(pk, |h| h[0] = 12289), sig, ctx, msg);
    g.must("pk-coeff511-max", false, &pk_with(pk, |h| h[511] = 16383), sig, ctx, msg);
    g.must("pk-coeff7-changed", false, &pk_with(pk, |h| h[7] = (h[7] + 1) % 12289), sig, ctx, msg);
    for (name, hdr) in [("sig-header-3a", 0x3Au8), ("sig-header-38", 0x38), ("sig-header-29", 0x29)] {
        let mut s = sig.clone();
        s[0] = hdr;
        g.must(name, false, pk, &s, ctx, msg);
    }
    let mut s = sig.clone();
    s[20] ^= 0x10;
    g.must("nonce-flipped", false, pk, &s, ctx, msg);
    for pos in [41usize, 42, 300, 500, 600] {
        let mut s = sig.clone();
        s[pos] ^= 0x04;
        g.add(&format!("s2-byte{pos}-flipped"), pk, &s, ctx, msg);
    }
    let s2 = decode_s2(sig);
    let nonce = &sig[1..41];
    let (_, bits) = make_sig(nonce, &s2);
    // a one bit right after the last coefficient (inside its byte, or the first padding byte)
    let mut s = sig.clone();
    s[41 + bits / 8] |= 1 << (bits % 8);
    g.must("s2-unused-bit-set", false, pk, &s, ctx, msg);
    let mut s = sig.clone();
    s[SIG_LEN - 1] = 0x80;
    g.must("s2-last-padding-byte-set", false, pk, &s, ctx, msg);
    // -0, out-of-range and boundary magnitudes
    let zero_at = s2.iter().position(|&x| x == 0).unwrap_or(5);
    let mut w = BitW::new();
    for (i, &x) in s2.iter().enumerate() {
        if i == zero_at {
            w.coeff(true, 0);
        } else {
            w.coeff(x < 0, x.unsigned_abs());
        }
    }
    let mut s = vec![0x39u8];
    s.extend_from_slice(nonce);
    s.extend_from_slice(&w.finish(BODY_LEN));
    g.must("s2-minus-zero", false, pk, &s, ctx, msg);
    for (name, v) in [("s2-coeff-841", 841i64), ("s2-coeff-minus-841", -841), ("s2-coeff-840", 840)] {
        let mut t = s2.clone();
        t[3] = v;
        g.must(name, false, pk, &make_sig(nonce, &t).0, ctx, msg);
    }
    g.must("s2-all-zero", false, pk, &make_sig(nonce, &[0i64; N]).0, ctx, msg);
    // the encoding runs out of bits (every coefficient 840 needs 15 bits; 512 × 15 > 5000)
    g.must("s2-runs-out-of-data", false, pk, &make_sig(nonce, &[840i64; N]).0, ctx, msg);

    // -- weak keys h = λ: forged signatures at the exact acceptance boundaries
    let lam = 111i64;
    let wpk = weak_pk(lam as u16);
    let wmsg = intent_like(&mut rng);
    let rounded = |c: &[i64]| c.iter().map(|&ci| round_div(ci, lam)).collect::<Vec<i64>>();
    let (n0, t0) = forge(&wpk, BUNKER_CTX, &wmsg, &mut rng, |c, _| Some(rounded(c)));
    g.must("weak-key-forgery", true, &wpk, &make_sig(&n0, &t0).0, BUNKER_CTX, &wmsg);
    g.stage(&wpk, BUNKER_CTX, &wmsg, &make_sig(&n0, &t0).0);
    for target in [840i64, 841, -840, -841] {
        let (n1, t1) = forge(&wpk, BUNKER_CTX, &wmsg, &mut rng, |c, _| {
            if (c[0] - target).rem_euclid(lam) != 0 {
                return None;
            }
            let mut t = rounded(c);
            t[0] = (c[0] - target) / lam;
            (t[0].abs() <= 127 && weak_s1(c, lam, &t)[0] == target).then_some(t)
        });
        g.must(&format!("weak-s1-eq-{target}"), target.abs() <= B_INF, &wpk, &make_sig(&n1, &t1).0, BUNKER_CTX, &wmsg);
    }
    for v in [840i64, -840] {
        let (n1, t1) = forge(&wpk, BUNKER_CTX, &wmsg, &mut rng, |c, _| {
            let mut t = rounded(c);
            t[0] = v;
            (weak_s1(c, lam, &t)[0].abs() <= B_INF).then_some(t)
        });
        g.must(&format!("weak-s2-eq-{v}"), true, &wpk, &make_sig(&n1, &t1).0, BUNKER_CTX, &wmsg);
    }
    for (name, target, want) in [("weak-norm-eq-bound", SQBETA, true), ("weak-norm-bound-plus-1", SQBETA + 1, false)] {
        let (n1, t1) = forge(&wpk, BUNKER_CTX, &wmsg, &mut rng, |c, r| norm_target(c, lam, target, r));
        g.must(name, want, &wpk, &make_sig(&n1, &t1).0, BUNKER_CTX, &wmsg);
    }

    json!({
        "generator": "svm-runner fndsa512-gen: fn-dsa / fn-dsa-vrfy 0.4.0, seed \"lean-svm fndsa512 vectors v1\"",
        "vectors": g.vectors,
        "stages": g.stages,
    })
}

pub fn write_vectors(path: Option<String>) {
    let path = path.map(PathBuf::from).unwrap_or_else(|| {
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../tests/fndsa512/vectors.json")
    });
    let v = generate();
    std::fs::create_dir_all(path.parent().unwrap()).unwrap();
    std::fs::write(&path, serde_json::to_string_pretty(&v).unwrap() + "\n").unwrap();
    println!("wrote {} ({} vectors, {} stages)", path.display(), v["vectors"].as_array().unwrap().len(),
        v["stages"].as_array().unwrap().len());
}

struct Chain {
    svm: LiteSVM,
    payer: Keypair,
    program: Address,
}

impl Chain {
    fn new(so: &[u8]) -> Self {
        let mut svm = LiteSVM::new();
        let payer = Keypair::new();
        let program = Address::new_unique();
        svm.add_program(program, so).unwrap();
        svm.airdrop(&payer.pubkey(), 100_000_000_000).unwrap();
        Chain { svm, payer, program }
    }

    /// Run the verifier; `(accepted, CU)`. Panics if the program crashed instead of rejecting.
    fn run(&mut self, name: &str, data: Vec<u8>) -> (bool, u64) {
        let compute_budget: Address = address!("ComputeBudget111111111111111111111111111111");
        let mut cu_limit = vec![2u8];
        cu_limit.extend_from_slice(&1_400_000u32.to_le_bytes());
        let ixs = [
            Instruction { program_id: compute_budget, accounts: vec![], data: cu_limit },
            Instruction { program_id: self.program, accounts: vec![], data },
        ];
        let message = Message::new(&ixs, Some(&self.payer.pubkey()));
        let tx = Transaction::new(&[&self.payer], message, self.svm.latest_blockhash());
        let res = self.svm.send_transaction(tx);
        self.svm.expire_blockhash();
        match res {
            Ok(meta) => (true, meta.compute_units_consumed),
            Err(e) => {
                let s = format!("{:?}", e.err);
                let code = s
                    .find("Custom(")
                    .and_then(|i| s[i + 7..].split(')').next())
                    .and_then(|x| x.parse::<u32>().ok());
                assert!(
                    code.is_some_and(|c| PROGRAM_ERRORS.contains(&c)),
                    "{name}: verifier failed without one of its custom errors: {s} | {}",
                    e.meta.logs.join(" | ")
                );
                (false, e.meta.compute_units_consumed)
            }
        }
    }
}

pub fn test() {
    let so = load_so("fndsa512_verify.so");
    let mut chain = Chain::new(&so);

    // 1. committed vectors
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../tests/fndsa512/vectors.json");
    let json: Value = serde_json::from_str(&std::fs::read_to_string(&path).expect("vectors.json")).expect("json");
    let vectors = json["vectors"].as_array().unwrap();
    let (mut bunker_cu, mut max_cu) = (0u64, 0u64);
    for v in vectors {
        let name = v["name"].as_str().unwrap();
        let get = |k: &str| unhex(v[k].as_str().unwrap());
        let (pk, sig, ctx, msg) = (get("pk"), get("sig"), get("ctx"), get("msg"));
        let expect = v["expect"].as_bool().unwrap();
        assert_eq!(ref_verify(&pk, &sig, &ctx, &msg), expect, "{name}: vectors.json disagrees with fn-dsa-vrfy");
        let (ok, cu) = chain.run(name, ix_data(&pk, &sig, &ctx, &msg));
        if std::env::var("FNDSA_VERBOSE").is_ok() {
            println!("  {name:<28} {:<5} CU={cu}", if ok { "ok" } else { "err" });
        }
        assert_eq!(ok, expect, "FN-DSA-512 vector {name}: on-chain {ok}, fn-dsa-vrfy {expect}");
        if ok {
            max_cu = max_cu.max(cu);
        }
        if name == "bunker-intent" {
            bunker_cu = cu;
        }
    }

    // 2. differential fuzz against fn-dsa-vrfy
    let iters: usize = std::env::var("FNDSA_FUZZ").ok().and_then(|s| s.parse().ok()).unwrap_or(300);
    let seed = std::env::var("FNDSA_SEED").unwrap_or_default();
    let mut rng = seeded(&format!("lean-svm fndsa512 fuzz v1{seed}"));
    let keys: Vec<KeyPair> = (0..4).map(|_| keygen(&mut rng)).collect();
    let (mut accepted, mut rejected) = (0usize, 0usize);
    for it in 0..iters {
        let kp = &keys[it % keys.len()];
        let mut ctx = match rng.next_u32() % 4 {
            0 => vec![],
            1 => BUNKER_CTX.to_vec(),
            _ => {
                let n = (rng.next_u32() % 256) as usize;
                rand_bytes(&mut rng, n)
            }
        };
        let mut msg = {
            let n = (rng.next_u32() % 700) as usize;
            rand_bytes(&mut rng, n)
        };
        let mut sig = sign(kp, &mut rng, &ctx, &msg);
        let mut pk = kp.pk.clone();
        let flip = |b: &mut [u8], r: u32| {
            let i = (r as usize / 8) % b.len();
            b[i] ^= 1 << (r % 8);
        };
        let kind = rng.next_u32() % 10;
        match kind {
            0..=3 => {}
            4 => flip(&mut sig[..], rng.next_u32()),
            5 => {
                // a flip inside the compressed s₂ (most likely to reach deep decoder paths)
                let r = rng.next_u32();
                let i = 41 + (r as usize >> 3) % BODY_LEN;
                sig[i] ^= 1 << (r & 7);
            }
            6 if !msg.is_empty() => flip(&mut msg[..], rng.next_u32()),
            6 => msg.push(0),
            7 if !ctx.is_empty() => flip(&mut ctx[..], rng.next_u32()),
            7 => ctx.push(0),
            8 => flip(&mut pk[..], rng.next_u32()),
            _ => pk = keys[(it + 1) % keys.len()].pk.clone(),
        }
        let expect = ref_verify(&pk, &sig, &ctx, &msg);
        let (ok, cu) = chain.run(&format!("fuzz#{it}"), ix_data(&pk, &sig, &ctx, &msg));
        assert_eq!(ok, expect, "fuzz #{it} (mutation {kind}, ctx {} B, msg {} B): on-chain {ok}, fn-dsa-vrfy {expect}",
            ctx.len(), msg.len());
        if ok {
            accepted += 1;
            max_cu = max_cu.max(cu);
        } else {
            rejected += 1;
        }
    }
    println!(
        "[PASS] FnDsa512     | .so = {:>6} B | {}/{} vectors + {iters} fuzz cases ({accepted} valid, {rejected} invalid) match fn-dsa-vrfy 0.4.0 | CUs: bunker intent={bunker_cu}, max valid={max_cu}",
        so.len(), vectors.len(), vectors.len()
    );
}
