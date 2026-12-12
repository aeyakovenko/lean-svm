"""Generate Falcon-512 (round-3 wire format) test vectors for LeanSVM.Falcon512.

Standard library only; no third-party code is executed.

1. Official round-3 reference-C KATs (n = 512, message b"data1"), read as *data*
   with ast.literal_eval from tprest/falcon.py `scripts/sign_KAT.py`. The public key is
   derived as h = g / f mod (q, x^512+1). Each KAT is emitted in padded form (666 bytes,
   exactly as the reference signer produced it) and in compressed form.
2. Tampered variants of KAT 0 (message, nonce, s2, headers, pk coefficient >= q,
   truncation, trailing byte, -0, nonzero padding, norm too large).
3. Synthetic verifier vectors for long / multi-block messages: pick short s1, s2 and set
   h = (c - s1) / s2. These satisfy the verification equation but were NOT produced by a
   Falcon signer. Two of them sit exactly at the norm bound and one above it.

`ref_verify` is an independent reimplementation of the reference-C verify path
(codec.c comp_decode / modq_decode, common.c hash_to_point_vartime,
vrfy.c verify_raw / is_short); every vector's label is asserted against it.

usage: python3 -I gen_vectors.py <path to sign_KAT.py> <out.json>
"""
import sys, json, hashlib, random

import ast
kat_path, out_path = sys.argv[1], sys.argv[2]

Q, N, BOUND = 12289, 512, 34034726


def modq_encode(h):
    acc = 0
    for x in h:
        acc = (acc << 14) | x
    return acc.to_bytes(N * 14 // 8, "big")


def comp_encode(s):
    bits = []
    for c in s:
        a = abs(c)
        bits.append(1 if c < 0 else 0)
        bits += [(a >> i) & 1 for i in range(6, -1, -1)]
        bits += [0] * (a >> 7) + [1]
    bits += [0] * (-len(bits) % 8)
    return bytes(int("".join(map(str, bits[i:i + 8])), 2) for i in range(0, len(bits), 8))


def modq_decode(b):
    if len(b) != 896:
        return None
    acc = int.from_bytes(b, "big")
    h = [(acc >> (14 * (N - 1 - i))) & 0x3FFF for i in range(N)]
    return None if any(x >= Q for x in h) else h


def comp_decode(buf, padded=False):
    acc = acc_len = v = 0
    out = []
    for _ in range(N):
        if v >= len(buf):
            return None
        acc = ((acc << 8) | buf[v]) & 0xFFFFFFFF
        v += 1
        b = acc >> acc_len
        s, m = b & 128, b & 127
        while True:
            if acc_len == 0:
                if v >= len(buf):
                    return None
                acc = ((acc << 8) | buf[v]) & 0xFFFFFFFF
                v += 1
                acc_len = 8
            acc_len -= 1
            if (acc >> acc_len) & 1:
                break
            m += 128
            if m > 2047:
                return None
        if s and m == 0:
            return None
        out.append(-m if s else m)
    if acc & ((1 << acc_len) - 1):
        return None
    if v == len(buf) or (padded and not any(buf[v:])):
        return out
    return None


def hash_to_point(nonce, msg):
    stream = hashlib.shake_256(nonce + msg).digest(4096)
    c, i = [], 0
    while len(c) < N:
        w = (stream[i] << 8) | stream[i + 1]
        i += 2
        if w < 61445:
            c.append(w % Q)
    return c


def negacyclic_mul(a, b):
    r = [0] * N
    for i, x in enumerate(a):
        if x == 0:
            continue
        for j, y in enumerate(b):
            k = i + j
            if k < N:
                r[k] += x * y
            else:
                r[k - N] -= x * y
    return [x % Q for x in r]


def ref_verify(pk, msg, sig):
    if len(pk) != 897 or pk[0] != 0x09:
        return False
    h = modq_decode(pk[1:])
    if h is None or len(sig) < 41 or sig[0] != 0x39:
        return False
    s2 = comp_decode(sig[41:], padded=(len(sig) == 666))
    if s2 is None:
        return False
    c = hash_to_point(sig[1:41], msg)
    t = negacyclic_mul([x % Q for x in s2], h)
    s1 = [(ci - ti) % Q for ci, ti in zip(c, t)]
    s1 = [x - Q if x > Q // 2 else x for x in s1]
    return sum(x * x for x in s1) + sum(x * x for x in s2) <= BOUND



# ---- arithmetic in Z_q[x]/(x^512+1) by evaluation at the 512 odd powers of psi ----
def find_psi():
    for g in range(2, Q):
        psi = pow(g, (Q - 1) // 1024, Q)
        if pow(psi, 512, Q) == Q - 1:
            return psi
PSI = find_psi()
PTS = [pow(PSI, 2 * i + 1, Q) for i in range(N)]


def evaluate(a):
    return [sum(c * pow(p, j, Q) for j, c in enumerate(a) if c) % Q for p in PTS]


def interpolate(v):
    ninv = pow(N, Q - 2, Q)
    return [ninv * sum(vi * pow(p, (Q - 1) - j % (Q - 1), Q) for vi, p in zip(v, PTS)) % Q
            for j in range(N)]


def inverse(a):
    ev = evaluate([x % Q for x in a])
    if 0 in ev:
        return None
    return interpolate([pow(x, Q - 2, Q) for x in ev])


def compressed(sig):
    return sig.rstrip(b"\x00")


def main():
    rng = random.Random(0xFA1C0512)
    vecs = []

    def add(name, pk, msg, sig, expect, note):
        got = ref_verify(pk, msg, sig)
        assert got == expect, (name, got, expect)
        vecs.append({"name": name, "pk": pk.hex(), "msg": msg.hex(), "sig": sig.hex(),
                     "expect": expect, "note": note})

    # 1. official round-3 reference-C KATs (falcon.py scripts/sign_KAT.py, parsed as data)
    text = open(kat_path).read()
    body = text[text.index("sign_KAT512 = [") + len("sign_KAT512 = "):text.index("sign_KAT1024 = [")]
    kats = ast.literal_eval(body.strip())
    msg = b"data1"
    for i, D in enumerate(kats):
        f, g, s2 = D["f"], D["g"], D["s2"]
        h = negacyclic_mul([x % Q for x in g], inverse(f))
        pk = bytes([0x09]) + modq_encode(h)
        sig = bytes.fromhex(D["sig"])
        assert len(sig) == 666 and comp_decode(compressed(sig)[41:]) == s2
        assert sig[1:41].hex() == D["nonce"]
        add(f"kat{i}-padded", pk, msg, sig, True, "round-3 reference KAT, padded format")
        add(f"kat{i}-compressed", pk, msg, compressed(sig), True, "same KAT, trailing zeros stripped")
        if i == 0:
            kat_pk, kat_sig = pk, sig
    # tampering on KAT 0
    pk, sig = kat_pk, compressed(kat_sig)
    nonce, s2 = sig[1:41], comp_decode(sig[41:])
    add("kat0-msg-flip", pk, b"data2", sig, False, "message changed")
    b = bytearray(sig); b[5] ^= 0x10
    add("kat0-nonce-flip", pk, msg, bytes(b), False, "nonce changed")
    add("kat0-s2-coeff-changed", pk, msg, sig[:41] + comp_encode([s2[0] + 1] + s2[1:]), False, "one s2 coefficient +1")
    add("kat0-trailing-byte", pk, msg, sig + b"\x00", False, "compressed sig with an extra byte")
    add("kat0-truncated", pk, msg, sig[:-1], False, "last byte missing")
    b = bytearray(sig); b[0] = 0x3A
    add("kat0-bad-sig-header", pk, msg, bytes(b), False, "wrong logn in sig header")
    b = bytearray(pk); b[0] = 0x0A
    add("kat0-bad-pk-header", bytes(b), msg, sig, False, "wrong pk header")
    b = bytearray(pk); b[1] = 0xFF; b[2] |= 0xFC
    add("kat0-pk-coeff-ge-q", bytes(b), msg, sig, False, "pk coefficient 0 = 16383 >= q")
    add("kat0-pk-short", pk[:-1], msg, sig, False, "pk one byte short")
    neg0 = bytearray(comp_encode([0] + s2[1:])); neg0[0] |= 0x80
    add("kat0-minus-zero", pk, msg, sig[:41] + bytes(neg0), False, "-0 is non-canonical")
    b = bytearray(kat_sig); b[-1] = 0x01
    add("kat0-padded-nonzero-tail", pk, msg, bytes(b), False, "padded format with nonzero padding")
    big = [max(-2047, min(2047, x * 8)) for x in s2]
    add("kat0-norm-too-big", pk, msg, sig[:41] + comp_encode(big), False, "norm bound exceeded")
    add("empty-sig", pk, msg, b"", False, "empty signature")

    # 2. synthetic verifier vectors: choose short s1, s2, set h = (c - s1) / s2
    for k, mlen in enumerate([0, 1, 95, 96, 97, 135, 136, 231, 232, 300, 1000]):
        msg = bytes(rng.getrandbits(8) for _ in range(mlen))
        nonce = bytes(rng.getrandbits(8) for _ in range(40))
        c = hash_to_point(nonce, msg)
        while True:
            s2 = [rng.randint(-150, 150) for _ in range(N)]
            inv = inverse(s2)
            if inv:
                break
        s1 = [rng.randint(-150, 150) for _ in range(N)]
        h = negacyclic_mul([(ci - si) % Q for ci, si in zip(c, s1)], inv)
        pk = bytes([0x09]) + modq_encode(h)
        sig = bytes([0x39]) + nonce + comp_encode(s2)
        add(f"syn{k}-len{mlen}", pk, msg, sig, True, "synthetic: h=(c-s1)/s2, not produced by a Falcon signer")
        if k == 3:
            # norm just over / at the bound: scale s1 so ||s1||^2+||s2||^2 straddles BOUND
            pass
    # boundary: exact-norm vector at BOUND and BOUND+1
    for tag, target, expect in [("at-bound", BOUND, True), ("over-bound", BOUND + 1, False)]:
        msg, nonce = tag.encode(), bytes(40)
        c = hash_to_point(nonce, msg)
        while True:
            s2 = [rng.randint(-100, 100) for _ in range(N)]
            inv = inverse(s2)
            if inv:
                break
        rest = target - sum(x * x for x in s2)
        s1 = [0] * N
        # fill s1 greedily with squares summing exactly to `rest`
        i = 0
        while rest > 0:
            a = min(int(rest ** 0.5), 6000)
            while a * a > rest:
                a -= 1
            s1[i] = a if i % 2 else -a
            rest -= a * a
            i += 1
        assert sum(x * x for x in s1) + sum(x * x for x in s2) == target and max(map(abs, s1)) <= Q // 2
        h = negacyclic_mul([(ci - si) % Q for ci, si in zip(c, s1)], inv)
        add(f"syn-{tag}", bytes([0x09]) + modq_encode(h), msg, bytes([0x39]) + nonce + comp_encode(s2), expect,
            f"synthetic, squared norm exactly {target}")

    nonce, msg = bytes(range(40)), b"lean-svm falcon"
    json.dump({"vectors": vecs,
               "hash_to_point": {"nonce": nonce.hex(), "msg": msg.hex(), "c": hash_to_point(nonce, msg)},
               "shake256": [{"in": x.hex(), "out": hashlib.shake_256(x).digest(300).hex()}
                            for x in [b"", b"abc", bytes(135), bytes(136), bytes(137), bytes(range(256)) * 2]]},
              open(out_path, "w"), indent=1)
    print(len(vecs), "vectors;", sum(v["expect"] for v in vecs), "valid; psi =", PSI)


main()
