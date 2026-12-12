#!/usr/bin/env python3
"""Independent mathematical cross-check, not a Lean/sBPF execution test."""
Q, N, PSI = 12289, 512, 10302
INV, NI = pow(PSI, -1, Q), pow(N, -1, Q)
def br(k):
    return int(f"{k:09b}"[::-1], 2)

def intt(a):
    a = list(a)
    for length in [1, 2, 4, 8, 16, 32, 64, 128, 256]:
        nb = N // (2 * length)
        for b in range(nb):
            z = pow(INV, br(nb + b), Q)
            for j in range(length):
                i = b * 2 * length + j
                x, y = a[i], a[i + length]
                a[i] = (x + y) % Q
                a[i + length] = z * ((x + Q - y) % Q) % Q
    return [v * NI % Q for v in a]

def weights():
    rows = []
    for k in range(N):
        root = pow(INV, 2 * br(k) + 1, Q)
        row = [1]
        for _ in range(N - 1):
            row.append(row[-1] * root % Q)
        rows.append(row)
    return list(zip(*rows))

def sample(seed):
    a = []
    for _ in range(N):
        seed = (seed * 6364136223846793005 + 1442695040888963407) % 2**64
        a.append((seed >> 33) % Q)
    return a, seed

def cases():
    out = [
        ("zero", [0]*N), ("max", [Q-1]*N),
        ("alternating", [0 if i%2==0 else Q-1 for i in range(N)]),
        ("ramp", [i*24%Q for i in range(N)]),
        ("unit-last", [0]*(N-1)+[1]),
        ("dense-upper", [1000+i*97%10001 for i in range(N)])]
    seed = 43
    for t in range(16):
        a, seed = sample(seed)
        b, seed = sample(seed)
        out.extend([(f"full-{t}", a), (f"pointwise-{t}", [x*y%Q for x,y in zip(a,b)])])
    return out

def main():
    cols = weights()
    inputs = cases()
    failures = []
    for name, a in inputs:
        expected = [sum(x*w for x,w in zip(a,col))*NI%Q for col in cols]
        if intt(a) != expected:
            failures.append(name)
    print(f"{len(inputs)} cases, {len(inputs)*N} coefficients, {len(failures)} mismatching cases")
    if failures:
        raise SystemExit("Mismatches: " + ", ".join(failures))

if __name__ == "__main__":
    main()
