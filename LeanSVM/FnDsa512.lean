/-
  LeanSVM.FnDsa512
  Pure, zero-dependency FN-DSA-512 signature **verification** (`logn = 9`), byte-compatible
  with Thomas Pornin's `fn-dsa-vrfy` 0.4.0 in raw-message mode:

    VerifyingKeyStandard::decode(pk)?.verify(sig, &DomainContext(ctx), &HASH_ID_RAW, msg)

  FN-DSA is the draft standardisation of Falcon. It keeps Falcon's lattice, ring and norm
  bound and changes the encodings and hashing. Differences from round-3 Falcon
  (`LeanSVM.Falcon512`), all taken from the `fn-dsa` sources:
  - Public key `0x09 ‖ modq_encode(ĥ)`: 512 × 14-bit fields packed **little-endian** (field
    `i` is bits `[14i, 14i + 14)` of the body read as a little-endian integer), each `< q`.
    The fields are `h` in **NTT representation**, not its coefficients: `fn-dsa`'s key
    generation stores `mqpoly_div_small_nttx(f, g)`, and its verifier multiplies `NTT(s₂)` by
    the decoded key pointwise. Field `i` is `ĥᵢ = h(ωᵢ)` with `ωᵢ = ψ^{2·brv₉(i)+1}` and
    `ψ = 49 = 7²`, where `7` is the primitive 2048-th root of unity behind `fn-dsa`'s `GM`
    twiddle table (`GM[i] = 7^{rev₁₀(i)}·2³² mod q`).
  - Signature: exactly 666 bytes, `0x39 ‖ nonce[40] ‖ comp_encode(s₂)`. The bit stream is
    read **least-significant bit first**: sign bit, 7 low bits of `|s₂ᵢ|` (LSB first), then
    the unary high part (zeros ended by a one). `|s₂ᵢ| ≤ 840` (`B_INF`), `-0` is rejected,
    and every bit after the last coefficient must be zero.
  - Message representative: `hk = SHAKE256(pk)[0..64]`, then
    `μ = SHAKE256(hk ‖ 0x00 ‖ len(ctx) ‖ ctx ‖ msg)[0..64]`, with `len(ctx) ≤ 255`.
  - HashToPoint: `SHAKE256(nonce ‖ μ)` read as **little-endian** 16-bit words, kept iff
    `< 5q = 61445`, reduced `mod q`.
  - Acceptance: `s₁ = c − s₂·h  mod (q, xⁿ+1)`, centred in `(-q/2, q/2]`. Accept iff every
    `|s₁ᵢ| ≤ 840`, `‖s₂‖² ≠ 0`, and `‖s₁‖² + ‖s₂‖² ≤ ⌊β²⌋ = 34034726`. This is exactly
    `fn-dsa`'s `norm1 < norm2.wrapping_neg() && norm1 + norm2 <= SQBETA` with its saturating
    `norm1` (`fnDsaNormCheck_eq` below).

  `verifySpec` interpolates `h` from `ĥ` with the explicit formula `hₖ = n⁻¹ Σᵢ ĥᵢ ωᵢ⁻ᵏ` and
  multiplies with the schoolbook product `LeanSVM.Falcon512.mulSpec` (the definitions are the
  specification); `verify` uses `INTT(NTT(s₂) ⊙ ĥ)` with the same CT/GS layout as
  `LeanSVM.Falcon512` but `ψ = 49`, i.e. exactly `fn-dsa`'s `mqpoly_int_to_NTT` order.

  This matches `fn-dsa` 0.4.0, the implementation bunker-mode signs with. The FN-DSA standard
  was still a draft when that crate was released; a later revision may change encodings.

  Both take HashToPoint `fuel` = 64 squeeze blocks, the same bound as the on-chain program
  (`Examples.FnDsa512Verify`). `fn-dsa` has no bound; the two can only differ if fewer than
  512 of 4,352 16-bit samples are accepted, which has probability far below `2⁻¹⁰⁰⁰⁰`.

  Proved here (zero `sorry`, kernel axioms only `propext`, `Classical.choice`, `Quot.sound`):
  the decoders only produce in-range coefficients, the acceptance predicate equals `fn-dsa`'s
  32-bit formula on every reachable input, and a `u64` accumulator cannot overflow.
  `verify = verifySpec` for all inputs (NTT ≡ evaluation at the `ωᵢ`, and `keyPoly` inverts
  it) is proved in `LeanSVM.FnDsaNttCorrect` (`LeanSVM.FnDsaNttCorrect.verify_eq_verifySpec`).
  Not proved: equality with `fn-dsa-vrfy` itself. It is checked by differential tests
  (`FnDsaVectors` and the `svm-runner fndsa512` fuzz loop, which signs and verifies with the
  `fn-dsa` crates).
-/
import LeanSVM.Falcon512

namespace LeanSVM.FnDsa512

open LeanSVM.Shake256
open LeanSVM.Falcon512 (q n sigBound nonceLen pkHeader sigHeader hashBound modq center sqNorm
  mulSpec readUnary brv9)

/-! ## Parameters -/

/-- `B_INF`: the L∞ bound on both `s₁` and `s₂`. -/
def bInf : Nat := 840
/-- FN-DSA-512 signatures have exactly this length. -/
def sigLen : Nat := 666
/-- Length of the compressed `s₂` after header and nonce. -/
def s2Len : Nat := 625
/-- Hashed key and `μ` lengths. -/
def hkLen : Nat := 64
def muLen : Nat := 64
/-- HashToPoint squeeze blocks (see the header). -/
def htpFuel : Nat := 64

theorem sigLen_split : sigLen = 1 + nonceLen + s2Len := by decide

/-! ## Public key: `0x09 ‖ 512 × 14-bit little-endian fields` (NTT-domain values) -/

/-- Little-endian integer of a byte string. -/
def leNat (bs : List UInt8) : Nat :=
  bs.foldr (fun b acc => acc * 256 + b.toNat) 0

/-- The 512 raw 14-bit fields of a 896-byte body, field 0 first. -/
def pkFields (body : List UInt8) : List Nat :=
  let x := leNat body
  (List.range n).map fun i => (x >>> (14 * i)) % 16384

def decodePk (pk : List UInt8) : Option (Array Nat) :=
  match pk with
  | hdr :: body =>
    if hdr != pkHeader || body.length != 896 then none
    else
      let h := pkFields body
      if h.all (· < q) then some h.toArray else none
  | [] => none

/-! ## Signature: `0x39 ‖ nonce ‖ comp_encode(s₂)`, LSB-first bit stream -/

/-- Bits of a byte string, least-significant bit of each byte first. -/
def bitsOfLE (bs : List UInt8) : List Bool :=
  bs.flatMap fun b => [b.toNat.testBit 0, b.toNat.testBit 1, b.toNat.testBit 2, b.toNat.testBit 3,
                       b.toNat.testBit 4, b.toNat.testBit 5, b.toNat.testBit 6, b.toNat.testBit 7]

/-- Value of a bit list read least-significant bit first. -/
def bitsToNatLE (bs : List Bool) : Nat :=
  bs.foldr (fun b acc => 2 * acc + (if b then 1 else 0)) 0

/-- One compressed coefficient: sign bit, 7 low bits (LSB first), unary high part. -/
def decodeCoeff : List Bool → Option (Int × List Bool)
  | s :: l0 :: l1 :: l2 :: l3 :: l4 :: l5 :: l6 :: rest =>
    match readUnary rest 0 with
    | none => none
    | some (z, rest') =>
      let m := bitsToNatLE [l0, l1, l2, l3, l4, l5, l6] + 128 * z
      if m > bInf then none
      else if s && m == 0 then none
      else some ((if s then -(m : Int) else (m : Int)), rest')
  | _ => none

def decodeCoeffs : Nat → List Bool → Option (List Int × List Bool)
  | 0, bits => some ([], bits)
  | k + 1, bits =>
    match decodeCoeff bits with
    | none => none
    | some (c, rest) =>
      match decodeCoeffs k rest with
      | none => none
      | some (cs, rest') => some (c :: cs, rest')

/-- `comp_decode` of the bytes after the nonce: 512 coefficients, then only zero bits. -/
def decodeS2 (body : List UInt8) : Option (Array Int) :=
  match decodeCoeffs n (bitsOfLE body) with
  | none => none
  | some (s2, rest) => if rest.any id then none else some s2.toArray

/-- Split a signature into `(nonce, s₂)`. -/
def decodeSig (sig : List UInt8) : Option (List UInt8 × Array Int) :=
  match sig with
  | hdr :: rest =>
    if hdr != sigHeader || sig.length != sigLen then none
    else
      match decodeS2 (rest.drop nonceLen) with
      | none => none
      | some s2 => some (rest.take nonceLen, s2)
  | [] => none

/-! ## Hashing: hashed key, `μ`, HashToPoint -/

/-- `hk = SHAKE256(pk)[0..64]` (`hashed_vrfykey_from_vrfykey`). -/
def hashedKey (pk : List UInt8) : List UInt8 := shake256 pk hkLen

/-- `μ = SHAKE256(hk ‖ 0x00 ‖ len(ctx) ‖ ctx ‖ msg)[0..64]` (`compute_mu`, raw message). -/
def computeMu (pk ctx msg : List UInt8) : List UInt8 :=
  shake256 (hashedKey pk ++ [0, UInt8.ofNat ctx.length] ++ ctx ++ msg) muLen

/-- Accepted samples of one 136-byte squeeze block (68 little-endian 16-bit words). -/
def blockSamples : List UInt8 → List Nat
  | b0 :: b1 :: rest =>
    let w := b0.toNat + 256 * b1.toNat
    if w < hashBound then (w % q) :: blockSamples rest else blockSamples rest
  | _ => []

/-- Squeeze blocks until 512 samples are accepted, at most `fuel` blocks. -/
def hashToPointLoop (st : LeanSVM.Keccak256.State) (acc : List Nat) : Nat → Option (Array Nat)
  | 0 => none
  | fuel + 1 =>
    let acc' := acc ++ blockSamples (rateBytes st)
    if acc'.length ≥ n then some (acc'.take n).toArray
    else hashToPointLoop (LeanSVM.Keccak256.permute st) acc' fuel

def hashToPoint (nonce mu : List UInt8) : Option (Array Nat) :=
  hashToPointLoop (absorb (nonce ++ mu)) [] htpFuel

/-! ## Ring arithmetic with an NTT-domain key (`ψ = 49`) -/

/-- `ψ = 7² mod q`: a primitive 1024-th root of unity (`ψ⁵¹² ≡ -1`). -/
def psi : Nat := 49
def psiInv : Nat := psi ^ (2 * n - 1) % q
def nInv : Nat := n ^ (q - 2) % q

/-- `zetas[k] = ψ^{brv(k)}`, `izetas[k] = ψ^{-brv(k)}` for `k < 512`. -/
def zetas : Array Nat := (List.range n).toArray.map fun k => psi ^ brv9 k % q
def izetas : Array Nat := (List.range n).toArray.map fun k => psiInv ^ brv9 k % q

/-- One Cooley–Tukey level of half-length `len`: block `b` uses `zetas[n/(2len) + b]`. This
    is `fn-dsa`'s `mqpoly_int_to_NTT` level (`GM[i + m]`, `m = n/(2len)`). -/
def nttLevel (len : Nat) (a : Array Nat) : Array Nat :=
  (List.range (n / (2 * len))).foldl (fun a blk =>
    let z := zetas[n / (2 * len) + blk]!
    (List.range len).foldl (fun a j =>
      let i := blk * 2 * len + j
      let x := a[i]!
      let t := z * a[i + len]! % q
      (a.set! i ((x + t) % q)).set! (i + len) ((x + q - t) % q)) a) a

/-- One Gentleman–Sande level (inverse of `nttLevel` up to a factor 2). -/
def inttLevel (len : Nat) (a : Array Nat) : Array Nat :=
  (List.range (n / (2 * len))).foldl (fun a blk =>
    let z := izetas[n / (2 * len) + blk]!
    (List.range len).foldl (fun a j =>
      let i := blk * 2 * len + j
      let x := a[i]!
      let y := a[i + len]!
      (a.set! i ((x + y) % q)).set! (i + len) (z * ((x + q - y) % q) % q)) a) a

def levels : List Nat := [256, 128, 64, 32, 16, 8, 4, 2, 1]

def ntt (a : Array Nat) : Array Nat := levels.foldl (fun a len => nttLevel len a) a
def intt (a : Array Nat) : Array Nat :=
  (levels.reverse.foldl (fun a len => inttLevel len a) a).map fun x => x * nInv % q

/-- Fast product with an NTT-domain key: `INTT(NTT(a) ⊙ ĥ)`. -/
def mulKeyNtt (a hh : Array Nat) : Array Nat :=
  let fa := ntt a
  intt ((List.range n).toArray.map fun i => fa[i]! * hh[i]! % q)

/-- Evaluation point of NTT slot `i`: `ωᵢ = ψ^{2·brv₉(i)+1}` (and its inverse). -/
def omega (i : Nat) : Nat := psi ^ (2 * brv9 i + 1) % q
def omegaInv (i : Nat) : Nat := psiInv ^ (2 * brv9 i + 1) % q

/-- **Specification** of the key encoding: the polynomial `h` whose evaluations at the `ωᵢ`
    are `ĥ`, by the interpolation formula `hₖ = n⁻¹ Σᵢ ĥᵢ ωᵢ⁻ᵏ` (the `ωᵢ` are the 512 roots
    of `x⁵¹² + 1`). -/
def keyPoly (hh : Array Nat) : Array Nat := Id.run do
  let mut acc := Array.replicate n 0
  for i in [0:n] do
    let w := omegaInv i
    let mut p := 1
    for k in [0:n] do
      acc := acc.set! k ((acc[k]! + hh[i]! * p) % q)
      p := p * w % q
  return acc.map fun x => x * nInv % q

/-- **Specification** product with an NTT-domain key: interpolate, then schoolbook. -/
def mulKeySpec (a hh : Array Nat) : Array Nat :=
  mulSpec a (keyPoly hh)

/-! ## Verification -/

/-- Shared pipeline of both verifiers, parameterised by the product `s₂ · h` (taking `s₂ mod q`
    and the decoded NTT-domain key `ĥ`). -/
def verifyWith (mul : Array Nat → Array Nat → Array Nat)
    (pk sig ctx msg : List UInt8) : Bool :=
  if ctx.length > 255 then false
  else
    match decodePk pk, decodeSig sig with
    | some h, some (nonce, s2) =>
      match hashToPoint nonce (computeMu pk ctx msg) with
      | none => false
      | some c =>
        let t := mul (s2.map modq) h
        let s1 := (List.range n).map fun i =>
          center (modq (((c[i]! : Nat) : Int) - ((t[i]! : Nat) : Int)))
        let norm2 := sqNorm s2.toList
        s1.all (fun x => x.natAbs ≤ bInf) && norm2 != 0 && sqNorm s1 + norm2 ≤ sigBound
    | _, _ => false

/-- **Specification verifier** (interpolation + schoolbook product). -/
def verifySpec (pk sig ctx msg : List UInt8) : Bool :=
  verifyWith mulKeySpec pk sig ctx msg

/-- **Fast verifier** (NTT product, `fn-dsa`'s transform). -/
def verify (pk sig ctx msg : List UInt8) : Bool :=
  verifyWith mulKeyNtt pk sig ctx msg

/-! ## Kernel-checked facts -/

/-! ### The NTT root is `fn-dsa`'s -/

/-- `7` is a primitive 2048-th root of unity mod `q` (`7¹⁰²⁴ ≡ -1`), the `g` of `fn-dsa`'s
    `GM[i] = g^{rev₁₀(i)}·2³²` table, and `ψ = g²`. -/
theorem g_pow_1024 : 7 ^ 1024 % q = q - 1 := by decide +kernel
theorem psi_eq_g_sq : psi = 7 ^ 2 % q := by decide

/-- `ψ⁵¹² ≡ -1 (mod q)`: `ψ` is a primitive 1024-th root of unity. -/
theorem psi_pow_n : psi ^ 512 % q = q - 1 := by decide +kernel
theorem psi_pow_2n : psi ^ 1024 % q = 1 := by decide +kernel
theorem psi_mul_psiInv : psi * psiInv % q = 1 := by decide +kernel
theorem psiInv_val : psiInv = 1254 := by decide +kernel
theorem n_mul_nInv : n * nInv % q = 1 := by decide +kernel

/-- Every table entry is reduced, and `izetas` is the pointwise inverse of `zetas`. -/
theorem zetas_size : zetas.size = 512 := by decide +kernel
theorem tables_inverse :
    (List.range n).all (fun k => zetas[k]! * izetas[k]! % q == 1 && zetas[k]! < q) = true := by
  decide +kernel

/-! ### The acceptance predicate is `fn-dsa`'s 32-bit formula

`fn-dsa` computes `norm2 = Σ s₂ᵢ²` as a `u32`, and `norm1` with `mqpoly_sqnorm_binf`, which
returns `Σ s₁ᵢ²` unless some `|s₁ᵢ| > 840` (or the running sum reaches `2³¹`), in which case it
returns `0xFFFFFFFF`. It then accepts iff
`norm1 < norm2.wrapping_neg() && norm1 + norm2 <= SQBETA[9]`. -/

/-- `fn-dsa`'s final check on `u32` values, with `u32` wrap-around written out. -/
def fnDsaNormCheck (norm1 norm2 : Nat) : Bool :=
  decide (norm1 < (2 ^ 32 - norm2) % 2 ^ 32) && decide ((norm1 + norm2) % 2 ^ 32 ≤ sigBound)

/-- On every reachable input (`norm2` of a decoded `s₂`, `norm1` either saturated or the sum
    over coefficients bounded by 840), `fn-dsa`'s check is: not saturated, `norm2 ≠ 0`, and
    the total is within `⌊β²⌋`. -/
theorem fnDsaNormCheck_eq (norm1 norm2 : Nat) (h2 : norm2 ≤ 512 * (840 * 840))
    (h1 : norm1 ≤ 512 * (840 * 840) ∨ norm1 = 2 ^ 32 - 1) :
    fnDsaNormCheck norm1 norm2 =
      (decide (norm1 ≠ 2 ^ 32 - 1) && decide (norm2 ≠ 0) && decide (norm1 + norm2 ≤ sigBound)) := by
  unfold fnDsaNormCheck sigBound
  rcases h1 with h1 | h1
  · by_cases hz : norm2 = 0
    · subst hz; simp
    · have e1 : (2 ^ 32 - norm2) % 2 ^ 32 = 2 ^ 32 - norm2 := Nat.mod_eq_of_lt (by omega)
      have e2 : (norm1 + norm2) % 2 ^ 32 = norm1 + norm2 := Nat.mod_eq_of_lt (by omega)
      rw [e1, e2]
      have hlt : norm1 < 2 ^ 32 - norm2 := by omega
      have hne : norm1 ≠ 2 ^ 32 - 1 := by omega
      simp [hlt, hne, hz]
  · subst h1
    by_cases hz : norm2 = 0
    · subst hz; simp
    · have e1 : (2 ^ 32 - norm2) % 2 ^ 32 = 2 ^ 32 - norm2 := Nat.mod_eq_of_lt (by omega)
      rw [e1]
      have : ¬ (2 ^ 32 - 1 < 2 ^ 32 - norm2) := by omega
      simp [this]

/-- The running sum in `mqpoly_sqnorm_binf` never reaches `2³¹` while every `|s₁ᵢ| ≤ 840`, so
    saturation happens exactly when some coefficient exceeds the bound. -/
theorem binf_sum_lt_2pow31 : 512 * (840 * 840) < 2 ^ 31 := by decide

/-- A `u64` accumulator of `Σ s₁ᵢ²` over centred coefficients (`|s₁ᵢ| ≤ 6144`) plus
    `Σ s₂ᵢ²` (`|s₂ᵢ| ≤ 840`) cannot overflow. -/
theorem norm_accumulator_fits : 512 * (6144 * 6144) + 512 * (840 * 840) < 2 ^ 64 := by decide

/-! ### Decoder range facts -/

theorem pkFields_lt (body : List UInt8) : ∀ x ∈ pkFields body, x < 16384 := by
  intro x hx
  simp only [pkFields, List.mem_map] at hx
  obtain ⟨_, _, rfl⟩ := hx
  exact Nat.mod_lt _ (by decide)

/-- Every coefficient of a decoded public key is reduced mod `q`. -/
theorem decodePk_lt (pk : List UInt8) (h : Array Nat) (hd : decodePk pk = some h) :
    ∀ x ∈ h.toList, x < q := by
  unfold decodePk at hd
  split at hd
  · rename_i hdr body
    by_cases hb : (hdr != pkHeader || body.length != 896) = true
    · simp [hb] at hd
    · by_cases hall : ((pkFields body).all fun x => decide (x < q)) = true
      · simp only [hb, hall, ite_false, ite_true, Bool.false_eq_true, Option.some.injEq] at hd
        subst hd
        intro x hx
        simp only at hx
        exact of_decide_eq_true (List.all_eq_true.mp hall x hx)
      · simp [hb, hall] at hd
  · contradiction

/-- A decoded public key has exactly `n` coefficients. -/
theorem decodePk_size (pk : List UInt8) (h : Array Nat) (hd : decodePk pk = some h) :
    h.size = n := by
  unfold decodePk at hd
  split at hd
  · rename_i hdr body
    by_cases hb : (hdr != pkHeader || body.length != 896) = true
    · simp [hb] at hd
    · by_cases hall : ((pkFields body).all fun x => decide (x < q)) = true
      · simp only [hb, hall, ite_false, ite_true, Bool.false_eq_true, Option.some.injEq] at hd
        subst hd
        simp [pkFields]
      · simp [hb, hall] at hd
  · contradiction

/-- One decoded signature coefficient lies in `[-840, 840]`. -/
theorem decodeCoeff_range (bits rest : List Bool) (c : Int)
    (hd : decodeCoeff bits = some (c, rest)) : -840 ≤ c ∧ c ≤ 840 := by
  unfold decodeCoeff at hd
  split at hd
  · rename_i s l0 l1 l2 l3 l4 l5 l6 rest0
    cases hr : readUnary rest0 0 with
    | none => simp [hr] at hd
    | some p =>
      obtain ⟨z, rest'⟩ := p
      simp only [hr] at hd
      generalize bitsToNatLE [l0, l1, l2, l3, l4, l5, l6] + 128 * z = m at hd
      by_cases hm : m > bInf
      · simp [hm] at hd
      · by_cases hs : (s && m == 0) = true
        · simp [hm, hs] at hd
        · simp only [hm, hs, ite_false, Bool.false_eq_true, Option.some.injEq,
            Prod.mk.injEq] at hd
          obtain ⟨rfl, _⟩ := hd
          unfold bInf at hm
          split <;> omega
  · contradiction

/-- `-0` is rejected: a decoded coefficient with the sign bit set is strictly negative. -/
theorem decodeCoeff_neg_nonzero (s l0 l1 l2 l3 l4 l5 l6 : Bool) (rest0 rest : List Bool) (c : Int)
    (hd : decodeCoeff (s :: l0 :: l1 :: l2 :: l3 :: l4 :: l5 :: l6 :: rest0) = some (c, rest))
    (hs : s = true) : c < 0 := by
  subst hs
  simp only [decodeCoeff] at hd
  cases hr : readUnary rest0 0 with
  | none => simp [hr] at hd
  | some p =>
    obtain ⟨z, rest'⟩ := p
    simp only [hr] at hd
    generalize bitsToNatLE [l0, l1, l2, l3, l4, l5, l6] + 128 * z = m at hd
    by_cases hm : m > bInf
    · simp [hm] at hd
    · by_cases h0 : m = 0
      · simp [h0] at hd
      · simp only [hm, ite_false, Bool.true_and, ite_true] at hd
        have : (m == 0) = false := by simpa using h0
        simp only [this, Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at hd
        omega

end LeanSVM.FnDsa512
