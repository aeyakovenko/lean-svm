/-
  LeanSVM.Falcon512
  Pure, zero-dependency Falcon-512 signature **verification** (Falcon round-3
  specification, `logn = 9`), byte-compatible with the reference implementation's
  `falcon_verify` for the compressed and padded signature formats.

  Layout
  - Parameters: `q = 12289`, `n = 512`, `⌊β²⌋ = 34034726`.
  - `decodePk`   : `0x09 ‖ modq_encode(h)` — 512 big-endian 14-bit coefficients, each `< q`.
  - `decodeSig`  : `0x39 ‖ nonce[40] ‖ comp_encode(s₂)` — sign bit, 7 low bits, unary high
                   bits; `|s₂ᵢ| ≤ 2047`; `-0` rejected; compressed form must use exactly
                   `⌈bits/8⌉` bytes with zero padding bits; padded form is exactly 666 bytes
                   with all-zero padding.
  - `hashToPoint`: `SHAKE256(nonce ‖ msg)` read as big-endian 16-bit words, kept iff
                   `< 5q = 61445`, reduced `mod q` (Falcon `hash_to_point_vartime`).
  - `verifySpec` : `s₁ = c - s₂·h  mod (q, xⁿ+1)`, centred in `(-q/2, q/2]`, accept iff
                   `‖s₁‖² + ‖s₂‖² ≤ ⌊β²⌋`. The ring product is the schoolbook negacyclic
                   convolution: the definition is the specification.
  - `verify`     : the same pipeline with the product computed by a negacyclic NTT over
                   `ψ = 10302`, a primitive 1024-th root of unity mod `q`.

  Proved here (zero `sorry`, kernel axioms only `propext`, `Classical.choice`, `Quot.sound`):
  arithmetic facts the NTT and an on-chain `u64` implementation rely on — `ψ` has order
  exactly 1024, the inverse tables are inverses, `n⁻¹` is correct, every intermediate fits
  in 64 bits, and the decoders only produce in-range coefficients.
  `verify = verifySpec` for all inputs (NTT ≡ schoolbook) is proved in `LeanSVM.NttCorrect`
  (`LeanSVM.NttCorrect.verify_eq_verifySpec`); `FalconVectors` still runs it differentially.
-/
import LeanSVM.Shake256

namespace LeanSVM.Falcon512

open LeanSVM.Shake256

/-! ## Parameters -/

def q : Nat := 12289
def n : Nat := 512
def logn : Nat := 9
/-- `⌊β²⌋` for Falcon-512. -/
def sigBound : Nat := 34034726
def nonceLen : Nat := 40
def pkLen : Nat := 897
def paddedSigLen : Nat := 666
def pkHeader : UInt8 := 0x09
def sigHeader : UInt8 := 0x39
/-- `5q`: rejection threshold of `hashToPoint` (`⌊2¹⁶/q⌋ · q`). -/
def hashBound : Nat := 61445

/-! ## Public key: `0x09 ‖ 512 × 14-bit big-endian coefficients` -/

/-- Big-endian integer of a byte string. -/
def beNat (bs : List UInt8) : Nat :=
  bs.foldl (fun acc b => acc * 256 + b.toNat) 0

/-- The 512 raw 14-bit fields of a 896-byte body, coefficient 0 first. -/
def pkFields (body : List UInt8) : List Nat :=
  let x := beNat body
  (List.range n).map fun i => (x >>> (14 * (n - 1 - i))) % 16384

def decodePk (pk : List UInt8) : Option (Array Nat) :=
  match pk with
  | hdr :: body =>
    if hdr != pkHeader || body.length != 896 then none
    else
      let h := pkFields body
      if h.all (· < q) then some h.toArray else none
  | [] => none

/-! ## Signature: `0x39 ‖ nonce ‖ comp_encode(s₂)` -/

def bitsOf (bs : List UInt8) : List Bool :=
  bs.flatMap fun b => [b.toNat.testBit 7, b.toNat.testBit 6, b.toNat.testBit 5, b.toNat.testBit 4,
                       b.toNat.testBit 3, b.toNat.testBit 2, b.toNat.testBit 1, b.toNat.testBit 0]

/-- Count `false`s up to the terminating `true`; `none` if the bits run out. -/
def readUnary : List Bool → Nat → Option (Nat × List Bool)
  | true :: rest, z => some (z, rest)
  | false :: rest, z => readUnary rest (z + 1)
  | [], _ => none

def bitsToNat (bs : List Bool) : Nat :=
  bs.foldl (fun acc b => 2 * acc + (if b then 1 else 0)) 0

/-- One compressed coefficient: sign, 7 low bits, unary high part. -/
def decodeCoeff : List Bool → Option (Int × List Bool)
  | s :: b6 :: b5 :: b4 :: b3 :: b2 :: b1 :: b0 :: rest =>
    match readUnary rest 0 with
    | none => none
    | some (z, rest') =>
      let m := bitsToNat [b6, b5, b4, b3, b2, b1, b0] + 128 * z
      if m > 2047 then none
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

/-- `comp_decode` of the bytes after the nonce. `padded`: trailing bytes may be any number
    of zero bytes; otherwise the encoding must end inside its last byte. -/
def decodeS2 (body : List UInt8) (padded : Bool) : Option (Array Int) :=
  match decodeCoeffs n (bitsOf body) with
  | none => none
  | some (s2, rest) =>
    if rest.any id then none
    else if !padded && rest.length ≥ 8 then none
    else some s2.toArray

/-- Split a signature into `(nonce, s₂)`. -/
def decodeSig (sig : List UInt8) : Option (List UInt8 × Array Int) :=
  match sig with
  | hdr :: rest =>
    if hdr != sigHeader || rest.length < nonceLen then none
    else
      match decodeS2 (rest.drop nonceLen) (sig.length == paddedSigLen) with
      | none => none
      | some s2 => some (rest.take nonceLen, s2)
  | [] => none

/-! ## HashToPoint -/

/-- Accepted samples of one 136-byte squeeze block (68 big-endian 16-bit words). -/
def blockSamples : List UInt8 → List Nat
  | b0 :: b1 :: rest =>
    let w := b0.toNat * 256 + b1.toNat
    if w < hashBound then (w % q) :: blockSamples rest else blockSamples rest
  | _ => []

/-- Squeeze blocks until 512 samples are accepted. `fuel` bounds the number of blocks;
    running out (probability far below `2⁻¹⁰⁰⁰` with the default) yields `none`. -/
def hashToPointLoop (st : LeanSVM.Keccak256.State) (acc : List Nat) : Nat → Option (Array Nat)
  | 0 => none
  | fuel + 1 =>
    let acc' := acc ++ blockSamples (rateBytes st)
    if acc'.length ≥ n then some (acc'.take n).toArray
    else hashToPointLoop (LeanSVM.Keccak256.permute st) acc' fuel

def hashToPoint (nonce msg : List UInt8) : Option (Array Nat) :=
  hashToPointLoop (absorb (nonce ++ msg)) [] 1024

/-! ## Ring arithmetic in `ℤ_q[x]/(x⁵¹² + 1)` -/

/-- Reduce an integer into `[0, q)`. -/
def modq (x : Int) : Nat := (x % (q : Int)).toNat

/-- **Specification** product: schoolbook negacyclic convolution
    `rₖ = Σ_{i+j=k} aᵢbⱼ − Σ_{i+j=k+n} aᵢbⱼ  (mod q)`. -/
def mulSpec (a b : Array Nat) : Array Nat :=
  (List.range n).toArray.map fun k =>
    modq <| (List.range n).foldl (fun acc i =>
      let ai : Int := ((a[i]! : Nat) : Int)
      if i ≤ k then acc + ai * ((b[k - i]! : Nat) : Int)
      else acc - ai * ((b[k + n - i]! : Nat) : Int)) 0

/-- Centre `x ∈ [0, q)` into `(-q/2, q/2]`. -/
def center (x : Nat) : Int :=
  if x > q / 2 then (x : Int) - q else x

def sqNorm (v : List Int) : Nat :=
  v.foldl (fun acc x => acc + (x * x).toNat) 0

/-- Shared tail of both verifiers, parameterised by the ring product. -/
def verifyWith (mul : Array Nat → Array Nat → Array Nat)
    (pk msg sig : List UInt8) : Bool :=
  match decodePk pk, decodeSig sig with
  | some h, some (nonce, s2) =>
    match hashToPoint nonce msg with
    | none => false
    | some c =>
      let t := mul (s2.map modq) h
      let s1 := (List.range n).map fun i => center (modq (((c[i]! : Nat) : Int) - ((t[i]! : Nat) : Int)))
      sqNorm s1 + sqNorm s2.toList ≤ sigBound
  | _, _ => false

/-- **Specification verifier** (schoolbook product). -/
def verifySpec (pk msg sig : List UInt8) : Bool :=
  verifyWith mulSpec pk msg sig

/-! ## Negacyclic NTT (`ψ = 10302`, `ψ⁵¹² ≡ -1`) -/

def psi : Nat := 10302
def psiInv : Nat := psi ^ (2 * n - 1) % q
def nInv : Nat := n ^ (q - 2) % q

/-- 9-bit bit reversal. -/
def brv9 (k : Nat) : Nat :=
  (List.range 9).foldl (fun acc i => acc * 2 + (k >>> i) % 2) 0

/-- `zetas[k] = ψ^{brv(k)}`, `izetas[k] = ψ^{-brv(k)}` for `k < 512`. -/
def zetas : Array Nat := (List.range n).toArray.map fun k => psi ^ brv9 k % q
def izetas : Array Nat := (List.range n).toArray.map fun k => psiInv ^ brv9 k % q

/-- One Cooley–Tukey level of half-length `len`: block `b` uses `zetas[n/(2len) + b]`. -/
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

/-- Fast product: `INTT(NTT(a) ⊙ NTT(b))`. -/
def mulNtt (a b : Array Nat) : Array Nat :=
  let fa := ntt a
  let fb := ntt b
  intt ((List.range n).toArray.map fun i => fa[i]! * fb[i]! % q)

/-- **Fast verifier** (NTT product). -/
def verify (pk msg sig : List UInt8) : Bool :=
  verifyWith mulNtt pk msg sig

/-! ## Kernel-checked arithmetic facts -/

theorem q_prime_witness : q - 1 = 1024 * 12 := by decide

/-- `ψ⁵¹² ≡ -1 (mod q)`: `ψ` is a primitive 1024-th root of unity (its order divides 1024
    and is not a divisor of 512). -/
theorem psi_pow_n : psi ^ 512 % q = q - 1 := by decide +kernel
theorem psi_pow_2n : psi ^ 1024 % q = 1 := by decide +kernel

theorem psi_mul_psiInv : psi * psiInv % q = 1 := by decide +kernel
theorem n_mul_nInv : n * nInv % q = 1 := by decide +kernel

/-- Every table entry is reduced, and `izetas` is the pointwise inverse of `zetas`. -/
theorem zetas_size : zetas.size = 512 := by decide +kernel
theorem tables_inverse :
    (List.range n).all (fun k => zetas[k]! * izetas[k]! % q == 1 && zetas[k]! < q) = true := by
  decide +kernel

/-! ### 64-bit headroom for a `u64` implementation (sBPF registers) -/

/-- A product of two reduced values (`< q`) fits easily in 64 bits. -/
theorem mul_reduced_lt (a b : Nat) (ha : a < q) (hb : b < q) : a * b < 2 ^ 28 := by
  have : a * b < q * q := Nat.mul_lt_mul'' ha hb
  have : q * q < 2 ^ 28 := by decide
  omega

/-- A centred coefficient has absolute value at most `⌊q/2⌋ = 6144`. -/
theorem center_natAbs_le (x : Nat) (hx : x < q) : (center x).natAbs ≤ 6144 := by
  unfold center q at *
  split <;> omega

/-- A centred coefficient squared is at most `6144²`. -/
theorem center_sq_le (x : Nat) (hx : x < q) : ((center x) * (center x)).toNat ≤ 6144 * 6144 := by
  have h := center_natAbs_le x hx
  rw [← Int.natAbs_mul_self, Int.toNat_natCast]
  exact Nat.mul_le_mul h h

/-- The full squared norm of `(s₁, s₂)` with `|s₂ᵢ| ≤ 2047` and centred `s₁` is below
    `512·6144² + 512·2047² < 2⁶⁴`: a plain `u64` accumulator cannot overflow. -/
theorem norm_accumulator_fits : 512 * (6144 * 6144) + 512 * (2047 * 2047) < 2 ^ 64 := by decide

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

/-- One decoded signature coefficient lies in `[-2047, 2047]`. -/
theorem decodeCoeff_range (bits rest : List Bool) (c : Int)
    (hd : decodeCoeff bits = some (c, rest)) : -2047 ≤ c ∧ c ≤ 2047 := by
  unfold decodeCoeff at hd
  split at hd
  · rename_i s b6 b5 b4 b3 b2 b1 b0 rest0
    cases hr : readUnary rest0 0 with
    | none => simp [hr] at hd
    | some p =>
      obtain ⟨z, rest'⟩ := p
      simp only [hr] at hd
      generalize bitsToNat [b6, b5, b4, b3, b2, b1, b0] + 128 * z = m at hd
      by_cases hm : m > 2047
      · simp [hm] at hd
      · by_cases hs : (s && m == 0) = true
        · simp [hm, hs] at hd
        · simp only [hm, hs, ite_false, Bool.false_eq_true, Option.some.injEq,
            Prod.mk.injEq] at hd
          obtain ⟨rfl, _⟩ := hd
          split <;> omega
  · contradiction

/-- `-0` is rejected: a decoded coefficient with the sign bit set is strictly negative. -/
theorem decodeCoeff_neg_nonzero (s b6 b5 b4 b3 b2 b1 b0 : Bool) (rest0 rest : List Bool) (c : Int)
    (hd : decodeCoeff (s :: b6 :: b5 :: b4 :: b3 :: b2 :: b1 :: b0 :: rest0) = some (c, rest))
    (hs : s = true) : c < 0 := by
  subst hs
  simp only [decodeCoeff] at hd
  cases hr : readUnary rest0 0 with
  | none => simp [hr] at hd
  | some p =>
    obtain ⟨z, rest'⟩ := p
    simp only [hr] at hd
    generalize bitsToNat [b6, b5, b4, b3, b2, b1, b0] + 128 * z = m at hd
    by_cases hm : m > 2047
    · simp [hm] at hd
    · by_cases h0 : m = 0
      · simp [h0] at hd
      · simp only [hm, ite_false, Bool.true_and, ite_true] at hd
        have : (m == 0) = false := by simpa using h0
        simp only [this, Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at hd
        omega

end LeanSVM.Falcon512
