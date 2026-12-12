/-
  Examples.FnDsa512Verify
  On-chain FN-DSA-512 signature verifier, byte-compatible with `fn-dsa-vrfy` 0.4.0 in
  raw-message mode (`HASH_ID_RAW`) with a domain-separation context. Zero accounts, zero heap
  allocation: a pure function of the instruction data, so a program can call it by CPI the way
  it would call a precompile.

  Instruction data: `pk[897] ‖ sig[666] ‖ ctxLen : u8 ‖ ctx[ctxLen] ‖ msg`.
  Accounts: none (any passed accounts are ignored).
  Scratch: the program's own 32 KiB heap region at `0x300000000` (every invocation, CPI
  included, gets a fresh one; this program uses the first `SCRATCH_END` bytes). Nothing is
  written to any account, so the verdict is the instruction's success or failure.

  Succeeds iff `LeanSVM.FnDsa512.verify pk sig ctx msg`. Otherwise fails with a custom error:
  2 bad instruction layout, 3 bad public key, 4 bad signature encoding, 5 norm check failed
  (some `|s₁ᵢ| > 840`, `s₂ = 0`, or `‖s₁‖² + ‖s₂‖² > ⌊β²⌋`), 7 hash fuel.

  The Keccak-f[1600] round and the NTT/INTT levels are the ones of `Examples.Falcon512Verify`
  (same scratch offsets). FN-DSA-specific here: the key holds `h` in NTT representation, so
  `NTT(s₂)` is multiplied by the decoded fields directly, with `fn-dsa`'s root `ψ = 49` (not
  round-3's `10302`) so the transforms line up slot for slot; little-endian key and signature
  bit streams; `B_INF = 840`; the hashed key and `μ`; little-endian HashToPoint; and `fn-dsa`'s
  acceptance predicate.
-/
import LeanSVM
import Examples.Falcon512Verify

open LeanSVM
open Examples.Falcon512Verify (Q N BOUND N_INV H_OFF S2_OFF C_OFF ST_OFF META_OFF M_P M_Z M_NS2
  M_CNT M_ACC P_OFF SCRATCH_LEN E_IX E_PK E_SIG E_NORM E_FUEL stepUp ldw stw initKeccakTables
  permute xorStateByte tables nttLevels inttLevels pointwise)

namespace Examples.FnDsa512Verify

/-! ## Constants -/

abbrev HEAP : UInt64 := 0x300000000
/-- `fn-dsa`'s NTT root (`LeanSVM.FnDsa512.psi`). -/
abbrev PSI : UInt64 := 49
abbrev B_INF : UInt64 := 840
abbrev PK_LEN : UInt64 := 897
abbrev SIG_LEN : UInt64 := 666
/-- `pk ‖ sig ‖ ctxLen`: the fixed-size prefix of the instruction data. -/
abbrev HDR_LEN : UInt64 := 1564
/-- Bits in the compressed `s₂` (625 bytes after header and nonce). -/
abbrev S2_BITS : UInt64 := 5000

/-- The program's `u64` constants are exactly those of the pure reference `LeanSVM.FnDsa512`. -/
theorem constants_match_spec :
    B_INF.toNat = LeanSVM.FnDsa512.bInf ∧ PK_LEN.toNat = LeanSVM.Falcon512.pkLen ∧
    SIG_LEN.toNat = LeanSVM.FnDsa512.sigLen ∧ S2_BITS.toNat = 8 * LeanSVM.FnDsa512.s2Len ∧
    HDR_LEN.toNat = LeanSVM.Falcon512.pkLen + LeanSVM.FnDsa512.sigLen + 1 ∧
    Q.toNat = LeanSVM.Falcon512.q ∧ BOUND.toNat = LeanSVM.Falcon512.sigBound ∧
    PSI.toNat = LeanSVM.FnDsa512.psi ∧ N_INV.toNat = LeanSVM.FnDsa512.nInv := by
  decide +kernel

/-! ## Scratch layout additions (byte offsets in the heap; see `Examples.Falcon512Verify`) -/

abbrev M_POS : UInt64 := 48         -- SHAKE256 absorb position in the rate (0..135)
abbrev HK_OFF : UInt64 := 21760     -- hk = SHAKE256(pk)[0..64]
abbrev MU_OFF : UInt64 := 21824     -- μ  = SHAKE256(hk ‖ 0 ‖ len(ctx) ‖ ctx ‖ msg)[0..64]
/-- End of the heap bytes used (`Examples.Falcon512Verify.SCRATCH_LEN`). -/
abbrev SCRATCH_END : UInt64 := SCRATCH_LEN

/-- Everything fits in the default 32 KiB heap. -/
theorem scratch_fits_heap : SCRATCH_END.toNat ≤ 32 * 1024 ∧ MU_OFF.toNat + 64 ≤ 23808 := by
  decide +kernel

/-! ## Public key decoding (14-bit little-endian fields = NTT-domain values `ĥᵢ`) -/

def decodePk (scr pk i : UInt64) : SolanaM Unit := do
  if i < N then
    let bitpos := 14 * i
    let byte := bitpos >>> 3
    let r := bitpos &&& 7
    let b0 ← loadU8 pk byte
    let b1 ← loadU8 pk (byte + 1)
    let v ←
      if r ≤ 2 then
        pure (((b0.toUInt64 ||| (b1.toUInt64 <<< 8)) >>> r) &&& 0x3FFF)
      else do
        let b2 ← loadU8 pk (byte + 2)
        pure (((b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16)) >>> r) &&& 0x3FFF)
    SolanaM.require (v < Q) E_PK
    stw scr H_OFF i v
    decodePk scr pk (i + 1)
  else pure ()
termination_by N.toNat - i.toNat
decreasing_by exact stepUp ‹_›

/-! ## Compressed s₂ decoding (least-significant-bit-first reader over the signature body) -/

@[inline] def getBit (body p : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 body (p >>> 3)
  return (b.toUInt64 >>> (p &&& 7)) &&& 1

/-- Unary high part: read bits until a `1`, rejecting once `low + 128·zeros > 840`. -/
def unary (scr body tb low k : UInt64) : SolanaM Unit := do
  if k < 7 then
    let p ← loadU64 scr (META_OFF + M_P)
    SolanaM.require (p < tb) E_SIG
    let b ← getBit body p
    storeU64 scr (META_OFF + M_P) (p + 1)
    if b == 1 then
      storeU64 scr (META_OFF + M_Z) k
    else
      SolanaM.require (low + 128 * (k + 1) ≤ B_INF) E_SIG
      unary scr body tb low (k + 1)
  else SolanaM.fail E_SIG
termination_by 7 - k.toNat
decreasing_by exact stepUp ‹_›

def decodeS2 (scr body tb i : UInt64) : SolanaM Unit := do
  if i < N then
    let p ← loadU64 scr (META_OFF + M_P)
    SolanaM.require (p + 8 ≤ tb) E_SIG
    -- sign + 7 low bits from a 16-bit little-endian window (the second byte only contributes
    -- when `p % 8 ≠ 0`, in which case `p + 8 ≤ tb` puts it inside the body; otherwise it is
    -- the `ctxLen` byte right after the signature, shifted out)
    let byte := p >>> 3
    let b0 ← loadU8 body byte
    let b1 ← loadU8 body (byte + 1)
    let w := ((b0.toUInt64 ||| (b1.toUInt64 <<< 8)) >>> (p &&& 7)) &&& 0xFF
    let s := w &&& 1
    let low := w >>> 1
    storeU64 scr (META_OFF + M_P) (p + 8)
    unary scr body tb low 0
    let z ← loadU64 scr (META_OFF + M_Z)
    let m := low + 128 * z
    SolanaM.require (!(s == 1 && m == 0)) E_SIG
    stw scr S2_OFF i (if s == 1 then Q - m else m)
    let ns ← loadU64 scr (META_OFF + M_NS2)
    storeU64 scr (META_OFF + M_NS2) (ns + m * m)
    decodeS2 scr body tb (i + 1)
  else pure ()
termination_by N.toNat - i.toNat
decreasing_by exact stepUp ‹_›

/-- Every bit in `[p, tb)` must be zero. -/
def zeroTail (body tb p : UInt64) : SolanaM Unit := do
  if p < tb then
    let b ← getBit body p
    SolanaM.require (b == 0) E_SIG
    zeroTail body tb (p + 1)
  else pure ()
termination_by tb.toNat - p.toNat
decreasing_by exact stepUp ‹_›

/-! ## Streaming SHAKE256 on the scratch state -/

/-- Fresh SHAKE256 state, absorb position 0. -/
@[noinline] def startShake (scr : Ptr) : SolanaM Unit := do
  memset (scr + ST_OFF) 0 200
  storeU64 scr (META_OFF + M_POS) 0

/-- Absorb `src[j..len)` at the current rate position, permuting after byte 135. -/
def absorbFrom (scr src len j : UInt64) : SolanaM Unit := do
  if j < len then
    let b ← loadU8 src j
    let pos ← loadU64 scr (META_OFF + M_POS)
    xorStateByte scr pos b.toUInt64
    if pos == 135 then
      permute scr
      storeU64 scr (META_OFF + M_POS) 0
    else
      storeU64 scr (META_OFF + M_POS) (pos + 1)
    absorbFrom scr src len (j + 1)
  else pure ()
termination_by len.toNat - j.toNat
decreasing_by exact stepUp ‹_›

/-- FIPS 202 XOF padding (`0x1F … 0x80`) and the final permutation: the rate now holds the
    first output block. -/
@[noinline] def finishShake (scr : Ptr) : SolanaM Unit := do
  let pos ← loadU64 scr (META_OFF + M_POS)
  xorStateByte scr pos 0x1F
  xorStateByte scr 135 0x80
  permute scr

/-! ## HashToPoint: squeeze 16-bit little-endian words, keep `w < 5q` -/

def sampleBlock (scr t : UInt64) : SolanaM Unit := do
  if t < 68 then
    let cnt ← loadU64 scr (META_OFF + M_CNT)
    let w16 ← loadU16 scr (ST_OFF + 2 * t)
    let w := w16.toUInt64
    if cnt < N && w < 61445 then
      stw scr C_OFF cnt (w % Q)
      storeU64 scr (META_OFF + M_CNT) (cnt + 1)
    else pure ()
    sampleBlock scr (t + 1)
  else pure ()
termination_by 68 - t.toNat
decreasing_by exact stepUp ‹_›

/-- At most 64 squeeze blocks (`LeanSVM.FnDsa512.htpFuel`). -/
def squeezeLoop (scr k : UInt64) : SolanaM Unit := do
  if k < 64 then
    sampleBlock scr 0
    let cnt ← loadU64 scr (META_OFF + M_CNT)
    if cnt < N then
      permute scr
      squeezeLoop scr (k + 1)
    else pure ()
  else SolanaM.fail E_FUEL
termination_by 64 - k.toNat
decreasing_by exact stepUp ‹_›

/-! ## NTT root table -/

/-- `P[k] = ψᵏ` for `ψ = 49`; `Examples.Falcon512Verify.tables` turns it into the
    `ψ^{±brv(k)}` twiddles (it only needs `ψ⁵¹² ≡ -1`, `LeanSVM.FnDsa512.psi_pow_n`). -/
def powTable (scr k cur : UInt64) : SolanaM Unit := do
  if k < N then
    stw scr P_OFF k cur
    powTable scr (k + 1) (cur * PSI % Q)
  else pure ()
termination_by N.toNat - k.toNat
decreasing_by exact stepUp ‹_›

/-! ## Norm check -/

/-- `s₁ = c − n⁻¹·INTT(…)`, centred; fail on `|s₁ᵢ| > 840`, accumulate `‖s₁‖²`. -/
def normS1 (scr i : UInt64) : SolanaM Unit := do
  if i < N then
    let t ← ldw scr S2_OFF i
    let c ← ldw scr C_OFF i
    let d := (c + Q - t * N_INV % Q) % Q
    let a := if d > 6144 then Q - d else d
    SolanaM.require (a ≤ B_INF) E_NORM
    let acc ← loadU64 scr (META_OFF + M_ACC)
    storeU64 scr (META_OFF + M_ACC) (acc + a * a)
    normS1 scr (i + 1)
  else pure ()
termination_by N.toNat - i.toNat
decreasing_by exact stepUp ‹_›

/-! ## Entrypoint -/

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (ix, _) ← Input.parse0 input
  -- instruction layout: pk ‖ sig ‖ ctxLen ‖ ctx ‖ msg
  SolanaM.require (ix.len ≥ HDR_LEN) E_IX
  let pk := ix.ptr
  let sig := ix.ptr + PK_LEN
  let ctxLen ← loadU8 ix.ptr (PK_LEN + SIG_LEN)
  SolanaM.require (HDR_LEN + ctxLen.toUInt64 ≤ ix.len) E_IX
  let scr := HEAP
  -- public key
  let pkHdr ← loadU8 pk 0
  SolanaM.require (pkHdr == 0x09) E_PK
  decodePk scr (pk + 1) 0
  -- signature
  let sigHdr ← loadU8 sig 0
  SolanaM.require (sigHdr == 0x39) E_SIG
  let body := sig + 41
  storeU64 scr (META_OFF + M_P) 0
  storeU64 scr (META_OFF + M_NS2) 0
  decodeS2 scr body S2_BITS 0
  let pEnd ← loadU64 scr (META_OFF + M_P)
  zeroTail body S2_BITS pEnd
  -- hk = SHAKE256(pk)
  initKeccakTables scr
  startShake scr
  absorbFrom scr pk PK_LEN 0
  finishShake scr
  memcpy (scr + HK_OFF) (scr + ST_OFF) 64
  -- μ = SHAKE256(hk ‖ 0x00 ‖ ctxLen ‖ ctx ‖ msg); `ctxLen ‖ ctx ‖ msg` is the data tail
  startShake scr
  absorbFrom scr (scr + HK_OFF) 64 0
  -- the 0x00 "raw message" byte sits at rate position 64: XOR with zero, advance only
  storeU64 scr (META_OFF + M_POS) 65
  absorbFrom scr (ix.ptr + (HDR_LEN - 1)) (ix.len - (HDR_LEN - 1)) 0
  finishShake scr
  memcpy (scr + MU_OFF) (scr + ST_OFF) 64
  -- c = HashToPoint(SHAKE256(nonce ‖ μ))
  startShake scr
  absorbFrom scr (sig + 1) 40 0
  absorbFrom scr (scr + MU_OFF) 64 0
  finishShake scr
  storeU64 scr (META_OFF + M_CNT) 0
  squeezeLoop scr 0
  -- s₂ · h = INTT(NTT(s₂) ⊙ ĥ): the key is already in the NTT domain
  powTable scr 0 1
  tables scr 0
  nttLevels scr S2_OFF 0
  pointwise scr 0
  inttLevels scr S2_OFF 0
  -- fn-dsa acceptance: every |s₁ᵢ| ≤ 840, s₂ ≠ 0, ‖s₁‖² + ‖s₂‖² ≤ ⌊β²⌋
  storeU64 scr (META_OFF + M_ACC) 0
  normS1 scr 0
  let n1 ← loadU64 scr (META_OFF + M_ACC)
  let n2 ← loadU64 scr (META_OFF + M_NS2)
  SolanaM.require (n2 != 0) E_NORM
  SolanaM.require (n1 + n2 ≤ BOUND) E_NORM

end Examples.FnDsa512Verify
