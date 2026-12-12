/-
  Examples.Falcon512Verify
  On-chain Falcon-512 signature verifier (round-3 format), zero heap.

  Accounts:
    0. `[]`         Public-key account: data `[0..897)` = `0x09 ‖ modq_encode(h)`.
    1. `[writable]` Scratch account owned by this program, data length ≥ `SCRATCH_LEN`
                    (NTT buffers, twiddle tables, Keccak state, `nonce ‖ msg` buffer).
  Instruction data: `sigLen : u16 LE ‖ sig[sigLen] ‖ msg`.

  Succeeds iff the signature verifies, writing `1` at scratch `RESULT`. Otherwise fails with
  a custom error: 1 bad accounts, 2 bad instruction layout, 3 bad public key,
  4 bad signature encoding, 5 norm bound exceeded, 6 message too long, 7 hash fuel.

  The pure reference this program is tested against is `LeanSVM.Falcon512.verify`
  (and `verifySpec`); `svm-runner` runs both on the same vectors.
-/
import LeanSVM

open LeanSVM

namespace Examples.Falcon512Verify

/-! ## Constants -/

abbrev Q : UInt64 := 12289
abbrev N : UInt64 := 512
abbrev BOUND : UInt64 := 34034726
abbrev PSI : UInt64 := 10302
abbrev PSI_INV : UInt64 := 8974
abbrev N_INV : UInt64 := 12265
abbrev ALL1 : UInt64 := 0xFFFFFFFFFFFFFFFF

/-- The program's `u64` constants are exactly those of the pure reference `LeanSVM.Falcon512`. -/
theorem constants_match_spec :
    Q.toNat = LeanSVM.Falcon512.q ∧ N.toNat = LeanSVM.Falcon512.n ∧
    BOUND.toNat = LeanSVM.Falcon512.sigBound ∧ PSI.toNat = LeanSVM.Falcon512.psi ∧
    PSI_INV.toNat = LeanSVM.Falcon512.psiInv ∧ N_INV.toNat = LeanSVM.Falcon512.nInv := by
  decide +kernel

/-! ## Scratch layout (byte offsets) -/

abbrev H_OFF : UInt64 := 0          -- 512 × u64: h, then NTT(h)
abbrev S2_OFF : UInt64 := 4096      -- 512 × u64: s₂ mod q, then the product
abbrev C_OFF : UInt64 := 8192       -- 512 × u64: HashToPoint(nonce ‖ msg)
abbrev Z_OFF : UInt64 := 12288      -- 512 × u64: ψ^{brv(k)}
abbrev IZ_OFF : UInt64 := 16384     -- 512 × u64: ψ^{-brv(k)}
abbrev ST_OFF : UInt64 := 20480     -- 25 × u64 Keccak state (little-endian lanes)
abbrev B_OFF : UInt64 := 20736      -- 25 × u64 Keccak temp
abbrev RC_OFF : UInt64 := 21056     -- 24 × u64 round constants
abbrev META_OFF : UInt64 := 21504   -- u64 slots below
abbrev M_P : UInt64 := 0            -- bit cursor in compressed s₂
abbrev M_Z : UInt64 := 8            -- unary count of the current coefficient
abbrev M_NS2 : UInt64 := 16         -- ‖s₂‖²
abbrev M_CNT : UInt64 := 24         -- accepted HashToPoint samples
abbrev M_ACC : UInt64 := 32         -- ‖s₁‖² accumulator
abbrev RESULT : UInt64 := 40        -- verdict (1 = valid)
abbrev BUF_OFF : UInt64 := 21760    -- nonce ‖ msg
abbrev BUF_CAP : UInt64 := 2048
abbrev P_OFF : UInt64 := 23808      -- 512 × u64: ψ^j
abbrev SCRATCH_LEN : UInt64 := 27904

abbrev E_ACCOUNTS : UInt64 := 1
abbrev E_IX : UInt64 := 2
abbrev E_PK : UInt64 := 3
abbrev E_SIG : UInt64 := 4
abbrev E_NORM : UInt64 := 5
abbrev E_MSG : UInt64 := 6
abbrev E_FUEL : UInt64 := 7

/-! ## Termination helper for ascending `UInt64` counters -/

theorem stepUp {i b : UInt64} (h : i < b) : b.toNat - (i + 1).toNat < b.toNat - i.toNat := by
  have hlt : i.toNat < b.toNat := UInt64.lt_iff_toNat_lt.mp h
  have hb : b.toNat < 2 ^ 64 := b.toBitVec.isLt
  have h1 : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add]
    have : (1 : UInt64).toNat = 1 := rfl
    rw [this, Nat.mod_eq_of_lt (by omega)]
  omega

/-! ## Word helpers -/

@[inline] def ldw (scr off i : UInt64) : SolanaM UInt64 := loadU64 scr (off + i * 8)
@[inline] def stw (scr off i v : UInt64) : SolanaM Unit := storeU64 scr (off + i * 8) v

@[inline] def rotl (x r : UInt64) : UInt64 :=
  if r == 0 then x else (x <<< r) ||| (x >>> (64 - r))

/-! ## Keccak-f[1600] on the scratch state -/

@[noinline] def initKeccakTables (scr : Ptr) : SolanaM Unit := do
  stw scr RC_OFF 0 0x0000000000000001; stw scr RC_OFF 1 0x0000000000008082
  stw scr RC_OFF 2 0x800000000000808a; stw scr RC_OFF 3 0x8000000080008000
  stw scr RC_OFF 4 0x000000000000808b; stw scr RC_OFF 5 0x0000000080000001
  stw scr RC_OFF 6 0x8000000080008081; stw scr RC_OFF 7 0x8000000000008009
  stw scr RC_OFF 8 0x000000000000008a; stw scr RC_OFF 9 0x0000000000000088
  stw scr RC_OFF 10 0x0000000080008009; stw scr RC_OFF 11 0x000000008000000a
  stw scr RC_OFF 12 0x000000008000808b; stw scr RC_OFF 13 0x800000000000008b
  stw scr RC_OFF 14 0x8000000000008089; stw scr RC_OFF 15 0x8000000000008003
  stw scr RC_OFF 16 0x8000000000008002; stw scr RC_OFF 17 0x8000000000000080
  stw scr RC_OFF 18 0x000000000000800a; stw scr RC_OFF 19 0x800000008000000a
  stw scr RC_OFF 20 0x8000000080008081; stw scr RC_OFF 21 0x8000000000008080
  stw scr RC_OFF 22 0x0000000080000001; stw scr RC_OFF 23 0x8000000080008008

/-- One unrolled Keccak-f[1600] round (θ, ρ, π, χ, ι) with literal offsets and rotations. -/
@[noinline] def keccakRound (scr rc : UInt64) : SolanaM Unit := do
  let a0 ← ldw scr ST_OFF 0
  let a5 ← ldw scr ST_OFF 5
  let a10 ← ldw scr ST_OFF 10
  let a15 ← ldw scr ST_OFF 15
  let a20 ← ldw scr ST_OFF 20
  let a1 ← ldw scr ST_OFF 1
  let a6 ← ldw scr ST_OFF 6
  let a11 ← ldw scr ST_OFF 11
  let a16 ← ldw scr ST_OFF 16
  let a21 ← ldw scr ST_OFF 21
  let a2 ← ldw scr ST_OFF 2
  let a7 ← ldw scr ST_OFF 7
  let a12 ← ldw scr ST_OFF 12
  let a17 ← ldw scr ST_OFF 17
  let a22 ← ldw scr ST_OFF 22
  let a3 ← ldw scr ST_OFF 3
  let a8 ← ldw scr ST_OFF 8
  let a13 ← ldw scr ST_OFF 13
  let a18 ← ldw scr ST_OFF 18
  let a23 ← ldw scr ST_OFF 23
  let a4 ← ldw scr ST_OFF 4
  let a9 ← ldw scr ST_OFF 9
  let a14 ← ldw scr ST_OFF 14
  let a19 ← ldw scr ST_OFF 19
  let a24 ← ldw scr ST_OFF 24
  let c0 := a0 ^^^ a5 ^^^ a10 ^^^ a15 ^^^ a20
  let c1 := a1 ^^^ a6 ^^^ a11 ^^^ a16 ^^^ a21
  let c2 := a2 ^^^ a7 ^^^ a12 ^^^ a17 ^^^ a22
  let c3 := a3 ^^^ a8 ^^^ a13 ^^^ a18 ^^^ a23
  let c4 := a4 ^^^ a9 ^^^ a14 ^^^ a19 ^^^ a24
  let d0 := c4 ^^^ ((c1 <<< 1) ||| (c1 >>> 63))
  let d1 := c0 ^^^ ((c2 <<< 1) ||| (c2 >>> 63))
  let d2 := c1 ^^^ ((c3 <<< 1) ||| (c3 >>> 63))
  let d3 := c2 ^^^ ((c4 <<< 1) ||| (c4 >>> 63))
  let d4 := c3 ^^^ ((c0 <<< 1) ||| (c0 >>> 63))
  stw scr B_OFF 0 (a0 ^^^ d0)
  let e5 := a5 ^^^ d0
  stw scr B_OFF 16 ((e5 <<< 36) ||| (e5 >>> 28))
  let e10 := a10 ^^^ d0
  stw scr B_OFF 7 ((e10 <<< 3) ||| (e10 >>> 61))
  let e15 := a15 ^^^ d0
  stw scr B_OFF 23 ((e15 <<< 41) ||| (e15 >>> 23))
  let e20 := a20 ^^^ d0
  stw scr B_OFF 14 ((e20 <<< 18) ||| (e20 >>> 46))
  let e1 := a1 ^^^ d1
  stw scr B_OFF 10 ((e1 <<< 1) ||| (e1 >>> 63))
  let e6 := a6 ^^^ d1
  stw scr B_OFF 1 ((e6 <<< 44) ||| (e6 >>> 20))
  let e11 := a11 ^^^ d1
  stw scr B_OFF 17 ((e11 <<< 10) ||| (e11 >>> 54))
  let e16 := a16 ^^^ d1
  stw scr B_OFF 8 ((e16 <<< 45) ||| (e16 >>> 19))
  let e21 := a21 ^^^ d1
  stw scr B_OFF 24 ((e21 <<< 2) ||| (e21 >>> 62))
  let e2 := a2 ^^^ d2
  stw scr B_OFF 20 ((e2 <<< 62) ||| (e2 >>> 2))
  let e7 := a7 ^^^ d2
  stw scr B_OFF 11 ((e7 <<< 6) ||| (e7 >>> 58))
  let e12 := a12 ^^^ d2
  stw scr B_OFF 2 ((e12 <<< 43) ||| (e12 >>> 21))
  let e17 := a17 ^^^ d2
  stw scr B_OFF 18 ((e17 <<< 15) ||| (e17 >>> 49))
  let e22 := a22 ^^^ d2
  stw scr B_OFF 9 ((e22 <<< 61) ||| (e22 >>> 3))
  let e3 := a3 ^^^ d3
  stw scr B_OFF 5 ((e3 <<< 28) ||| (e3 >>> 36))
  let e8 := a8 ^^^ d3
  stw scr B_OFF 21 ((e8 <<< 55) ||| (e8 >>> 9))
  let e13 := a13 ^^^ d3
  stw scr B_OFF 12 ((e13 <<< 25) ||| (e13 >>> 39))
  let e18 := a18 ^^^ d3
  stw scr B_OFF 3 ((e18 <<< 21) ||| (e18 >>> 43))
  let e23 := a23 ^^^ d3
  stw scr B_OFF 19 ((e23 <<< 56) ||| (e23 >>> 8))
  let e4 := a4 ^^^ d4
  stw scr B_OFF 15 ((e4 <<< 27) ||| (e4 >>> 37))
  let e9 := a9 ^^^ d4
  stw scr B_OFF 6 ((e9 <<< 20) ||| (e9 >>> 44))
  let e14 := a14 ^^^ d4
  stw scr B_OFF 22 ((e14 <<< 39) ||| (e14 >>> 25))
  let e19 := a19 ^^^ d4
  stw scr B_OFF 13 ((e19 <<< 8) ||| (e19 >>> 56))
  let e24 := a24 ^^^ d4
  stw scr B_OFF 4 ((e24 <<< 14) ||| (e24 >>> 50))
  let b0 ← ldw scr B_OFF 0
  let b1 ← ldw scr B_OFF 1
  let b2 ← ldw scr B_OFF 2
  let b3 ← ldw scr B_OFF 3
  let b4 ← ldw scr B_OFF 4
  stw scr ST_OFF 0 ((b0 ^^^ ((b1 ^^^ ALL1) &&& b2)) ^^^ rc)
  stw scr ST_OFF 1 (b1 ^^^ ((b2 ^^^ ALL1) &&& b3))
  stw scr ST_OFF 2 (b2 ^^^ ((b3 ^^^ ALL1) &&& b4))
  stw scr ST_OFF 3 (b3 ^^^ ((b4 ^^^ ALL1) &&& b0))
  stw scr ST_OFF 4 (b4 ^^^ ((b0 ^^^ ALL1) &&& b1))
  let b5 ← ldw scr B_OFF 5
  let b6 ← ldw scr B_OFF 6
  let b7 ← ldw scr B_OFF 7
  let b8 ← ldw scr B_OFF 8
  let b9 ← ldw scr B_OFF 9
  stw scr ST_OFF 5 (b5 ^^^ ((b6 ^^^ ALL1) &&& b7))
  stw scr ST_OFF 6 (b6 ^^^ ((b7 ^^^ ALL1) &&& b8))
  stw scr ST_OFF 7 (b7 ^^^ ((b8 ^^^ ALL1) &&& b9))
  stw scr ST_OFF 8 (b8 ^^^ ((b9 ^^^ ALL1) &&& b5))
  stw scr ST_OFF 9 (b9 ^^^ ((b5 ^^^ ALL1) &&& b6))
  let b10 ← ldw scr B_OFF 10
  let b11 ← ldw scr B_OFF 11
  let b12 ← ldw scr B_OFF 12
  let b13 ← ldw scr B_OFF 13
  let b14 ← ldw scr B_OFF 14
  stw scr ST_OFF 10 (b10 ^^^ ((b11 ^^^ ALL1) &&& b12))
  stw scr ST_OFF 11 (b11 ^^^ ((b12 ^^^ ALL1) &&& b13))
  stw scr ST_OFF 12 (b12 ^^^ ((b13 ^^^ ALL1) &&& b14))
  stw scr ST_OFF 13 (b13 ^^^ ((b14 ^^^ ALL1) &&& b10))
  stw scr ST_OFF 14 (b14 ^^^ ((b10 ^^^ ALL1) &&& b11))
  let b15 ← ldw scr B_OFF 15
  let b16 ← ldw scr B_OFF 16
  let b17 ← ldw scr B_OFF 17
  let b18 ← ldw scr B_OFF 18
  let b19 ← ldw scr B_OFF 19
  stw scr ST_OFF 15 (b15 ^^^ ((b16 ^^^ ALL1) &&& b17))
  stw scr ST_OFF 16 (b16 ^^^ ((b17 ^^^ ALL1) &&& b18))
  stw scr ST_OFF 17 (b17 ^^^ ((b18 ^^^ ALL1) &&& b19))
  stw scr ST_OFF 18 (b18 ^^^ ((b19 ^^^ ALL1) &&& b15))
  stw scr ST_OFF 19 (b19 ^^^ ((b15 ^^^ ALL1) &&& b16))
  let b20 ← ldw scr B_OFF 20
  let b21 ← ldw scr B_OFF 21
  let b22 ← ldw scr B_OFF 22
  let b23 ← ldw scr B_OFF 23
  let b24 ← ldw scr B_OFF 24
  stw scr ST_OFF 20 (b20 ^^^ ((b21 ^^^ ALL1) &&& b22))
  stw scr ST_OFF 21 (b21 ^^^ ((b22 ^^^ ALL1) &&& b23))
  stw scr ST_OFF 22 (b22 ^^^ ((b23 ^^^ ALL1) &&& b24))
  stw scr ST_OFF 23 (b23 ^^^ ((b24 ^^^ ALL1) &&& b20))
  stw scr ST_OFF 24 (b24 ^^^ ((b20 ^^^ ALL1) &&& b21))

def keccakRounds (scr : Ptr) (r : UInt64) : SolanaM Unit := do
  if r < 24 then
    let rc ← ldw scr RC_OFF r
    keccakRound scr rc
    keccakRounds scr (r + 1)
  else pure ()
termination_by 24 - r.toNat
decreasing_by exact stepUp ‹_›

@[noinline] def permute (scr : Ptr) : SolanaM Unit := keccakRounds scr 0

/-! ## SHAKE256 absorb of `buf[0..len)` -/

@[noinline] def xorStateByte (scr pos v : UInt64) : SolanaM Unit := do
  let s ← loadU8 scr (ST_OFF + pos)
  storeU8 scr (ST_OFF + pos) (s ^^^ v.toUInt8)

def absorbLoop (scr len j : UInt64) : SolanaM Unit := do
  if j < len then
    let b ← loadU8 scr (BUF_OFF + j)
    let pos := j % 136
    xorStateByte scr pos b.toUInt64
    if pos == 135 then permute scr else pure ()
    absorbLoop scr len (j + 1)
  else pure ()
termination_by len.toNat - j.toNat
decreasing_by exact stepUp ‹_›

/-! ## HashToPoint: squeeze 16-bit big-endian words, keep `w < 5q` -/

def sampleBlock (scr t : UInt64) : SolanaM Unit := do
  if t < 68 then
    let cnt ← loadU64 scr (META_OFF + M_CNT)
    let hi ← loadU8 scr (ST_OFF + 2 * t)
    let lo ← loadU8 scr (ST_OFF + 2 * t + 1)
    let w := hi.toUInt64 * 256 + lo.toUInt64
    if cnt < N && w < 61445 then
      stw scr C_OFF cnt (w % Q)
      storeU64 scr (META_OFF + M_CNT) (cnt + 1)
    else pure ()
    sampleBlock scr (t + 1)
  else pure ()
termination_by 68 - t.toNat
decreasing_by exact stepUp ‹_›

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

/-! ## Public key decoding (14-bit big-endian fields) -/

def decodePk (scr pk i : UInt64) : SolanaM Unit := do
  if i < N then
    let bitpos := 14 * i
    let byte := bitpos >>> 3
    let r := bitpos &&& 7
    let b0 ← loadU8 pk byte
    let b1 ← loadU8 pk (byte + 1)
    let v ←
      if r ≤ 2 then
        pure (((b0.toUInt64 <<< 8) ||| b1.toUInt64) >>> (2 - r) &&& 0x3FFF)
      else do
        let b2 ← loadU8 pk (byte + 2)
        pure (((b0.toUInt64 <<< 16) ||| (b1.toUInt64 <<< 8) ||| b2.toUInt64) >>> (10 - r) &&& 0x3FFF)
    SolanaM.require (v < Q) E_PK
    stw scr H_OFF i v
    decodePk scr pk (i + 1)
  else pure ()
termination_by N.toNat - i.toNat
decreasing_by exact stepUp ‹_›

/-! ## Compressed s₂ decoding (bit reader over the signature body) -/

@[inline] def getBit (body p : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 body (p >>> 3)
  return (b.toUInt64 >>> (7 - (p &&& 7))) &&& 1

/-- Unary high part: read bits until a `1`, rejecting once `low + 128·zeros > 2047`. -/
def unary (scr body tb low k : UInt64) : SolanaM Unit := do
  if k < 17 then
    let p ← loadU64 scr (META_OFF + M_P)
    SolanaM.require (p < tb) E_SIG
    let b ← getBit body p
    storeU64 scr (META_OFF + M_P) (p + 1)
    if b == 1 then
      storeU64 scr (META_OFF + M_Z) k
    else
      SolanaM.require (low + 128 * (k + 1) ≤ 2047) E_SIG
      unary scr body tb low (k + 1)
  else SolanaM.fail E_SIG
termination_by 17 - k.toNat
decreasing_by exact stepUp ‹_›

def decodeS2 (scr body tb i : UInt64) : SolanaM Unit := do
  if i < N then
    let p ← loadU64 scr (META_OFF + M_P)
    SolanaM.require (p + 8 ≤ tb) E_SIG
    -- sign + 7 low bits from a 16-bit big-endian window (the second byte is only used when
    -- `p % 8 ≠ 0`, in which case `p + 8 ≤ tb` puts it inside the body)
    let byte := p >>> 3
    let b0 ← loadU8 body byte
    let b1 ← loadU8 body (byte + 1)
    let w := (((b0.toUInt64 <<< 8) ||| b1.toUInt64) >>> (8 - (p &&& 7))) &&& 0xFF
    let s := w >>> 7
    let low := w &&& 127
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

/-! ## NTT over `ℤ_q`, `ψ = 10302` -/

def powTable (scr k cur : UInt64) : SolanaM Unit := do
  if k < N then
    stw scr P_OFF k cur
    powTable scr (k + 1) (cur * PSI % Q)
  else pure ()
termination_by N.toNat - k.toNat
decreasing_by exact stepUp ‹_›

@[inline] def brv9 (k : UInt64) : UInt64 :=
  ((k &&& 1) <<< 8) ||| (((k >>> 1) &&& 1) <<< 7) ||| (((k >>> 2) &&& 1) <<< 6) |||
  (((k >>> 3) &&& 1) <<< 5) ||| (((k >>> 4) &&& 1) <<< 4) ||| (((k >>> 5) &&& 1) <<< 3) |||
  (((k >>> 6) &&& 1) <<< 2) ||| (((k >>> 7) &&& 1) <<< 1) ||| ((k >>> 8) &&& 1)

/-- `Z[k] = ψ^{brv k}` and `IZ[k] = ψ^{-brv k} = −ψ^{512 − brv k}` (since `ψ⁵¹² = −1`). -/
def tables (scr k : UInt64) : SolanaM Unit := do
  if k < N then
    let e := brv9 k
    let z ← ldw scr P_OFF e
    stw scr Z_OFF k z
    if e == 0 then stw scr IZ_OFF k 1
    else do
      let w ← ldw scr P_OFF (N - e)
      stw scr IZ_OFF k (Q - w)
    tables scr (k + 1)
  else pure ()
termination_by N.toNat - k.toNat
decreasing_by exact stepUp ‹_›

def ctInner (scr base z start len j : UInt64) : SolanaM Unit := do
  if j < len then
    let x ← ldw scr base (start + j)
    let y ← ldw scr base (start + j + len)
    let t := z * y % Q
    stw scr base (start + j) ((x + t) % Q)
    stw scr base (start + j + len) ((x + Q - t) % Q)
    ctInner scr base z start len (j + 1)
  else pure ()
termination_by len.toNat - j.toNat
decreasing_by exact stepUp ‹_›

def ctBlocks (scr base len nb blk : UInt64) : SolanaM Unit := do
  if blk < nb then
    let z ← ldw scr Z_OFF (nb + blk)
    ctInner scr base z (blk * 2 * len) len 0
    ctBlocks scr base len nb (blk + 1)
  else pure ()
termination_by nb.toNat - blk.toNat
decreasing_by exact stepUp ‹_›

def nttLevels (scr base lvl : UInt64) : SolanaM Unit := do
  if lvl < 9 then
    ctBlocks scr base (256 >>> lvl) (1 <<< lvl) 0
    nttLevels scr base (lvl + 1)
  else pure ()
termination_by 9 - lvl.toNat
decreasing_by exact stepUp ‹_›

def gsInner (scr base z start len j : UInt64) : SolanaM Unit := do
  if j < len then
    let x ← ldw scr base (start + j)
    let y ← ldw scr base (start + j + len)
    stw scr base (start + j) ((x + y) % Q)
    stw scr base (start + j + len) (z * ((x + Q - y) % Q) % Q)
    gsInner scr base z start len (j + 1)
  else pure ()
termination_by len.toNat - j.toNat
decreasing_by exact stepUp ‹_›

def gsBlocks (scr base len nb blk : UInt64) : SolanaM Unit := do
  if blk < nb then
    let z ← ldw scr IZ_OFF (nb + blk)
    gsInner scr base z (blk * 2 * len) len 0
    gsBlocks scr base len nb (blk + 1)
  else pure ()
termination_by nb.toNat - blk.toNat
decreasing_by exact stepUp ‹_›

def inttLevels (scr base lvl : UInt64) : SolanaM Unit := do
  if lvl < 9 then
    gsBlocks scr base (1 <<< lvl) (256 >>> lvl) 0
    inttLevels scr base (lvl + 1)
  else pure ()
termination_by 9 - lvl.toNat
decreasing_by exact stepUp ‹_›

/-- `S2[i] := S2[i] · H[i] mod q` (pointwise product in the NTT domain). -/
def pointwise (scr i : UInt64) : SolanaM Unit := do
  if i < N then
    let a ← ldw scr S2_OFF i
    let b ← ldw scr H_OFF i
    stw scr S2_OFF i (a * b % Q)
    pointwise scr (i + 1)
  else pure ()
termination_by N.toNat - i.toNat
decreasing_by exact stepUp ‹_›

/-- `‖s₁‖²` with `s₁ = c − n⁻¹·INTT(…)`, centred in `(−q/2, q/2]`. -/
def normS1 (scr i : UInt64) : SolanaM Unit := do
  if i < N then
    let t ← ldw scr S2_OFF i
    let c ← ldw scr C_OFF i
    let d := (c + Q - t * N_INV % Q) % Q
    let a := if d > 6144 then Q - d else d
    let acc ← loadU64 scr (META_OFF + M_ACC)
    storeU64 scr (META_OFF + M_ACC) (acc + a * a)
    normS1 scr (i + 1)
  else pure ()
termination_by N.toNat - i.toNat
decreasing_by exact stepUp ‹_›

/-! ## Entrypoint -/

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (pkAcc, scrAcc, ix, progId) ← Input.parse2 input
  -- accounts
  let pkLen ← AccountView.dataLen pkAcc
  SolanaM.require (pkLen ≥ 897) E_ACCOUNTS
  let writable ← AccountView.isWritable scrAcc
  SolanaM.require writable E_ACCOUNTS
  let owned ← pubkeyEq (AccountView.ownerPtr scrAcc) progId
  SolanaM.require owned E_ACCOUNTS
  let scrLen ← AccountView.dataLen scrAcc
  SolanaM.require (scrLen ≥ SCRATCH_LEN) E_ACCOUNTS
  let scr := AccountView.dataPtr scrAcc
  let pk := AccountView.dataPtr pkAcc
  -- instruction layout
  SolanaM.require (ix.len ≥ 2) E_IX
  let sigLen16 ← loadU16 ix.ptr 0
  let sigLen := sigLen16.toUInt64
  SolanaM.require (sigLen ≥ 41 && sigLen + 2 ≤ ix.len) E_IX
  let sig := ix.ptr + 2
  let msgLen := ix.len - 2 - sigLen
  SolanaM.require (msgLen + 40 ≤ BUF_CAP) E_MSG
  storeU64 scr (META_OFF + RESULT) 0
  -- public key
  let pkHdr ← loadU8 pk 0
  SolanaM.require (pkHdr == 0x09) E_PK
  decodePk scr (pk + 1) 0
  -- signature
  let sigHdr ← loadU8 sig 0
  SolanaM.require (sigHdr == 0x39) E_SIG
  let body := sig + 41
  let tb := (sigLen - 41) * 8
  storeU64 scr (META_OFF + M_P) 0
  storeU64 scr (META_OFF + M_NS2) 0
  decodeS2 scr body tb 0
  let pEnd ← loadU64 scr (META_OFF + M_P)
  zeroTail body tb pEnd
  SolanaM.require (sigLen == 666 || tb - pEnd < 8) E_SIG
  -- HashToPoint(nonce ‖ msg)
  memcpy (scr + BUF_OFF) (sig + 1) 40
  memcpy (scr + BUF_OFF + 40) (sig + sigLen) msgLen
  memset (scr + ST_OFF) 0 200
  initKeccakTables scr
  let total := msgLen + 40
  absorbLoop scr total 0
  xorStateByte scr (total % 136) 0x1F
  xorStateByte scr 135 0x80
  permute scr
  storeU64 scr (META_OFF + M_CNT) 0
  squeezeLoop scr 0
  -- s₂ · h via NTT
  powTable scr 0 1
  tables scr 0
  nttLevels scr H_OFF 0
  nttLevels scr S2_OFF 0
  pointwise scr 0
  inttLevels scr S2_OFF 0
  -- norm check
  storeU64 scr (META_OFF + M_ACC) 0
  normS1 scr 0
  let n1 ← loadU64 scr (META_OFF + M_ACC)
  let n2 ← loadU64 scr (META_OFF + M_NS2)
  SolanaM.require (n1 + n2 ≤ BOUND) E_NORM
  storeU64 scr (META_OFF + RESULT) 1

end Examples.Falcon512Verify
