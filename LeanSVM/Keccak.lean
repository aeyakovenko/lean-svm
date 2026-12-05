/-
  LeanSVM.Keccak
  Pure, zero-dependency FIPS 202 Keccak in Lean 4: the Keccak-p[1600] permutation (24 rounds, and the
  12-round variant SIMD-0579 exposes), the sponge, Keccak-256 (Ethereum/Solana `keccak256`, padding `0x01`)
  and SHAKE256 (padding `0x1F`), for faithful `sol_keccak256` syscall verification in `LeanSVM.Runtime`.

  The state is 25 little-endian `UInt64` lanes, lane `A[x,y]` at index `x + 5*y`.

  Zero `sorry`, zero custom axioms, zero external dependencies.
-/

namespace LeanSVM.Keccak

/-- FIPS 202 round constants `RC[0..23]` for Keccak-p[1600]. -/
def RC : List UInt64 :=
  [0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
   0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
   0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
   0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
   0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
   0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

/-- 64-bit left rotation by `n` (`0 < n < 64`). -/
@[inline] def rotl (v : UInt64) (n : UInt64) : UInt64 :=
  (v <<< n) ||| (v >>> (64 - n))

/-- One Keccak-p[1600] round (θ, ρ, π, χ, ι) with round constant `rc`. A state that is not exactly
    25 lanes is returned unchanged (it never arises: every function here keeps 25 lanes). -/
def round (rc : UInt64) : List UInt64 → List UInt64
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24] =>
    -- θ
    let c0 := a0 ^^^ a5 ^^^ a10 ^^^ a15 ^^^ a20
    let c1 := a1 ^^^ a6 ^^^ a11 ^^^ a16 ^^^ a21
    let c2 := a2 ^^^ a7 ^^^ a12 ^^^ a17 ^^^ a22
    let c3 := a3 ^^^ a8 ^^^ a13 ^^^ a18 ^^^ a23
    let c4 := a4 ^^^ a9 ^^^ a14 ^^^ a19 ^^^ a24
    let d0 := c4 ^^^ rotl c1 1
    let d1 := c0 ^^^ rotl c2 1
    let d2 := c1 ^^^ rotl c3 1
    let d3 := c2 ^^^ rotl c4 1
    let d4 := c3 ^^^ rotl c0 1
    -- ρ and π
    let b0 := (a0 ^^^ d0)
    let b1 := rotl (a6 ^^^ d1) 44
    let b2 := rotl (a12 ^^^ d2) 43
    let b3 := rotl (a18 ^^^ d3) 21
    let b4 := rotl (a24 ^^^ d4) 14
    let b5 := rotl (a3 ^^^ d3) 28
    let b6 := rotl (a9 ^^^ d4) 20
    let b7 := rotl (a10 ^^^ d0) 3
    let b8 := rotl (a16 ^^^ d1) 45
    let b9 := rotl (a22 ^^^ d2) 61
    let b10 := rotl (a1 ^^^ d1) 1
    let b11 := rotl (a7 ^^^ d2) 6
    let b12 := rotl (a13 ^^^ d3) 25
    let b13 := rotl (a19 ^^^ d4) 8
    let b14 := rotl (a20 ^^^ d0) 18
    let b15 := rotl (a4 ^^^ d4) 27
    let b16 := rotl (a5 ^^^ d0) 36
    let b17 := rotl (a11 ^^^ d1) 10
    let b18 := rotl (a17 ^^^ d2) 15
    let b19 := rotl (a23 ^^^ d3) 56
    let b20 := rotl (a2 ^^^ d2) 62
    let b21 := rotl (a8 ^^^ d3) 55
    let b22 := rotl (a14 ^^^ d4) 39
    let b23 := rotl (a15 ^^^ d0) 41
    let b24 := rotl (a21 ^^^ d1) 2
    -- χ and ι
    [(b0 ^^^ ((~~~b1) &&& b2)) ^^^ rc,
     (b1 ^^^ ((~~~b2) &&& b3)),
     (b2 ^^^ ((~~~b3) &&& b4)),
     (b3 ^^^ ((~~~b4) &&& b0)),
     (b4 ^^^ ((~~~b0) &&& b1)),
     (b5 ^^^ ((~~~b6) &&& b7)),
     (b6 ^^^ ((~~~b7) &&& b8)),
     (b7 ^^^ ((~~~b8) &&& b9)),
     (b8 ^^^ ((~~~b9) &&& b5)),
     (b9 ^^^ ((~~~b5) &&& b6)),
     (b10 ^^^ ((~~~b11) &&& b12)),
     (b11 ^^^ ((~~~b12) &&& b13)),
     (b12 ^^^ ((~~~b13) &&& b14)),
     (b13 ^^^ ((~~~b14) &&& b10)),
     (b14 ^^^ ((~~~b10) &&& b11)),
     (b15 ^^^ ((~~~b16) &&& b17)),
     (b16 ^^^ ((~~~b17) &&& b18)),
     (b17 ^^^ ((~~~b18) &&& b19)),
     (b18 ^^^ ((~~~b19) &&& b15)),
     (b19 ^^^ ((~~~b15) &&& b16)),
     (b20 ^^^ ((~~~b21) &&& b22)),
     (b21 ^^^ ((~~~b22) &&& b23)),
     (b22 ^^^ ((~~~b23) &&& b24)),
     (b23 ^^^ ((~~~b24) &&& b20)),
     (b24 ^^^ ((~~~b20) &&& b21))]
  | st => st

/-- Apply one round per constant in `rcs`, in order. -/
def permuteWith : List UInt64 → List UInt64 → List UInt64
  | [], st => st
  | rc :: rcs, st => permuteWith rcs (round rc st)

/-- Keccak-p[1600, 24] = Keccak-f[1600]. -/
def keccakF1600 (st : List UInt64) : List UInt64 := permuteWith RC st

/-- Keccak-p[1600, 12]: the last 12 round constants (TurboSHAKE / KangarooTwelve; SIMD-0579's 12-round mode). -/
def keccakP1600_12 (st : List UInt64) : List UInt64 := permuteWith (RC.drop 12) st

/-- The all-zero 25-lane state. -/
def zeroState : List UInt64 := List.replicate 25 0

/-- Little-endian `UInt64` lanes, 8 bytes at a time (callers pass a multiple of 8 bytes). -/
def lanesLE : List UInt8 → List UInt64
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    (b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24) |||
     (b4.toUInt64 <<< 32) ||| (b5.toUInt64 <<< 40) ||| (b6.toUInt64 <<< 48) ||| (b7.toUInt64 <<< 56))
      :: lanesLE rest
  | _ => []

/-- A lane as 8 little-endian bytes. -/
@[inline] def laneBytesLE (w : UInt64) : List UInt8 :=
  [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8,
   (w >>> 32).toUInt8, (w >>> 40).toUInt8, (w >>> 48).toUInt8, (w >>> 56).toUInt8]

/-- Lanes as little-endian bytes. -/
def bytesOfLanes : List UInt64 → List UInt8
  | [] => []
  | w :: ws => laneBytesLE w ++ bytesOfLanes ws

/-- XOR a block's lanes into the front of the state (the state keeps its length). -/
def xorInto : List UInt64 → List UInt64 → List UInt64
  | b :: bs, a :: as => (a ^^^ b) :: xorInto bs as
  | [], as => as
  | _ :: _, [] => []

/-- FIPS 202 `pad10*1` with domain-separation byte `ds` (`0x01` Keccak, `0x06` SHA-3, `0x1F` SHAKE),
    to a multiple of `rate` bytes. -/
def pad (rate : Nat) (ds : UInt8) (msg : List UInt8) : List UInt8 :=
  let q := rate - msg.length % rate
  if q = 1 then msg ++ [ds ||| 0x80] else msg ++ [ds] ++ List.replicate (q - 2) 0 ++ [0x80]

/-- Absorb `k` blocks of `rate` bytes into `st`. -/
def absorb (rate : Nat) : Nat → List UInt8 → List UInt64 → List UInt64
  | 0, _, st => st
  | k + 1, bytes, st => absorb rate k (bytes.drop rate) (keccakF1600 (xorInto (lanesLE (bytes.take rate)) st))

/-- Squeeze `k` blocks of `rate` bytes (permuting only between blocks). -/
def squeeze (rate : Nat) : Nat → List UInt64 → List UInt8
  | 0, _ => []
  | 1, st => bytesOfLanes (st.take (rate / 8))
  | k + 2, st => bytesOfLanes (st.take (rate / 8)) ++ squeeze rate (k + 1) (keccakF1600 st)

/-- The Keccak sponge over Keccak-f[1600]: `outLen` bytes of output. -/
def sponge (rate : Nat) (ds : UInt8) (msg : List UInt8) (outLen : Nat) : List UInt8 :=
  let padded := pad rate ds msg
  let st := absorb rate (padded.length / rate) padded zeroState
  (squeeze rate ((outLen + rate - 1) / rate) st).take outLen

/-- Keccak-256 (rate 136, padding `0x01`): Solana's `sol_keccak256`, Ethereum's `keccak256`. -/
def keccak256 (msg : List UInt8) : List UInt8 := sponge 136 0x01 msg 32

/-- SHAKE256 (rate 136, padding `0x1F`) with `outLen` output bytes. -/
def shake256 (msg : List UInt8) (outLen : Nat) : List UInt8 := sponge 136 0x1F msg outLen

/-! ### Lengths -/

theorem round_length (rc : UInt64) (st : List UInt64) : (round rc st).length = st.length := by
  unfold round; split <;> rfl

theorem permuteWith_length (rcs st : List UInt64) : (permuteWith rcs st).length = st.length := by
  induction rcs generalizing st with
  | nil => rfl
  | cons rc rcs ih => simp only [permuteWith, ih, round_length]

theorem keccakF1600_length (st : List UInt64) : (keccakF1600 st).length = st.length :=
  permuteWith_length _ _

theorem xorInto_length (bs st : List UInt64) : (xorInto bs st).length = st.length := by
  induction st generalizing bs with
  | nil => cases bs <;> rfl
  | cons a as ih => cases bs <;> simp [xorInto, ih]

theorem absorb_length (rate k : Nat) (bytes : List UInt8) (st : List UInt64) :
    (absorb rate k bytes st).length = st.length := by
  induction k generalizing bytes st with
  | zero => rfl
  | succ k ih => simp only [absorb, ih, keccakF1600_length, xorInto_length]

theorem bytesOfLanes_length (ws : List UInt64) : (bytesOfLanes ws).length = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [bytesOfLanes, List.length_append, ih, laneBytesLE, List.length_cons,
      List.length_nil]; omega

/-- **THEOREM (`Keccak.keccak256_length`)**: every Keccak-256 digest is exactly 32 bytes. -/
theorem keccak256_length (msg : List UInt8) : (keccak256 msg).length = 32 := by
  have hst : (absorb 136 ((pad 136 1 msg).length / 136) (pad 136 1 msg) zeroState).length = 25 := by
    rw [absorb_length]; rfl
  unfold keccak256 sponge
  simp only [show (32 + 136 - 1) / 136 = 1 from rfl, squeeze, List.length_take, bytesOfLanes_length, hst]
  rfl

/-! ### Known-answer vectors (kernel-checked; generated with Python and checked against `hashlib`) -/

set_option maxRecDepth 100000 in
/-- Keccak-f[1600] on the all-zero state (the first state in the Keccak team's reference trace). -/
theorem keccakF1600_zero : keccakF1600 zeroState =
      [0xf1258f7940e1dde7, 0x84d5ccf933c0478a, 0xd598261ea65aa9ee,
       0xbd1547306f80494d, 0x8b284e056253d057, 0xff97a42d7f8e6fd4,
       0x90fee5a0a44647c4, 0x8c5bda0cd6192e76, 0xad30a6f71b19059c,
       0x30935ab7d08ffc64, 0xeb5aa93f2317d635, 0xa9a6e6260d712103,
       0x81a57c16dbcf555f, 0x43b831cd0347c826, 0x01f22f1a11a5569f,
       0x05e5635a21d9ae61, 0x64befef28cc970f2, 0x613670957bc46611,
       0xb87c5a554fd00ecb, 0x8c3ee88a1ccf32c8, 0x940c7922ae3a2614,
       0x1841f924a2c509e4, 0x16f53526e70465c2, 0x75f644e97f30a13b,
       0xeaf1ff7b5ceca249] := by
  rfl

set_option maxRecDepth 100000 in
/-- Keccak-p[1600, 12] on the all-zero state (SIMD-0579's 12-round mode). -/
theorem keccakP1600_12_zero : keccakP1600_12 zeroState =
      [0x8e5e5438b9a78617, 0xd9cd6a50f259d01e, 0x87b8e7c652a91f35,
       0x1093e067cde4e0c5, 0xb033ab90f2d95a45, 0xe0a72f72a8dd1a45,
       0xc53780aa14672f9c, 0x3edd47f50051071d, 0xb3a31d310c178acc,
       0x79b586a59257aaa0, 0xbc4a7c3db3b1f99b, 0x68874063e68a6793,
       0x5c6c03332e0e2566, 0x9caa1202b9f030da, 0x5f3b9a782bcf7a9f,
       0xe536c1e061ae7923, 0x6de9b618b73c87ec, 0x2abed1f170918ac2,
       0x6aabbd53daed24b7, 0xbfc1416a2c2ee15a, 0xc6cfe036b90952af,
       0x45503617dc7060d7, 0x625611b2c29f7ae4, 0xd43671db2c30647a,
       0xcffd0d76222ca01c] := by
  rfl

set_option maxRecDepth 100000 in
/-- `keccak256("")`. -/
theorem keccak256_empty : keccak256 [] =
      [0xc5, 0xd2, 0x46, 0x01, 0x86, 0xf7, 0x23, 0x3c,
       0x92, 0x7e, 0x7d, 0xb2, 0xdc, 0xc7, 0x03, 0xc0,
       0xe5, 0x00, 0xb6, 0x53, 0xca, 0x82, 0x27, 0x3b,
       0x7b, 0xfa, 0xd8, 0x04, 0x5d, 0x85, 0xa4, 0x70] := by
  rfl

set_option maxRecDepth 100000 in
/-- `keccak256("abc")`. -/
theorem keccak256_abc : keccak256 [0x61, 0x62, 0x63] =
      [0x4e, 0x03, 0x65, 0x7a, 0xea, 0x45, 0xa9, 0x4f,
       0xc7, 0xd4, 0x7b, 0xa8, 0x26, 0xc8, 0xd6, 0x67,
       0xc0, 0xd1, 0xe6, 0xe3, 0x3a, 0x64, 0xa0, 0x36,
       0xec, 0x44, 0xf5, 0x8f, 0xa1, 0x2d, 0x6c, 0x45] := by
  rfl

set_option maxRecDepth 100000 in
/-- `keccak256` of a 136-byte message: exactly one full block, so padding takes a second block. -/
theorem keccak256_136 : keccak256 (List.replicate 136 0x61) =
      [0xa6, 0xc4, 0xd4, 0x03, 0x27, 0x9f, 0xe3, 0xe0,
       0xaf, 0x03, 0x72, 0x9c, 0xaa, 0xda, 0x83, 0x74,
       0xb5, 0xca, 0x54, 0xd8, 0x06, 0x53, 0x29, 0xa3,
       0xeb, 0xca, 0xeb, 0x4b, 0x60, 0xaa, 0x38, 0x6e] := by
  rfl

set_option maxRecDepth 100000 in
/-- `SHAKE256("")`, 64 bytes. -/
theorem shake256_empty_64 : shake256 [] 64 =
      [0x46, 0xb9, 0xdd, 0x2b, 0x0b, 0xa8, 0x8d, 0x13,
       0x23, 0x3b, 0x3f, 0xeb, 0x74, 0x3e, 0xeb, 0x24,
       0x3f, 0xcd, 0x52, 0xea, 0x62, 0xb8, 0x1b, 0x82,
       0xb5, 0x0c, 0x27, 0x64, 0x6e, 0xd5, 0x76, 0x2f,
       0xd7, 0x5d, 0xc4, 0xdd, 0xd8, 0xc0, 0xf2, 0x00,
       0xcb, 0x05, 0x01, 0x9d, 0x67, 0xb5, 0x92, 0xf6,
       0xfc, 0x82, 0x1c, 0x49, 0x47, 0x9a, 0xb4, 0x86,
       0x40, 0x29, 0x2e, 0xac, 0xb3, 0xb7, 0xc4, 0xbe] := by
  rfl

set_option maxRecDepth 100000 in
/-- `SHAKE256("abc")`, 200 bytes: two squeeze blocks. -/
theorem shake256_abc_200 : shake256 [0x61, 0x62, 0x63] 200 =
      [0x48, 0x33, 0x66, 0x60, 0x13, 0x60, 0xa8, 0x77,
       0x1c, 0x68, 0x63, 0x08, 0x0c, 0xc4, 0x11, 0x4d,
       0x8d, 0xb4, 0x45, 0x30, 0xf8, 0xf1, 0xe1, 0xee,
       0x4f, 0x94, 0xea, 0x37, 0xe7, 0x8b, 0x57, 0x39,
       0xd5, 0xa1, 0x5b, 0xef, 0x18, 0x6a, 0x53, 0x86,
       0xc7, 0x57, 0x44, 0xc0, 0x52, 0x7e, 0x1f, 0xaa,
       0x9f, 0x87, 0x26, 0xe4, 0x62, 0xa1, 0x2a, 0x4f,
       0xeb, 0x06, 0xbd, 0x88, 0x01, 0xe7, 0x51, 0xe4,
       0x13, 0x85, 0x14, 0x12, 0x04, 0xf3, 0x29, 0x97,
       0x9f, 0xd3, 0x04, 0x7a, 0x13, 0xc5, 0x65, 0x77,
       0x24, 0xad, 0xa6, 0x4d, 0x24, 0x70, 0x15, 0x7b,
       0x3c, 0xdc, 0x28, 0x86, 0x20, 0x94, 0x4d, 0x78,
       0xdb, 0xcd, 0xdb, 0xd9, 0x12, 0x99, 0x3f, 0x09,
       0x13, 0xf1, 0x64, 0xfb, 0x2c, 0xe9, 0x51, 0x31,
       0xa2, 0xd0, 0x9a, 0x3e, 0x6d, 0x51, 0xcb, 0xfc,
       0x62, 0x27, 0x20, 0xd7, 0xa7, 0x5c, 0x63, 0x34,
       0xe8, 0xa2, 0xd7, 0xec, 0x71, 0xa7, 0xcc, 0x29,
       0xcf, 0x0e, 0xa6, 0x10, 0xee, 0xff, 0x1a, 0x58,
       0x82, 0x90, 0xa5, 0x30, 0x00, 0xfa, 0xa7, 0x99,
       0x32, 0xbe, 0xce, 0xc0, 0xbd, 0x3c, 0xd0, 0xb3,
       0x3a, 0x7e, 0x5d, 0x39, 0x7f, 0xed, 0x1a, 0xda,
       0x94, 0x42, 0xb9, 0x99, 0x03, 0xf4, 0xdc, 0xfd,
       0x85, 0x59, 0xed, 0x39, 0x50, 0xfa, 0xf4, 0x0f,
       0xe6, 0xf3, 0xb5, 0xd7, 0x10, 0xed, 0x3b, 0x67,
       0x75, 0x13, 0x77, 0x1a, 0xf6, 0xbf, 0xe1, 0x19] := by
  rfl

end LeanSVM.Keccak
