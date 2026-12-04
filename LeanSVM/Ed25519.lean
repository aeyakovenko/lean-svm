/-
  LeanSVM.Ed25519
  Pure, kernel-evaluable Agave / `curve25519-dalek` Ed25519 point decompression check
  (`ed25519IsOnCurveNat`, `ed25519IsOnCurveBytes`, `ed25519IsOffCurveBytes`).

  Shared leaf module imported by both `LeanSVM.Runtime` (for `sol_create_program_address`
  and `sol_try_find_program_address`) and `LeanSVM.Verify.CryptoPda`.
  Strictly pure Lean 4 kernel: ZERO `sorry`, ZERO `axiom`.
-/

namespace LeanSVM.Ed25519

/-- Curve25519 / Ed25519 field prime `p = 2^255 - 19`. -/
def ed25519P : Nat :=
  57896044618658097711785492504343953926634992332820282019728792003956564819949

/-- Twisted Edwards constant `d = -121665 * 121666^(-1) mod p` for `-x^2 + y^2 = 1 + d*x^2*y^2`. -/
def ed25519D : Nat :=
  37095705934669439343138083508754565189542113879843219016388785533085940283555

/-- Square-root exponent `(p - 5) / 8 = 2^252 - 3`. -/
def ed25519Exp : Nat :=
  7237005577332262213973186563042994240829374041602535252466099000494570602493

/-- Constant `2^255` used to clear the top sign bit of a 32-byte compressed Edwards point. -/
def ed25519Mask255 : Nat :=
  57896044618658097711785492504343953926634992332820282019728792003956564819968

theorem ed25519P_eq : ed25519P = 2 ^ 255 - 19 := by decide
theorem ed25519D_spec : (ed25519D * 121666 + 121665) % ed25519P = 0 := by decide
theorem ed25519Exp_eq : ed25519Exp = (ed25519P - 5) / 8 := by decide
theorem ed25519Mask255_eq : ed25519Mask255 = 2 ^ 255 := by decide

/-- Strict binary square-and-multiply `base^exp mod m` with structural fuel
    (256 steps suffices for every 255-bit exponent; forces intermediates at every bit). -/
def ed25519ModPowGo (m : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | fuel + 1, base, exp, acc =>
    match exp with
    | 0 => acc
    | _ =>
      let acc' := if exp % 2 == 1 then (acc * base) % m else acc
      let base' := (base * base) % m
      let exp' := exp / 2
      match acc', base' with
      | 0, 0 => ed25519ModPowGo m fuel 0 exp' 0
      | 0, b + 1 => ed25519ModPowGo m fuel (b + 1) exp' 0
      | a + 1, 0 => ed25519ModPowGo m fuel 0 exp' (a + 1)
      | a + 1, b + 1 => ed25519ModPowGo m fuel (b + 1) exp' (a + 1)

/-- Modular exponentiation `base^exp mod m` for exponents `exp < 2^256`. -/
def ed25519ModPow (base exp m : Nat) : Nat :=
  ed25519ModPowGo m 256 (base % m) exp 1

/-- Interpret any little-endian byte list as a natural number. -/
def leBytesToNat : List UInt8 → Nat
  | [] => 0
  | b :: rest => b.toNat + 256 * leBytesToNat rest

/-- Exact Agave / `curve25519-dalek` Ed25519 point decompression check on a 256-bit
    little-endian integer (`CompressedEdwardsY::decompress().is_some()`). -/
def ed25519IsOnCurveNat (rawNat : Nat) : Bool :=
  let yRaw := rawNat % ed25519Mask255
  let y := yRaw % ed25519P
  let y2 := (y * y) % ed25519P
  let u := (y2 + ed25519P - 1) % ed25519P
  let v := (ed25519D * y2 + 1) % ed25519P
  let v2 := (v * v) % ed25519P
  let v3 := (v2 * v) % ed25519P
  let v4 := (v2 * v2) % ed25519P
  let uv3 := (u * v3) % ed25519P
  let uv7 := (uv3 * v4) % ed25519P
  let pow := ed25519ModPow uv7 ed25519Exp ed25519P
  let x := (uv3 * pow) % ed25519P
  let vx2 := (v * ((x * x) % ed25519P)) % ed25519P
  (vx2 == u) || (vx2 == (ed25519P - u) % ed25519P)

/-- Exact Agave / `curve25519-dalek` Ed25519 point decompression check on a 32-byte list. -/
def ed25519IsOnCurveBytes (bs : List UInt8) : Bool :=
  ed25519IsOnCurveNat (leBytesToNat bs)

/-- Boolean off-curve PDA check on a 32-byte list (`!ed25519IsOnCurveBytes bs`). -/
def ed25519IsOffCurveBytes (bs : List UInt8) : Bool :=
  !ed25519IsOnCurveBytes bs

end LeanSVM.Ed25519
