import LeanSVM.Falcon512

/-!
Independent source-level inverse transform check for the Falcon-512 model.
This checks pure Lean evaluation, not compiled SolanaM/sBPF behavior.
-/
namespace FalconInttParity
open LeanSVM.Falcon512

/-- The reduced-input GS butterfly fits in the machine arithmetic widths. -/
theorem butterfly_headroom (x y z : Nat) (hx : x < q) (hy : y < q) (hz : z < q) :
    x + y < 2 ^ 15 ∧ x + q - y < 2 ^ 15 ∧
      z * ((x + q - y) % q) < 2 ^ 28 := by
  have hprod := mul_reduced_lt z ((x + q - y) % q) hz (Nat.mod_lt _ (by decide))
  refine ⟨?_, ?_, hprod⟩
  · unfold q at *
    omega
  · unfold q at *
    omega

/-- Direct inverse evaluation at odd powers of the inverse root, in bit-reversed
frequency order. No butterfly, inverse table, or level schedule is used. -/
def inverseOracle (a : Array Nat) : Array Nat := Id.run do
  let mut out := Array.replicate n 0
  for k in [0:n] do
    let root := psiInv ^ (2 * brv9 k + 1) % q
    let mut p := 1
    for j in [0:n] do
      out := out.set! j ((out[j]! + a[k]! * p) % q)
      p := p * root % q
  return out.map fun x => x * nInv % q

def sample (seed : Nat) : Array Nat × Nat := Id.run do
  let mut s := seed
  let mut a : Array Nat := #[]
  for _ in [0:n] do
    s := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
    a := a.push ((s >>> 33) % q)
  return (a, s)

def cases : List (String × Array Nat) := Id.run do
  let indices := (List.range n).toArray
  let mut out := [
    ("zero", Array.replicate n 0),
    ("max", Array.replicate n (q - 1)),
    ("alternating", indices.map fun i => if i % 2 == 0 then 0 else q - 1),
    ("ramp", indices.map fun i => i * 24 % q),
    ("unit-last", (Array.replicate n 0).set! (n - 1) 1),
    ("dense-upper", indices.map fun i => 1000 + i * 97 % 10001)]
  let mut s := 43
  for t in [0:16] do
    let (a, s1) := sample s
    let (b, s2) := sample s1
    s := s2
    out := out ++ [(s!"full-{t}", a),
      (s!"pointwise-{t}", indices.map fun i => a[i]! * b[i]! % q)]
  return out

end FalconInttParity

def main : IO UInt32 := do
  let mut failures := 0
  for (name, a) in FalconInttParity.cases do
    if LeanSVM.Falcon512.intt a != FalconInttParity.inverseOracle a then
      IO.println s!"FAIL inverse transform {name}"
      failures := failures + 1
  IO.println s!"Inverse transform: {FalconInttParity.cases.length} cases; {failures} mismatches"
  return if failures == 0 then 0 else 1

#print axioms FalconInttParity.butterfly_headroom
