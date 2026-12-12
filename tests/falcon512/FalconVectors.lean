/-
  Differential test runner for `LeanSVM.Falcon512` and `LeanSVM.Shake256`.

    lake build falcon-vectors && .lake/build/bin/falcon-vectors tests/falcon512/vectors.json

  For every vector: `verify` (NTT) and `verifySpec` (schoolbook) must both equal `expect`.
  Also: `mulNtt = mulSpec` on random inputs, `hashToPoint` and SHAKE256 against hashlib.
  Exits non-zero on any mismatch.
-/
import Lean
import LeanSVM.Falcon512

open Lean LeanSVM.Falcon512

def hexToBytes (s : String) : List UInt8 :=
  let d (c : Char) : Nat :=
    if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10
  let rec go : List Char → List UInt8
    | a :: b :: rest => UInt8.ofNat (d a * 16 + d b) :: go rest
    | _ => []
  go s.toList

def getStr (j : Json) (k : String) : IO String :=
  match j.getObjValAs? String k with
  | .ok v => pure v
  | .error e => throw (IO.userError s!"field {k}: {e}")

/-- Small deterministic LCG for random polynomials. -/
def lcg (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

def randPoly (seed : Nat) : Array Nat × Nat := Id.run do
  let mut s := seed
  let mut a : Array Nat := #[]
  for _ in [0:n] do
    s := lcg s
    a := a.push ((s >>> 33) % q)
  return (a, s)

def main (args : List String) : IO UInt32 := do
  let path := args.headD "tests/falcon512/vectors.json"
  let json ← match Json.parse (← IO.FS.readFile path) with
    | .ok j => pure j
    | .error e => throw (IO.userError e)
  let mut failures := 0
  -- SHAKE256 vs hashlib
  let shakes ← match json.getObjValAs? (Array Json) "shake256" with
    | .ok a => pure a | .error e => throw (IO.userError e)
  for v in shakes do
    let input := hexToBytes (← getStr v "in")
    let out := hexToBytes (← getStr v "out")
    if LeanSVM.Shake256.shake256 input out.length != out then
      IO.println s!"FAIL shake256 len={input.length}"; failures := failures + 1
  IO.println s!"shake256: {shakes.size} vectors checked"
  -- hashToPoint
  let htp ← match json.getObjVal? "hash_to_point" with
    | .ok a => pure a | .error e => throw (IO.userError e)
  let expC ← match htp.getObjValAs? (Array Nat) "c" with
    | .ok a => pure a | .error e => throw (IO.userError e)
  if hashToPoint (hexToBytes (← getStr htp "nonce")) (hexToBytes (← getStr htp "msg")) != some expC then
    IO.println "FAIL hash_to_point"; failures := failures + 1
  else IO.println "hash_to_point: ok"
  -- NTT product vs schoolbook
  let mut seed := 0xFA1C0
  for t in [0:20] do
    let (a, s1) := randPoly seed
    let (b, s2) := randPoly s1
    seed := s2
    let a := if t == 0 then (Array.replicate n 0).set! 511 1 else a
    let b := if t == 0 then (Array.replicate n 0).set! 1 1 else b
    if mulNtt a b != mulSpec a b then
      IO.println s!"FAIL mulNtt != mulSpec (trial {t})"; failures := failures + 1
  IO.println "mulNtt = mulSpec: 20 trials checked"
  -- signature vectors
  let vecs ← match json.getObjValAs? (Array Json) "vectors" with
    | .ok a => pure a | .error e => throw (IO.userError e)
  let mut valid := 0
  for v in vecs do
    let name ← getStr v "name"
    let expect ← match v.getObjValAs? Bool "expect" with
      | .ok b => pure b | .error e => throw (IO.userError e)
    let pk := hexToBytes (← getStr v "pk")
    let msg := hexToBytes (← getStr v "msg")
    let sig := hexToBytes (← getStr v "sig")
    let fast := verify pk msg sig
    let spec := verifySpec pk msg sig
    if fast != expect || spec != expect then
      IO.println s!"FAIL {name}: expect={expect} verify={fast} verifySpec={spec}"
      failures := failures + 1
    if expect then valid := valid + 1
  IO.println s!"signatures: {vecs.size} vectors ({valid} valid, {vecs.size - valid} invalid) checked"
  if failures == 0 then
    IO.println "ALL OK"
    return 0
  else
    IO.println s!"{failures} FAILURES"
    return 1
