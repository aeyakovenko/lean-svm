/-
  Differential test runner for `LeanSVM.FnDsa512`.

    lake build fndsa-vectors && .lake/build/bin/fndsa-vectors tests/fndsa512/vectors.json

  `vectors.json` is written by `svm-runner fndsa512-gen`; every `expect` there is the verdict
  of `fn-dsa-vrfy` 0.4.0. For every vector, `verify` (NTT) and `verifySpec` (interpolation +
  schoolbook) must both equal `expect`. For every stage, the hashed key, `μ` and HashToPoint
  must equal `fn-dsa-comm`'s. Also: `ntt ∘ keyPoly = id` and `mulKeyNtt = mulKeySpec` on
  random inputs. Exits non-zero on any mismatch.
-/
import Lean
import LeanSVM.FnDsa512

open Lean LeanSVM.FnDsa512
open LeanSVM.Falcon512 (q n)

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
  let path := args.headD "tests/fndsa512/vectors.json"
  let json ← match Json.parse (← IO.FS.readFile path) with
    | .ok j => pure j
    | .error e => throw (IO.userError e)
  let mut failures := 0
  -- NTT-domain key: interpolation and the fast product
  let mut seed := 0xF9D5A
  for t in [0:12] do
    let (a, s1) := randPoly seed
    let (hh, s2) := randPoly s1
    seed := s2
    let a := if t == 0 then (Array.replicate n 0).set! 511 1 else a
    if ntt (keyPoly hh) != hh then
      IO.println s!"FAIL ntt (keyPoly hh) != hh (trial {t})"; failures := failures + 1
    if mulKeyNtt a hh != mulKeySpec a hh then
      IO.println s!"FAIL mulKeyNtt != mulKeySpec (trial {t})"; failures := failures + 1
  IO.println "ntt ∘ keyPoly = id, mulKeyNtt = mulKeySpec: 12 trials checked"
  -- hashing stages against fn-dsa-comm
  let stages ← match json.getObjValAs? (Array Json) "stages" with
    | .ok a => pure a | .error e => throw (IO.userError e)
  for st in stages do
    let pk := hexToBytes (← getStr st "pk")
    let ctx := hexToBytes (← getStr st "ctx")
    let msg := hexToBytes (← getStr st "msg")
    let nonce := hexToBytes (← getStr st "nonce")
    let hk := hexToBytes (← getStr st "hk")
    let mu := hexToBytes (← getStr st "mu")
    let c ← match st.getObjValAs? (Array Nat) "c" with
      | .ok a => pure a | .error e => throw (IO.userError e)
    if hashedKey pk != hk then
      IO.println s!"FAIL hashed key (ctx {ctx.length} B, msg {msg.length} B)"; failures := failures + 1
    if computeMu pk ctx msg != mu then
      IO.println s!"FAIL mu (ctx {ctx.length} B, msg {msg.length} B)"; failures := failures + 1
    if hashToPoint nonce mu != some c then
      IO.println s!"FAIL hash_to_point (ctx {ctx.length} B, msg {msg.length} B)"; failures := failures + 1
  IO.println s!"hashed key / mu / hash_to_point: {stages.size} stages checked"
  -- signature vectors
  let vecs ← match json.getObjValAs? (Array Json) "vectors" with
    | .ok a => pure a | .error e => throw (IO.userError e)
  let mut valid := 0
  for v in vecs do
    let name ← getStr v "name"
    let expect ← match v.getObjValAs? Bool "expect" with
      | .ok b => pure b | .error e => throw (IO.userError e)
    let pk := hexToBytes (← getStr v "pk")
    let sig := hexToBytes (← getStr v "sig")
    let ctx := hexToBytes (← getStr v "ctx")
    let msg := hexToBytes (← getStr v "msg")
    let fast := verify pk sig ctx msg
    let spec := verifySpec pk sig ctx msg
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
