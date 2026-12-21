import LeanSVM.Verify.VerifiedHandler
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.DslBranch
import LeanSVM.Verify.DslArith
import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslScalarQueryCertTest

Strict 0-heap certification gate (`compileEntrypointCertifiedStrict`) for `lean-svm#148`
(`lean-svm#128` item `#16`): compiles ALL 4 Percolator `Scalar` / `Query` shapes directly AS IS
— with NO hand `SolanaM` twin, NO `Scalar.specialize`, and NO `Query.specialize` — via BOTH
`unroll_branch` AND zero-boilerplate `dsl_entry`:
1. Shape 1 (Core Withdraw-like): nested `Scalar` do-block with mid-chain `Scalar.require`,
   checked arithmetic, and conditional branch returning a 2-tuple.
2. Shape 2 (Vault-like): multi-stage `Scalar` do-block with `Scalar.mulDiv`, mid-chain
   `Scalar.require`, and nested branch returning a 3-tuple.
3. Shape 3 (Insurance-like): doubly-nested `Scalar` branches with mid-chain `Scalar.require`
   in both arms followed by shared post-join arithmetic returning a 3-tuple.
4. Shape 4 (Insurance Op 4-like): `Query.branch` over `Query.word` reads with per-arm
   `Query.check` returning a tuple (no `Query.specialize`).
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslScalarQueryCertTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslEvent LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslBranch
open LeanSVM.Verify.DslArith LeanSVM.Verify.DslGenericEntry

private def spec0 : AccountSpec (Fin 2) :=
  { writable := true, owner := .program, minSize := 64 }
private def spec1 : AccountSpec (Fin 2) :=
  { writable := true, owner := .program, minSize := 64 }

/-- Shape 1 (Core Withdraw-like): nested `Scalar` do-block with mid-chain `Scalar.require`,
    `Scalar.sub`, and conditional branch returning a 2-tuple. -/
def withdrawScalarCompute (cash locked reqAmt minReserve : UInt64) :
    Scalar (UInt64 × UInt64) := do
  Scalar.require (reqAmt > 0) 1001
  let avail ← Scalar.sub cash locked
  Scalar.require (avail >= reqAmt) 1002
  let cash' ← Scalar.sub cash reqAmt
  let remAvail ← Scalar.sub avail reqAmt
  let fee ←
    if remAvail < minReserve then do
      Scalar.require (cash' >= 10) 1003
      Scalar.pure 10
    else do
      Scalar.pure 0
  let finalCash ← Scalar.sub cash' fee
  return (finalCash, fee)

def shape1Handler : VerifiedHandler (Fin 2) 16
    (UInt64 × UInt64 × UInt64 × UInt64) (UInt64 × UInt64) :=
  { target := 0
    specs := [(0, spec0), (1, spec1)]
    distinct := [(0, 1)]
    read := do
      let cash ← Query.word 0 8
      let locked ← Query.word 0 16
      let reqAmt ← Query.arg 0
      let minRes ← Query.arg 8
      return (cash, locked, reqAmt, minRes)
    compute := fun r _ => withdrawScalarCompute r.1 r.2.1 r.2.2.1 r.2.2.2
    fields := fun _ _ out => Writes.put 8 out.1 (Writes.put 24 out.2 Writes.nil)
    event := fun _ _ out => ⟨1, out.1, out.2, 0, 0⟩ }

def shape1Entry (input : Ptr) : SolanaM Unit :=
  dsl_entry shape1Handler noClock Err.invalidAccountData input

theorem shape1Entry_eq (input : Ptr) :
    shape1Entry input = shape1Handler.entry noClock Err.invalidAccountData input := by
  unfold shape1Entry
  exact verifiedBody_eq ..

/-- Shape 2 (Vault-like): multi-stage `Scalar` do-block with `Scalar.mulDiv`, mid-chain
    `Scalar.require`, and nested conditional returning a 3-tuple. -/
def vaultScalarCompute (nav totalShares amt feeBps : UInt64) :
    Scalar (UInt64 × UInt64 × UInt64) := do
  Scalar.require (amt > 0) 2001
  Scalar.require (feeBps <= 1000) 2002
  let fee ← Scalar.mulDiv amt feeBps 10000
  let net ← Scalar.sub amt fee
  Scalar.require (net > 0) 2004
  let shares ←
    if totalShares == 0 then do
      Scalar.require (nav == 0) 2005
      Scalar.pure net
    else do
      Scalar.require (nav > 0) 2006
      let s ← Scalar.mulDiv net totalShares nav
      Scalar.require (s > 0) 2008
      Scalar.pure s
  let nav' ← Scalar.add nav net
  let totalShares' ← Scalar.add totalShares shares
  return (nav', totalShares', shares)

def shape2Handler : VerifiedHandler (Fin 2) 16
    (UInt64 × UInt64 × UInt64 × UInt64) (UInt64 × UInt64 × UInt64) :=
  { target := 0
    specs := [(0, spec0), (1, spec1)]
    distinct := [(0, 1)]
    read := do
      let nav ← Query.word 0 8
      let shares ← Query.word 0 16
      let amt ← Query.arg 0
      let feeBps ← Query.arg 8
      return (nav, shares, amt, feeBps)
    compute := fun r _ => vaultScalarCompute r.1 r.2.1 r.2.2.1 r.2.2.2
    fields := fun _ _ out =>
      Writes.put 8 out.1 (Writes.put 16 out.2.1 (Writes.put 24 out.2.2 Writes.nil))
    event := fun _ _ out => ⟨2, out.1, out.2.1, out.2.2, 0⟩ }

def shape2Entry (input : Ptr) : SolanaM Unit :=
  dsl_entry shape2Handler noClock Err.invalidAccountData input

theorem shape2Entry_eq (input : Ptr) :
    shape2Entry input = shape2Handler.entry noClock Err.invalidAccountData input := by
  unfold shape2Entry
  exact verifiedBody_eq ..

/-- Shape 3 (Insurance-like): doubly-nested `Scalar.bind` with multiple conditional
    `Scalar.require` guards inside both arms followed by shared post-join arithmetic. -/
def insuranceScalarCompute (pool debt claim cap : UInt64) :
    Scalar (UInt64 × UInt64 × UInt64) := do
  Scalar.require (claim > 0) 3001
  let (payout, newDebt) ←
    if claim <= cap then do
      Scalar.require (pool >= claim) 3002
      let d' ←
        if debt >= claim then Scalar.sub debt claim
        else do
          Scalar.require (debt == 0) 3003
          Scalar.pure 0
      Scalar.pure (claim, d')
    else do
      Scalar.require (cap > 0) 3004
      Scalar.require (pool >= cap) 3005
      let rem ← Scalar.sub claim cap
      let d' ← Scalar.add debt rem
      Scalar.pure (cap, d')
  let pool' ← Scalar.sub pool payout
  return (pool', newDebt, payout)

def shape3Handler : VerifiedHandler (Fin 2) 16
    (UInt64 × UInt64 × UInt64 × UInt64) (UInt64 × UInt64 × UInt64) :=
  { target := 0
    specs := [(0, spec0), (1, spec1)]
    distinct := [(0, 1)]
    read := do
      let pool ← Query.word 0 8
      let debt ← Query.word 0 16
      let claim ← Query.arg 0
      let cap ← Query.arg 8
      return (pool, debt, claim, cap)
    compute := fun r _ => insuranceScalarCompute r.1 r.2.1 r.2.2.1 r.2.2.2
    fields := fun _ _ out =>
      Writes.put 8 out.1 (Writes.put 16 out.2.1 (Writes.put 24 out.2.2 Writes.nil))
    event := fun _ _ out => ⟨3, out.1, out.2.1, out.2.2, 0⟩ }

def shape3Entry (input : Ptr) : SolanaM Unit :=
  dsl_entry shape3Handler noClock Err.invalidAccountData input

theorem shape3Entry_eq (input : Ptr) :
    shape3Entry input = shape3Handler.entry noClock Err.invalidAccountData input := by
  unfold shape3Entry
  exact verifiedBody_eq ..

/-- Shape 4 (Insurance Op 4-like): `Query.branch` over `Query.word` reads (no `Query.specialize`),
    reading different offsets/accounts in each branch and checking a guard in each arm. -/
def shape4Handler : VerifiedHandler (Fin 2) 8
    (UInt64 × UInt64) UInt64 :=
  { target := 0
    specs := [(0, spec0), (1, spec1)]
    distinct := [(0, 1)]
    read := do
      let mode ← Query.word 0 8
      let argAmt ← Query.arg 0
      let base ← Query.branch (mode == 0)
        (do
          let v ← Query.word 0 16
          Query.check (v >= argAmt) 4001
          return v)
        (do
          let v ← Query.word 1 16
          let bonus ← Query.word 1 24
          Query.check (v + bonus >= argAmt) 4002
          return (v + bonus))
      return (base, argAmt)
    compute := fun r _ => Scalar.sub r.1 r.2
    fields := fun _ _ out => Writes.put 32 out Writes.nil
    event := fun _ _ out => ⟨4, out, 0, 0, 0⟩ }

def shape4Entry (input : Ptr) : SolanaM Unit :=
  dsl_entry shape4Handler noClock Err.invalidAccountData input

theorem shape4Entry_eq (input : Ptr) :
    shape4Entry input = shape4Handler.entry noClock Err.invalidAccountData input := by
  unfold shape4Entry
  exact verifiedBody_eq ..

/-- Non-vacuous pure evaluation witnesses across both branches of the 3 `Scalar` computes. -/
theorem scalar_computes_non_vacuous :
    (withdrawScalarCompute 100 20 50 40).eval = .ok (40, 10) ∧
    (withdrawScalarCompute 100 20 10 40).eval = .ok (90, 0) ∧
    (vaultScalarCompute 0 0 1000 100).eval = .ok (990, 990, 990) ∧
    (vaultScalarCompute 1000 1000 1000 100).eval = .ok (1990, 1990, 990) ∧
    (insuranceScalarCompute 500 100 60 100).eval = .ok (440, 40, 60) ∧
    (insuranceScalarCompute 500 100 150 100).eval = .ok (400, 150, 100) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  for nm in [``shape1Entry, ``shape2Entry, ``shape3Entry, ``shape4Entry] do
    match LeanSVM.Compiler.compileEntrypointCertifiedStrict env nm with
    | .ok res =>
      if !res.lowerValid then
        throwError "compileEntrypointCertifiedStrict lowerValid=false for {nm}"
      if res.heapBytes != 0 then
        throwError "compileEntrypointCertifiedStrict allocated {res.heapBytes}B heap for {nm}"
      IO.println s!"[STRICT-CERT OK] {nm}: insns={res.insnCount} heap={res.heapBytes}B lowerValid={res.lowerValid}"
    | .error err =>
      throwError "compileEntrypointCertifiedStrict failed for {nm}: {err}"

end LeanSVM.Verify.DslScalarQueryCertTest

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslScalarQueryCertTest."
