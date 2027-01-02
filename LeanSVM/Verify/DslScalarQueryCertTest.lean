import LeanSVM.Verify.Arguments
import LeanSVM.Verify.HandlerForm
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.DslBranch
import LeanSVM.Verify.DslArith
import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslScalarQueryCertTest

Strict 0-heap certification gate (`compileEntrypointCertifiedStrict`): compiles five shapes of `Scalar` /
`Query` code as they are,
with no hand-written `SolanaM` twin, no `Scalar.specialize` and no `Query.specialize`, via
`dsl_entry`:
1. Shape 1: nested `Scalar` do-block with mid-chain `Scalar.require`,
   checked arithmetic, and conditional branch returning a 2-tuple.
2. Shape 2: multi-stage `Scalar` do-block with `Scalar.mulDiv`, mid-chain
   `Scalar.require`, and nested branch returning a 3-tuple.
3. Shape 3: doubly-nested `Scalar` branches with mid-chain `Scalar.require`
   in both arms followed by shared post-join arithmetic returning a 3-tuple.
4. Shape 4: `Query.branch` over `Query.word` reads with per-arm
   `Query.check` returning a tuple (no `Query.specialize`).
5. Shape 5 (Record-valued plan + `Scalar.when` + `Scalar.ite` + nested `Query.branch`):
   custom structure output (`PlanOut`) returned from `Scalar.ite`/`Scalar.when` over a doubly
   nested `Query.branch` read stage.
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

/-- Shape 1: nested `Scalar` do-block with mid-chain `Scalar.require`,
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

arguments SwapArgs where
  reqAmt : u64 @ 0
  minRes : u64 @ 8

def shape1Handler (_ : UInt64) : Handler 1 (Fin 2) 16
    (UInt64 × UInt64 × UInt64 × UInt64) (UInt64 × UInt64) :=
  { targets := fun _ => 0
    specs := [(0, spec0), (1, spec1)]
    distinct := [(0, 1)]
    read := do
      let cash ← Query.word 0 8
      let locked ← Query.word 0 16
      let reqAmt ← SwapArgs.arg.reqAmt
      let minRes ← SwapArgs.arg.minRes
      return (cash, locked, reqAmt, minRes)
    compute := fun r _ => withdrawScalarCompute r.1 r.2.1 r.2.2.1 r.2.2.2
    fields := fun _ _ _ out => Writes.put 8 out.1 (Writes.put 24 out.2 Writes.nil)
    event := fun _ _ out => ⟨1, out.1, out.2, 0, 0⟩ }

def shape1Entry (input : Ptr) : SolanaM Unit :=
  dsl_entry shape1Handler noClock Err.invalidAccountData input

theorem shape1Entry_eq (input : Ptr) :
    shape1Entry input = Handler.entry shape1Handler noClock Err.invalidAccountData input := by
  unfold shape1Entry
  exact verifiedBody_eq ..

/-- Shape 2: multi-stage `Scalar` do-block with `Scalar.mulDiv`, mid-chain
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

arguments FeeArgs where
  amt : u64 @ 0
  feeBps : u64 @ 8

def shape2Handler (_ : UInt64) : Handler 1 (Fin 2) 16
    (UInt64 × UInt64 × UInt64 × UInt64) (UInt64 × UInt64 × UInt64) :=
  { targets := fun _ => 0
    specs := [(0, spec0), (1, spec1)]
    distinct := [(0, 1)]
    read := do
      let nav ← Query.word 0 8
      let shares ← Query.word 0 16
      let amt ← FeeArgs.arg.amt
      let feeBps ← FeeArgs.arg.feeBps
      return (nav, shares, amt, feeBps)
    compute := fun r _ => vaultScalarCompute r.1 r.2.1 r.2.2.1 r.2.2.2
    fields := fun _ _ _ out =>
      Writes.put 8 out.1 (Writes.put 16 out.2.1 (Writes.put 24 out.2.2 Writes.nil))
    event := fun _ _ out => ⟨2, out.1, out.2.1, out.2.2, 0⟩ }

def shape2Entry (input : Ptr) : SolanaM Unit :=
  dsl_entry shape2Handler noClock Err.invalidAccountData input

theorem shape2Entry_eq (input : Ptr) :
    shape2Entry input = Handler.entry shape2Handler noClock Err.invalidAccountData input := by
  unfold shape2Entry
  exact verifiedBody_eq ..

/-- Shape 3: doubly-nested `Scalar.bind` with multiple conditional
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

arguments ClaimArgs where
  claim : u64 @ 0
  cap : u64 @ 8

def shape3Handler (_ : UInt64) : Handler 1 (Fin 2) 16
    (UInt64 × UInt64 × UInt64 × UInt64) (UInt64 × UInt64 × UInt64) :=
  { targets := fun _ => 0
    specs := [(0, spec0), (1, spec1)]
    distinct := [(0, 1)]
    read := do
      let pool ← Query.word 0 8
      let debt ← Query.word 0 16
      let claim ← ClaimArgs.arg.claim
      let cap ← ClaimArgs.arg.cap
      return (pool, debt, claim, cap)
    compute := fun r _ => insuranceScalarCompute r.1 r.2.1 r.2.2.1 r.2.2.2
    fields := fun _ _ _ out =>
      Writes.put 8 out.1 (Writes.put 16 out.2.1 (Writes.put 24 out.2.2 Writes.nil))
    event := fun _ _ out => ⟨3, out.1, out.2.1, out.2.2, 0⟩ }

def shape3Entry (input : Ptr) : SolanaM Unit :=
  dsl_entry shape3Handler noClock Err.invalidAccountData input

theorem shape3Entry_eq (input : Ptr) :
    shape3Entry input = Handler.entry shape3Handler noClock Err.invalidAccountData input := by
  unfold shape3Entry
  exact verifiedBody_eq ..

arguments MoveArgs where
  argAmt : u64 @ 0

/-- Shape 4: `Query.branch` over `Query.word` reads (no `Query.specialize`),
    reading different offsets/accounts in each branch and checking a guard in each arm. -/
def shape4Handler (_ : UInt64) : Handler 1 (Fin 2) 8
    (UInt64 × UInt64) UInt64 :=
  { targets := fun _ => 0
    specs := [(0, spec0), (1, spec1)]
    distinct := [(0, 1)]
    read := do
      let mode ← Query.word 0 8
      let argAmt ← MoveArgs.arg.argAmt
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
    fields := fun _ _ _ out => Writes.put 32 out Writes.nil
    event := fun _ _ out => ⟨4, out, 0, 0, 0⟩ }

def shape4Entry (input : Ptr) : SolanaM Unit :=
  dsl_entry shape4Handler noClock Err.invalidAccountData input

theorem shape4Entry_eq (input : Ptr) :
    shape4Entry input = Handler.entry shape4Handler noClock Err.invalidAccountData input := by
  unfold shape4Entry
  exact verifiedBody_eq ..

/-- Shape 5: custom record-valued plan (`PlanOut`) using `Scalar.when`, `Scalar.ite`, and a
    nested `Query.branch` read stage (no `SolanaM` twin, no `Query.specialize`). -/
structure PlanOut where
  nextBal : UInt64
  fee : UInt64
  flag : UInt64
  deriving DecidableEq

def recordPlanCompute (bal amt tier : UInt64) : Scalar PlanOut := do
  Scalar.require (amt > 0) 5001
  Scalar.when (tier == 1) (do
    Scalar.require (amt <= 500) 5002)
  let fee ← Scalar.ite (tier == 0) (Scalar.pure 5) (Scalar.pure 15)
  let total ← Scalar.add amt fee
  Scalar.require (bal >= total) 5003
  let nextBal ← Scalar.sub bal total
  let flag : UInt64 := if tier == 0 then 1 else 2
  return { nextBal := nextBal, fee := fee, flag := flag }

arguments PlanArgs where
  amt : u64 @ 0

def shape5Handler (_ : UInt64) : Handler 1 (Fin 2) 8 (UInt64 × UInt64 × UInt64) PlanOut :=
  { targets := fun _ => 0
    specs := [(0, spec0), (1, spec1)]
    distinct := [(0, 1)]
    read := do
      let tier ← Query.word 0 8
      let amt ← PlanArgs.arg.amt
      let bal ← Query.branch (tier == 0)
        (do
          let b0 ← Query.word 0 16
          Query.check (b0 > 0) 5010
          return b0)
        (Query.branch (tier == 1)
          (do
            let b1 ← Query.word 1 16
            Query.check (b1 >= amt) 5011
            return b1)
          (do
            let b2 ← Query.word 1 24
            Query.check (b2 >= 20) 5012
            return b2))
      return (bal, amt, tier)
    compute := fun r _ => recordPlanCompute r.1 r.2.1 r.2.2
    fields := fun _ _ _ out =>
      Writes.put 16 out.nextBal (Writes.put 24 out.fee (Writes.put 32 out.flag Writes.nil))
    event := fun _ _ out => ⟨5, out.nextBal, out.fee, out.flag, 0⟩ }

def shape5Entry (input : Ptr) : SolanaM Unit :=
  dsl_entry shape5Handler noClock Err.invalidAccountData input

theorem shape5Entry_eq (input : Ptr) :
    shape5Entry input = Handler.entry shape5Handler noClock Err.invalidAccountData input := by
  unfold shape5Entry
  exact verifiedBody_eq ..

/-- Non-vacuous pure evaluation witnesses: both succeeding and exact-error rejecting paths
    for all 4 `Scalar` computes (`withdraw`, `vault`, `insurance`, `recordPlan`). -/
theorem scalar_computes_non_vacuous :
    (withdrawScalarCompute 100 20 50 40).eval = .ok (40, 10) ∧
    (withdrawScalarCompute 100 20 10 40).eval = .ok (90, 0) ∧
    (withdrawScalarCompute 100 20 0 40).eval = .error 1001 ∧
    (withdrawScalarCompute 100 20 90 40).eval = .error 1002 ∧
    (withdrawScalarCompute 15 0 10 40).eval = .error 1003 ∧
    (vaultScalarCompute 0 0 1000 100).eval = .ok (990, 990, 990) ∧
    (vaultScalarCompute 1000 1000 1000 100).eval = .ok (1990, 1990, 990) ∧
    (vaultScalarCompute 0 0 0 100).eval = .error 2001 ∧
    (vaultScalarCompute 10 0 1000 100).eval = .error 2005 ∧
    (insuranceScalarCompute 500 100 60 100).eval = .ok (440, 40, 60) ∧
    (insuranceScalarCompute 500 100 150 100).eval = .ok (400, 150, 100) ∧
    (insuranceScalarCompute 500 100 0 100).eval = .error 3001 ∧
    (insuranceScalarCompute 50 100 60 100).eval = .error 3002 ∧
    (insuranceScalarCompute 500 30 60 100).eval = .error 3003 ∧
    (recordPlanCompute 200 50 0).eval = .ok ⟨145, 5, 1⟩ ∧
    (recordPlanCompute 200 50 1).eval = .ok ⟨135, 15, 2⟩ ∧
    (recordPlanCompute 200 600 1).eval = .error 5002 ∧
    (recordPlanCompute 50 50 0).eval = .error 5003 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl⟩

private def mkWordsBuf (w1 w2 w3 : UInt64) : ByteArray :=
  ByteArray.mk
    (u64ToLeBytes 0 ++ u64ToLeBytes w1 ++ u64ToLeBytes w2 ++ u64ToLeBytes w3).toArray

private def mkArgBuf (a0 : UInt64) : ByteArray :=
  ByteArray.mk (u64ToLeBytes a0).toArray

private def mkQueryInputs (d0 d1 ix : ByteArray) : Query.Inputs (Fin 2) :=
  let pk0 : Pubkey := ⟨1, 0, 0, 0⟩
  let pk1 : Pubkey := ⟨2, 0, 0, 0⟩
  let prog : Pubkey := ⟨9, 0, 0, 0⟩
  { key := fun i => if i = 0 then pk0 else pk1
    acct := fun i => if i = 0 then ⟨pk0, prog, 1000, d0, false⟩ else ⟨pk1, prog, 1000, d1, false⟩
    writable := fun _ => true
    signer := fun _ => false
    ix := ix
    pid := prog }

/-- Shape 6: a `UInt16` field read with `Query.u16`. -/
def shape6Handler (_ : UInt64) : Handler 1 (Fin 2) 0 UInt64 UInt64 :=
  { targets := fun _ => 0
    specs := [(0, spec0), (1, spec1)]
    distinct := [(0, 1)]
    read := do
      let bps ← Query.u16 0 14
      check (bps.toUInt64 <= 10000) 6001
      return bps.toUInt64
    compute := fun r _ => Scalar.pure r
    fields := fun _ _ _ out => Writes.put 8 out Writes.nil
    event := fun _ _ out => ⟨6, out, 0, 0, 0⟩ }

def shape6Entry (input : Ptr) : SolanaM Unit :=
  dsl_entry shape6Handler noClock Err.invalidAccountData input

/-- The byte at 14 is the low one. -/
theorem shape6_u16_non_vacuous :
    (shape6Handler 0).read.eval (mkQueryInputs (mkWordsBuf 0x0201000000000000 0 0) (mkWordsBuf 0 0 0) (mkArgBuf 0)) =
      .ok 0x0201 := rfl

/-- Concrete non-vacuous witnesses for Shape 4 (`Query.branch`): both arms succeed AND both
    arms reject with their exact error codes (`4001`, `4002`). -/
theorem shape4_query_branch_non_vacuous :
    let xArm0Ok := mkQueryInputs (mkWordsBuf 0 100 0) (mkWordsBuf 0 0 0) (mkArgBuf 40)
    let xArm0Err := mkQueryInputs (mkWordsBuf 0 30 0) (mkWordsBuf 0 0 0) (mkArgBuf 40)
    let xArm1Ok := mkQueryInputs (mkWordsBuf 1 0 0) (mkWordsBuf 0 70 50) (mkArgBuf 100)
    let xArm1Err := mkQueryInputs (mkWordsBuf 1 0 0) (mkWordsBuf 0 20 30) (mkArgBuf 100)
    (shape4Handler 0).read.eval xArm0Ok = .ok (100, 40) ∧
    (shape4Handler 0).read.eval xArm0Err = .error 4001 ∧
    (shape4Handler 0).read.eval xArm1Ok = .ok (120, 100) ∧
    (shape4Handler 0).read.eval xArm1Err = .error 4002 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Concrete non-vacuous witnesses for Shape 5 (nested `Query.branch` across 3 arms + rejections). -/
theorem shape5_nested_query_branch_non_vacuous :
    let xT0Ok := mkQueryInputs (mkWordsBuf 0 200 0) (mkWordsBuf 0 0 0) (mkArgBuf 50)
    let xT0Err := mkQueryInputs (mkWordsBuf 0 0 0) (mkWordsBuf 0 0 0) (mkArgBuf 50)
    let xT1Ok := mkQueryInputs (mkWordsBuf 1 0 0) (mkWordsBuf 0 180 0) (mkArgBuf 50)
    let xT1Err := mkQueryInputs (mkWordsBuf 1 0 0) (mkWordsBuf 0 20 0) (mkArgBuf 50)
    let xT2Ok := mkQueryInputs (mkWordsBuf 2 0 0) (mkWordsBuf 0 0 90) (mkArgBuf 10)
    let xT2Err := mkQueryInputs (mkWordsBuf 2 0 0) (mkWordsBuf 0 0 15) (mkArgBuf 10)
    (shape5Handler 0).read.eval xT0Ok = .ok (200, 50, 0) ∧
    (shape5Handler 0).read.eval xT0Err = .error 5010 ∧
    (shape5Handler 0).read.eval xT1Ok = .ok (180, 50, 1) ∧
    (shape5Handler 0).read.eval xT1Err = .error 5011 ∧
    (shape5Handler 0).read.eval xT2Ok = .ok (90, 10, 2) ∧
    (shape5Handler 0).read.eval xT2Err = .error 5012 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  for nm in [``shape1Entry, ``shape2Entry, ``shape3Entry, ``shape4Entry, ``shape5Entry, ``shape6Entry] do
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
