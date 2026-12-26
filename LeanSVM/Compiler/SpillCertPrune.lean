/- LeanSVM.Compiler.SpillCertPrune (lean-svm#173): drops from a `SpillProgCert` what no later instruction reads.

The synthesizer keeps every register it ever learned about, so the environment at a block grows with the
length of the function, and checking an edge costs its square. A register that is dead at a block does
not have to be in that block's environment. Untrusted, like the synthesizer: the result goes to
`checkSpillProgFrame`, and a function whose pruned form is refused keeps its full one. -/
import Std.Data.HashSet
import LeanSVM.Compiler.SpillReachability
import LeanSVM.Compiler.Validate

set_option autoImplicit false

namespace LeanSVM.Compiler.SpillCertPrune

open LeanSVM.Compiler SpillSafeProofs SpillTransfer SpillReachability

/-- Drop the entries of dead registers. A value of the account walk stays: the checker reads it from the
whole environment, not from one register. So does a register that a relation or a box slot names. -/
private def pruneEnv (live : Std.HashSet VReg) (e : SpillEnv) : SpillEnv :=
  let named (r : VReg) : Bool :=
    e.affRels.any (·.touches r) || e.boxSlots.any (·.1 == r)
  { e with entries := e.entries.filter fun p => live.contains p.1 || p.2.isWalk || named p.1 }

private def pruneFunc (f : Func) (fc : SpillFuncCert) : SpillFuncCert :=
  let liveIn := (computeLivenessCert f f.blocks).1
  let params : Std.HashMap BlockId (Array VReg) :=
    f.blocks.foldl (fun m b => m.insert b.id b.params) ∅
  let live : Std.HashMap BlockId (List VReg) := Std.HashMap.ofList liveIn
  { fc with blocks := fc.blocks.map fun (bid, e) =>
      let regs := live.getD bid [] ++ (params.getD bid #[]).toList ++ f.params.toList
      (bid, pruneEnv (Std.HashSet.ofList regs) e) }

/-- Prune function by function, and keep each step that `accepts`. -/
def pruneSpillCert (p : Program) (accepts : SpillProgCert → Bool) (cert : SpillProgCert) : SpillProgCert :=
  let all : SpillProgCert :=
    { cert with
      entry := pruneFunc p.entry cert.entry
      helpers := cert.helpers.map fun (name, fc) =>
        match p.helpers.find? (·.labelPrefix == name) with
        | some f => (name, pruneFunc f fc)
        | none => (name, fc) }
  if accepts all then all else
    let c : SpillProgCert :=
      let c := { cert with entry := all.entry }
      if accepts c then c else cert
    (List.range c.helpers.length).foldl (init := c) fun c i =>
      match c.helpers[i]?, all.helpers[i]? with
      | some _, some h =>
          let c' := { c with helpers := c.helpers.set i h }
          if accepts c' then c' else c
      | _, _ => c


end LeanSVM.Compiler.SpillCertPrune
