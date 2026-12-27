/- LeanSVM.Compiler.SpillCertPrune (lean-svm#173): drops from a `SpillProgCert` what no later instruction reads.

The synthesizer keeps every register it ever learned about, so the environment at a block grows with the
length of the function, and checking an edge costs its square. A register that is dead at a block does
not have to be in that block's environment. Untrusted, like the synthesizer: the result goes to
`checkSpillProgFrame`; if it refuses the pruned certificate, the full one is written. -/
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
  -- only the first entry of a register is read; `unknown` is the same as none (a full range is not: it says
  -- that the value is a number, not a pointer)
  let first := e.entries.foldl (init := ((∅ : Std.HashSet VReg), (#[] : Array (VReg × SpillVal))))
    fun (seen, kept) p =>
      if seen.contains p.1 then (seen, kept) else (seen.insert p.1, kept.push p)
  { e with entries := first.2.toList.filter fun p =>
      p.2 != .unknown &&
        (live.contains p.1 || p.2.isWalk || named p.1) }

private def pruneFunc (f : Func) (fc : SpillFuncCert) : SpillFuncCert :=
  let liveIn := (computeLivenessCert f f.blocks).1
  let params : Std.HashMap BlockId (Array VReg) :=
    f.blocks.foldl (fun m b => m.insert b.id b.params) ∅
  let live : Std.HashMap BlockId (List VReg) := Std.HashMap.ofList liveIn
  { fc with blocks := fc.blocks.map fun (bid, e) =>
      let regs := live.getD bid [] ++ (params.getD bid #[]).toList ++ f.params.toList
      (bid, pruneEnv (Std.HashSet.ofList regs) e) }

/-- The pruned certificate if `accepts` takes it, and the full one, with a warning, if not. -/
def pruneSpillCert (p : Program) (accepts : SpillProgCert → Bool) (cert : SpillProgCert) : SpillProgCert :=
  let pruned : SpillProgCert :=
    { cert with
      entry := pruneFunc p.entry cert.entry
      helpers := cert.helpers.map fun (name, fc) =>
        match p.helpers.find? (·.labelPrefix == name) with
        | some f => (name, pruneFunc f fc)
        | none => (name, fc) }
  if accepts pruned then pruned else
    dbg_trace "warning: the pruned spill certificate is refused; writing the full one"
    cert

end LeanSVM.Compiler.SpillCertPrune
