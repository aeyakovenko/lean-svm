import Examples.StrictFallibleReplay.Base

namespace Examples.StrictFallibleReplay

open LeanSVM LeanSVM.Compiler LowerSource LowerCertificate LowerABIEndToEnd

def directEvilResult : Program × LowerEvidence := strict_fallible_fixture directEvilEntry

theorem direct_evil_accepted :
    validateLowerProgramABI directEvilResult.2.monoProg directEvilResult.2.rodata
      directEvilResult.1 directEvilResult.2.lowerCert = true := by decide +kernel

theorem evil_accepted :
    validateLowerProgramABI evilResult.2.monoProg evilResult.2.rodata
      evilResult.1 evilResult.2.lowerCert = true := by decide +kernel

/-- The helper call has independent success and error resumes and both return tags. -/
theorem evil_rules :
    evilResult.2.lowerCert.nodes.toList.any (fun n => n.rule == .helperCall && n.succs.length == 3) = true ∧
      evilResult.2.lowerCert.nodes.toList.any (fun n => n.rule == .fallibleRet &&
        match n.srcCode with
        | .ret v => match n.varMap.lookup? v with
          | some (.ctorTag 0 _) => true
          | _ => false
        | _ => false) = true ∧
      evilResult.2.lowerCert.nodes.toList.any (fun n => n.rule == .fallibleRet &&
        match n.srcCode with
        | .ret v => match n.varMap.lookup? v with
          | some (.ctorTag 1 _) => true
          | _ => false
        | _ => false) = true := by decide +kernel

/-- Production strict compilation, including the machine checker and exact ELF checker. -/
def evilStrict : CertifiedCompileResult := strict_fixture evilEntry

def evilBackend : StrictBackend := strict_backend_fixture evilEntry

def evilAssembly : SBPF.AssembledText := strict_assembly_fixture evilEntry

def evilStrictEvidence : LowerEvidence :=
  evilStrict.lowerEvidence?.getD evilResult.2

end Examples.StrictFallibleReplay
