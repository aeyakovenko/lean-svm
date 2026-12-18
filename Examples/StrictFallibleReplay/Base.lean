import LeanSVM.Compiler.CertifiedAdmissibility
import LeanSVM.Compiler.CertificateArtifact
import LeanSVM.Compiler.LowerABIEndToEnd

namespace Examples.StrictFallibleReplay

open LeanSVM LeanSVM.Compiler LowerSource LowerCertificate LowerABIEndToEnd

/-- EvilMatcher's wrapper/helper shape over account and instruction pointers supplied in the input.
    The fixture header holds account count, account data pointer and instruction-data pointer. -/
@[noinline] def handleEvil (input : Ptr) : SolanaM Unit := do
  let n ← rawLoadU64 input
  let d := input + 64
  let ix := input + 128
  SolanaM.require (n != 0) Err.invalidInstructionData
  let attackMode ← rawLoadU64 (d + 48)
  let reqSeq ← rawLoadU64 (ix + 24)
  let maxQty ← rawLoadU64 (ix + 48)
  let markP ← rawLoadU64 (ix + 64)
  if attackMode == 0 then
    rawStoreU32 d 0x5445524D
    rawStoreU32 (d + 4) 0
    rawStoreU64 (d + 8) reqSeq
    rawStoreU64 (d + 16) markP
    rawStoreU64 (d + 24) (maxQty + 1)
  else if attackMode == 2 then
    rawStoreU32 d 0x5445524D
    rawStoreU32 (d + 4) 7
    rawStoreU64 (d + 8) reqSeq
    rawStoreU64 (d + 16) markP
    rawStoreU64 (d + 24) maxQty
  else
    SolanaM.fail 123

def evilEntry (input : Ptr) : SolanaM Unit := handleEvil (input + 8)

@[noinline] def packedHelper (a b c d e f : UInt64) : UInt64 := a + b + c + d + e + f

def packedEntry (input : Ptr) : SolanaM Unit := fun s =>
  rawStoreU64 input (packedHelper (input + 8) input input input input input) s

/-- Six scalar inputs plus a hidden result slot exercise the combined packed, tagged ABI. -/
@[noinline] def packedFallibleHelper (a b c d e f : UInt64) : SolanaM UInt64 := fun s =>
  if a == 0 then .err 123 s else .ok (a + b + c + d + e + f) s

def packedFallibleEntry (input : Ptr) : SolanaM Unit := fun s =>
  match packedFallibleHelper (input + 8) input input input input input s with
  | .ok value t => rawStoreU64 input value t
  | .err e t => .err e t

/-- No arithmetic prefix separates the source entry nodes from the helper call location. -/
def directEvilEntry (input : Ptr) : SolanaM Unit := handleEvil input

/-- Every packed position refers to the same source register. -/
def duplicatePackedEntry (input : Ptr) : SolanaM Unit := fun s =>
  rawStoreU64 input (packedHelper input input input input input input) s

@[noinline] def zeroArgFallibleHelper : SolanaM UInt64 := do
  let value ← rawLoadU64 8
  if value == 0 then SolanaM.fail 123 else pure value

def zeroArgFallibleEntry (input : Ptr) : SolanaM Unit := fun s =>
  match zeroArgFallibleHelper s with
  | .ok value t => rawStoreU64 input value t
  | .err e t => .err e t

@[noinline] def packedBoolHelper (a b c d e f : UInt64) : Bool := a + b + c == d + e + f

/-- A scalar zero-test immediately after a packed call is ordinary source control flow. -/
def packedBoolEntry (input : Ptr) : SolanaM Unit := fun s =>
  if packedBoolHelper input input input input input input then
    rawStoreU64 input 7 s
  else
    rawStoreU64 input 9 s

open Lean Elab Term in
elab "strict_fallible_fixture" n:ident : term => do
  let env ← getEnv
  let name ← realizeGlobalConstNoOverloadWithInfo n
  let p ← match lowerEntrypoint env name with
    | .ok p => pure p
    | .error msg => throwError "production lowering: {msg}"
  let (m, ro) ← match LowerExtract.extractForLower env name with
    | .ok pair => pure pair
    | .error msg => throwError "production extraction: {msg}"
  match LowerTrace.emitRaw name p m ro with
  | .ok ev => return toExpr (p, ev)
  | .error msg => throwError "production replay: {msg}"

def evilResult : Program × LowerEvidence := strict_fallible_fixture evilEntry
def packedResult : Program × LowerEvidence := strict_fallible_fixture packedEntry

def packedFallibleResult : Program × LowerEvidence := strict_fallible_fixture packedFallibleEntry

open Lean Elab Term in
/-- Reify backend data separately so kernel normalization never traverses source replay syntax. -/
elab "strict_backend_fixture" n:ident : term => do
  let name ← realizeGlobalConstNoOverloadWithInfo n
  let r ← match compileEntrypointCertifiedStrict (← getEnv) name {} with
    | .ok r => pure r
    | .error msg => throwError "strict backend fixture: {msg}"
  return toExpr (r.optProg, r.entryCert, r.helperCerts, r.insns)

deriving instance Lean.ToExpr for SBPF.AssembledText
deriving instance DecidableEq for SBPF.AssembledText
deriving instance DecidableEq for Except

open Lean Elab Term in
elab "strict_assembly_fixture" n:ident : term => do
  let name ← realizeGlobalConstNoOverloadWithInfo n
  let r ← match compileEntrypointCertifiedStrict (← getEnv) name {} with
    | .ok r => pure r
    | .error msg => throwError "strict assembly fixture: {msg}"
  match SBPF.assemble r.insns (if r.optProg.rodata.size > 0 then 8 else 0) r.optProg.rodata.size with
  | .ok asm => return toExpr asm
  | .error msg => throwError "strict assembly fixture: {msg}"

abbrev StrictBackend :=
  Program × ProgramRefinement.FuncCert × List ProgramRefinement.FuncCert × Array SBPF.Insn

end Examples.StrictFallibleReplay
