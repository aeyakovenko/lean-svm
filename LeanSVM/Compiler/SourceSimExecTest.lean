/-
  LeanSVM.Compiler.SourceSimExecTest (`lean-svm#127`):
  `svm_safe_exec` on a multi-helper program lowered by the production extractor: both
  `sourceCorrespondence` and `boundaryAddrs` come from one `SafeEntry` proof.
-/
import LeanSVM.Compiler.SourceSimExecTac
import LeanSVM.Compiler.LowerExtract
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.Compiler.SourceSimExecTest

open LeanSVM LeanSVM.Compiler LowerSource LowerSemantics LowerReachEndToEnd ExecutionContract
open LowerObservation LowerCertificate SourceSimKit SourceSimExec

/-- Account-data reader: fails on a short account, otherwise returns the first data word. -/
@[noinline] def readOp (input : Ptr) : SolanaM UInt64 := do
  let dlen ← rawLoadU64 (input + 88)
  if dlen < 16 then SolanaM.fail 2
  else rawLoadU64 (input + 96)

/-- Account-data writer. -/
@[noinline] def writeOut (input : Ptr) (v : UInt64) : SolanaM Unit := do
  rawStoreU64 (input + 104) v
  rawStoreU8 (input + 112) 1

def handler (input : Ptr) : SolanaM Unit := do
  let n ← rawLoadU64 input
  if n == 0 then SolanaM.fail 1
  else
    let op ← readOp input
    let tag ← rawLoadU8 (input + 10)
    if tag == 7 then SolanaM.fail 3
    else
      let clamped := if op ≤ 100 then op else 100
      writeOut input (clamped + 1)

open Lean Elab Term in
elab "extracted_handler" : term => do
  match LowerExtract.extractForLower (← getEnv) ``handler with
  | .error msg => throwError "extraction: {msg}"
  | .ok (m, _) => return toExpr m

def mono : MonoProgram := extracted_handler

/-- Entry body of the extracted program. -/
def body : MonoCode := (mono.decls.head (by decide)).body

theorem mono_entry : findDecl mono mono.entry = some ⟨mono.entry, [0], body⟩ := rfl

/-- The helpers survive extraction as separate declarations. -/
theorem mono_multi : mono.decls.length = 3 := rfl

/-- The `runEntry` pair wrapper used as the program entry by generated entrypoints. -/
def wrapped (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (handler input) s

open Lean Elab Term in
elab "extracted_wrapped" : term => do
  match LowerExtract.extractForLower (← getEnv) ``wrapped with
  | .error msg => throwError "extraction: {msg}"
  | .ok (m, _) => return toExpr m

def wrappedMono : MonoProgram := extracted_wrapped

theorem wrapped_safe :
    SafeEntry wrappedMono [] 0 (wrappedMono.decls.head (by decide)).body (fun _ => True)
      handler := by
  svm_safe_exec [handler, readOp, writeOut]

theorem handler_safe : SafeEntry mono [] 0 body (fun _ => True) handler := by
  svm_safe_exec [handler, readOp, writeOut]

private abbrev Dom (x : Input) (s : SvmState) : Prop :=
  RuntimeInputContract x s ∧ x.initStackSp = sbpfInitStackSp

theorem handler_sourceCorrespondence : SourceCorrespondenceOn Dom handler mono [] :=
  handler_safe.sourceCorrespondence mono_entry (fun _ _ h => h.1.ptrEq) (fun _ _ _ _ => trivial)

theorem handler_boundaryAddrs (bcert : BoundaryLoadCert) (ctx : LowerCtx)
    (hNoExt : checkNoExternNodes ctx = true) (x : Input) (s : SvmState)
    (hR : RuntimeInputContract x s) (hSp : x.initStackSp = sbpfInitStackSp) :
    ∀ st, MonoStepStar mono [] (MonoState.init mono x) st →
      BoundaryAddrsInAccountMem bcert ctx x st :=
  handler_safe.boundaryAddrs (P := Dom) mono_entry (fun _ _ h => h.1.ptrEq)
    (fun _ _ _ _ => trivial) bcert ctx hNoExt x s hR.inputRep ⟨hR, hSp⟩

/-! ## Arithmetic, narrow-width and standard-wrapper coverage -/

@[noinline] def quote (d : Ptr) (a b : UInt64) : SolanaM UInt64 := do
  SolanaM.require (b != 0) 9
  let x := (a * b) >>> 3
  let y := (x <<< 2) ||| (a &&& 0xFF)
  let z := (y - b) / b + y % b
  storeU64 d 8 (z ^^^ ((a >>> b) <<< b))
  return z

def opsHandler (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input 0
  SolanaM.require (n == 1) 1
  SolanaM.require (← AccountView.isWritable (input + 8)) 2
  let len ← AccountView.dataLen (input + 8)
  SolanaM.require (len >= 64) 3
  let d := AccountView.dataPtr (input + 8)
  let magic ← loadU32 d 0
  SolanaM.require (magic == 0x5445524D) 4
  let k8 ← loadU8 d 4
  SolanaM.require (k8 &&& 1 == 0) 5
  let k := k8.toUInt64
  let a ← loadU64 d 16
  let b ← loadU64 d 24
  let z ← quote d a b
  storeU32 d 0 magic
  storeU8 d 5 k8
  storeU64 d 32 (z + k)

open Lean Elab Term in
elab "extracted_ops" : term => do
  match LowerExtract.extractForLower (← getEnv) ``opsHandler with
  | .error msg => throwError "extraction: {msg}"
  | .ok (m, _) => return toExpr m

def opsMono : MonoProgram := extracted_ops

theorem ops_safe :
    SafeEntry opsMono [] 0 (opsMono.decls.head (by decide)).body (fun _ => True) opsHandler := by
  svm_safe_exec [opsHandler, quote]

end LeanSVM.Compiler.SourceSimExecTest

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.SourceSimExecTest."
