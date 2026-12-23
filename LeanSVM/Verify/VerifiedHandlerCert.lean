import LeanSVM.Verify.StrictInput
import LeanSVM.Verify.VerifiedHandler
import LeanSVM.Verify.VerifiedCpiHandler
import LeanSVM.Verify.DslMultiWrite
import LeanSVM.Verify.DslBranch

/-!
Certified-artifact `checked_result` / `cpi_checked_result` extractors for the declarative DSL
(`lean-svm#124`). Kept separate from `LeanSVM.Verify.VerifiedHandler` / `VerifiedCpiHandler` /
`DslMultiWrite` / `DslBranch` so `LeanSVM.Svm.Decl` does not pull `HandlerCertified`,
`CheckedDispatch`, or `Compiler.*` into its transitive audit closure.
-/

set_option autoImplicit false

namespace LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward
open LeanSVM.Verify.CheckedDispatch

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {len : UInt64} {α β : Type}

/-- **Extractor 4b (`checked_result`)**: Lift a `VerifiedHandler` prefix validation straight to
    certified ELF `Contract.CheckedResult`. -/
theorem VerifiedHandler.checked_result {n : Nat} {sz hex} (h : VerifiedHandler (Fin n) len α β)
    (art : LeanSVM.Compiler.CheckedArtifact sz hex)
    {lowerPriv : LeanSVM.Compiler.LowerObservation.Input → Ptr → Prop}
    {xIn : LeanSVM.Compiler.LowerObservation.Input}
    (safe : h.toUpdate.Safe) (bound : h.toUpdate.Bounded)
    (S : StrictInput.Prefix n c ms sg ix pid) (dupErr sp slot : UInt64) (hLen : n ≤ ms.length)
    {clock : SolanaM UInt64} {w : SvmState}
    (time : TxExecState (fun _ => False) clock { S.slots.sPre with stackSp := sp } slot w)
    (ptr : xIn.ptr = ACC_MEM_LO)
    (obs : CheckedCursorRuntimeObligations art (h.entry clock dupErr) lowerPriv xIn
        { S.slots.sPre with stackSp := sp } ∨
      CheckedProgramAuto.DirectRuntimeObligations art (h.entry clock dupErr) lowerPriv xIn
        { S.slots.sPre with stackSp := sp }) :
    Contract.CheckedResult art xIn (h.model (Query.inputs c ms sg ix pid (prefixIndex n hLen)) slot)
      (fun _ _ => False) ⟨pid, ms, sg⟩ c :=
  (ptr.symm ▸ (h.verify_prefix safe bound S dupErr sp slot hLen time).valid).checked_result
    art obs S.bounds

/-- **Extractor 4b (`checked_result`)**: Lift a `VerifiedHandler2` prefix validation straight to
    certified ELF `Contract.CheckedResult`. -/
theorem VerifiedHandler2.checked_result {n : Nat} {sz hex} (h : VerifiedHandler2 (Fin n) len α β)
    (art : LeanSVM.Compiler.CheckedArtifact sz hex)
    {lowerPriv : LeanSVM.Compiler.LowerObservation.Input → Ptr → Prop}
    {xIn : LeanSVM.Compiler.LowerObservation.Input}
    (safe : h.toUpdate2.Safe) (bound : h.toUpdate2.Bounded)
    (S : StrictInput.Prefix n c ms sg ix pid) (dupErr sp slot : UInt64) (hLen : n ≤ ms.length)
    {clock : SolanaM UInt64} {w : SvmState}
    (time : TxExecState (fun _ => False) clock { S.slots.sPre with stackSp := sp } slot w)
    (ptr : xIn.ptr = ACC_MEM_LO)
    (obs : CheckedCursorRuntimeObligations art (h.entry clock dupErr) lowerPriv xIn
        { S.slots.sPre with stackSp := sp } ∨
      CheckedProgramAuto.DirectRuntimeObligations art (h.entry clock dupErr) lowerPriv xIn
        { S.slots.sPre with stackSp := sp }) :
    Contract.CheckedResult art xIn (h.model (Query.inputs c ms sg ix pid (prefixIndex n hLen)) slot)
      (fun _ _ => False) ⟨pid, ms, sg⟩ c :=
  (ptr.symm ▸ (h.verify_prefix safe bound S dupErr sp slot hLen time).valid).checked_result
    art obs S.bounds

end LeanSVM.Verify.VerifiedHandler

namespace LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward
open LeanSVM.Verify.CheckedDispatch

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {n : Nat} {len : UInt64} {α β : Type}

/-- Lift any `cpiModel` `Validates` (from `cpi_compose_*`) straight to certified ELF
    `CheckedResult`. -/
theorem VerifiedCpiHandler2.cpi_checked_result {sz hex}
    (h : VerifiedCpiHandler2 (Fin n) len α β)
    (art : LeanSVM.Compiler.CheckedArtifact sz hex)
    {lowerPriv : LeanSVM.Compiler.LowerObservation.Input → Ptr → Prop}
    {xIn : LeanSVM.Compiler.LowerObservation.Input}
    (S : StrictInput.Prefix n c ms sg ix pid) {st : SvmState} (dupErr slot : UInt64)
    (hLen : n ≤ ms.length)
    {clock : SolanaM UInt64} {child : Scope} {body : Contract} {pda : Pubkey → Pubkey → Prop}
    (hVal : (h.cpiModel (Query.inputs c ms sg ix pid (prefixIndex n hLen)) slot child body).Validates
      pda ⟨pid, ms, sg⟩ c (h.entry clock dupErr ACC_MEM_LO st))
    (ptr : xIn.ptr = ACC_MEM_LO)
    (obs : CheckedCursorRuntimeObligations art (h.entry clock dupErr) lowerPriv xIn st ∨
      CheckedProgramAuto.DirectRuntimeObligations art (h.entry clock dupErr) lowerPriv xIn st) :
    Contract.CheckedResult art xIn
      (h.cpiModel (Query.inputs c ms sg ix pid (prefixIndex n hLen)) slot child body)
      pda ⟨pid, ms, sg⟩ c :=
  (ptr.symm ▸ hVal).checked_result art obs S.bounds

theorem VerifiedCloseHandler.checked_result {sz hex}
    (h : VerifiedCloseHandler (Fin n) len α β)
    (art : LeanSVM.Compiler.CheckedArtifact sz hex)
    {lowerPriv : LeanSVM.Compiler.LowerObservation.Input → Ptr → Prop}
    {xIn : LeanSVM.Compiler.LowerObservation.Input}
    (safe : h.toClose.Safe) (bound : h.toClose.Bounded)
    (S : StrictInput.Prefix n c ms sg ix pid) (dupErr sp slot : UInt64) (hLen : n ≤ ms.length)
    {clock : SolanaM UInt64} {w : SvmState}
    (time : TxExecState (fun _ => False) clock { S.slots.sPre with stackSp := sp } slot w)
    (ptr : xIn.ptr = ACC_MEM_LO)
    (obs : CheckedCursorRuntimeObligations art (h.entry clock dupErr) lowerPriv xIn
        { S.slots.sPre with stackSp := sp } ∨
      CheckedProgramAuto.DirectRuntimeObligations art (h.entry clock dupErr) lowerPriv xIn
        { S.slots.sPre with stackSp := sp }) :
    Contract.CheckedResult art xIn (h.model (Query.inputs c ms sg ix pid (prefixIndex n hLen)) slot)
      (fun _ _ => False) ⟨pid, ms, sg⟩ c :=
  (ptr.symm ▸ (h.verify_prefix safe bound S dupErr sp slot hLen time).valid).checked_result
    art obs S.bounds (fun enabled => h.toClose.after_sameLive (prefixIndex n hLen) slot
      ((h.toClose.enabled safe (prefixIndex n hLen) slot).mp enabled))
    (Contract.NoLonger.released (Contract.noLonger_apply _ _))

end LeanSVM.Verify.VerifiedCpiHandler

namespace LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward
open LeanSVM.Verify.CheckedDispatch

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {k : Nat} {len : UInt64} {α β : Type}

theorem VerifiedHandlerN.checked_result {n : Nat} {sz hex}
    (h : VerifiedHandlerN k (Fin n) len α β)
    (art : LeanSVM.Compiler.CheckedArtifact sz hex)
    {lowerPriv : LeanSVM.Compiler.LowerObservation.Input → Ptr → Prop}
    {xIn : LeanSVM.Compiler.LowerObservation.Input}
    (safe : h.toUpdateN.Safe) (bound : h.toUpdateN.Bounded)
    (S : StrictInput.Prefix n c ms sg ix pid) (dupErr sp slot : UInt64) (hLen : n ≤ ms.length)
    {clock : SolanaM UInt64} {w : SvmState}
    (time : TxExecState (fun _ => False) clock { S.slots.sPre with stackSp := sp } slot w)
    (ptr : xIn.ptr = ACC_MEM_LO)
    (obs : CheckedCursorRuntimeObligations art (h.entry clock dupErr) lowerPriv xIn
        { S.slots.sPre with stackSp := sp } ∨
      CheckedProgramAuto.DirectRuntimeObligations art (h.entry clock dupErr) lowerPriv xIn
        { S.slots.sPre with stackSp := sp }) :
    Contract.CheckedResult art xIn (h.model (inputs c ms sg ix pid (prefixIndex n hLen)) slot)
      (fun _ _ => False) ⟨pid, ms, sg⟩ c :=
  (ptr.symm ▸ (h.verify_prefix safe bound S dupErr sp slot hLen time).valid).checked_result
    art obs S.bounds

end LeanSVM.Verify.DslMultiWrite

namespace LeanSVM.Verify.DslBranch
open LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward
open LeanSVM.Verify.CheckedDispatch

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {k : Nat} {len : UInt64} {α β₁ β₂ : Type}

theorem BranchHandlerN.checked_result {n : Nat} {sz hex}
    (h : BranchHandlerN k (Fin n) len α β₁ β₂)
    (art : LeanSVM.Compiler.CheckedArtifact sz hex)
    {lowerPriv : LeanSVM.Compiler.LowerObservation.Input → Ptr → Prop}
    {xIn : LeanSVM.Compiler.LowerObservation.Input}
    (safe : h.toUpdate.Safe) (bound : h.toUpdate.Bounded)
    (S : StrictInput.Prefix n c ms sg ix pid) (dupErr sp slot : UInt64) (hLen : n ≤ ms.length)
    {clock : SolanaM UInt64} {w : SvmState}
    (time : TxExecState (fun _ => False) clock { S.slots.sPre with stackSp := sp } slot w)
    (ptr : xIn.ptr = ACC_MEM_LO)
    (obs : CheckedCursorRuntimeObligations art (h.entry clock dupErr) lowerPriv xIn
        { S.slots.sPre with stackSp := sp } ∨
      CheckedProgramAuto.DirectRuntimeObligations art (h.entry clock dupErr) lowerPriv xIn
        { S.slots.sPre with stackSp := sp }) :
    Contract.CheckedResult art xIn (h.model (inputs c ms sg ix pid (prefixIndex n hLen)) slot)
      (fun _ _ => False) ⟨pid, ms, sg⟩ c :=
  (ptr.symm ▸ (h.verify_prefix safe bound S dupErr sp slot hLen time).valid).checked_result
    art obs S.bounds

end LeanSVM.Verify.DslBranch
