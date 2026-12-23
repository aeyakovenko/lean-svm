import LeanSVM.Verify.DslUnrollAttr
import LeanSVM.Verify.DslBoundCpiInvoke

/-!
# LeanSVM.Verify.DslBoundCpiExt

Deliverable for `lean-svm#138` (`#128` Item `#26` gap) — Extended `BoundCpiSpec` with:
- Runtime stored-key or constant target (`TargetKey ι`),
- Unsigned (`signer := none`) and PDA-signed (`signer := some pda`) variants,
- Straight-line declarative instruction data (`IxBytes`),
- Straight-line declarative account entries (`BoundEntries ι`) driving both metas and infos
  with 0-heap sBPF v3 compilability (`compileEntrypointCertifiedStrict`),
- `invokeBoundExt_spec`, `invokeBoundExt_rejects_wrong_target`, `BoundCpiSpecExt`,
  `CpiUpdate2.only_invokes_bound_ext`, and `VerifiedCpiHandler2.only_invokes_bound_ext`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslBoundCpiExt

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.AccountFrameAuto LeanSVM.Verify.DslCpiEffect
open LeanSVM.Verify.DslCpiBind LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.MathSpecs

/-! ### Declarative `BoundCpiSpecExt` & `CpiUpdate2` / `VerifiedCpiHandler2` Integration -/

/-- Extended declarative bound-CPI specification with runtime `TargetKey ι`, declarative
    `IxBytes`, unified `BoundEntries ι`, and optional `PdaSpecN ι` signer. -/
structure BoundCpiSpecExt (ι α β : Type) where
  target    : TargetKey ι
  progSlot  : ι
  reserve   : UInt64
  ixReserve : UInt64
  data      : α → UInt64 → β → IxBytes
  entries   : α → UInt64 → β → BoundEntries ι
  signer    : α → UInt64 → β → Option (PdaSpecN ι) := fun _ _ _ => none
  err       : UInt64 := Err.incorrectProgramId
  /-- `some max`: after `entries`, the call also gets every account after the handler's declared ones, in order,
  read-only and not as a signer. More than `max` of them fail the instruction, and so does one that repeats an
  earlier account of the instruction, a declared one too. `max` is at most `maxPassed`, and `reserve` at least
  `40 + 72 * (number of entries + max)`. -/
  passed    : Option Nat := none

namespace BoundCpiSpecExt

/-- How many accounts may follow the declared ones: none, or the call's `passed` maximum, never more than
`maxPassed`. -/
@[inline, dsl_unroll] def more {ι α β : Type} (spec : BoundCpiSpecExt ι α β) : Nat :=
  match spec.passed with
  | none => 0
  | some max => min max maxPassed
variable {ι α β : Type}

@[inline, dsl_unroll] def toAfter (spec : BoundCpiSpecExt ι α β)
    (a : α) (slot : UInt64) (b : β) (p : Query.Cursor ι) : SolanaM Unit :=
  match spec.passed with
  | none => invokeBoundExt spec.target spec.reserve spec.ixReserve (p.slot spec.progSlot)
      (spec.data a slot b) (spec.entries a slot b) (CallSigner.ofSeeds (spec.signer a slot b)) p spec.err
  | some max => invokeBoundPassed spec.target spec.reserve spec.ixReserve (p.slot spec.progSlot)
      (spec.data a slot b) (spec.entries a slot b) (CallSigner.ofSeeds (spec.signer a slot b)) p max spec.err

/-- The call, signed with the signer of a passed address check in place of the one that `spec` names. -/
@[inline, dsl_unroll] def toAfterSigned (spec : BoundCpiSpecExt ι α β) (signer : DslPdaExt.PdaSigner ι)
    (a : α) (slot : UInt64) (b : β) (p : Query.Cursor ι) : SolanaM Unit :=
  match spec.passed with
  | none => invokeBoundExt spec.target spec.reserve spec.ixReserve (p.slot spec.progSlot)
      (spec.data a slot b) (spec.entries a slot b) (some (.checked signer)) p spec.err
  | some max => invokeBoundPassed spec.target spec.reserve spec.ixReserve (p.slot spec.progSlot)
      (spec.data a slot b) (spec.entries a slot b) (some (.checked signer)) p max spec.err

@[inline, dsl_unroll] def unsigned (target : TargetKey ι) (progSlot : ι) (reserve ixReserve : UInt64)
    (data : α → UInt64 → β → IxBytes)
    (entries : α → UInt64 → β → BoundEntries ι)
    (err : UInt64 := Err.incorrectProgramId) : BoundCpiSpecExt ι α β :=
  { target, progSlot, reserve, ixReserve, data, entries, signer := fun _ _ _ => none, err }

@[inline] def signed (target : TargetKey ι) (progSlot : ι) (reserve ixReserve : UInt64)
    (data : α → UInt64 → β → IxBytes)
    (entries : α → UInt64 → β → BoundEntries ι)
    (signer : α → UInt64 → β → PdaSpecN ι)
    (err : UInt64 := Err.incorrectProgramId) : BoundCpiSpecExt ι α β :=
  { target, progSlot, reserve, ixReserve, data, entries,
    signer := fun a s b => some (signer a s b), err }

end BoundCpiSpecExt

/-! ### Cross-Program Callee Contract Generation (`#138` + `#128 #3` Bridge) -/

/-- Generate a memory-level cross-program callee contract directly from a `BoundCpiSpecExt` and
    a callee audit promise `calleePromise` (e.g. Core Audit's `ClaimRewardBooksAndAuth`,
    eliminating hand-written `CoreClaimRewardCpi` glue in `Reward/CrossAudit.lean`). -/
theorem BoundCpiSpecExt.toAfter_with_callee {ι α β : Type}
    (spec : BoundCpiSpecExt ι α β)
    (calleePromise : Pubkey → List UInt8 → SvmState → SvmState → CpiInvocation → Prop)
    {a : α} {slot : UInt64} {b : β} {p : Query.Cursor ι} {mid postCpi : SvmState}
    (hIxAl : ((spec.ixReserve + 7) &&& 0xfffffffffffffff8) = spec.ixReserve)
    (hIxFit : (spec.data a slot b).byteLen ≤ spec.ixReserve.toNat)
    (hResAl : ((spec.reserve + 7) &&& 0xfffffffffffffff8) = spec.reserve)
    (hResFit : 40 + 72 * (spec.entries a slot b).list.length ≤ spec.reserve.toNat)
    (hRoom :
      STACK_MEM_LO.toNat + spec.ixReserve.toNat +
        (PdaSpecN.optReserve (spec.signer a slot b)).toNat + spec.reserve.toNat ≤ mid.stackSp.toNat ∧
      mid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hHeaders : ∀ e ∈ (spec.entries a slot b).list,
      ACC_MEM_LO.toNat ≤ (p.slot e.1).toNat ∧ (p.slot e.1).toNat + 88 ≤ 2 ^ 64)
    (hProgAbove : mid.stackSp.toNat ≤ (p.slot spec.progSlot).keyPtr.toNat)
    (hProgNW : (p.slot spec.progSlot).keyPtr.toNat + 32 ≤ 2 ^ 64)
    (hCallee : ∀ (call : CpiCallArgs) (uPost : SvmState),
      readPubkey uPost (call.inv uPost).progKeyPtr = spec.target.read mid p →
      memReadBytes uPost.mem (call.inv uPost).dataPtr (spec.data a slot b).byteLen =
        (spec.data a slot b).toBytes →
      (call.inv uPost).dataLen = UInt64.ofNat (spec.data a slot b).byteLen →
      SignedCpiCallSpec call uPost postCpi →
      calleePromise (spec.target.read mid p) (spec.data a slot b).toBytes uPost postCpi
        (call.inv uPost))
    (hRun : spec.toAfter a slot b p mid = .ok () postCpi) (plain : spec.passed = none := by rfl) :
    let ixBuf := mid.stackSp - spec.ixReserve
    let spAfter := ixBuf - PdaSpecN.optReserve (spec.signer a slot b)
    ∃ groups count sPre uPost,
      let call := callArgs (spAfter - spec.reserve)
        (toMetaEntries p (spec.entries a slot b).list)
        (toAccountViews p (spec.entries a slot b).list) groups count
      BoundCpiTrace (spec.target.read mid p) (p.slot spec.progSlot)
        ⟨ixBuf, UInt64.ofNat (spec.data a slot b).byteLen⟩
        (toMetaEntries p (spec.entries a slot b).list)
        (toAccountViews p (spec.entries a slot b).list)
        groups count sPre uPost postCpi call ∧
      calleePromise (spec.target.read mid p) (spec.data a slot b).toBytes uPost postCpi
        (call.inv uPost) ∧
      (spec.signer a slot b = none → groups = 0 ∧ count = 0) ∧
      ((spec.signer a slot b).isSome = true → count = 1) := by
  simp only [BoundCpiSpecExt.toAfter, plain] at hRun
  have hRes := CallSigner.optReserve_ofSeeds (spec.signer a slot b)
  obtain ⟨groups, count, sPre, uPost, hTrace, hData, hDataLen, hNone, hSome, _, _, _, _⟩ :=
    invokeBoundExt_spec hIxAl hIxFit hResAl hResFit (hRes ▸ hRoom) hHeaders hProgAbove hProgNW hRun
  rw [hRes] at hTrace hData hDataLen
  have hProm := hCallee _ uPost hTrace.targetEq hData hDataLen hTrace.signed
  exact ⟨groups, count, sPre, uPost, hTrace, hProm, fun h => hNone (CallSigner.ofSeeds_none h),
    fun h => hSome (CallSigner.ofSeeds_isSome h)⟩

private theorem writeWords_eq_fold_ext (p : Ptr) (fs : Contract.Words) (tail : SolanaM Unit)
    (w : SvmState) :
    wordStores p fs tail w = tail (Contract.writeWords p w fs) := by
  induction fs generalizing w with
  | nil => rfl
  | cons _ _ ih => exact ih _

private theorem writeWords_stackSp_ext (ptr : Ptr) (st : SvmState) (fs : Contract.Words) :
    (Contract.writeWords ptr st fs).stackSp = st.stackSp := by
  induction fs generalizing st with
  | nil => rfl
  | cons _ _ ih => exact ih _

/-- **Handler-Level Binding Theorem (`CpiUpdate2.only_invokes_bound_ext`)**. -/
theorem CpiUpdate2.only_invokes_bound_ext {ι α β : Type} {len : UInt64}
    (u : Query.CpiUpdate2 ι len α β) (spec : BoundCpiSpecExt ι α β)
    (hAfter : u.after = spec.toAfter) (bound : u.Bounded)
    {x : Query.Inputs ι} {p : Query.Cursor ι} {s w t : SvmState}
    {clock : SolanaM UInt64} {slot : UInt64}
    (packet : p.ix.len.toNat = x.ix.size)
    (reads : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x p s)
    (time : clock s = .ok slot w)
    (hIxAl : ((spec.ixReserve + 7) &&& 0xfffffffffffffff8) = spec.ixReserve)
    (hIxFit : ∀ a b, (spec.data a slot b).byteLen ≤ spec.ixReserve.toNat)
    (hResAl : ((spec.reserve + 7) &&& 0xfffffffffffffff8) = spec.reserve)
    (hResFit : ∀ a b, 40 + 72 * (spec.entries a slot b).list.length ≤ spec.reserve.toNat)
    (hRoom : ∀ a b,
      STACK_MEM_LO.toNat + spec.ixReserve.toNat +
        (PdaSpecN.optReserve (spec.signer a slot b)).toNat + spec.reserve.toNat ≤ w.stackSp.toNat ∧
      w.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hHeaders : ∀ a b, ∀ e ∈ (spec.entries a slot b).list,
      ACC_MEM_LO.toNat ≤ (p.slot e.1).toNat ∧ (p.slot e.1).toNat + 88 ≤ 2 ^ 64)
    (hProgAbove : w.stackSp.toNat ≤ (p.slot spec.progSlot).keyPtr.toNat)
    (hProgNW : (p.slot spec.progSlot).keyPtr.toNat + 32 ≤ 2 ^ 64)
    (hRun : u.run clock p s = .ok () t) (plain : spec.passed = none := by rfl) :
    ∃ a b fs₁ fs₂ groups count sPre uPost,
      let mid := Contract.writeWords (AccountView.dataPtr (p.slot u.second))
        (Contract.writeWords (AccountView.dataPtr (p.slot u.first)) w fs₁) fs₂
      let ixBuf := mid.stackSp - spec.ixReserve
      let spAfter := ixBuf - PdaSpecN.optReserve (spec.signer a slot b)
      let call := callArgs (spAfter - spec.reserve)
        (toMetaEntries p (spec.entries a slot b).list)
        (toAccountViews p (spec.entries a slot b).list) groups count
      u.eval x slot = .ok (a, b, fs₁, fs₂) ∧
      BoundCpiTrace (spec.target.read mid p) (p.slot spec.progSlot)
        ⟨ixBuf, UInt64.ofNat (spec.data a slot b).byteLen⟩
        (toMetaEntries p (spec.entries a slot b).list)
        (toAccountViews p (spec.entries a slot b).list)
        groups count sPre uPost t call ∧
      memReadBytes uPost.mem (call.inv uPost).dataPtr (spec.data a slot b).byteLen =
        (spec.data a slot b).toBytes ∧
      (spec.signer a slot b = none → groups = 0 ∧ count = 0) ∧
      ((spec.signer a slot b).isSome = true → count = 1) ∧
      t.cpiTrace = w.cpiTrace ++ [call.inv uPost] ∧
      uPost.cpiHandler = w.cpiHandler ∧
      uPost.linkedCalleeProgs = w.linkedCalleeProgs ∧
      (∀ x, w.stackSp.toNat ≤ x.toNat → uPost.mem x = mid.mem x) := by
  have perf := u.performs bound packet reads time
  cases hEv : u.eval x slot with
  | error e =>
    rw [hEv] at perf
    obtain ⟨t', hErr⟩ := perf
    rw [hRun] at hErr
    cases hErr
  | ok r =>
    obtain ⟨a, b, fs₁, fs₂⟩ := r
    rw [hEv] at perf
    dsimp only [Query.CpiUpdate2.Performs] at perf
    rw [writeWords_eq_fold_ext, writeWords_eq_fold_ext, hAfter, hRun] at perf
    have hSpMid : (Contract.writeWords (AccountView.dataPtr (p.slot u.second))
        (Contract.writeWords (AccountView.dataPtr (p.slot u.first)) w fs₁) fs₂).stackSp =
        w.stackSp := by
      rw [writeWords_stackSp_ext, writeWords_stackSp_ext]
    have hHandMid : (Contract.writeWords (AccountView.dataPtr (p.slot u.second))
        (Contract.writeWords (AccountView.dataPtr (p.slot u.first)) w fs₁) fs₂).cpiHandler =
        w.cpiHandler := by
      have hW : ∀ (base : Ptr) (st : SvmState) (fs : List (UInt64 × UInt64)),
          (Contract.writeWords base st fs).cpiHandler = st.cpiHandler := by
        intro base st fs
        induction fs generalizing st with
        | nil => rfl
        | cons f rest ih => exact ih _
      rw [hW, hW]
    have hLinkMid : (Contract.writeWords (AccountView.dataPtr (p.slot u.second))
        (Contract.writeWords (AccountView.dataPtr (p.slot u.first)) w fs₁) fs₂).linkedCalleeProgs =
        w.linkedCalleeProgs := by
      have hW : ∀ (base : Ptr) (st : SvmState) (fs : List (UInt64 × UInt64)),
          (Contract.writeWords base st fs).linkedCalleeProgs = st.linkedCalleeProgs := by
        intro base st fs
        induction fs generalizing st with
        | nil => rfl
        | cons f rest ih => exact ih _
      rw [hW, hW]
    have hTrMid : (Contract.writeWords (AccountView.dataPtr (p.slot u.second))
        (Contract.writeWords (AccountView.dataPtr (p.slot u.first)) w fs₁) fs₂).cpiTrace =
        w.cpiTrace := by
      have hW : ∀ (base : Ptr) (st : SvmState) (fs : List (UInt64 × UInt64)),
          (Contract.writeWords base st fs).cpiTrace = st.cpiTrace := by
        intro base st fs
        induction fs generalizing st with
        | nil => rfl
        | cons f rest ih => exact ih _
      rw [hW, hW]
    simp only [BoundCpiSpecExt.toAfter, plain] at perf
    have hRes := CallSigner.optReserve_ofSeeds (spec.signer a slot b)
    obtain ⟨groups, count, sPre, uPost, hTrace, hData, _, hNone, hSome, hTr, hUHand, hULink, hAbove⟩ :=
      invokeBoundExt_spec hIxAl (hIxFit a b) hResAl (hResFit a b)
        (hRes ▸ hSpMid.symm ▸ hRoom a b) (hHeaders a b) (hSpMid ▸ hProgAbove) hProgNW perf.symm
    rw [hRes] at hTrace hData hTr
    exact ⟨a, b, fs₁, fs₂, groups, count, sPre, uPost, rfl, hTrace, hData,
      fun h => hNone (CallSigner.ofSeeds_none h), fun h => hSome (CallSigner.ofSeeds_isSome h),
    hTrMid ▸ hTr, hUHand.trans hHandMid, hULink.trans hLinkMid, fun x hx => hAbove x (hSpMid ▸ hx)⟩

/-- Direct wrapper of `CpiUpdate2.only_invokes_bound_ext` for `VerifiedCpiHandler2`. -/
theorem VerifiedCpiHandler2.only_invokes_bound_ext {ι α β : Type} {len : UInt64}
    (h : VerifiedCpiHandler2 ι len α β) (spec : BoundCpiSpecExt ι α β)
    (hAfter : h.after = spec.toAfter) (bound : h.toCpiUpdate2.Bounded)
    {x : Query.Inputs ι} {p : Query.Cursor ι} {s w t : SvmState}
    {clock : SolanaM UInt64} {slot : UInt64}
    (packet : p.ix.len.toNat = x.ix.size)
    (reads : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x p s)
    (time : clock s = .ok slot w)
    (hIxAl : ((spec.ixReserve + 7) &&& 0xfffffffffffffff8) = spec.ixReserve)
    (hIxFit : ∀ a b, (spec.data a slot b).byteLen ≤ spec.ixReserve.toNat)
    (hResAl : ((spec.reserve + 7) &&& 0xfffffffffffffff8) = spec.reserve)
    (hResFit : ∀ a b, 40 + 72 * (spec.entries a slot b).list.length ≤ spec.reserve.toNat)
    (hRoom : ∀ a b,
      STACK_MEM_LO.toNat + spec.ixReserve.toNat +
        (PdaSpecN.optReserve (spec.signer a slot b)).toNat + spec.reserve.toNat ≤ w.stackSp.toNat ∧
      w.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hHeaders : ∀ a b, ∀ e ∈ (spec.entries a slot b).list,
      ACC_MEM_LO.toNat ≤ (p.slot e.1).toNat ∧ (p.slot e.1).toNat + 88 ≤ 2 ^ 64)
    (hProgAbove : w.stackSp.toNat ≤ (p.slot spec.progSlot).keyPtr.toNat)
    (hProgNW : (p.slot spec.progSlot).keyPtr.toNat + 32 ≤ 2 ^ 64)
    (hRun : h.run clock p s = .ok () t) (plain : spec.passed = none := by rfl) :
    ∃ a b fs₁ fs₂ groups count sPre uPost,
      let mid := Contract.writeWords (AccountView.dataPtr (p.slot h.second))
        (Contract.writeWords (AccountView.dataPtr (p.slot h.first)) w fs₁) fs₂
      let ixBuf := mid.stackSp - spec.ixReserve
      let spAfter := ixBuf - PdaSpecN.optReserve (spec.signer a slot b)
      let call := callArgs (spAfter - spec.reserve)
        (toMetaEntries p (spec.entries a slot b).list)
        (toAccountViews p (spec.entries a slot b).list) groups count
      h.eval x slot = .ok (a, b, fs₁, fs₂) ∧
      BoundCpiTrace (spec.target.read mid p) (p.slot spec.progSlot)
        ⟨ixBuf, UInt64.ofNat (spec.data a slot b).byteLen⟩
        (toMetaEntries p (spec.entries a slot b).list)
        (toAccountViews p (spec.entries a slot b).list)
        groups count sPre uPost t call ∧
      memReadBytes uPost.mem (call.inv uPost).dataPtr (spec.data a slot b).byteLen =
        (spec.data a slot b).toBytes ∧
      (spec.signer a slot b = none → groups = 0 ∧ count = 0) ∧
      ((spec.signer a slot b).isSome = true → count = 1) ∧
      t.cpiTrace = w.cpiTrace ++ [call.inv uPost] ∧
      uPost.cpiHandler = w.cpiHandler ∧
      uPost.linkedCalleeProgs = w.linkedCalleeProgs ∧
      (∀ x, w.stackSp.toNat ≤ x.toNat → uPost.mem x = mid.mem x) :=
  CpiUpdate2.only_invokes_bound_ext h.toCpiUpdate2 spec hAfter bound packet reads time
    hIxAl hIxFit hResAl hResFit hRoom hHeaders hProgAbove hProgNW hRun plain

/-- Convenience aliases matching `#138` spec terminology (`CpiTarget.storedKey`, `IxDataSpec`,
    `only_invokes_bound_target`). -/
abbrev CpiTarget := TargetKey
abbrev CpiTarget.storedKey {ι : Type} (i : ι) (off : UInt64) : CpiTarget ι :=
  TargetKey.field i off
abbrev IxDataSpec := IxBytes
abbrev only_invokes_bound_target := @VerifiedCpiHandler2.only_invokes_bound_ext

end LeanSVM.Verify.DslBoundCpiExt

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslBoundCpiExt."
