import LeanSVM.Verify.DslUnrollAttr
import LeanSVM.Verify.CallSizes

/-!
# LeanSVM.Verify.DslBoundCpiExt

Deliverable for `lean-svm#138` (`#128` Item `#26` gap) — a declared bound call with:
- Runtime stored-key or constant target (`TargetKey ι`),
- Unsigned (`signer := none`) and PDA-signed (`signer := some pda`) variants,
- Straight-line declarative instruction data (`IxBytes`),
- Straight-line declarative account entries (`BoundEntries ι`) driving both metas and infos
  with 0-heap sBPF v3 compilability (`compileEntrypointCertifiedStrict`),
- `invokeBoundExt_spec`, `invokeBoundExt_rejects_wrong_target` and `BoundCpiSpecExt`, made with `unsigned` or
  `signed`, which compute the two stack sizes (`CallSizes`).
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslBoundCpiExt

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.AccountFrameAuto LeanSVM.Verify.DslCpiEffect
open LeanSVM.Verify.DslCpiBind LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.MathSpecs

/-! ### Declarative `BoundCpiSpecExt` -/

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
  `40 + 72 * (number of entries + max)`: give `max` to `unsigned` or `signed` as `(passed := some max)`, not with
  `{ call with passed := some max }`, which keeps the sizes of `call`. -/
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

/-- A call that the handler makes without a signer of its own. The two stack sizes are computed from the call
(`CallSizes`). -/
@[inline, dsl_unroll] def unsigned (target : TargetKey ι) (progSlot : ι)
    (data : α → UInt64 → β → IxBytes)
    (entries : α → UInt64 → β → BoundEntries ι)
    (err : UInt64 := Err.incorrectProgramId)
    (passed : Option Nat := none)
    (sizes : CallSizes data entries passed := by call_sizes) : BoundCpiSpecExt ι α β :=
  { target, progSlot, reserve := sizes.reserve, ixReserve := sizes.ixReserve, data, entries,
    signer := fun _ _ _ => none, err, passed }

/-- `unsigned` with a program address that signs. -/
@[inline, dsl_unroll] def signed (target : TargetKey ι) (progSlot : ι)
    (data : α → UInt64 → β → IxBytes)
    (entries : α → UInt64 → β → BoundEntries ι)
    (signer : α → UInt64 → β → PdaSpecN ι)
    (err : UInt64 := Err.incorrectProgramId)
    (passed : Option Nat := none)
    (sizes : CallSizes data entries passed := by call_sizes) : BoundCpiSpecExt ι α β :=
  { target, progSlot, reserve := sizes.reserve, ixReserve := sizes.ixReserve, data, entries,
    signer := fun a s b => some (signer a s b), err, passed }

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

/-- Convenience aliases matching `#138` spec terminology (`CpiTarget.storedKey`, `IxDataSpec`,
    `only_invokes_bound_target`). -/
abbrev CpiTarget := TargetKey
abbrev CpiTarget.storedKey {ι : Type} (i : ι) (off : UInt64) : CpiTarget ι :=
  TargetKey.field i off
abbrev IxDataSpec := IxBytes

end LeanSVM.Verify.DslBoundCpiExt

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslBoundCpiExt."
