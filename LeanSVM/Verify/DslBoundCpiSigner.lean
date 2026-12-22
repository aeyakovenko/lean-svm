import LeanSVM.Verify.DslBoundCpiExt
import LeanSVM.Verify.DslPdaStoredBump
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslBoundCpiSigner

Which address a bound CPI signs for (`lean-svm#137`). The signer comes from a check, see `DslPdaSigner`:
- `SentCpi`: one CPI, tied to the state in which the runtime received it.
- `invokeBoundExt_signs`: in the CPI that is sent, the signer group is valid for a key iff the key is the address of
  the seeds and bump.
- `PdaCheck.signer_only`: for the signer of an accepted check, that address is the key of the account that the check
  accepted, and no other key.
`DslPdaSignerRun` puts them together for the run of a whole handler.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslPdaExt

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.DslPdaQuery
open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslCpiBind

/-- One group of seeds has at most one address. -/
private theorem matches_only {seeds : List ByteArray} {pid key₀ : Pubkey} (h : pdaMatchesBytes seeds pid key₀ = true)
    (key : Pubkey) : pdaMatchesBytes seeds pid key = true ↔ key = key₀ := by
  refine ⟨fun hKey => ?_, fun hEq => hEq ▸ h⟩
  rw [pdaMatchesBytes_eq_true_iff] at h hKey
  exact pubkeyToBytes_injective (hKey.1.symm.trans h.1)

/-- The signer from an accepted check is valid for the checked account and for no other key. -/
theorem PdaCheck.signer_only {ι : Type} (chk : PdaCheck ι) {x : Query.Inputs ι} (h : chk.matchesPda x = true)
    (key : Pubkey) :
    pdaMatchesBytes ((chk.signer x).spec.seedList x) (chk.prog.get x) key = true ↔ key = x.key chk.account := by
  have hFound := congrArg (Option.map Prod.snd) ((chk.matchesPda_iff x).mp h)
  have hValid : pdaMatchesBytes ((chk.signer x).spec.seedList x) (chk.prog.get x) (x.key chk.account) = true :=
    (chk.validFor_iff_matchesPda hFound).mpr h
  exact matches_only hValid key

private theorem PdaSeedItem.ptrAbove_mono {ι : Type} {p : Query.Cursor ι} {sp sp' : UInt64}
    (hLe : sp'.toNat ≤ sp.toNat) : ∀ item : PdaSeedItem ι, item.ptrAbove p sp → item.ptrAbove p sp'
  | .none, _ => trivial
  | .key _, h => ⟨Nat.le_trans hLe h.1, h.2⟩
  | .u64Ix _, h => ⟨Nat.le_trans hLe h.1, h.2⟩
  | .u64Field _ _, h => ⟨Nat.le_trans hLe h.1, h.2⟩
  | .u64Const _, _ => trivial

theorem PdaSeeds.ptrsAbove_mono {ι : Type} (seeds : PdaSeeds ι) {p : Query.Cursor ι} {sp sp' : UInt64}
    (hLe : sp'.toNat ≤ sp.toNat) (h : seeds.ptrsAbove p sp) : seeds.ptrsAbove p sp' :=
  ⟨⟨Nat.le_trans hLe h.1.1, h.1.2⟩, seeds.seed1.ptrAbove_mono hLe h.2.1, seeds.seed2.ptrAbove_mono hLe h.2.2.1,
    seeds.seed3.ptrAbove_mono hLe h.2.2.2⟩

/-- One CPI with the given target program, instruction data and accounts. The handler starts it in state `s`. In state
    `u` its tables are in memory and the runtime receives `call`, and `t` is the state after the callee returned. -/
structure SentCpi {ι : Type} (p : Query.Cursor ι) (program : AccountView) (target : Pubkey) (ix : IxBytes)
    (entries : BoundEntries ι) (s : SvmState) (call : CpiCallArgs) (u t : SvmState) : Prop where
  /-- The call and its result, with the exact target, account metas and account infos. -/
  bound : ∃ ixBuf groups count s₁, BoundCpiTrace target program ⟨ixBuf, UInt64.ofNat ix.byteLen⟩
    (toMetaEntries p entries.list) (toAccountViews p entries.list) groups count s₁ u t call
  data  : memReadBytes u.mem (call.inv u).dataPtr ix.byteLen = ix.toBytes
  /-- It is the only CPI between `s` and `t`. -/
  trace : t.cpiTrace = s.cpiTrace ++ [call.inv u]
  /-- Building the tables changed only free stack memory, so the callee gets the accounts as the handler left them. -/
  above : ∀ a, s.stackSp.toNat ≤ a.toNat → u.mem a = s.mem a

/-- The runtime step: `call`, received in the state `u`, succeeded and gave `t`. -/
theorem SentCpi.step {ι : Type} {p : Query.Cursor ι} {program : AccountView} {target : Pubkey} {ix : IxBytes}
    {entries : BoundEntries ι} {s : SvmState} {call : CpiCallArgs} {u t : SvmState}
    (h : SentCpi p program target ix entries s call u t) : SignedCpiCallSpec call u t :=
  let ⟨_, _, _, _, hTrace⟩ := h.bound
  hTrace.signed

/-- **The CPI signs for at most one address.** In the state `u` in which the runtime receives the call, it accepts the
    signer group for the key at `keyPtr` iff that key is the address of the seeds and the bump of `signer`. -/
theorem invokeBoundExt_signs {ι : Type} {target : TargetKey ι} {reserve ixReserve : UInt64}
    {s t : SvmState} {program : AccountView} {ix : IxBytes} {entries : BoundEntries ι} {signer : PdaSigner ι}
    {p : Query.Cursor ι} {err : UInt64} {l : Nat} {x : Query.Inputs ι}
    (hIxAl : ((ixReserve + 7) &&& 0xfffffffffffffff8) = ixReserve)
    (hIxFit : ix.byteLen ≤ ixReserve.toNat)
    (hResAl : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve)
    (hResFit : 40 + 72 * entries.list.length ≤ reserve.toNat)
    (hRoom : STACK_MEM_LO.toNat + ixReserve.toNat + 160 + reserve.toNat ≤ s.stackSp.toNat ∧
      s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hHeaders : ∀ e ∈ entries.list, ACC_MEM_LO.toNat ≤ (p.slot e.1).toNat ∧ (p.slot e.1).toNat + 88 ≤ 2 ^ 64)
    (hProgAbove : s.stackSp.toNat ≤ program.keyPtr.toNat) (hProgNW : program.keyPtr.toNat + 32 ≤ 2 ^ 64)
    (hDec : ∀ s1, MemStackOr s s1 (fun _ => False) → Query.Decodes l x p s1)
    (hFits : signer.toPdaSeeds.fits x) (hPtrs : signer.toPdaSeeds.ptrsAbove p s.stackSp)
    (hCaller : s.callerProgramId = pubkeyToBytes (signer.prog.get x))
    (hRun : invokeBoundExt target reserve ixReserve program ix entries (some signer) p err s = .ok () t) :
    ∃ (call : CpiCallArgs) (u : SvmState), SentCpi p program (target.read s p) ix entries s call u t ∧
      ∀ keyPtr : Ptr, cpiSignedBySeeds u.mem (call.inv u).callerProgramId keyPtr (call.inv u).seedsPtr
          (call.inv u).seedsLen =
        pdaMatchesBytes (signer.spec.seedList x) (signer.prog.get x) (readPubkey u keyPtr) := by
  obtain ⟨groups, count, sPre, u, hTrace, hData, _, _, hCount, hCpi, _, _, hAbove, hCallerPre, hSign⟩ :=
    invokeBoundExt_spec_signer (signer := some signer) hIxAl hIxFit hResAl hResFit hRoom hHeaders hProgAbove
      hProgNW hRun
  obtain ⟨s1, hWrite, hFrame, hSp⟩ := hSign signer rfl
  have hSpNat : s1.stackSp.toNat = s.stackSp.toNat - ixReserve.toNat := by
    rw [hSp]
    exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
  refine ⟨_, u, ⟨⟨_, _, _, _, hTrace⟩, hData, hCpi, hAbove⟩, fun keyPtr => ?_⟩
  have h := signer.write_signs (hDec s1 hFrame) hFits ⟨by omega, by omega⟩
    (signer.toPdaSeeds.ptrsAbove_mono (by omega) hPtrs) hWrite hTrace.wire.above keyPtr
  rw [hTrace.seedsEq.1, hTrace.seedsEq.2, hCount rfl]
  change cpiSignedBySeeds u.mem u.callerProgramId keyPtr groups 1 = _
  rw [hTrace.wire.caller, hCallerPre, hCaller]
  exact h

end LeanSVM.Verify.DslPdaExt

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslPdaExt."
