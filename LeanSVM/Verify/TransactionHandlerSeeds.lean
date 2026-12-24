import LeanSVM.Verify.TransactionHandler
import LeanSVM.Verify.DslCpiRecord
import LeanSVM.Verify.DslPdaQuery
import LeanSVM.Verify.SplTokenSpecs
import LeanSVM.Verify.CryptoPda

/-!
# Who signs a call that names its seeds (`lean-svm#137`)

`Handler.ran_call` says which call was made, not who signed it. `Handler.ran_signed` says so for `Handler.signedEntry`,
whose signer is the address of a check. `Handler.ran_call_signers` says so for `Handler.entry`, when the call names its
seeds itself: one account's key and a bump.
-/
set_option autoImplicit false

namespace LeanSVM.Verify
open LeanSVM LeanSVM.Verify ConstructiveChainAuto HandlerContract TxForward TxCommitFrame
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.DslPdaExt
open LeanSVM.Verify.DslPdaQuery LeanSVM.Verify.CallRecord

/-- The seeds of a call that signs with a tag, the key of an account and a bump. -/
def keySeeds (tag : UInt32) (key : Pubkey) (bump : UInt8) : List ByteArray :=
  [⟨(u32ToLeBytes tag).toArray⟩, ⟨(pubkeyToBytes key).toArray⟩, ⟨#[bump]⟩]

private theorem flatten_keySeeds (tag : UInt32) (key : Pubkey) (bump : UInt8) :
    flattenSeedBytes (keySeeds tag key bump) = pda3SeedsBytes tag key bump := by
  simp [keySeeds, flattenSeedBytes, pda3SeedsBytes]

/-- `keySeeds` is the seed list of the declared signer with one account key. -/
theorem keySeeds_eq_seedList {ι : Type} (tag : UInt32) (j : ι) (bump : UInt8) (x : Query.Inputs ι) :
    keySeeds tag (x.key j) bump =
      ({ tag := tag, seed1 := some (.account j), bump := bump } : DslPdaQuery.PdaSeedSpec ι).seedList x := rfl

namespace Handler

section Call

variable {ι : Type} {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- An account that a call marks as signer signed the transaction, or is at an address of the seeds that the call
names. `s` is the state in which the call starts. -/
theorem signs_seeds (b : TxSlotBundle c ms sg ix pid ms.length) (index : ι → Fin ms.length)
    (full : ∀ i, b.nonDup (index i) = true) {dirty : List (Fin ms.length)} {s t : SvmState}
    {target : TargetKey ι} {reserve ixReserve : UInt64} {program j : ι} {data : IxBytes} {entries : BoundEntries ι}
    {tag : UInt32} {bump : UInt8} {err : UInt64}
    (hFrame : MemStackOr b.sPre s (dirtyData b dirty)) (hCaller : s.callerProgramId = pubkeyToBytes pid)
    (hPriv : s.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (hLens : s.callerSlotOrigDataLens = b.sPre.callerSlotOrigDataLens)
    (hIxAl : ((ixReserve + 7) &&& 0xfffffffffffffff8) = ixReserve) (hIxFit : data.byteLen ≤ ixReserve.toNat)
    (hResAl : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve)
    (hResFit : 40 + 72 * entries.list.length ≤ reserve.toNat)
    (hRoom : STACK_MEM_LO.toNat + ixReserve.toNat + 72 + reserve.toNat ≤ s.stackSp.toNat ∧
      s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hRun : invokeBoundExt target reserve ixReserve ((Query.slotCursor b index).slot program) data entries
      (some (.seeds { tag := tag, seed1 := some (.account j), bump := bump }))
      (Query.slotCursor b index) err s = .ok () t)
    {i : ι} {w : Bool} (hEntry : (i, w, true) ∈ entries.list) :
    b.key (index i) ∈ sg ∨ pdaMatchesBytes (keySeeds tag (b.key (index j)) bump) pid (b.key (index i)) = true := by
  have low : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have top : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have floor : 0 < STACK_MEM_LO.toNat := by decide
  have h72 : (72 : UInt64).toNat = 72 := rfl
  have slots : ∀ a : ι, ACC_MEM_LO.toNat ≤ (b.slotPtr (index a).val).toNat ∧
      (b.slotPtr (index a).val).toNat + 88 ≤ 2 ^ 64 := fun a => by
    have := b.slot_info (full a)
    exact ⟨by omega, by omega⟩
  have hKey := slotCursor_keyPtr_above b index full (.account program) trivial
  obtain ⟨groups, count, sPre, u, hTrace, hData, _, _, hCount, hCpi, _, _, hAbove, hSign, -⟩ :=
    invokeBoundExt_spec_signer (signer := some (.seeds { tag := tag, seed1 := some (.account j), bump := bump }))
      hIxAl hIxFit hResAl hResFit hRoom (fun e _ => slots e.1) (Nat.le_trans hRoom.2 hKey.1) hKey.2 hRun
  obtain ⟨s1, hWrite, _, hSp, hCallerPre, hPrivPre, hLensPre⟩ := hSign _ rfl
  have spNat : s1.stackSp.toNat = s.stackSp.toNat - ixReserve.toNat := by
    rw [hSp]
    exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
  have bufNat : (s1.stackSp - 72).toNat = s1.stackSp.toNat - 72 :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
  change (stackAlloc 72 >>= fun buf => CPI.writePdaSigner3 buf tag
    (AccountView.keyPtr (b.slotPtr (index j).val)) bump) s1 = .ok groups sPre at hWrite
  obtain ⟨buf, s2, alloc, written⟩ := (bind_ok_iff ..).mp hWrite
  rw [stackAlloc_ok_ext s1 72 rfl] at alloc
  obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj alloc
  obtain ⟨group, sameSp, -, -, -, -, table, -⟩ :=
    SplTokenSpecs.mirrorWritePdaSigner3_ok_spec _ _ _ _ _ _ _ (by omega) written
  have sent : SentCpi (Query.slotCursor b index) ((Query.slotCursor b index).slot program)
      (target.read s (Query.slotCursor b index)) data entries s _ u t :=
    ⟨⟨_, _, _, _, hTrace⟩, hData, hCpi, hAbove, hTrace.wire.privileges.trans hPrivPre,
      hTrace.wire.origDataLens.trans hLensPre⟩
  have frameU : MemStackOr b.sPre u (dirtyData b dirty) := fun a outside =>
    (hAbove a (Nat.le_trans hRoom.2 (Nat.le_of_not_lt fun h => outside (Or.inl h)))).trans (hFrame a outside)
  refine (sent.signer_of b index full frameU (sent.rights.1.trans hPriv) (sent.rights.2.trans hLens)
    hEntry).imp_right fun signed => ?_
  have bufU : SplTokenSpecs.Pda3BufAt u (s1.stackSp - 72) tag (AccountView.keyPtr (b.slotPtr (index j).val)) bump :=
    SplTokenSpecs.pda3Buf_transfer (by omega) (fun x inside => hTrace.wire.above x (by
      rw [sameSp]
      exact inside.1)) table
  have keyAt : ∀ a : ι, readPubkey u (AccountView.keyPtr (b.slotPtr (index a).val)) = b.key (index a) := fun a =>
    (b.slot_hdr_info_of_unchanged (full a) (b.hdr_unchanged_of_inDirtyDataSlots frameU (full a))).1
  have keyNat : ∀ a : ι, ACC_MEM_LO.toNat ≤ (AccountView.keyPtr (b.slotPtr (index a).val)).toNat ∧
      (AccountView.keyPtr (b.slotPtr (index a).val)).toNat + 32 < 2 ^ 64 := fun a => by
    have := slots a
    have : (AccountView.keyPtr (b.slotPtr (index a).val)).toNat = (b.slotPtr (index a).val).toNat + 8 :=
      u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
    exact ⟨by omega, by omega⟩
  have caller : ((callArgs (s.stackSp - ixReserve -
      CallSigner.optReserve (some (.seeds { tag := tag, seed1 := some (.account j), bump := bump })) - reserve)
      (toMetaEntries (Query.slotCursor b index) entries.list)
      (toAccountViews (Query.slotCursor b index) entries.list) groups count).inv u).callerProgramId =
      pubkeyToBytes pid :=
    hTrace.wire.caller.trans (hCallerPre.trans hCaller)
  rw [caller, hTrace.seedsEq.1, hTrace.seedsEq.2, hCount rfl, group] at signed
  have derived := SplTokenSpecs.pda3_derive_from_buf (s0 := u) (by omega) (by omega) (keyNat j).1 (keyNat j).2
    (keyNat i).1 (keyNat i).2 (fun _ _ => rfl) bufU signed
  rw [keyAt, keyAt] at derived
  rw [pdaMatchesBytes_eq_true_iff, flatten_keySeeds]
  exact ⟨derived.1, (concreteIsOffCurvePda_iff_isOffCurveBytes _).mp derived.2⟩

end Call

variable {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- What a successful instruction of `entry` did, for a call that names its seeds: every account that the call marks as
signer signed the transaction, or is at an address of the program derived from the tag, the key of account `j` and the
bump. The bump is the one the handler passed; no check says that it is the canonical one. The call passes no further
accounts on (`plain`).

`ran_call` says which call was made, and applies to the same run. -/
theorem ran_call_signers {k n : Nat} {len : UInt64} {α β : Type} (h : UInt64 → Handler k (Fin n) len α β)
    (safe : (h c.slot).toUpdateN.Safe) (bound : (h c.slot).toUpdateN.Bounded)
    {spec : BoundCpiSpecExt (Fin n) α β} {when_ : α → UInt64 → β → Bool} (sized : WellSized spec)
    (declared : ∀ a slot new p,
      (h c.slot).after a slot new p = if when_ a slot new then spec.toAfter a slot new p else Pure.pure ())
    (plain : spec.passed = none) {tag : UInt32} {j : Fin n} {bump : α → UInt64 → β → UInt8}
    (seeded : ∀ a slot b,
      spec.signer a slot b = some { tag := tag, seed1 := some (.account j), bump := bump a slot b })
    {dupErr : UInt64} {calls : List CpiCall} (bounds : AgaveTxBounds c ms sg ix)
    (success : RanCalling (entry h getClockSlot dupErr) c ms sg ix pid c' calls) (fits : n < 2 ^ 64 := by decide) :
    ∃ count : n ≤ ms.length,
      let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
      ∃ (v : α) (new : β), (h c.slot).read.eval x = .ok v ∧ ((h c.slot).compute v c.slot).eval = .ok new ∧
        ∀ made ∈ calls, ∀ key writable, made.hasAccount key writable true →
          key ∈ sg ∨ pdaMatchesBytes (keySeeds tag (x.key j) (bump v c.slot new)) pid key = true := by
  obtain ⟨st, post, rest⟩ := success
  obtain ⟨count, v, new, b, before, done, -, -, read, computed, -, at_, memory, low, -, silent, -, -, caller,
    privileges, -, -, stepped, -, -, made, -, -, lens, -⟩ :=
    Handler.ran_with h safe bound bounds ⟨st, post, rfl, rest⟩ fits
  refine ⟨count, v, new, read, computed, fun one listed key writable signs => ?_⟩
  rw [made] at listed
  rw [declared] at stepped
  split at stepped
  case isFalse =>
    cases stepped
    rw [silent] at listed
    exact (List.not_mem_nil listed).elim
  unfold BoundCpiSpecExt.toAfter at stepped
  simp only [plain, seeded, CallSigner.ofSeeds] at stepped
  replace stepped := (congrFun (invoke_trailing spec.target spec.reserve spec.ixReserve _ (spec.data v c.slot new)
    (spec.entries v c.slot new) _ (Query.slotCursor b (prefixIndex n count))
    ⟨b.slotPtr n, UInt64.ofNat (ms.length - n)⟩ spec.err) before).symm.trans stepped
  have full : ∀ i, b.nonDup (prefixIndex n count i) = true := fun i => (at_ i).1
  have room : STACK_MEM_LO.toNat + spec.ixReserve.toNat + 72 + spec.reserve.toNat ≤ before.stackSp.toNat ∧
      before.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [low]
    have := sized.room v c.slot new
    rw [seeded] at this
    exact ⟨this, by decide⟩
  obtain ⟨call, grown, is⟩ := call_of_invoke full sized.ixAligned (sized.ixFits v c.slot new) sized.aligned
    (sized.sized v c.slot new)
    (signer := some (.seeds { tag := tag, seed1 := some (.account j), bump := bump v c.slot new }))
    room memory stepped
  rw [grown, silent, List.nil_append, List.mem_singleton] at listed
  subst listed
  unfold CpiCall.hasAccount at signs
  rw [is.2.1] at signs
  obtain ⟨⟨key', flags⟩, named, eq⟩ := List.mem_map.mp signs
  obtain ⟨keyEq, rfl⟩ := Prod.mk.inj eq
  obtain rfl := pubkeyToBytes_injective keyEq
  obtain ⟨⟨i, flags⟩, entry, eq⟩ := List.mem_map.mp named
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  have who := signs_seeds b (prefixIndex n count) full memory caller privileges lens sized.ixAligned
    (sized.ixFits v c.slot new) sized.aligned (sized.sized v c.slot new) room stepped entry
  rw [(at_ i).2, (at_ j).2] at who
  exact who

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.Handler."

end Handler

end LeanSVM.Verify
