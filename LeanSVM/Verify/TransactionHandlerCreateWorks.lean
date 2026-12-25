import LeanSVM.Verify.EndAcceptedCreate
import LeanSVM.Verify.CreateHandlerForm
import LeanSVM.Verify.DslLedgerExt
import LeanSVM.Verify.DslCreateStepWorks
import LeanSVM.Verify.TransactionHandlerCreate
import LeanSVM.Verify.TransactionHandlerSigned
import LeanSVM.Verify.TransactionHandlerWorks

/-!
# When an instruction that creates an account succeeds (`lean-svm#140`, `#185`)

`Handler.works_create` is `Handler.works` for `Handler.createEntry`: with the declared accounts, the specs, `read` and
`compute` satisfied, and `CreateCall.CanCreate`, the instruction is a step of the transaction model. What it then did
follows from `Handler.ran_create`, applied to the `RanCalling` that it returns. `Handler.createEntry_runs` says that the
program runs to the end, for a sentence about `Attempt.ok`. `Handler.works_create_token` and
`Handler.createTokenEntry_runs` are the same for a token account.

About other programs it assumes only `CpiPolicyNested`, which already says that the System program answers as Solana's.
-/
set_option autoImplicit false

namespace LeanSVM.Verify
open LeanSVM LeanSVM.Verify ConstructiveChainAuto HandlerContract TxForward TxCommitFrame
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslCreateRecord LeanSVM.Verify.DslStageRunKit

namespace Handler

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}

/-- An entry that creates an account runs to the end when its address check passes, its handler runs and the step of
the creation succeeds from the state after the writes (`step`). `createEntry_runs` and `createTokenEntry_runs` prove
the step from what the chain holds. `nothing`: the handler has no `after`.

`seedsApart`: the handler does not write over a seed of the new address. The creation signs with the seeds as they are
after the writes. So a number that the handler counts up cannot be a seed: the check would read the old number and the
signature the new one, and every creation would fail. -/
theorem createAccountEntry_runs {k n : Nat} {len : UInt64} {α β : Type} (new : NewAccount (Fin n) α β)
    (h : PdaSigner (Fin n) → UInt64 → Handler k (Fin n) len α β) {dupErr : UInt64} {pid : Pubkey}
    {cpi : VerifyCpiHandler} {linked : List (List UInt8)} {returns : ReturnData}
    (policy : CpiPolicyNested pid cpi) (unlinked : PinnedUnlinked linked) (bounds : AgaveTxBounds c ms sg ix)
    (count : n ≤ ms.length) (unique : ((ms.take n).map TxAccMeta.key).Nodup) (long : len.toNat ≤ ix.size)
    {x : Inputs (Fin n)} (inputs : x = trailingInputs c ms sg ix pid (prefixIndex n count) n)
    (safe : (h (new.address.gate.signer x) c.slot).toUpdateN.Safe)
    (bound : (h (new.address.gate.signer x) c.slot).toUpdateN.Bounded) {v : α} {computed : β}
    (sat : ∀ p ∈ (h (new.address.gate.signer x) c.slot).specs, p.2.Sat x p.1)
    (apart : ∀ p ∈ (h (new.address.gate.signer x) c.slot).distinct, x.key p.1 ≠ x.key p.2)
    (read : (h (new.address.gate.signer x) c.slot).read.eval x = .ok v)
    (computes : ((h (new.address.gate.signer x) c.slot).compute v c.slot).eval = .ok computed)
    (atItsAddress : new.address.matchesPda x = true) (seedsInside : new.address.bounded x)
    (seedsApart : ∀ i a slot b', new.address.toPdaSeeds.apartFrom
      ((h (new.address.gate.signer x) c.slot).targets i)
      ((((h (new.address.gate.signer x) c.slot).fields i a slot b').words.map Prod.fst)) = true)
    (step : ∀ before : SvmState,
      MemStackOr (canonical (ix := ix) (sg := sg) bounds pid).sPre before
        (dirtyData (canonical (ix := ix) (sg := sg) bounds pid)
          (slotsListN k fun i => prefixIndex n count ((h (new.address.gate.signer x) c.slot).targets i))) →
      before.callerProgramId = pubkeyToBytes pid →
      before.callerSlotPrivileges = (canonical (ix := ix) (sg := sg) bounds pid).sPre.callerSlotPrivileges →
      before.callerSlotOrigDataLens = (canonical (ix := ix) (sg := sg) bounds pid).sPre.callerSlotOrigDataLens →
      PinnedUnlinked before.linkedCalleeProgs → before.cpiBaselineMem = none → before.txDataAllocated = 0 →
      CpiPolicyNested pid before.cpiHandler → before.rent = c.rent →
      STACK_MEM_LO.toNat + 1024 ≤ before.stackSp.toNat ∧ before.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      before.stackSp.toNat % 8 = 0 →
      new.address.toPdaSeeds.flatBytes (midInputs (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count)
        before) = new.address.toPdaSeeds.flatBytes x →
      ∃ done, new.run (new.address.gate.signer x) v c.slot computed
        (trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count) n) before = .ok () done)
    (nothing : (h (new.address.gate.signer x) c.slot).after = fun _ _ _ _ => Pure.pure () := by rfl) :
    ∃ post, createAccountEntry new h dupErr ACC_MEM_LO (start c ms sg ix pid cpi linked returns) = .ok () post ∧
      EndAccepted c ms sg pid post := by
  let S : StrictInput.Prefix n c ms sg ix pid := ⟨bounds, unique⟩
  let b : TxSlotBundle c ms sg ix pid ms.length := canonical bounds pid
  let idx := prefixIndex n count
  subst inputs
  let x := trailingInputs c ms sg ix pid idx n
  have full : ∀ j : Fin n, b.nonDup (idx j) = true := fun j => S.full _ j.isLt
  let st : SvmState := start c ms sg ix pid cpi linked returns
  have same : st.mem = b.sPre.mem := rfl
  have stack : st.stackSp = STACK_MEM_HI := rfl
  have valid : ValidSerializedInput st ACC_MEM_LO b.specs (UInt64.ofNat ix.size) := by
    have v' := validSerializedInput_of_mem_eq same (serializeTx_valid_input_of_bounds c ms sg ix pid bounds)
    rwa [TxSlotBundle.specs]
  have clean : MemStackOr b.sPre st (fun _ => False) := fun a _ => congrFun same a
  have decodes : Query.Decodes 0 x (trailingCursor b idx n) st :=
    decodeTrailing b idx full clean (Nat.zero_le _) n count
  have hi : st.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  let gate := new.address.gate
  -- The check of the address.
  obtain ⟨s1, checked, frame1, meta1, sp1, -⟩ := gate.exec decodes seedsInside (by
      rw [stack]
      decide) (by
      rw [stack]
      decide) (gate.ptrsAbove_slots b idx full hi _ _ seedsInside)
  have accepted : gate.matchesPda x = true := atItsAddress
  rw [accepted] at checked
  have record := gate.quiet _ _ _ _ checked
  rw [stack] at sp1
  -- The clock.
  obtain ⟨slot, w, clock, is, -⟩ := fwd_getClockSlot s1 (by
    unfold MathSpecs.StackRoom
    rw [sp1]
    decide) (by
    rw [sp1]
    decide)
  obtain rfl : slot = c.slot := is.trans meta1.1
  have shape := getClockSlot_frame (st := s1) clock.run
  have sp : w.stackSp = STACK_MEM_HI - 184 := by
    rw [shape]
    change s1.stackSp - 40 = _
    rw [sp1]
    decide
  have fresh : MemStackOr b.sPre w (fun _ => False) := fun a ha =>
    (clock.mem a ha).trans ((frame1 a ha).trans (clean a ha))
  -- The handler and the creation.
  let handler : Handler k (Fin n) len α β := (h (gate.signer x) c.slot).withStep (new.run (gate.signer x))
  obtain ⟨before, only, memory, writes, fit, -, rest⟩ :=
    run_from handler safe bound bounds count full long sat apart read computes fresh
  have low : before.stackSp = STACK_MEM_HI - 184 := by
    rw [only]
    exact sp
  obtain ⟨done, stepped⟩ := step before memory (by
      rw [only, shape]
      exact meta1.2.2.2.2.1) (by
      rw [only, shape]
      exact record.privileges) (by
      rw [only, shape]
      exact record.dataLens) (by
      rw [only, shape]
      change PinnedUnlinked s1.linkedCalleeProgs
      rw [record.linked]
      exact unlinked) (by
      rw [only, shape]
      exact record.baseline) (by
      rw [only, shape]
      exact record.allocated) (by
      rw [only, shape]
      change CpiPolicyNested pid s1.cpiHandler
      rw [meta1.2.2.2.2.2]
      exact policy) (by
      rw [only, shape]
      exact record.rent) (by
      rw [low]
      decide) (by
      rw [low]
      decide) (by
      rw [writes, new.address.toPdaSeeds.flatBytes_writeWordsN b idx (fun _ _ => prefixIndex_injective) full
        seedsInside k _ _ w fit fun i => seedsApart i v c.slot computed, midInputs_clean b idx full fresh]
      rfl)
  have silent : before.cpiCalls = [] := by
    rw [only, shape]
    exact record.calls
  have lens : before.callerSlotOrigDataLens = b.sPre.callerSlotOrigDataLens := by
    rw [only, shape]
    exact record.dataLens
  have synced : Synced c ms sg done := by
    refine InSync.of_newAccount (b := b) (idx := idx) full (p := trailingCursor b idx n) (fun _ => rfl)
      ⟨Synced.of_data_writes memory silent, SlotsHeld.of_data_writes memory, lens, ?_, ?_⟩ ?_ stepped
    all_goals
      rw [low]
      decide
  obtain ⟨last, handled, -, -, logs, only_logs⟩ := rest done (by
    change (new.run _ v c.slot computed _ >>= fun _ => (h (gate.signer x) c.slot).after v c.slot computed _) before = _
    rw [show (h (gate.signer x) c.slot).after = _ from nothing]
    exact then_nothing.mpr stepped)
  refine ⟨last, ?_, only_logs ▸ synced.endAccepted⟩
  unfold createAccountEntry
  rw [withPrefixTrailing_run n dupErr _ b valid count full]
  unfold runWithSigner runWithPda
  exact (CheckedDispatch.bind_ok checked).trans ((CheckedDispatch.bind_ok clock.run).trans handled)

/-- `createEntry` runs to the end when its handler does and the account can be created (`CanCreate`). `seedsApart`
(see `createAccountEntry_runs`) is found automatically for constant offsets. -/
theorem createEntry_runs {k n : Nat} {len : UInt64} {α β : Type} (h : UInt64 → Handler k (Fin n) len α β)
    {create : CreateCall (Fin n) α β} {dupErr : UInt64} (safe : (h c.slot).toUpdateN.Safe)
    (bound : (h c.slot).toUpdateN.Bounded) {pid : Pubkey}
    {cpi : VerifyCpiHandler} {linked : List (List UInt8)} {returns : ReturnData}
    (policy : CpiPolicyNested pid cpi) (unlinked : PinnedUnlinked linked) (bounds : AgaveTxBounds c ms sg ix)
    (count : n ≤ ms.length) (unique : ((ms.take n).map TxAccMeta.key).Nodup) (long : len.toNat ≤ ix.size)
    {v : α} {new : β}
    (sat : ∀ p ∈ (h c.slot).specs, p.2.Sat (trailingInputs c ms sg ix pid (prefixIndex n count) n) p.1)
    (apart : ∀ p ∈ (h c.slot).distinct, (trailingInputs c ms sg ix pid (prefixIndex n count) n).key p.1 ≠
      (trailingInputs c ms sg ix pid (prefixIndex n count) n).key p.2)
    (read : (h c.slot).read.eval (trailingInputs c ms sg ix pid (prefixIndex n count) n) = .ok v)
    (computed : ((h c.slot).compute v c.slot).eval = .ok new)
    (can : create.CanCreate (trailingInputs c ms sg ix pid (prefixIndex n count) n) sg c.rent)
    (seedsApart : ∀ i a slot b, create.address.toPdaSeeds.apartFrom ((h c.slot).targets i)
      (((h c.slot).fields i a slot b).words.map Prod.fst) = true := by seeds_apart)
    (nothing : (h c.slot).after = fun _ _ _ _ => Pure.pure () := by rfl) :
    ∃ post, createEntry create h dupErr ACC_MEM_LO (start c ms sg ix pid cpi linked returns) = .ok () post ∧
      EndAccepted c ms sg pid post := by
  have run := createAccountEntry_runs (.record create) (fun _ => h) (dupErr := dupErr) (returns := returns) policy
    unlinked bounds count unique long rfl safe bound sat apart read computed can.atItsAddress can.seedsInside
    seedsApart (fun before memory caller privileges lens unlinked' baseline allocated policy' rent room aligned seeds =>
      create.works (canonical bounds pid) (prefixIndex n count) (fun j => by
        exact (⟨bounds, unique⟩ : StrictInput.Prefix n c ms sg ix pid).full _ j.isLt) memory caller privileges lens
        unlinked' baseline allocated policy' rent room aligned seeds can v c.slot new)
    nothing
  exact run

/-- An instruction of `createEntry` succeeds when its handler does and the account can be created: it is a step of the
transaction model. What it did follows from `ran_create`, applied to the returned `RanCalling`. The premises are those
of `works` and `createEntry_runs`. -/
theorem works_create {k n : Nat} {len : UInt64} {α β : Type} (h : UInt64 → Handler k (Fin n) len α β)
    {create : CreateCall (Fin n) α β} {dupErr : UInt64} (safe : (h c.slot).toUpdateN.Safe)
    (bound : (h c.slot).toUpdateN.Bounded) (d : Deployment)
    {cpi : VerifyCpiHandler} {linked : List (List UInt8)} {returns : ReturnData}
    (policy : CpiPolicyNested d.progId cpi) (unlinked : PinnedUnlinked linked)
    (entryIs : d.entrypoint ACC_MEM_LO (start c ms sg ix d.progId cpi linked returns) =
      createEntry create h dupErr ACC_MEM_LO (start c ms sg ix d.progId cpi linked returns))
    (signed : ExtendedSignerOk d.isOffCurve d.userSigns d.pdaSigns sg) (bounds : AgaveTxBounds c ms sg ix)
    (count : n ≤ ms.length) (unique : ((ms.take n).map TxAccMeta.key).Nodup) (long : len.toNat ≤ ix.size)
    {v : α} {new : β}
    (sat : ∀ p ∈ (h c.slot).specs, p.2.Sat (trailingInputs c ms sg ix d.progId (prefixIndex n count) n) p.1)
    (apart : ∀ p ∈ (h c.slot).distinct, (trailingInputs c ms sg ix d.progId (prefixIndex n count) n).key p.1 ≠
      (trailingInputs c ms sg ix d.progId (prefixIndex n count) n).key p.2)
    (read : (h c.slot).read.eval (trailingInputs c ms sg ix d.progId (prefixIndex n count) n) = .ok v)
    (computed : ((h c.slot).compute v c.slot).eval = .ok new)
    (can : create.CanCreate (trailingInputs c ms sg ix d.progId (prefixIndex n count) n) sg c.rent)
    (seedsApart : ∀ i a slot b, create.address.toPdaSeeds.apartFrom ((h c.slot).targets i)
      (((h c.slot).fields i a slot b).words.map Prod.fst) = true := by seeds_apart)
    (nothing : (h c.slot).after = fun _ _ _ _ => Pure.pure () := by rfl) :
    ∃ calls c', EntryStep d c (.ours ms sg ix calls) c' ∧
      RanCalling (createEntry create h dupErr) c ms sg ix d.progId c' calls := by
  obtain ⟨last, run, accepted⟩ := createEntry_runs h (create := create) (dupErr := dupErr) safe bound
    (returns := returns) policy unlinked bounds count unique long sat apart read computed can seedsApart nothing
  exact ⟨last.cpiCalls, commitIx c ms sg last,
    .ours (cpi := cpi) (linked := linked) (returns := returns) policy signed bounds unlinked (entryIs.trans run)
      rfl accepted,
    start c ms sg ix d.progId cpi linked returns, last, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, policy, unlinked,
    run, rfl, rfl⟩


/-- `createAccountEntry` for a token account runs to the end when its handler does and the account can be created
(`CreateTokenCall.CanCreate`). `foreign`: this program is not the token program, so the handler cannot have written to
the mint. `seedsApart`: see `createAccountEntry_runs`. -/
theorem createTokenEntry_runs {k n : Nat} {len : UInt64} {α β : Type} (create : CreateTokenCall (Fin n))
    (h : PdaSigner (Fin n) → UInt64 → Handler k (Fin n) len α β) {dupErr : UInt64} {pid : Pubkey}
    {cpi : VerifyCpiHandler} {linked : List (List UInt8)} {returns : ReturnData}
    (policy : CpiPolicyNested pid cpi) (unlinked : PinnedUnlinked linked) (foreign : pid ≠ splTokenProgId)
    (bounds : AgaveTxBounds c ms sg ix) (count : n ≤ ms.length)
    (unique : ((ms.take n).map TxAccMeta.key).Nodup) (long : len.toNat ≤ ix.size) {x : Inputs (Fin n)}
    (inputs : x = trailingInputs c ms sg ix pid (prefixIndex n count) n)
    (safe : (h (create.address.gate.signer x) c.slot).toUpdateN.Safe)
    (bound : (h (create.address.gate.signer x) c.slot).toUpdateN.Bounded) {v : α} {new : β}
    (sat : ∀ p ∈ (h (create.address.gate.signer x) c.slot).specs, p.2.Sat x p.1)
    (apart : ∀ p ∈ (h (create.address.gate.signer x) c.slot).distinct, x.key p.1 ≠ x.key p.2)
    (read : (h (create.address.gate.signer x) c.slot).read.eval x = .ok v)
    (computed : ((h (create.address.gate.signer x) c.slot).compute v c.slot).eval = .ok new)
    (can : create.CanCreate x sg c.rent)
    (seedsApart : ∀ i a slot b', create.address.toPdaSeeds.apartFrom
      ((h (create.address.gate.signer x) c.slot).targets i)
      ((((h (create.address.gate.signer x) c.slot).fields i a slot b').words.map Prod.fst)) = true)
    (nothing : (h (create.address.gate.signer x) c.slot).after = fun _ _ _ _ => Pure.pure () := by rfl) :
    ∃ post, createAccountEntry (.token create) h dupErr ACC_MEM_LO (start c ms sg ix pid cpi linked returns) =
      .ok () post ∧ EndAccepted c ms sg pid post := by
  refine createAccountEntry_runs (.token create) h (dupErr := dupErr) (returns := returns) policy unlinked bounds count
    unique long inputs safe bound sat apart read computed can.atItsAddress can.seedsInside seedsApart
    (fun before memory caller privileges lens unlinked' baseline allocated policy' rent room aligned seeds => ?_)
    nothing
  subst inputs
  have evaluated : (h (create.address.gate.signer (trailingInputs c ms sg ix pid (prefixIndex n count) n))
        c.slot).toUpdateN.eval (trailingInputs c ms sg ix pid (prefixIndex n count) n) c.slot =
      .ok (fun i => ((h (create.address.gate.signer (trailingInputs c ms sg ix pid (prefixIndex n count) n))
        c.slot).fields i v c.slot new).words) :=
    (VerifiedHandlerN.toUpdateN _ |>.eval_ok _ c.slot _).mpr
      ⟨long, v, (guardedRead_eval_ok_iff _ _ _ _ _ v).mpr ⟨sat, apart, read⟩, new, computed, rfl⟩
  have owned := (safe _ _ _ evaluated).2
  refine create.works (canonical bounds pid) (prefixIndex n count) (fun j =>
      (⟨bounds, unique⟩ : StrictInput.Prefix n c ms sg ix pid).full _ j.isLt) memory caller privileges lens unlinked'
    baseline allocated policy' rent room aligned (fun j inDirty same => ?_) seeds can
  obtain ⟨i, rfl⟩ := (DslLedgerExt.mem_slotsListN_iff _ _).mp inDirty
  have mine := (owned i).2.1
  have theirs : (c.acctOrEmpty ((canonical (ix := ix) (sg := sg) bounds pid).key
      (prefixIndex n count create.mint))).owner = splTokenProgId := can.mintOwned
  rw [← same] at theirs
  exact foreign (mine.symm.trans theirs)

/-- An instruction that creates a token account succeeds when its handler does and the account can be created: it is a
step of the transaction model. What it did follows from `ran_create_token`, applied to the returned `RanCalling`. -/
theorem works_create_token {k n : Nat} {len : UInt64} {α β : Type} (create : CreateTokenCall (Fin n))
    (h : PdaSigner (Fin n) → UInt64 → Handler k (Fin n) len α β) {dupErr : UInt64} (d : Deployment)
    {cpi : VerifyCpiHandler} {linked : List (List UInt8)} {returns : ReturnData}
    (policy : CpiPolicyNested d.progId cpi) (unlinked : PinnedUnlinked linked) (foreign : d.progId ≠ splTokenProgId)
    (entryIs : d.entrypoint ACC_MEM_LO (start c ms sg ix d.progId cpi linked returns) =
      createAccountEntry (.token create) h dupErr ACC_MEM_LO (start c ms sg ix d.progId cpi linked returns))
    (signed : ExtendedSignerOk d.isOffCurve d.userSigns d.pdaSigns sg) (bounds : AgaveTxBounds c ms sg ix)
    (count : n ≤ ms.length) (unique : ((ms.take n).map TxAccMeta.key).Nodup) (long : len.toNat ≤ ix.size)
    {x : Inputs (Fin n)} (inputs : x = trailingInputs c ms sg ix d.progId (prefixIndex n count) n)
    (safe : (h (create.address.gate.signer x) c.slot).toUpdateN.Safe)
    (bound : (h (create.address.gate.signer x) c.slot).toUpdateN.Bounded) {v : α} {new : β}
    (sat : ∀ p ∈ (h (create.address.gate.signer x) c.slot).specs, p.2.Sat x p.1)
    (apart : ∀ p ∈ (h (create.address.gate.signer x) c.slot).distinct, x.key p.1 ≠ x.key p.2)
    (read : (h (create.address.gate.signer x) c.slot).read.eval x = .ok v)
    (computed : ((h (create.address.gate.signer x) c.slot).compute v c.slot).eval = .ok new)
    (can : create.CanCreate x sg c.rent)
    (seedsApart : ∀ i a slot b', create.address.toPdaSeeds.apartFrom
      ((h (create.address.gate.signer x) c.slot).targets i)
      ((((h (create.address.gate.signer x) c.slot).fields i a slot b').words.map Prod.fst)) = true)
    (nothing : (h (create.address.gate.signer x) c.slot).after = fun _ _ _ _ => Pure.pure () := by rfl) :
    ∃ calls c', EntryStep d c (.ours ms sg ix calls) c' ∧
      RanCalling (createAccountEntry (.token create) h dupErr) c ms sg ix d.progId c' calls := by
  obtain ⟨last, run, accepted⟩ := createTokenEntry_runs create h (dupErr := dupErr) (returns := returns) policy unlinked
    foreign bounds count unique long inputs safe bound sat apart read computed can seedsApart nothing
  exact ⟨last.cpiCalls, commitIx c ms sg last,
    .ours (cpi := cpi) (linked := linked) (returns := returns) policy signed bounds unlinked (entryIs.trans run)
      rfl accepted,
    start c ms sg ix d.progId cpi linked returns, last, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, policy, unlinked,
    run, rfl, rfl⟩

end Handler
end LeanSVM.Verify

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.Handler."
