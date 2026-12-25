import LeanSVM.Verify.TransactionHandlerSigned
import LeanSVM.Verify.TransactionHandlerCall

/-!
# An instruction with a signed call succeeds (`lean-svm#185`)

`Handler.works_signed` is `Handler.works_call` for `Handler.signedEntry`: the call is signed for the address that the
handler checks. The author shows that the check accepts (`matchesPda`) and, when the call is made, what the instruction
must grant it (`CanCall`, where the checked address counts as a signer) and that the called program accepts it
(`Accepts`). The signer seeds, the marshalling and the privileges are proved here.
-/
set_option autoImplicit false

namespace LeanSVM.Verify
open LeanSVM LeanSVM.Verify ConstructiveChainAuto HandlerContract TxForward TxCommitFrame
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.CallRecord
open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.DslPdaExt
open LeanSVM.Verify.DslStageRunKit LeanSVM.Verify.DslPdaQuery

namespace Handler

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}

/-- The signed call of `signedEntry` succeeds from the state `before` that the handler's writes leave, at the stack
position that the address check and the clock leave. -/
private theorem signed_call_step {n : Nat} {α β : Type} {authority : PdaGate (Fin n)}
    {spec : BoundCpiSpecExt (Fin n) α β} (sized : WellSized spec)
    {pid program : Pubkey} {v : α} {new : β}
    {slot : UInt64} (bounds : AgaveTxBounds c ms sg ix)
    (count : n ≤ ms.length) (unique : ((ms.take n).map TxAccMeta.key).Nodup) {dirty : List (Fin ms.length)}
    {writes : List (Pubkey × Contract.Words)} {cpi : VerifyCpiHandler}
    (writable : ∀ i ∈ dirty, metaIsWritable ms ((canonical (ix := ix) (sg := sg) bounds pid).key i) = true)
    (bounded : authority.bounded (trailingInputs c ms sg ix pid (prefixIndex n count) n))
    (accepted : authority.matchesPda (trailingInputs c ms sg ix pid (prefixIndex n count) n) = true)
    (owned : authority.seeds.prog = .program)
    (can : CanCall (trailingInputs c ms sg ix pid (prefixIndex n count) n)
      (authority.key.get (trailingInputs c ms sg ix pid (prefixIndex n count) n) :: sg) program spec v slot new)
    (passed : PassedFits (trailingInputs c ms sg ix pid (prefixIndex n count) n) spec)
    (accepts : ∀ c₁, Wrote c c₁ pid writes → Accepts cpi program (spec.data v slot new).toBytes
      (calledWith (trailingInputs c ms sg ix pid (prefixIndex n count) n) spec v slot new) c₁)
    {before : SvmState}
    (memory : MemStackOr (canonical (ix := ix) (sg := sg) bounds pid).sPre before
      (dirtyData (canonical (ix := ix) (sg := sg) bounds pid) dirty))
    (wrote : Wrote c (commitIx c ms sg before) pid writes)
    (seedsKept : authority.seeds.flatBytes
        (midInputs (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count) before) =
      authority.seeds.flatBytes (trailingInputs c ms sg ix pid (prefixIndex n count) n))
    (stack : before.stackSp = STACK_MEM_HI - 184) (handler : before.cpiHandler = cpi)
    (allocated : before.txDataAllocated = 0) (baseline : before.cpiBaselineMem = none)
    (caller : before.callerProgramId = pubkeyToBytes pid)
    (privileges : before.callerSlotPrivileges = (canonical (ix := ix) (sg := sg) bounds pid).sPre.callerSlotPrivileges)
    (lens : before.callerSlotOrigDataLens = (canonical (ix := ix) (sg := sg) bounds pid).sPre.callerSlotOrigDataLens)
    (clock : before.sysvars = c.sysvars)
    (targetOk : requireProgTarget
      ((trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count) n).slot spec.progSlot)
      spec.target (trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count) n) spec.err
      before = .ok () before)
    (room : STACK_MEM_LO.toNat + spec.ixReserve.toNat + spec.reserve.toNat + 344 ≤ STACK_MEM_HI.toNat) :
    ∃ done, spec.toAfterSigned (authority.signer (trailingInputs c ms sg ix pid (prefixIndex n count) n)) v slot new
      (trailingCursor (canonical bounds pid) (prefixIndex n count) n) before = .ok () done := by
  let b : TxSlotBundle c ms sg ix pid ms.length := canonical bounds pid
  let idx := prefixIndex n count
  let x := trailingInputs c ms sg ix pid idx n
  let p : Query.Cursor (Fin n) := Query.slotCursor b idx
  let q : Query.Cursor (Fin n) := trailingCursor b idx n
  let data := spec.data v slot new
  let signer := authority.signer x
  have S : StrictInput.Prefix n c ms sg ix pid := ⟨bounds, unique⟩
  have full : ∀ j : Fin n, b.nonDup (idx j) = true := fun j => S.full _ j.isLt
  have high : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have stackSmall : STACK_MEM_HI.toNat < 2 ^ 63 := by decide
  have low : 0 < STACK_MEM_LO.toNat := by decide
  have keyHere : ∀ i, accKey before (p.slot i) = x.key i := fun i =>
    (b.slot_hdr_info_of_unchanged (full i) (b.hdr_unchanged_of_inDirtyDataSlots memory (full i))).1
  have top : (STACK_MEM_HI - 184).toNat = STACK_MEM_HI.toNat - 184 := by decide
  have stackNat : before.stackSp.toNat = STACK_MEM_HI.toNat - 184 := by rw [stack, top]
  let s1 : SvmState := { before with stackSp := before.stackSp - spec.ixReserve }
  have first : stackAlloc spec.ixReserve before = .ok (before.stackSp - spec.ixReserve) s1 :=
    stackAlloc_ok_ext before spec.ixReserve sized.ixAligned
  have bufNat : (before.stackSp - spec.ixReserve).toNat = before.stackSp.toNat - spec.ixReserve.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
  have len : data.byteLen ≤ spec.ixReserve.toNat := sized.ixFits v slot new
  obtain ⟨w, emitted, bytes, kept, sp, handler', caller', -, privs, base, -, alloc, lens', sys⟩ :=
    IxBytes.write_spec (before.stackSp - spec.ixReserve) 0 data
      (CallSigner.withOpt (some (.checked signer)) p fun groups count_ =>
        callBody spec q v slot new (before.stackSp - spec.ixReserve) groups count_) s1 (by
      rw [u64_add_0]
      omega) (by
      have := spec.ixReserve.toNat_lt
      change 0 + data.byteLen < 2 ^ 64
      omega)
  rw [u64_add_0] at bytes kept
  have wNat : w.stackSp.toNat = STACK_MEM_HI.toNat - 184 - spec.ixReserve.toNat := by
    rw [sp]
    change (before.stackSp - spec.ixReserve).toNat = _
    rw [bufNat, stackNat]
  have keep : ∀ a : Ptr, STACK_MEM_HI.toNat ≤ a.toNat → w.mem a = before.mem a := fun a far => by
    refine kept a (Or.inr ?_)
    omega
  have wRoom : STACK_MEM_LO.toNat + 160 ≤ w.stackSp.toNat ∧ w.stackSp.toNat ≤ STACK_MEM_HI.toNat :=
    ⟨by omega, by omega⟩
  obtain ⟨t, signing, same, above⟩ := signer.write_frame p w wRoom
  have after160 : (w.stackSp - 160).toNat = w.stackSp.toNat - 160 :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_trans (Nat.le_add_left _ _) wRoom.1))
  have tStack : t.stackSp = w.stackSp - 160 := by
    generalize t.mem = m at same
    rw [same]
  have tNat : t.stackSp.toNat = STACK_MEM_HI.toNat - 344 - spec.ixReserve.toNat := by
    rw [tStack, after160, wNat]
    omega
  have tField : t.cpiHandler = cpi ∧ t.txDataAllocated = 0 ∧ t.cpiBaselineMem = none ∧
      t.callerProgramId = pubkeyToBytes pid ∧ t.callerSlotPrivileges = b.sPre.callerSlotPrivileges ∧
      t.callerSlotOrigDataLens = b.sPre.callerSlotOrigDataLens := by
    generalize t.mem = m at same
    rw [same]
    exact ⟨handler'.trans handler, alloc.trans allocated, base.trans baseline, caller'.trans caller,
      privs.trans privileges, lens'.trans lens⟩
  have tClock : t.sysvars = c.sysvars := by
    generalize t.mem = m at same
    rw [same]
    exact sys.trans clock
  have tKeep : ∀ a : Ptr, STACK_MEM_HI.toNat ≤ a.toNat → t.mem a = before.mem a := fun a far =>
    (above a (by omega)).trans (keep a far)
  -- The state in which the signer seeds are written decodes like the state after the writes.
  let y := midInputs b idx before
  have inputsFit : authority.seeds.fits (Query.inputs c ms sg ix pid idx) := (authority.fits bounded).1
  have fitsY : authority.seeds.fits y :=
    authority.seeds.fits_congr (x := Query.inputs c ms sg ix pid idx)
      (fun i => midAcct_data_size b before (idx i)) rfl inputsFit
  have stackOnly : MemStackOr before w (fun _ => False) := fun a out =>
    keep a (Nat.le_of_not_lt fun h => out (Or.inl h))
  have decodes : Query.Decodes 0 y p w := decodes_mid b idx full memory stackOnly
  have pointers : signer.toPdaSeeds.ptrsAbove p w.stackSp :=
    authority.seeds.ptrsAbove_slotCursor b idx full wRoom.2 inputsFit
  have prog : signer.prog.get y = pid := by
    change authority.seeds.prog.get y = _
    rw [owned]
    rfl
  have flat : signer.toPdaSeeds.flatBytes y = authority.seeds.flatBytes x := seedsKept
  have address : IsProgramAddress (authority.seeds.flatBytes x) (authority.bump x) pid (authority.key.get x) := by
    have sound := authority.sound x accepted
    have same_ : authority.seeds.prog.get x = pid := by
      rw [owned]
      rfl
    rwa [same_] at sound
  have small : ∀ i, (p.slot i).toNat + 88 < 2 ^ 64 := fun i => by
    have := (b.slot_info (full i)).2.1
    change (b.slotPtr (idx i).val).toNat + 88 < 2 ^ 64
    omega
  have writesKept : ∀ e : Fin n, ACC_MEM_LO.toNat ≤ (p.slot e).toNat := fun e => (b.slot_info (full e)).1
  obtain ⟨u, run⟩ := invoke_step sized bounds count unique writable can.program can.different can.writable
    (passed_tail passed) accepts memory wrote lens
    (w := t) (clock := tClock) tField.1 tField.2.1 tField.2.2.1 tField.2.2.2.2.1 tField.2.2.2.2.2 tKeep
    (by omega) (by omega) (buf := before.stackSp - spec.ixReserve) (by omega) (by
      have : data.byteLen ≤ spec.ixReserve.toNat := len
      change _ + data.byteLen ≤ _
      omega) (by
      refine (memReadBytes_congr_ext ?_ fun k inside => above _ ?_).trans bytes
      · change _ + data.byteLen < _
        omega
      · change _ ≤ (before.stackSp - spec.ixReserve + UInt64.ofNat k).toNat
        change k < data.byteLen at inside
        rw [add_ofNat_toNat_ext (by omega)]
        omega) (groups := w.stackSp - 160) (count := 1)
    (fun call u groupsAre countIs aboveT callerT => by
      refine signer.write_valid decodes fitsY wRoom pointers signing (m := u.mem) aboveT ?_ (call.inv u) countIs
        groupsAre ?_
      · rw [flat, prog, show signer.bump = authority.bump x from rfl, address.1]
        exact address.2
      · rw [prog]
        exact callerT.trans tField.2.2.2.1)
    (fun u aboveT callerT e inside signs => by
      rcases List.mem_cons.mp (can.signed e inside signs) with isAuthority | signed
      · refine Or.inr ?_
        have far := writesKept e.1
        have keyAt : memReadPubkey u.mem (AccountView.keyPtr (p.slot e.1)) = x.key e.1 := by
          have := small e.1
          have at8 : (AccountView.keyPtr (p.slot e.1)).toNat = (p.slot e.1).toNat + 8 :=
            keyPtr_toNat_of_lt (by omega)
          have read : memReadBytes u.mem (AccountView.keyPtr (p.slot e.1)) 32 =
              memReadBytes before.mem (AccountView.keyPtr (p.slot e.1)) 32 :=
            memReadBytes_congr_ext (by omega) fun k inside_ => by
              have farK : STACK_MEM_HI.toNat ≤ (AccountView.keyPtr (p.slot e.1) + UInt64.ofNat k).toNat := by
                change ACC_MEM_LO.toNat ≤ (p.slot e.1).toNat at far
                rw [add_ofNat_toNat_ext (by omega)]
                omega
              exact (aboveT _ (by omega)).trans (tKeep _ farK)
          apply pubkeyToBytes_injective
          rw [← memReadBytes_32_eq_pubkeyToBytes_mem, read, memReadBytes_32_eq_pubkeyToBytes_mem,
            memReadPubkey_eq_readPubkey]
          exact congrArg pubkeyToBytes (keyHere e.1)
        have signs_ := signer.write_signs decodes fitsY wRoom pointers signing (m := u.mem) aboveT
          (AccountView.keyPtr (p.slot e.1))
        rw [prog] at signs_
        rw [callerT, tField.2.2.2.1]
        refine signs_.trans ?_
        rw [keyAt, isAuthority, pdaMatchesBytes_eq_true_iff, PdaSeedSpecExt.flattenSeedBytes_seedList]
        have spec_ : signer.spec.flatBytes y = authority.seeds.flatBytes x ++ [authority.bump x] :=
          congrArg (· ++ [authority.bump x]) seedsKept
        rw [spec_]
        exact address
      · exact Or.inl signed)
  refine ⟨u, ?_⟩
  have counted : ∀ max, spec.passed = some max → q.rest.count ≤ UInt64.ofNat (min max maxPassed) := by
    intro max passing
    have few := (passed_tail passed max passing).1
    have sixteen : maxPassed = 16 := rfl
    have := bounds.1
    change UInt64.ofNat (ms.length - n) ≤ _
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    exact few
  have targetSlots : requireProgTarget (q.slot spec.progSlot) spec.target q spec.err before = .ok () before :=
    targetOk
  rw [show authority.signer (trailingInputs c ms sg ix pid (prefixIndex n count) n) = signer from rfl]
  change spec.toAfterSigned signer v slot new q before = .ok () u
  rw [toAfterSigned_body spec signer q v slot new counted, CheckedDispatch.bind_ok targetSlots,
    CheckedDispatch.bind_ok first]
  refine emitted.trans ?_
  change (signer.write q >>= fun group => _) w = _
  refine (CheckedDispatch.bind_ok signing).trans ?_
  exact run

/-- `works_signed` for `signedEntryWith`: `g` is `h` with the signer of the check. -/
theorem works_signed_with {k n : Nat} {len : UInt64} {α β : Type} {authority : PdaGate (Fin n)}
    (h : PdaSigner (Fin n) → UInt64 → VerifiedHandlerN k (Fin n) len α β) {call : BoundCpiSpecExt (Fin n) α β}
    {when_ : α → UInt64 → β → Bool} {dupErr : UInt64} {owned : authority.seeds.prog = .program}
    {unsigned : ∀ a slot b, call.signer a slot b = none} (safe : ∀ signer, (h signer c.slot).toUpdateN.Safe)
    (bound : ∀ signer, (h signer c.slot).toUpdateN.Bounded) (sized : WellSized call)
    (d : Deployment)
    {cpi : VerifyCpiHandler} {linked : List (List UInt8)} {returns : ReturnData}
    (policy : CpiPolicyNested d.progId cpi) (unlinked : PinnedUnlinked linked)
    (entryIs : d.entrypoint ACC_MEM_LO (start c ms sg ix d.progId cpi linked returns) =
      signedEntryWith authority h call when_ dupErr owned unsigned ACC_MEM_LO
        (start c ms sg ix d.progId cpi linked returns))
    (signed : ExtendedSignerOk d.isOffCurve d.userSigns d.pdaSigns sg) (bounds : AgaveTxBounds c ms sg ix)
    (count : n ≤ ms.length) (unique : ((ms.take n).map TxAccMeta.key).Nodup) (long : len.toNat ≤ ix.size)
    {g : UInt64 → VerifiedHandlerN k (Fin n) len α β}
    (chosen : h (authority.signer (trailingInputs c ms sg ix d.progId (prefixIndex n count) n)) = g)
    {v : α} {new : β}
    (bounded : authority.bounded (trailingInputs c ms sg ix d.progId (prefixIndex n count) n))
    (accepted : authority.matchesPda (trailingInputs c ms sg ix d.progId (prefixIndex n count) n) = true)
    (sat : ∀ p ∈ (g c.slot).specs, p.2.Sat (trailingInputs c ms sg ix d.progId (prefixIndex n count) n) p.1)
    (distinct : ∀ p ∈ (g c.slot).distinct, (trailingInputs c ms sg ix d.progId (prefixIndex n count) n).key p.1 ≠
      (trailingInputs c ms sg ix d.progId (prefixIndex n count) n).key p.2)
    (read : (g c.slot).read.eval (trailingInputs c ms sg ix d.progId (prefixIndex n count) n) = .ok v)
    (computed : ((g c.slot).compute v c.slot).eval = .ok new)
    (can : when_ v c.slot new = true →
      CanCall (trailingInputs c ms sg ix d.progId (prefixIndex n count) n)
        (authority.key.get (trailingInputs c ms sg ix d.progId (prefixIndex n count) n) :: sg)
        (call.target.eval (trailingInputs c ms sg ix d.progId (prefixIndex n count) n)) call v c.slot new)
    (accepts : when_ v c.slot new = true → ∀ c₁, Wrote c c₁ d.progId
        (List.ofFn fun i => ((trailingInputs c ms sg ix d.progId (prefixIndex n count) n).key ((g c.slot).targets i),
          ((g c.slot).fields i v c.slot new).words)) →
      Accepts cpi (call.target.eval (trailingInputs c ms sg ix d.progId (prefixIndex n count) n))
        (call.data v c.slot new).toBytes
        (calledWith (trailingInputs c ms sg ix d.progId (prefixIndex n count) n) call v c.slot new) c₁)
    (apart : ∀ signer i a slot b, authority.seeds.apartFrom ((h signer c.slot).targets i)
      (((h signer c.slot).fields i a slot b).words.map Prod.fst) = true := by
      intro _
      seeds_apart)
    (room : STACK_MEM_LO.toNat + call.ixReserve.toNat + call.reserve.toNat + 344 ≤ STACK_MEM_HI.toNat := by decide)
    (inside : call.target.fits (trailingInputs c ms sg ix d.progId (prefixIndex n count) n) := by trivial)
    (kept : ∀ signer i a slot b, call.target.apartFrom ((h signer c.slot).targets i)
      (((h signer c.slot).fields i a slot b).words.map Prod.fst) = true := by
      intro _
      seeds_apart)
    (fits : n < 2 ^ 64 := by decide)
    (passed : when_ v c.slot new = true →
      PassedFits (trailingInputs c ms sg ix d.progId (prefixIndex n count) n) call := by
        intro _ _ h
        first | cases h | simp_all) :
    let x := trailingInputs c ms sg ix d.progId (prefixIndex n count) n
    let writes := List.ofFn fun i => (x.key ((g c.slot).targets i), ((g c.slot).fields i v c.slot new).words)
    ∃ calls c', EntryStep d c (.ours ms sg ix calls) c' ∧
      Called x (if when_ v c.slot new then some call else none) v c.slot new calls ∧
      WroteBut c c' d.progId writes (passedTo x (if when_ v c.slot new then some call else none) v c.slot new) ∧
      ∃ post, signedEntryWith authority h call when_ dupErr owned unsigned ACC_MEM_LO
          (start c ms sg ix d.progId cpi linked returns) = .ok () post ∧
        post.cpiCalls = calls ∧ c' = commitIx c ms sg post ∧ Synced c ms sg post ∧
        SlotsHeld (canonical (ix := ix) (sg := sg) bounds d.progId) post := by
  intro x writes
  subst chosen
  let S : StrictInput.Prefix n c ms sg ix d.progId := ⟨bounds, unique⟩
  let b : TxSlotBundle c ms sg ix d.progId ms.length := canonical bounds d.progId
  let idx := prefixIndex n count
  have full : ∀ j : Fin n, b.nonDup (idx j) = true := fun j => S.full _ j.isLt
  let st : SvmState := start c ms sg ix d.progId cpi linked returns
  have same : st.mem = b.sPre.mem := rfl
  have stack : st.stackSp = STACK_MEM_HI := rfl
  have valid : ValidSerializedInput st ACC_MEM_LO b.specs (UInt64.ofNat ix.size) := by
    have v' := validSerializedInput_of_mem_eq same (serializeTx_valid_input_of_bounds c ms sg ix d.progId bounds)
    rwa [TxSlotBundle.specs]
  have clean : MemStackOr b.sPre st (fun _ => False) := fun a _ => congrFun same a
  have decodes : Query.Decodes 0 x (trailingCursor b idx n) st :=
    decodeTrailing b idx full clean (Nat.zero_le _) n count
  have hi : st.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [stack]
    exact Nat.le_refl _
  obtain ⟨s1, checked, frame1, meta1, sp1, -⟩ := authority.exec decodes bounded (by
    rw [stack]
    decide) (by
    rw [stack]
    decide) (authority.ptrsAbove_slots b idx full hi _ _ bounded)
  rw [show authority.matchesPda x = true from accepted] at checked
  rw [stack] at sp1
  have record := authority.quiet _ _ _ _ checked
  obtain ⟨slot, w, clock, now, -⟩ := fwd_getClockSlot s1 (by
    unfold MathSpecs.StackRoom
    rw [sp1]
    decide) (by
    rw [sp1]
    decide)
  obtain rfl : slot = c.slot := now.trans meta1.1
  have shape := getClockSlot_frame clock.run
  have sp : w.stackSp = STACK_MEM_HI - 184 := by
    rw [shape]
    change s1.stackSp - 40 = _
    rw [sp1]
    decide
  have fresh : MemStackOr b.sPre w (fun _ => False) := fun a ha =>
    (clock.mem a ha).trans ((frame1 a ha).trans (clean a ha))
  let h' : Handler k (Fin n) len α β :=
    { h (authority.signer x) c.slot with
      after := fun a slot b p =>
        if when_ a slot b then call.toAfterSigned (authority.signer x) a slot b p else pure () }
  obtain ⟨before, only, memory, stores, fit, wrote, finish⟩ :=
    run_from h' (safe _) (bound _) bounds count full long sat distinct read computed fresh
  have evaluated : (h (authority.signer x) c.slot).toUpdateN.eval x c.slot =
      .ok (fun i => ((h (authority.signer x) c.slot).fields i v c.slot new).words) :=
    ((h (authority.signer x) c.slot).toUpdateN.eval_ok x c.slot _).mpr
      ⟨long, v, (guardedRead_eval_ok_iff _ _ _ _ x v).mpr ⟨sat, distinct, read⟩, new, computed, rfl⟩
  obtain ⟨-, each⟩ := safe _ x c.slot _ evaluated
  obtain ⟨done, stepped⟩ : ∃ done, h'.after v c.slot new (trailingCursor b idx n) before = .ok () done := by
    change ∃ done, (if when_ v c.slot new then
        call.toAfterSigned (authority.signer x) v c.slot new (trailingCursor b idx n)
      else (pure () : SolanaM Unit)) before = .ok () done
    cases yes : when_ v c.slot new with
    | false => exact ⟨before, rfl⟩
    | true =>
      have inputsFit : authority.seeds.fits (Query.inputs c ms sg ix d.progId idx) := (authority.fits bounded).1
      have target := target_read bounds count unique inside (targets := (h (authority.signer x) c.slot).targets)
        (fields := fun i => ((h (authority.signer x) c.slot).fields i v c.slot new).words) fresh fit
        (fun i => kept (authority.signer x) i v c.slot new)
        (stores ▸ memory)
      rw [← stores] at target
      have targetOk := (requireProgTarget_ok_iff _ call.target (trailingCursor b idx n) call.err before before).mpr
        ⟨rfl, (b.slot_hdr_info_of_unchanged (full call.progSlot)
          (b.hdr_unchanged_of_inDirtyDataSlots memory (full call.progSlot))).1.trans
            ((can yes).program.trans target.symm)⟩
      refine signed_call_step sized bounds count unique (fun i member => ?_) bounded accepted owned (can yes)
        (passed yes) (accepts yes) memory wrote ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ targetOk room
      · obtain ⟨j, rfl⟩ := (DslLedgerExt.mem_slotsListN_iff ..).mp member
        exact (each j).1
      · rw [stores, authority.seeds.flatBytes_writeWordsN b idx (fun _ _ => prefixIndex_injective) full inputsFit k
          (h (authority.signer x) c.slot).targets _ w fit fun i => apart
            (authority.signer x) i v c.slot new, midInputs_clean b idx full fresh]
        rfl
      · rw [only]
        exact sp
      · rw [only, shape]
        exact meta1.2.2.2.2.2
      · rw [only, shape]
        exact record.allocated
      · rw [only, shape]
        exact record.baseline
      · rw [only, shape]
        exact meta1.2.2.2.2.1
      · rw [only, shape]
        exact record.privileges
      · rw [only, shape]
        exact record.dataLens
      · rw [only, shape]
        change (_, _, _) = c.sysvars
        rw [meta1.1, meta1.2.1, record.rent]
        rfl
  obtain ⟨last, ran_, sameCalls, -, logs, only_logs⟩ := finish done stepped
  have silent : before.cpiCalls = [] := by
    rw [only, shape]
    exact record.calls
  have kept_ : Synced c ms sg done ∧ SlotsHeld b done := by
    have synced : Synced c ms sg before := Synced.of_data_writes memory silent
    change (if when_ v c.slot new then call.toAfterSigned (authority.signer x) v c.slot new (trailingCursor b idx n)
      else (pure () : SolanaM Unit)) before = .ok () done at stepped
    cases yes : when_ v c.slot new with
    | false =>
      simp only [yes, Bool.false_eq_true, ite_false] at stepped
      cases stepped
      exact ⟨synced, SlotsHeld.of_data_writes memory⟩
    | true =>
      simp only [yes, ite_true] at stepped
      refine (synced_declared_call sized synced (SlotsHeld.of_data_writes memory) (by
        rw [only, shape]
        exact record.dataLens) memory bounds full (signer := some (.checked (authority.signer x))) ?_ stepped)
      rw [show before.stackSp = STACK_MEM_HI - 184 by
        rw [only]
        exact sp]
      refine ⟨?_, by decide⟩
      have signerSmall : (CallSigner.optReserve (some (.checked (authority.signer x) :
          CallSigner (Fin n)))).toNat ≤ 160 := Nat.le_refl (160 : UInt64).toNat
      have frame : (STACK_MEM_HI - 184).toNat + 344 = STACK_MEM_HI.toNat + 160 := by decide
      omega
  have run : signedEntryWith authority h call when_ dupErr owned unsigned ACC_MEM_LO st = .ok () last := by
    unfold signedEntryWith entryPda
    rw [withPrefixTrailing_run n dupErr _ b valid count full]
    unfold runWithSigner runWithPda
    refine (CheckedDispatch.bind_ok checked).trans ?_
    refine (CheckedDispatch.bind_ok clock.run).trans ?_
    exact ran_
  have ran : RanCalling (signedEntryWith authority h call when_ dupErr owned unsigned) c ms sg ix d.progId
      (commitIx c ms sg last) last.cpiCalls :=
    ⟨st, last, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, policy, unlinked, run, rfl, rfl⟩
  obtain ⟨count', v', new', -, -, -, read', computed', -, called, -, others, -⟩ :=
    ran_signed_with h safe bound sized bounds ran apart room fits
  obtain rfl : v = v' := by
    have both : (h (authority.signer x) c.slot).read.eval x = .ok v' := read'
    rw [show (h (authority.signer x) c.slot).read.eval x = .ok v from read] at both
    exact Except.ok.inj both
  obtain rfl : new = new' := by
    rw [computed] at computed'
    exact Except.ok.inj computed'
  exact ⟨last.cpiCalls, commitIx c ms sg last,
    .ours (cpi := cpi) (linked := linked) (returns := returns) policy signed bounds unlinked (entryIs.trans run) rfl
      (only_logs ▸ kept_.1.endAccepted),
    called, others, last, run, rfl, rfl, only_logs ▸ kept_.1, only_logs ▸ kept_.2⟩

/-- An instruction of `signedEntry` succeeds and is a step of the transaction model. The accounts and data meet the
specs and the address check as they are on the chain, `read` and `compute` succeed, and `apart` says that the handler
writes over no seed. When `when_` holds, the instruction grants what the call passes (`CanCall`, where the checked
address counts as a signer) and the called program accepts this data and these accounts as the handler's writes left
them (`Accepts`). It then made that call and wrote the declared words on every account that was not passed writable to
the callee; when `when_` does not hold it made no call.

`inside` says that a target read from account data lies within it, and `kept` that the handler does not write over it.

For a call with `passed := some max` the called program gets every account after the handler's too (`calledWith`), and
`PassedFits` says what the instruction may name there.

Not covered: the same account passed twice in one call. -/
theorem works_signed {k n : Nat} {len : UInt64} {α β : Type} {authority : PdaGate (Fin n)}
    (h : UInt64 → VerifiedHandlerN k (Fin n) len α β) {call : BoundCpiSpecExt (Fin n) α β}
    {when_ : α → UInt64 → β → Bool} {dupErr : UInt64} {owned : authority.seeds.prog = .program}
    {unsigned : ∀ a slot b, call.signer a slot b = none} (safe : (h c.slot).toUpdateN.Safe)
    (bound : (h c.slot).toUpdateN.Bounded) (sized : WellSized call)
    (d : Deployment)
    {cpi : VerifyCpiHandler} {linked : List (List UInt8)} {returns : ReturnData}
    (policy : CpiPolicyNested d.progId cpi) (unlinked : PinnedUnlinked linked)
    (entryIs : d.entrypoint ACC_MEM_LO (start c ms sg ix d.progId cpi linked returns) =
      signedEntry authority h call when_ dupErr owned unsigned ACC_MEM_LO
        (start c ms sg ix d.progId cpi linked returns))
    (signed : ExtendedSignerOk d.isOffCurve d.userSigns d.pdaSigns sg) (bounds : AgaveTxBounds c ms sg ix)
    (count : n ≤ ms.length) (unique : ((ms.take n).map TxAccMeta.key).Nodup) (long : len.toNat ≤ ix.size)
    {v : α} {new : β}
    (bounded : authority.bounded (trailingInputs c ms sg ix d.progId (prefixIndex n count) n))
    (accepted : authority.matchesPda (trailingInputs c ms sg ix d.progId (prefixIndex n count) n) = true)
    (sat : ∀ p ∈ (h c.slot).specs, p.2.Sat (trailingInputs c ms sg ix d.progId (prefixIndex n count) n) p.1)
    (distinct : ∀ p ∈ (h c.slot).distinct, (trailingInputs c ms sg ix d.progId (prefixIndex n count) n).key p.1 ≠
      (trailingInputs c ms sg ix d.progId (prefixIndex n count) n).key p.2)
    (read : (h c.slot).read.eval (trailingInputs c ms sg ix d.progId (prefixIndex n count) n) = .ok v)
    (computed : ((h c.slot).compute v c.slot).eval = .ok new)
    (can : when_ v c.slot new = true →
      CanCall (trailingInputs c ms sg ix d.progId (prefixIndex n count) n)
        (authority.key.get (trailingInputs c ms sg ix d.progId (prefixIndex n count) n) :: sg)
        (call.target.eval (trailingInputs c ms sg ix d.progId (prefixIndex n count) n)) call v c.slot new)
    (accepts : when_ v c.slot new = true → ∀ c₁, Wrote c c₁ d.progId
        (List.ofFn fun i => ((trailingInputs c ms sg ix d.progId (prefixIndex n count) n).key ((h c.slot).targets i),
          ((h c.slot).fields i v c.slot new).words)) →
      Accepts cpi (call.target.eval (trailingInputs c ms sg ix d.progId (prefixIndex n count) n))
        (call.data v c.slot new).toBytes
        (calledWith (trailingInputs c ms sg ix d.progId (prefixIndex n count) n) call v c.slot new) c₁)
    (apart : ∀ i a slot b, authority.seeds.apartFrom ((h c.slot).targets i)
      (((h c.slot).fields i a slot b).words.map Prod.fst) = true := by seeds_apart)
    (room : STACK_MEM_LO.toNat + call.ixReserve.toNat + call.reserve.toNat + 344 ≤ STACK_MEM_HI.toNat := by decide)
    (inside : call.target.fits (trailingInputs c ms sg ix d.progId (prefixIndex n count) n) := by trivial)
    (kept : ∀ i a slot b, call.target.apartFrom ((h c.slot).targets i)
      (((h c.slot).fields i a slot b).words.map Prod.fst) = true := by seeds_apart)
    (fits : n < 2 ^ 64 := by decide)
    (passed : when_ v c.slot new = true →
      PassedFits (trailingInputs c ms sg ix d.progId (prefixIndex n count) n) call := by
        intro _ _ h
        first | cases h | simp_all) :
    let x := trailingInputs c ms sg ix d.progId (prefixIndex n count) n
    let writes := List.ofFn fun i => (x.key ((h c.slot).targets i), ((h c.slot).fields i v c.slot new).words)
    ∃ calls c', EntryStep d c (.ours ms sg ix calls) c' ∧
      Called x (if when_ v c.slot new then some call else none) v c.slot new calls ∧
      WroteBut c c' d.progId writes (passedTo x (if when_ v c.slot new then some call else none) v c.slot new) ∧
      ∃ post, signedEntry authority h call when_ dupErr owned unsigned ACC_MEM_LO
          (start c ms sg ix d.progId cpi linked returns) = .ok () post ∧
        post.cpiCalls = calls ∧ c' = commitIx c ms sg post ∧ Synced c ms sg post ∧
        SlotsHeld (canonical (ix := ix) (sg := sg) bounds d.progId) post :=
  works_signed_with (fun _ => h) (dupErr := dupErr) (owned := owned) (unsigned := unsigned) (fun _ => safe)
    (fun _ => bound) sized d policy unlinked entryIs signed bounds count unique long rfl bounded accepted sat distinct
    read computed can accepts (fun _ => apart) room inside (fun _ => kept) fits passed

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.Handler."

end Handler
end LeanSVM.Verify
