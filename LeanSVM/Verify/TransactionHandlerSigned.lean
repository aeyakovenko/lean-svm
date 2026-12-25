import LeanSVM.Verify.TransactionHandlerPda
import LeanSVM.Verify.DslPdaSignerRun

/-!
# What an instruction with a signed call did (`lean-svm#137`)

`Handler.ran_signed` is `Handler.ran_call` for `Handler.signedEntry`. It says in addition that the address check passed,
and that the call has no signer other than those of the transaction and the checked account.
-/
set_option autoImplicit false

namespace LeanSVM.Verify
open LeanSVM LeanSVM.Verify ConstructiveChainAuto HandlerContract TxForward TxCommitFrame
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.CallRecord
open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.DslPdaExt
open LeanSVM.Verify.DslStageRunKit

namespace Handler

variable {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- The signed call reads only the declared accounts, so the accounts after them make no difference to it. -/
theorem toAfterSigned_trailing {ι α β : Type} (spec : BoundCpiSpecExt ι α β) (signer : PdaSigner ι) (a : α)
    (slot : UInt64) (new : β) (p : Query.Cursor ι) (rest : Query.Trailing)
    (plain : spec.passed = none) :
    spec.toAfterSigned signer a slot new { p with rest := rest } = spec.toAfterSigned signer a slot new p := by
  simp only [BoundCpiSpecExt.toAfterSigned, plain]
  unfold invokeBoundExt
  have body : ∀ (ixBuf ixLen : UInt64) (groups count : Ptr) (q : Query.Cursor ι),
      (stackAlloc spec.reserve >>= fun buf =>
        let infos := buf + (spec.entries a slot new).infosOff
        (spec.entries a slot new).emitInfos q infos ((spec.entries a slot new).emitMetas q (buf + 40) (
          CPI.writeInstruction buf (AccountView.keyPtr (p.slot spec.progSlot)) (buf + 40)
            (spec.entries a slot new).num ixBuf ixLen >>= fun _ =>
          sysInvokeSignedC buf infos (spec.entries a slot new).num groups count >>= fun rc =>
          SolanaM.require (rc == 0) rc))) =
      invokeSigned spec.reserve (p.slot spec.progSlot) ⟨ixBuf, ixLen⟩
        (toMetaEntries q (spec.entries a slot new).list) (toAccountViews q (spec.entries a slot new).list)
        groups count := fun ixBuf ixLen groups count q => invokeBody_eq_invokeSigned _ _ _ _ _ _ _ _
  simp only [body]
  rfl

/-- Proves that a handler writes over no seed, when the offsets it writes are constants. -/
macro "seeds_apart" : tactic =>
  `(tactic| (
    refine fun i _ _ _ => ?_
    revert i
    repeat' first
      | exact fun i => Fin.elim0 i
      | refine Fin.forall_fin_succ.mpr ⟨?_, ?_⟩
      | rfl))

/-- `signed_from` for `signedEntryWith`: the handler is `h` with the signer of the check. -/
theorem signed_from_with {k n : Nat} {len : UInt64} {α β : Type} {authority : PdaGate (Fin n)}
    (h : PdaSigner (Fin n) → UInt64 → VerifiedHandlerN k (Fin n) len α β) {call : BoundCpiSpecExt (Fin n) α β}
    {when_ : α → UInt64 → β → Bool} {dupErr : UInt64} {owned : authority.seeds.prog = .program}
    {unsigned : ∀ a slot b, call.signer a slot b = none} (safe : ∀ signer, (h signer c.slot).toUpdateN.Safe)
    (bound : ∀ signer, (h signer c.slot).toUpdateN.Bounded) {st post : SvmState} (bounds : AgaveTxBounds c ms sg ix)
    (same : st.mem = (serializeTx c ms sg ix pid).mem) (stack : st.stackSp = STACK_MEM_HI) (now : st.slot = c.slot)
    (none : st.cpiCalls = [])
    (run : signedEntryWith authority h call when_ dupErr owned unsigned ACC_MEM_LO st = .ok () post)
    (fits : n < 2 ^ 64 := by decide) :
    ∃ count : n ≤ ms.length,
      let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
      ∃ (v : α) (new : β) (b : TxSlotBundle c ms sg ix pid ms.length) (w before done : SvmState),
        b = canonical bounds pid ∧ ((ms.take n).map TxAccMeta.key).Nodup ∧
        (∀ j, b.nonDup (prefixIndex n count j) = true) ∧ authority.bounded x ∧ authority.matchesPda x = true ∧
        Saw x c ms sg ix pid ∧ (∀ p ∈ (h (authority.signer x) c.slot).specs, p.2.Sat x p.1) ∧
          (h (authority.signer x) c.slot).read.eval x = .ok v ∧
        ((h (authority.signer x) c.slot).compute v c.slot).eval = .ok new ∧
        (∀ i j, i ≠ j → x.key ((h (authority.signer x) c.slot).targets i) ≠ x.key ((h
          (authority.signer x) c.slot).targets j)) ∧
        (∀ i, Contract.Fits (x.acct ((h (authority.signer x) c.slot).targets i)).data.size ((h
          (authority.signer x) c.slot).fields i v c.slot new).words) ∧
        before = writeWordsN k (fun i => b.dataPtr (prefixIndex n count ((h (authority.signer x) c.slot).targets i)))
          (fun i => ((h (authority.signer x) c.slot).fields i v c.slot new).words) w ∧
        MemStackOr b.sPre w (fun _ => False) ∧
        MemStackOr b.sPre before (dirtyData b (slotsListN k fun i => prefixIndex n count ((h
          (authority.signer x) c.slot).targets i))) ∧
        before.stackSp = STACK_MEM_HI - 184 ∧ before.cpiCalls = [] ∧ before.cpiHandler = st.cpiHandler ∧
        before.linkedCalleeProgs = st.linkedCalleeProgs ∧
        before.callerProgramId = st.callerProgramId ∧ before.callerSlotPrivileges = st.callerSlotPrivileges ∧
        before.callerSlotOrigDataLens = st.callerSlotOrigDataLens ∧
        (∀ i, x.writable ((h (authority.signer x) c.slot).targets i) = true) ∧
        Wrote c (commitIx c ms sg before) pid
          (List.ofFn fun i => (x.key ((h (authority.signer x) c.slot).targets i), ((h
            (authority.signer x) c.slot).fields i v c.slot new).words)) ∧
        (if when_ v c.slot new then
            call.toAfterSigned (authority.signer x) v c.slot new (trailingCursor b (prefixIndex n count) n)
          else Pure.pure ()) before = .ok () done ∧
        (∀ q, (commitIx c ms sg post).accts q = (commitIx c ms sg done).accts q) ∧ post.cpiCalls = done.cpiCalls ∧
        before.sysvars = st.sysvars := by
  unfold signedEntryWith at run
  obtain ⟨count, b, w, is, unique, full, _, bounded, accepted, fresh, sp, slot, caller, handler, record, run, unix⟩ :=
    entryPda_checked (fun signer now => { h signer now with
      after := fun a slot b p => if when_ a slot b then call.toAfterSigned signer a slot b p else pure () })
      bounds same stack now run fits
  obtain ⟨v, new, before, done, -, saw, sat, read, computed, ne, fit, stores, only, memory, wrote, stepped, agree,
    made, writes_, -⟩ :=
    ran_parsed _ (safe _) (bound _) b count full fresh run
  have silent : before.cpiCalls = [] := by
    rw [only]
    exact record.calls.trans none
  refine ⟨count, v, new, b, w, before, done, is, unique, full, bounded, accepted, saw, sat, read, computed,
    ne, fit, stores, fresh, memory, ?_, silent, ?_, ?_, ?_, ?_, ?_, writes_, wrote, stepped, agree, made, by
      rw [only]
      simp only [SvmState.sysvars, slot, ← now, unix, record.rent]⟩
  · rw [only]
    exact sp
  · rw [only]
    exact handler
  · rw [only]
    exact record.linked
  · rw [only]
    exact caller
  · rw [only]
    exact record.privileges
  · rw [only]
    exact record.dataLens

/-- `ran_signed`'s run up to `after`, from any state `st` that holds the serialized instruction, whatever its call
handler does. `w` is the state in which the address check and the clock read leave the handler, `before` the state in
which `after` starts and `done` the state it leaves. -/
theorem signed_from {k n : Nat} {len : UInt64} {α β : Type} {authority : PdaGate (Fin n)}
    (h : UInt64 → VerifiedHandlerN k (Fin n) len α β) {call : BoundCpiSpecExt (Fin n) α β}
    {when_ : α → UInt64 → β → Bool} {dupErr : UInt64} {owned : authority.seeds.prog = .program}
    {unsigned : ∀ a slot b, call.signer a slot b = none} (safe : (h c.slot).toUpdateN.Safe)
    (bound : (h c.slot).toUpdateN.Bounded) {st post : SvmState} (bounds : AgaveTxBounds c ms sg ix)
    (same : st.mem = (serializeTx c ms sg ix pid).mem) (stack : st.stackSp = STACK_MEM_HI) (now : st.slot = c.slot)
    (none : st.cpiCalls = [])
    (run : signedEntry authority h call when_ dupErr owned unsigned ACC_MEM_LO st = .ok () post)
    (fits : n < 2 ^ 64 := by decide) :
    ∃ count : n ≤ ms.length,
      let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
      ∃ (v : α) (new : β) (b : TxSlotBundle c ms sg ix pid ms.length) (w before done : SvmState),
        b = canonical bounds pid ∧ ((ms.take n).map TxAccMeta.key).Nodup ∧
        (∀ j, b.nonDup (prefixIndex n count j) = true) ∧ authority.bounded x ∧ authority.matchesPda x = true ∧
        Saw x c ms sg ix pid ∧ (∀ p ∈ (h c.slot).specs, p.2.Sat x p.1) ∧ (h c.slot).read.eval x = .ok v ∧
        ((h c.slot).compute v c.slot).eval = .ok new ∧
        (∀ i j, i ≠ j → x.key ((h c.slot).targets i) ≠ x.key ((h c.slot).targets j)) ∧
        (∀ i, Contract.Fits (x.acct ((h c.slot).targets i)).data.size ((h c.slot).fields i v c.slot new).words) ∧
        before = writeWordsN k (fun i => b.dataPtr (prefixIndex n count ((h c.slot).targets i)))
          (fun i => ((h c.slot).fields i v c.slot new).words) w ∧
        MemStackOr b.sPre w (fun _ => False) ∧
        MemStackOr b.sPre before (dirtyData b (slotsListN k fun i => prefixIndex n count ((h c.slot).targets i))) ∧
        before.stackSp = STACK_MEM_HI - 184 ∧ before.cpiCalls = [] ∧ before.cpiHandler = st.cpiHandler ∧
        before.linkedCalleeProgs = st.linkedCalleeProgs ∧
        before.callerProgramId = st.callerProgramId ∧ before.callerSlotPrivileges = st.callerSlotPrivileges ∧
        before.callerSlotOrigDataLens = st.callerSlotOrigDataLens ∧
        (∀ i, x.writable ((h c.slot).targets i) = true) ∧
        Wrote c (commitIx c ms sg before) pid
          (List.ofFn fun i => (x.key ((h c.slot).targets i), ((h c.slot).fields i v c.slot new).words)) ∧
        (if when_ v c.slot new then
            call.toAfterSigned (authority.signer x) v c.slot new (trailingCursor b (prefixIndex n count) n)
          else Pure.pure ()) before = .ok () done ∧
        (∀ q, (commitIx c ms sg post).accts q = (commitIx c ms sg done).accts q) ∧ post.cpiCalls = done.cpiCalls ∧
        before.sysvars = st.sysvars :=
  signed_from_with (fun _ => h) (dupErr := dupErr) (owned := owned) (unsigned := unsigned) (fun _ => safe)
    (fun _ => bound) bounds same stack now none run fits

/-- `ran_signed` for `signedEntryWith`: the handler is `h` with the signer of the check. -/
theorem ran_signed_with {k n : Nat} {len : UInt64} {α β : Type} {authority : PdaGate (Fin n)}
    (h : PdaSigner (Fin n) → UInt64 → VerifiedHandlerN k (Fin n) len α β) {call : BoundCpiSpecExt (Fin n) α β}
    {when_ : α → UInt64 → β → Bool} {dupErr : UInt64} {owned : authority.seeds.prog = .program}
    {unsigned : ∀ a slot b, call.signer a slot b = none} (safe : ∀ signer, (h signer c.slot).toUpdateN.Safe)
    (bound : ∀ signer, (h signer c.slot).toUpdateN.Bounded) (sized : WellSized call)
    {calls : List CpiCall} (bounds : AgaveTxBounds c ms sg ix)
    (success : RanCalling (signedEntryWith authority h call when_ dupErr owned unsigned) c ms sg ix pid c'
      calls)
    (apart : ∀ signer i a slot b, authority.seeds.apartFrom ((h signer c.slot).targets i)
      (((h signer c.slot).fields i a slot b).words.map Prod.fst) = true := by
      intro _
      seeds_apart)
    (room : STACK_MEM_LO.toNat + call.ixReserve.toNat + call.reserve.toNat + 344 ≤ STACK_MEM_HI.toNat := by decide)
    (fits : n < 2 ^ 64 := by decide) :
    ∃ count : n ≤ ms.length,
      let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
      ∃ (v : α) (new : β), Saw x c ms sg ix pid ∧ authority.matchesPda x = true ∧
        (∀ p ∈ (h (authority.signer x) c.slot).specs, p.2.Sat x p.1) ∧
        (h (authority.signer x) c.slot).read.eval x = .ok v ∧ ((h
          (authority.signer x) c.slot).compute v c.slot).eval = .ok new ∧
        (∀ i j, i ≠ j → x.key ((h (authority.signer x) c.slot).targets i) ≠ x.key ((h
          (authority.signer x) c.slot).targets j)) ∧
        Called x (if when_ v c.slot new then some call else none) v c.slot new calls ∧
        (∀ made ∈ calls, ∀ key writable, made.hasAccount key writable true → key ∈ sg ∨ key = authority.key.get x) ∧
        WroteBut c c' pid
          (List.ofFn fun i => (x.key ((h (authority.signer x) c.slot).targets i), ((h
            (authority.signer x) c.slot).fields i v c.slot new).words))
          (passedTo x (if when_ v c.slot new then some call else none) v c.slot new) ∧
        (when_ v c.slot new = true → ∀ key, call.target = .const key → x.key call.progSlot = key) ∧
        (when_ v c.slot new = true → PassedFits x call) := by
  obtain ⟨st, post, same, stack, now, -, none, callerIs, privilegesAre, lensAre, -, -, -, run, rfl, recorded⟩ := success
  obtain ⟨count, v, new, b, w, before, done, is, unique, full, bounded, accepted, saw, sat, read, computed, ne,
    fit, stores, fresh, memory, low, silent, -, -, caller, privileges, lens, -, wrote, stepped, agree, made, -⟩ :=
    signed_from_with h (dupErr := dupErr) (owned := owned) (unsigned := unsigned) safe bound bounds same stack now none
      run fits
  refine ⟨count, v, new, saw, accepted, sat, read, computed, ne, ?_⟩
  let idx := prefixIndex n count
  let x := trailingInputs c ms sg ix pid idx n
  have after : calls = done.cpiCalls := recorded.symm.trans made
  split at stepped
  · next yes =>
    unfold BoundCpiSpecExt.toAfterSigned at stepped
    have at_ : STACK_MEM_LO.toNat + call.ixReserve.toNat + 160 + call.reserve.toNat ≤ before.stackSp.toNat ∧
        before.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
      have top : (STACK_MEM_HI - 184).toNat = STACK_MEM_HI.toNat - 184 := by decide
      rw [low, top]
      exact ⟨by omega, by omega⟩
    obtain ⟨called, others, declared, further⟩ := called_from
      (signer := some (.checked (authority.signer x))) call sized.ixAligned sized.aligned (sized.ixFits v c.slot new)
      (sized.sized v c.slot new) (fun max is => sized.passedFits max is v c.slot new) b count full at_ memory bounds
      wrote silent agree rfl stepped
    simp only [yes, ↓reduceIte]
    rw [after]
    refine ⟨called, fun one listed key writable signs => ?_, others, fun _ => declared, fun _ => further⟩
    obtain ⟨sent, single, is⟩ := called
    rw [single, List.mem_singleton] at listed
    subst listed
    unfold CpiCall.hasAccount at signs
    rw [is.2.1] at signs
    have declaredEntry : (key, writable, true) ∈ (call.entries v c.slot new).list.map fun e => (x.key e.1, e.2) := by
      obtain ⟨⟨k', flags⟩, named, eq⟩ := List.mem_map.mp signs
      obtain ⟨key', rfl⟩ := Prod.mk.inj eq
      obtain rfl := pubkeyToBytes_injective key'
      unfold calledWith at named
      split at named
      · exact named
      · rcases List.mem_append.mp named with first | later
        · exact first
        · obtain ⟨_, -, no⟩ := List.mem_map.mp later
          cases no
    obtain ⟨⟨i, flags⟩, entry, eq⟩ := List.mem_map.mp declaredEntry
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    have inputsFit : authority.seeds.fits (Query.inputs c ms sg ix pid idx) := (authority.fits bounded).1
    have seeds : authority.seeds.flatBytes (midInputs b idx before) = authority.seeds.flatBytes x := by
      rw [stores, authority.seeds.flatBytes_writeWordsN b idx (fun _ _ => prefixIndex_injective) full inputsFit k
        (h (authority.signer x) c.slot).targets _ w fit fun i => apart
          (authority.signer x) i v c.slot new, midInputs_clean b idx full fresh]
      rfl
    cases passing : call.passed with
    | none =>
      simp only [passing] at stepped
      have ran : invokeBoundExt call.target call.reserve call.ixReserve ((Query.slotCursor b idx).slot call.progSlot)
          (call.data v c.slot new) (call.entries v c.slot new) (some (.checked (authority.signer x)))
          (Query.slotCursor b idx) call.err before = .ok () done :=
        (congrFun (invoke_trailing call.target call.reserve call.ixReserve _ (call.data v c.slot new)
          (call.entries v c.slot new) _ (Query.slotCursor b idx) ⟨b.slotPtr n, UInt64.ofNat (ms.length - n)⟩
          call.err) before).symm.trans stepped
      exact signs_checked authority b idx full inputsFit accepted owned rfl memory (caller.trans callerIs)
        (privileges.trans privilegesAre) (lens.trans lensAre) seeds sized.ixAligned (sized.ixFits v c.slot new)
        sized.aligned (sized.sized v c.slot new) at_ ran entry
    | some max =>
      simp only [passing] at stepped
      have lenOk : ms.length < 2 ^ 64 := by
        have := bounds.1
        omega
      obtain ⟨-, dups, sent, w', u, low', kept, wire, signed, -, -, -, bytes, -, checked, -⟩ :=
        PassedCall.invokeBoundPassed_tables (dirty := slotsListN k fun i => idx ((h
          (authority.signer x) c.slot).targets i))
          (signer := some (.checked (authority.signer x))) full lenOk
          sized.ixAligned (sized.ixFits v c.slot new) sized.aligned (sized.passedFits max passing v c.slot new) at_
          memory stepped
      obtain ⟨s1, s2, fresh1, s1sp, written, one', below, same', pid', priv', lens'⟩ :=
        checked (authority.signer x) rfl
      have sp1 : s1.stackSp.toNat = before.stackSp.toNat - call.ixReserve.toNat := by
        rw [s1sp]
        exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
      have framed : MemStackOr b.sPre w' (dirtyData b (slotsListN k fun i => idx ((h
        (authority.signer x) c.slot).targets i))) :=
        fun y outside =>
          (kept y (Nat.le_trans at_.2 (Nat.le_of_not_lt fun small => outside (Or.inl small)))).trans
            (memory y outside)
      have small : (call.data v c.slot new).byteLen < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (sized.ixFits v c.slot new) call.ixReserve.toNat_lt
      have member : (idx i, writable, true) ∈ PassedCall.allEntries idx n (call.entries v c.slot new) :=
        List.mem_append_left _ (List.mem_map.mpr ⟨_, entry, rfl⟩)
      exact signs_checked_tables authority (PassedCall.every b) idx (fun i => PassedCall.every_full (full i))
        (s := before) inputsFit accepted owned rfl (PassedCall.every_frame memory) (caller.trans callerIs)
        (privileges.trans privilegesAre) (lens.trans lensAre) seeds
        (fun e listed => PassedCall.every_all (fun j => full j) dups e listed) small wire signed bytes fresh1
        ⟨by rw [sp1]; omega, by rw [sp1]; omega⟩ written one' below same' (PassedCall.every_frame framed) pid' priv'
        lens' member
  · next no =>
    cases stepped
    have off : when_ v c.slot new = false := by simpa using no
    have none : calls = [] := after.trans silent
    subst none
    simp only [off, Bool.false_eq_true, ↓reduceIte, Called, passedTo]
    exact ⟨trivial, fun _ listed => (List.not_mem_nil listed).elim, WroteBut.of_agree wrote (fun q _ => agree q) rfl,
      fun yes => (nomatch yes), fun yes => (nomatch yes)⟩

/-- What a successful instruction of `signedEntry` did.
- `authority` passed its address check. For a `PdaCheck` this is the one address of its seeds
  (`PdaCheck.matchesPda_iff`), for a stored bump a valid address of the seeds (`PdaCheck.storedBump_says`).
- The checks, reads and writes are those of `h`.
- The call was made if `when_` holds, and then it is the only one. Every signer in it signed the transaction or is
  `authority`. If `when_` does not hold there was no call, and the address was checked all the same.
- Accounts that were neither written nor passed writable to the call are unchanged.
- If the call was made and `call.target` is a fixed program, the program account passed is that one.

`apart`: the handler does not write over a seed of `authority`. The call signs with the seeds as they are after the
writes. The last three conditions are found automatically for a handler with constant offsets. -/
theorem ran_signed {k n : Nat} {len : UInt64} {α β : Type} {authority : PdaGate (Fin n)}
    (h : UInt64 → VerifiedHandlerN k (Fin n) len α β) {call : BoundCpiSpecExt (Fin n) α β}
    {when_ : α → UInt64 → β → Bool} {dupErr : UInt64} {owned : authority.seeds.prog = .program}
    {unsigned : ∀ a slot b, call.signer a slot b = none} (safe : (h c.slot).toUpdateN.Safe)
    (bound : (h c.slot).toUpdateN.Bounded) (sized : WellSized call)
    {calls : List CpiCall} (bounds : AgaveTxBounds c ms sg ix)
    (success : RanCalling (signedEntry authority h call when_ dupErr owned unsigned) c ms sg ix pid c'
      calls)
    (apart : ∀ i a slot b, authority.seeds.apartFrom ((h c.slot).targets i)
      (((h c.slot).fields i a slot b).words.map Prod.fst) = true := by seeds_apart)
    (room : STACK_MEM_LO.toNat + call.ixReserve.toNat + call.reserve.toNat + 344 ≤ STACK_MEM_HI.toNat := by decide)
    (fits : n < 2 ^ 64 := by decide) :
    ∃ count : n ≤ ms.length,
      let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
      ∃ (v : α) (new : β), Saw x c ms sg ix pid ∧ authority.matchesPda x = true ∧
        (∀ p ∈ (h c.slot).specs, p.2.Sat x p.1) ∧
        (h c.slot).read.eval x = .ok v ∧ ((h c.slot).compute v c.slot).eval = .ok new ∧
        (∀ i j, i ≠ j → x.key ((h c.slot).targets i) ≠ x.key ((h c.slot).targets j)) ∧
        Called x (if when_ v c.slot new then some call else none) v c.slot new calls ∧
        (∀ made ∈ calls, ∀ key writable, made.hasAccount key writable true → key ∈ sg ∨ key = authority.key.get x) ∧
        WroteBut c c' pid
          (List.ofFn fun i => (x.key ((h c.slot).targets i), ((h c.slot).fields i v c.slot new).words))
          (passedTo x (if when_ v c.slot new then some call else none) v c.slot new) ∧
        (when_ v c.slot new = true → ∀ key, call.target = .const key → x.key call.progSlot = key) ∧
        (when_ v c.slot new = true → PassedFits x call) :=
  ran_signed_with (fun _ => h) (dupErr := dupErr) (owned := owned) (unsigned := unsigned) (fun _ => safe)
    (fun _ => bound) sized bounds success (fun _ => apart) room fits

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.Handler."

end Handler
end LeanSVM.Verify
