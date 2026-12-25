import LeanSVM.Verify.SignedHandlerForm
import LeanSVM.Verify.TransactionHandler
import LeanSVM.Verify.DslPdaSignerRun

/-!
# What an instruction behind an address check did (`lean-svm#137`)

For `Handler.entryPda check h`. Each theorem says what its counterpart for `Handler.entry` says, and that the address
check passed. The handler ran with `check.signer x`, so the bump that it got is `check.bump x`.

- `ran_pda_no_call`: `after` does nothing. For a record at its address that stores the bump.
- `ran_pda_call`: `after` is one declared call, or none.
- `ran_pda`: any `after`, for a proof about a new kind of `after`. `ran_pda_from` is the same from any state.
-/
set_option autoImplicit false

namespace LeanSVM.Verify
open LeanSVM LeanSVM.Verify ConstructiveChainAuto HandlerContract TxForward TxCommitFrame
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.CallRecord
open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslStageRunKit

namespace Handler

variable {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- The part before the handler: the check passed, and `h` ran with its signer from a state `w` in which the accounts
are as the transaction gave them. -/
theorem entryPda_checked {k n : Nat} {len : UInt64} {α β : Type} {check : PdaGate (Fin n)}
    (h : PdaSigner (Fin n) → UInt64 → Handler k (Fin n) len α β) {dupErr : UInt64}
    {owned : check.seeds.prog = .program} {st post : SvmState} (bounds : AgaveTxBounds c ms sg ix)
    (same : st.mem = (serializeTx c ms sg ix pid).mem) (stack : st.stackSp = STACK_MEM_HI) (now : st.slot = c.slot)
    (run : entryPda check h dupErr owned ACC_MEM_LO st = .ok () post) (fits : n < 2 ^ 64 := by decide) :
    ∃ count : n ≤ ms.length,
      let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
      ∃ (b : TxSlotBundle c ms sg ix pid ms.length) (w : SvmState),
        b = canonical bounds pid ∧ ((ms.take n).map TxAccMeta.key).Nodup ∧
        (∀ i, b.nonDup (prefixIndex n count i) = true) ∧
        (∀ j : Fin ms.length, ((txAccSpecs c ms sg)[j.val]'((txAccSpecs_length c ms sg).symm ▸ j.isLt)).isDup = false →
          b.nonDup j = true ∧ b.acct j = c.acctOrEmpty (ms[j.val]).key) ∧
        check.bounded x ∧ check.matchesPda x = true ∧ MemStackOr b.sPre w (fun _ => False) ∧
        w.stackSp = STACK_MEM_HI - 184 ∧ w.slot = c.slot ∧ w.callerProgramId = st.callerProgramId ∧
        w.cpiHandler = st.cpiHandler ∧ SameRecord st w ∧
        (h (check.signer x) c.slot).run (pure c.slot) (trailingCursor b (prefixIndex n count) n) w = .ok () post ∧
        w.unixTimestamp = st.unixTimestamp := by
  obtain ⟨count, distinct⟩ := StrictInput.Prefix.of_ok dupErr bounds same fits run
  let b := distinct.slots
  have valid : ValidSerializedInput st ACC_MEM_LO b.specs (UInt64.ofNat ix.size) := by
    have v := validSerializedInput_of_mem_eq same (serializeTx_valid_input_of_bounds c ms sg ix pid bounds)
    rwa [TxSlotBundle.specs]
  let idx := prefixIndex n count
  have full : ∀ j : Fin n, b.nonDup (idx j) = true := fun j => distinct.full _ j.isLt
  let x := trailingInputs c ms sg ix pid idx n
  have clean : MemStackOr b.sPre st (fun _ => False) := fun a _ => congrFun same a
  have decodes : Query.Decodes 0 x (trailingCursor b idx n) st :=
    decodeTrailing b idx full clean (Nat.zero_le _) n count
  unfold entryPda at run
  rw [withPrefixTrailing_run n dupErr _ b valid count full] at run
  have hi : st.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [stack]
    exact Nat.le_refl _
  have bounded : check.bounded x := Classical.byContradiction fun out => by
    cases (runWithSigner_oob_rejects check _ owned decodes out).symm.trans run
  obtain ⟨accepted, s1, checked, run, frame1, meta1, sp1⟩ := runWithSigner_ok_elim check _ owned decodes bounded
    (by
      rw [stack]
      decide) (by
      rw [stack]
      decide) (check.ptrsAbove_slots b idx full hi _ _ bounded) run
  rw [stack] at sp1
  obtain ⟨slot, w, time, run⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp run
  obtain ⟨slot', w', forward, is, -⟩ := fwd_getClockSlot s1 (by
    unfold MathSpecs.StackRoom
    rw [sp1]
    decide) (by
    rw [sp1]
    decide)
  cases forward.run.symm.trans time
  obtain rfl : slot = c.slot := is.trans (meta1.1.trans now)
  have shape := getClockSlot_frame time
  have record := check.quiet _ _ _ _ checked
  refine ⟨count, b, w, rfl, distinct.unique, full,
    fun j nodup => ⟨by simp only [b, canonical, nodup, Bool.not_false], rfl⟩, bounded, accepted,
    fun a ha => (forward.mem a ha).trans ((frame1 a ha).trans (clean a ha)), ?_, ?_, ?_, ?_,
    record.trans ?_, run, ?_⟩
  · rw [shape]
    change s1.stackSp - 40 = _
    rw [sp1]
    decide
  · rw [shape]
    exact meta1.1.trans now
  · rw [shape]
    exact meta1.2.2.2.2.1
  · rw [shape]
    exact meta1.2.2.2.2.2
  · rw [shape]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [shape]
    exact meta1.2.1

/-- A successful `entryPda` got at least the `len` bytes of instruction data that `h` declares. This also covers
`signedEntry` and `signedEntryWith`, which are `entryPda` by `rfl`. -/
theorem entryPda_long {k n : Nat} {len : UInt64} {α β : Type} {check : PdaGate (Fin n)}
    {h : PdaSigner (Fin n) → UInt64 → Handler k (Fin n) len α β} {dupErr : UInt64}
    {owned : check.seeds.prog = .program} {calls : List CpiCall} (bounds : AgaveTxBounds c ms sg ix)
    (success : RanCalling (entryPda check h dupErr owned) c ms sg ix pid c' calls) (fits : n < 2 ^ 64 := by decide) :
    len.toNat ≤ ix.size := by
  obtain ⟨_, _, same, stack, now, _, _, _, _, _, _, _, _, run, _, _⟩ := success
  obtain ⟨_, b, _, _, _, _, _, _, _, _, _, _, _, _, _, run, _⟩ := entryPda_checked h bounds same stack now run fits
  unfold Handler.run at run
  obtain ⟨_, _, enough, _⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp run
  have le := of_decide_eq_true ((require_ok_iff ..).mp enough).1
  rw [ge_iff_le, UInt64.le_iff_toNat_le] at le
  exact b.ixSlice_len_toNat ▸ le

/-- `ran_from` for a handler behind an address check. `after` starts 144 bytes lower on the stack than without it. -/
theorem ran_pda_from {k n : Nat} {len : UInt64} {α β : Type} {check : PdaGate (Fin n)}
    (h : PdaSigner (Fin n) → UInt64 → Handler k (Fin n) len α β) {dupErr : UInt64}
    {owned : check.seeds.prog = .program} (safe : ∀ signer, (h signer c.slot).toUpdateN.Safe)
    (bound : ∀ signer, (h signer c.slot).toUpdateN.Bounded) {st post : SvmState} (bounds : AgaveTxBounds c ms sg ix)
    (same : st.mem = (serializeTx c ms sg ix pid).mem) (stack : st.stackSp = STACK_MEM_HI) (now : st.slot = c.slot)
    (none : st.cpiCalls = [])
    (run : entryPda check h dupErr owned ACC_MEM_LO st = .ok () post) (fits : n < 2 ^ 64 := by decide) :
    ∃ count : n ≤ ms.length,
      let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
      let g := h (check.signer x) c.slot
      ∃ (v : α) (new : β) (b : TxSlotBundle c ms sg ix pid ms.length) (before done : SvmState),
        len.toNat ≤ ix.size ∧ Saw x c ms sg ix pid ∧ check.matchesPda x = true ∧ (∀ p ∈ g.specs, p.2.Sat x p.1) ∧
        g.read.eval x = .ok v ∧ (g.compute v c.slot).eval = .ok new ∧
        (∀ i j, i ≠ j → x.key (g.targets i) ≠ x.key (g.targets j)) ∧
        (∀ i, b.nonDup (prefixIndex n count i) = true ∧ b.key (prefixIndex n count i) = x.key i) ∧
        MemStackOr b.sPre before (dirtyData b (slotsListN k fun i => prefixIndex n count (g.targets i))) ∧
        before.stackSp = STACK_MEM_HI - 184 ∧ before.slot = c.slot ∧ before.rent = st.rent ∧ before.cpiCalls = [] ∧
        before.cpiHandler = st.cpiHandler ∧ before.linkedCalleeProgs = st.linkedCalleeProgs ∧
        before.callerProgramId = st.callerProgramId ∧ before.callerSlotPrivileges = st.callerSlotPrivileges ∧
        before.callerSlotOrigDataLens = st.callerSlotOrigDataLens ∧
        (∀ j : Fin ms.length, ((txAccSpecs c ms sg)[j.val]'((txAccSpecs_length c ms sg).symm ▸ j.isLt)).isDup = false →
          b.nonDup j = true ∧ b.acct j = c.acctOrEmpty (ms[j.val]).key) ∧
        Wrote c (commitIx c ms sg before) pid
          (List.ofFn fun i => (x.key (g.targets i), (g.fields i v c.slot new).words)) ∧
        g.after v c.slot new (trailingCursor b (prefixIndex n count) n) before = .ok () done ∧
        (∀ q, (commitIx c ms sg post).accts q = (commitIx c ms sg done).accts q) ∧ post.cpiCalls = done.cpiCalls ∧
        before.sysvars = st.sysvars := by
  obtain ⟨count, b, w, _, _, full, slots, _, accepted, fresh, sp, slot, caller, handler, record, run, unix⟩ :=
    entryPda_checked h bounds same stack now run fits
  obtain ⟨v, new, before, done, long, saw, sat, read, computed, ne, _, _, only, memory, wrote, stepped, agree, made,
    _⟩ :=
    ran_parsed _ (safe _) (bound _) b count full fresh run
  refine ⟨count, v, new, b, before, done, long, saw, accepted, sat, read, computed, ne, fun i => ⟨full i, rfl⟩, memory,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, slots, wrote, stepped, agree, made, by
      rw [only]
      simp only [SvmState.sysvars, slot, ← now, unix, record.rent]⟩
  · rw [only]
    exact sp
  · rw [only]
    exact slot
  · rw [only]
    exact record.rent
  · rw [only]
    exact record.calls.trans none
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

/-- `ran` for a handler behind an address check, for proving a new kind of `after`. -/
theorem ran_pda {k n : Nat} {len : UInt64} {α β : Type} {check : PdaGate (Fin n)}
    (h : PdaSigner (Fin n) → UInt64 → Handler k (Fin n) len α β) {dupErr : UInt64}
    {owned : check.seeds.prog = .program} (safe : ∀ signer, (h signer c.slot).toUpdateN.Safe)
    (bound : ∀ signer, (h signer c.slot).toUpdateN.Bounded) {calls : List CpiCall} (bounds : AgaveTxBounds c ms sg ix)
    (success : RanCalling (entryPda check h dupErr owned) c ms sg ix pid c' calls)
    (fits : n < 2 ^ 64 := by decide) :
    ∃ count : n ≤ ms.length,
      let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
      let g := h (check.signer x) c.slot
      ∃ (v : α) (new : β) (b : TxSlotBundle c ms sg ix pid ms.length) (before done : SvmState),
        Saw x c ms sg ix pid ∧ check.matchesPda x = true ∧ (∀ p ∈ g.specs, p.2.Sat x p.1) ∧
        g.read.eval x = .ok v ∧ (g.compute v c.slot).eval = .ok new ∧
        (∀ i j, i ≠ j → x.key (g.targets i) ≠ x.key (g.targets j)) ∧
        (∀ i, b.nonDup (prefixIndex n count i) = true ∧ b.key (prefixIndex n count i) = x.key i) ∧
        MemStackOr b.sPre before (dirtyData b (slotsListN k fun i => prefixIndex n count (g.targets i))) ∧
        before.stackSp = STACK_MEM_HI - 184 ∧ before.slot = c.slot ∧ before.rent = c.rent ∧ before.cpiCalls = [] ∧
        CpiPolicyNested pid before.cpiHandler ∧ PinnedUnlinked before.linkedCalleeProgs ∧
        before.callerProgramId = pubkeyToBytes pid ∧ before.callerSlotPrivileges = b.sPre.callerSlotPrivileges ∧
        before.callerSlotOrigDataLens = b.sPre.callerSlotOrigDataLens ∧
        (∀ j : Fin ms.length, ((txAccSpecs c ms sg)[j.val]'((txAccSpecs_length c ms sg).symm ▸ j.isLt)).isDup = false →
          b.nonDup j = true ∧ b.acct j = c.acctOrEmpty (ms[j.val]).key) ∧
        Wrote c (commitIx c ms sg before) pid
          (List.ofFn fun i => (x.key (g.targets i), (g.fields i v c.slot new).words)) ∧
        g.after v c.slot new (trailingCursor b (prefixIndex n count) n) before = .ok () done ∧
        (∀ q, c'.accts q = (commitIx c ms sg done).accts q) ∧ c'.slot = c.slot ∧ calls = done.cpiCalls ∧
        before.sysvars = c.sysvars := by
  obtain ⟨st, post, same, stack, now, unix, none, caller, privileges, lens, rent, policy, unlinked, run, rfl,
    recorded⟩ := success
  obtain ⟨count, v, new, b, before, done, -, saw, accepted, sat, read, computed, ne, at_, memory, low, slot, rent',
    silent, handler, linked, by_, passed, lens', slots, wrote, stepped, agree, made, sys⟩ :=
    ran_pda_from h safe bound bounds same stack now none run fits
  exact ⟨count, v, new, b, before, done, saw, accepted, sat, read, computed, ne, at_, memory, low, slot,
    rent'.trans rent, silent, handler ▸ policy, linked ▸ unlinked, by_.trans caller, passed.trans privileges,
    lens'.trans lens, slots, wrote, stepped, agree, rfl, recorded.symm.trans made,
    sys.trans (by simp only [SvmState.sysvars, Chain.sysvars, now, unix, rent])⟩

/-- What a successful instruction behind an address check did, for a handler that makes no call: the account of `check`
is at the address of its seeds, and `h` with the found bump read and wrote what it declares. -/
theorem ran_pda_no_call {k n : Nat} {len : UInt64} {α β : Type} {check : PdaGate (Fin n)}
    (h : PdaSigner (Fin n) → UInt64 → Handler k (Fin n) len α β) {dupErr : UInt64}
    {owned : check.seeds.prog = .program} (safe : ∀ signer, (h signer c.slot).toUpdateN.Safe)
    (bound : ∀ signer, (h signer c.slot).toUpdateN.Bounded)
    (quiet : ∀ signer v new p, (h signer c.slot).after v c.slot new p = Pure.pure ()) {calls : List CpiCall}
    (bounds : AgaveTxBounds c ms sg ix)
    (success : RanCalling (entryPda check h dupErr owned) c ms sg ix pid c' calls)
    (fits : n < 2 ^ 64 := by decide) :
    ∃ count : n ≤ ms.length,
      let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
      let g := h (check.signer x) c.slot
      ∃ (v : α) (new : β), Saw x c ms sg ix pid ∧ check.matchesPda x = true ∧ (∀ p ∈ g.specs, p.2.Sat x p.1) ∧
        g.read.eval x = .ok v ∧ (g.compute v c.slot).eval = .ok new ∧
        (∀ i j, i ≠ j → x.key (g.targets i) ≠ x.key (g.targets j)) ∧ calls = [] ∧
        Wrote c c' pid (List.ofFn fun i => (x.key (g.targets i), (g.fields i v c.slot new).words)) := by
  obtain ⟨count, v, new, b, before, done, saw, accepted, sat, read, computed, ne, _, _, _, _, _, silent, _, _, _, _, _,
    _, wrote, stepped, agree, slotKept, made, -⟩ := ran_pda h safe bound bounds success fits
  rw [quiet] at stepped
  cases stepped
  refine ⟨count, v, new, saw, accepted, sat, read, computed, ne, made.trans silent, wrote.owned,
    fun p listed a get => (agree _).trans (wrote.written p listed a get),
    fun q a get out => (agree _).trans (wrote.kept q a get out), fun q out => ?_, slotKept, success.sysvars⟩
  refine Eq.trans ?_ (wrote.others q out)
  unfold Chain.acctOrEmpty
  rw [agree q]

private theorem optReserve_le {ι : Type} (signer : Option (PdaSpecN ι)) :
    (PdaSpecN.optReserve signer).toNat ≤ 88 := by
  cases signer with
  | none => exact Nat.zero_le _
  | some pda =>
    simp only [PdaSpecN.optReserve, PdaSpecN.reserve]
    split
    all_goals decide

/-- `ran_call` for a handler behind an address check: `after` is `spec`, made only when `when_` holds. For a call that
is signed for the checked account use `signedEntry` and `ran_signed`. -/
theorem ran_pda_call {k n : Nat} {len : UInt64} {α β : Type} {check : PdaGate (Fin n)}
    (h : PdaSigner (Fin n) → UInt64 → Handler k (Fin n) len α β) {dupErr : UInt64}
    {owned : check.seeds.prog = .program} (safe : ∀ signer, (h signer c.slot).toUpdateN.Safe)
    (bound : ∀ signer, (h signer c.slot).toUpdateN.Bounded) {spec : BoundCpiSpecExt (Fin n) α β}
    {when_ : α → UInt64 → β → Bool} (sized : WellSized spec)
    (declared : ∀ signer a slot new p,
      (h signer c.slot).after a slot new p = if when_ a slot new then spec.toAfter a slot new p else Pure.pure ())
    {calls : List CpiCall} (bounds : AgaveTxBounds c ms sg ix)
    (success : RanCalling (entryPda check h dupErr owned) c ms sg ix pid c' calls)
    (room : STACK_MEM_LO.toNat + spec.ixReserve.toNat + spec.reserve.toNat + 272 ≤ STACK_MEM_HI.toNat := by decide)
    (fits : n < 2 ^ 64 := by decide) :
    ∃ count : n ≤ ms.length,
      let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
      let g := h (check.signer x) c.slot
      ∃ (v : α) (new : β), Saw x c ms sg ix pid ∧ check.matchesPda x = true ∧ (∀ p ∈ g.specs, p.2.Sat x p.1) ∧
        g.read.eval x = .ok v ∧ (g.compute v c.slot).eval = .ok new ∧
        (∀ i j, i ≠ j → x.key (g.targets i) ≠ x.key (g.targets j)) ∧
        Called x (if when_ v c.slot new then some spec else none) v c.slot new calls ∧
        WroteBut c c' pid (List.ofFn fun i => (x.key (g.targets i), (g.fields i v c.slot new).words))
          (passedTo x (if when_ v c.slot new then some spec else none) v c.slot new) ∧
        (when_ v c.slot new = true → ∀ key, spec.target = .const key → x.key spec.progSlot = key) := by
  obtain ⟨count, v, new, b, before, done, saw, accepted, sat, read, computed, ne, at_, memory, low, _, _, silent, _, _,
    _, _, _, _, wrote, stepped, agree, slotKept, made, -⟩ := ran_pda h safe bound bounds success fits
  refine ⟨count, v, new, saw, accepted, sat, read, computed, ne, ?_⟩
  rw [declared] at stepped
  split at stepped
  · next yes =>
    simp only [yes, ↓reduceIte]
    rw [made]
    have small := optReserve_le (spec.signer v c.slot new)
    have top : (STACK_MEM_HI - 184).toNat = STACK_MEM_HI.toNat - 184 := by decide
    obtain ⟨called, others, declared⟩ := called_from spec sized.ixAligned sized.aligned (sized.ixFits v c.slot new)
      (sized.sized v c.slot new) (fun max is => sized.passedFits max is v c.slot new) b count (fun i => (at_ i).1)
      (by
        rw [low, CallSigner.optReserve_ofSeeds, top]
        exact ⟨by omega, by omega⟩) memory bounds wrote silent agree slotKept stepped
    exact ⟨called, others, fun _ => declared.1⟩
  · next no =>
    cases stepped
    have off : when_ v c.slot new = false := by simpa using no
    simp only [off, Bool.false_eq_true, ↓reduceIte, Called, passedTo]
    exact ⟨by rw [made, silent], WroteBut.of_agree wrote (fun q _ => agree q) slotKept, fun yes => nomatch yes⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.Handler."

end Handler
end LeanSVM.Verify
