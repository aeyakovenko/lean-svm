import LeanSVM.Verify.PassedCall

/-!
# A declared call leaves the runtime's own tables alone

`call_keeps_bytes` asks which programs are linked in the state in which the call is made. That
state has the list the handler had before the call, because `done` has it too (`linked_invokeBoundExt`,
`linked_invokeBoundPassed`) and the call itself does not change it (`linked_of_step`). The same holds of the data
lengths of the start of the instruction, with which the runtime finds the accounts of the caller
(`lens_invokeBoundExt`, `lens_invokeBoundPassed`, `lens_of_step`).
-/
set_option autoImplicit false

namespace LeanSVM.Verify.CallLinked
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslBoundCpiExt
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.DslCpiBind LeanSVM.Verify.DslCpiEffect LeanSVM.Verify.PassedCall

/-- `m` leaves the list of linked programs alone. -/
def KeepsLinked {α : Type} (m : SolanaM α) : Prop :=
  ∀ s v t, m s = .ok v t → t.linkedCalleeProgs = s.linkedCalleeProgs

/-- `m` leaves the list of linked programs and the data lengths of the start alone. -/
def KeepsTables {α : Type} (m : SolanaM α) : Prop :=
  ∀ s v t, m s = .ok v t →
    t.linkedCalleeProgs = s.linkedCalleeProgs ∧ t.callerSlots = s.callerSlots

private theorem tables_of_step {call : CpiCallArgs} {u t : SvmState} (step : CpiStep call 0 u t) :
    t.linkedCalleeProgs = u.linkedCalleeProgs ∧ t.callerSlots = u.callerSlots := by
  unfold CpiStep sysInvokeSignedC at step
  split at step
  · cases step
  dsimp only at step
  split at step
  · cases step
  split at step
  · cases step
  split at step
  · cases step
  split at step
  · cases step
  split at step
  · cases step
  split at step
  · cases step
  cases step
  exact ⟨rfl, rfl⟩

theorem linked_of_step {call : CpiCallArgs} {u t : SvmState} (step : CpiStep call 0 u t) :
    t.linkedCalleeProgs = u.linkedCalleeProgs :=
  (tables_of_step step).1

theorem lens_of_step {call : CpiCallArgs} {u t : SvmState} (step : CpiStep call 0 u t) :
    t.callerSlots = u.callerSlots :=
  (tables_of_step step).2

namespace KeepsTables

theorem pure {α : Type} (a : α) : KeepsTables (Pure.pure a : SolanaM α) := fun _ _ _ run => by
  cases run
  exact ⟨rfl, rfl⟩

theorem bind {α β : Type} {m : SolanaM α} {k : α → SolanaM β} (hm : KeepsTables m)
    (hk : ∀ a, KeepsTables (k a)) : KeepsTables (m >>= k) := fun _ _ _ run => by
  obtain ⟨a, _, first, rest⟩ := (bind_ok_iff ..).mp run
  have later := hk a _ _ _ rest
  have before := hm _ _ _ first
  exact ⟨later.1.trans before.1, later.2.trans before.2⟩

theorem stack (n : UInt64) : KeepsTables (stackAlloc n) := fun _ _ _ run => by
  obtain ⟨_, rfl⟩ := (stackAlloc_ok_iff ..).mp run
  exact ⟨rfl, rfl⟩

theorem metas (p : Ptr) (es : List MetaEntry) : KeepsTables (writeMetasList p es) := by
  induction es generalizing p with
  | nil => exact pure ()
  | cons e es ih =>
    exact bind (fun _ _ _ run => by
      cases (writeMeta_ok run).2
      exact ⟨rfl, rfl⟩) fun _ => ih (p + 16)

theorem infos (p : Ptr) (views : List AccountView) : KeepsTables (writeInfosList p views) := by
  induction views generalizing p with
  | nil => exact pure ()
  | cons a views ih =>
    exact bind (fun _ _ _ run => by
      cases run
      exact ⟨rfl, rfl⟩) fun _ => ih (p + 56)

theorem writeMeta (p : Ptr) (acc : AccountView) (w g : UInt8) : KeepsTables (CPI.writeMeta p acc w g) :=
    fun _ _ _ run => by
  have stores := (writeMeta_ok run).2
  unfold storeU64 rawStoreU64 storeU8 rawStoreU8 at stores
  cases stores
  exact ⟨rfl, rfl⟩

theorem writeInfo (p : Ptr) (acc : AccountView) : KeepsTables (CPI.writeAccountInfo p acc) := fun _ _ _ run => by
  unfold CPI.writeAccountInfo AccountView.dataLen rawLoadU64 rawLoadU8 storeU64 rawStoreU64 storeU8 rawStoreU8 at run
  cases run
  exact ⟨rfl, rfl⟩

theorem instruction (a b c d e f : UInt64) : KeepsTables (CPI.writeInstruction a b c d e f) := fun _ _ _ run => by
  cases run
  exact ⟨rfl, rfl⟩

theorem store8 (p off : UInt64) (v : UInt8) : KeepsTables (storeU8 p off v) := fun _ _ _ run => by
  cases run
  exact ⟨rfl, rfl⟩

theorem store32 (p off : UInt64) (v : UInt32) : KeepsTables (storeU32 p off v) := fun _ _ _ run => by
  cases run
  exact ⟨rfl, rfl⟩

theorem store64 (p off v : UInt64) : KeepsTables (storeU64 p off v) := fun _ _ _ run => by
  cases run
  exact ⟨rfl, rfl⟩

/-- The call, and the check that it returned 0. -/
theorem call (args : CpiCallArgs) : KeepsTables (sysInvokeSignedC args.ixPtr args.infosPtr args.infosLen args.seedsPtr
    args.seedsLen >>= fun rc => SolanaM.require (rc == 0) rc) := fun _ _ _ run =>
  tables_of_step (call := args) (cpi_require_rc0_elim (err := id) run)

theorem data (ix : IxBytes) (buf off : UInt64) {done : SolanaM Unit} (rest : KeepsTables done) :
    KeepsTables (ix.emit buf off done) := by
  rw [ix.valid]
  induction ix.atoms generalizing off with
  | nil => exact rest
  | cons x xs ih =>
    unfold writeIxAtoms
    refine bind ?_ fun _ => ih _
    intro _ _ _ run
    cases x
    all_goals
      cases run
      exact ⟨rfl, rfl⟩

theorem signer {ι : Type} (signer : CallSigner ι) (p : Query.Cursor ι) : KeepsTables (signer.write p) := by
  cases signer with
  | seeds pda =>
    change KeepsTables (pda.write p)
    unfold PdaSpecN.write
    split
    all_goals
      refine bind (stack _) fun _ => fun _ _ _ run => ?_
      cases run
      exact ⟨rfl, rfl⟩
  | checked signer =>
    have table (seeds : DslPdaExt.PdaSeeds ι) (bumpPtr : Ptr → Ptr) (bump : UInt8) :
        KeepsTables (seeds.writeTable p bumpPtr bump) :=
      bind (stack _) fun _ => bind (store64 _ _ _) fun _ => bind (store64 _ _ _) fun _ => bind (store64 _ _ _) fun _ =>
        bind (store64 _ _ _) fun _ => bind (store64 _ _ _) fun _ => bind (store64 _ _ _) fun _ =>
        bind (store64 _ _ _) fun _ => bind (store64 _ _ _) fun _ => bind (store64 _ _ _) fun _ =>
        bind (store64 _ _ _) fun _ => bind (store32 _ _ _) fun _ => bind (store8 _ _ _) fun _ =>
        bind (store64 _ _ _) fun _ => bind (store64 _ _ _) fun _ => bind (store64 _ _ _) fun _ => pure _
    exact bind (table _ _ _) fun _ => bind (stack _) fun _ => bind (store64 _ _ _) fun _ =>
      bind (store64 _ _ _) fun _ => pure _

theorem passInfos (cur : AccountView) (at_ : Ptr) (i n : UInt64) : KeepsTables (passInfos cur at_ i n) := by
  fun_induction DslBoundCpiExt.passInfos cur at_ i n with
  | case1 cur i _ _ ih =>
    exact bind (fun _ _ _ run => by
      rw [((AccountView.requireNonDup_ok_iff ..).mp run).2]
      exact ⟨rfl, rfl⟩) fun _ =>
      bind (fun _ _ _ run => by
        cases run
        exact ⟨rfl, rfl⟩) fun _ => bind (fun _ _ _ run => by
      rw [((nextCursor_ok_iff ..).mp run).1]
      exact ⟨rfl, rfl⟩) fun next => ih next
  | case2 => exact pure ()
  | case3 => exact pure ()

theorem passMetas (cur : AccountView) (at_ : Ptr) (i n : UInt64) : KeepsTables (passMetas cur at_ i n) := by
  fun_induction DslBoundCpiExt.passMetas cur at_ i n with
  | case1 cur i _ _ ih =>
    exact bind (fun _ _ _ run => by
      cases run
      exact ⟨rfl, rfl⟩) fun _ => bind (fun _ _ _ run => by
      rw [((nextCursor_ok_iff ..).mp run).1]
      exact ⟨rfl, rfl⟩) fun next => ih next
  | case2 => exact pure ()
  | case3 => exact pure ()

theorem prefill (at_ : Ptr) (acc : AccountView) {done : SolanaM Unit} (rest : KeepsTables done) (k : Nat) :
    KeepsTables (prefill at_ acc k done) := by
  induction k with
  | zero => exact rest
  | succ k ih =>
    exact bind (fun _ _ _ run => by
      cases run
      exact ⟨rfl, rfl⟩) fun _ => ih

end KeepsTables

open KeepsTables in
theorem tables_invokeSigned (reserve : UInt64) (program : AccountView) (ix : ByteSlice) (entries : List MetaEntry)
    (views : List AccountView) (groups count : Ptr) :
    KeepsTables (invokeSigned reserve program ix entries views groups count) :=
  bind (stack _) fun buf => bind (bind (infos _ _) fun _ => bind (metas _ _) fun _ => instruction _ _ _ _ _ _)
    fun _ => call (callArgs buf entries views groups count)

open KeepsTables in
theorem tables_invokeBoundExt {ι : Type} (target : TargetKey ι) (reserve ixReserve : UInt64)
    (program : AccountView)
    (ix : IxBytes) (entries : BoundEntries ι) (signed : Option (CallSigner ι)) (p : Query.Cursor ι) (err : UInt64) :
    KeepsTables (invokeBoundExt target reserve ixReserve program ix entries signed p err) := by
  have body (ixBuf groups count : UInt64) := invokeBody_eq_invokeSigned reserve program ixBuf ix.len entries
    groups count p ▸ tables_invokeSigned reserve program ⟨ixBuf, ix.len⟩ (toMetaEntries p entries.list)
      (toAccountViews p entries.list) groups count
  refine bind (fun _ _ _ run => ?_) fun _ => bind (stack _) fun ixBuf => data _ _ _ ?_
  · rw [((requireProgTarget_ok_iff ..).mp run).1]
    exact ⟨rfl, rfl⟩
  · cases signed with
    | none => exact body ixBuf 0 0
    | some pda => exact bind (signer pda p) fun groups => body ixBuf groups 1

open KeepsTables in
theorem tables_invokeBoundPassed {ι : Type} (target : TargetKey ι) (reserve ixReserve : UInt64)
    (program : AccountView) (ix : IxBytes) (entries : BoundEntries ι) (signed : Option (CallSigner ι))
    (p : Query.Cursor ι) (max : Nat) (err : UInt64) :
    KeepsTables (invokeBoundPassed target reserve ixReserve program ix entries signed p max err) := by
  refine bind (fun _ _ _ run => ?_) fun _ => bind (fun _ _ _ run => ?_) fun _ => bind (stack _) fun ixBuf =>
    data _ _ _ ?_
  · rw [((requireProgTarget_ok_iff ..).mp run).1]
    exact ⟨rfl, rfl⟩
  · rw [((require_ok_iff ..).mp run).2]
    exact ⟨rfl, rfl⟩
  have body (groups count : Ptr) : KeepsTables (stackAlloc reserve >>= fun buf =>
      let infos := buf + entries.infosOff + UInt64.ofNat (16 * max)
      let num := entries.num + p.rest.count
      DslBoundCpiExt.prefill (infos + entries.num * 56) program max (
        entries.emitInfos p infos (
          DslBoundCpiExt.passInfos p.rest.start (infos + entries.num * 56) 0 p.rest.count >>= fun _ =>
          entries.emitMetas p (buf + 40) (
            DslBoundCpiExt.passMetas p.rest.start (buf + entries.infosOff) 0 p.rest.count >>= fun _ =>
            CPI.writeInstruction buf (AccountView.keyPtr program) (buf + 40) num ixBuf ix.len >>= fun _ =>
            sysInvokeSignedC buf infos num groups count >>= fun rc =>
            SolanaM.require (rc == 0) rc)))) := by
    refine bind (stack _) fun buf => prefill _ _ ?_ _
    rw [entries.infosValid, entries.metasValid]
    exact bind (infos _ _) fun _ => bind (passInfos _ _ _ _) fun _ => bind (metas _ _) fun _ =>
      bind (passMetas _ _ _ _) fun _ => bind (instruction _ _ _ _ _ _) fun _ =>
      call ⟨buf, buf + entries.infosOff + UInt64.ofNat (16 * max), entries.num + p.rest.count, groups, count⟩
  cases signed with
  | none => exact body 0 0
  | some pda => exact bind (signer pda p) fun groups => body groups 1

theorem tables_systemTransfer (sysProg fromAcc toAcc : AccountView) (lamports : UInt64) :
    KeepsTables (CPI.systemTransfer sysProg fromAcc toAcc lamports) := by
  unfold CPI.systemTransfer
  exact (KeepsTables.stack _).bind fun buf => (KeepsTables.store32 _ _ _).bind fun _ =>
    (KeepsTables.store64 _ _ _).bind fun _ => (KeepsTables.writeMeta _ _ _ _).bind fun _ =>
    (KeepsTables.writeMeta _ _ _ _).bind fun _ => (KeepsTables.writeInfo _ _).bind fun _ =>
    (KeepsTables.writeInfo _ _).bind fun _ => (KeepsTables.instruction _ _ _ _ _ _).bind fun _ =>
    KeepsTables.call ⟨buf, buf + 72, 2, 0, 0⟩

theorem linked_invokeBoundExt {ι : Type} (target : TargetKey ι) (reserve ixReserve : UInt64) (program : AccountView)
    (ix : IxBytes) (entries : BoundEntries ι) (signed : Option (CallSigner ι)) (p : Query.Cursor ι) (err : UInt64) :
    KeepsLinked (invokeBoundExt target reserve ixReserve program ix entries signed p err) := fun s v t run =>
  (tables_invokeBoundExt target reserve ixReserve program ix entries signed p err s v t run).1

theorem lens_invokeBoundExt {ι : Type} (target : TargetKey ι) (reserve ixReserve : UInt64) (program : AccountView)
    (ix : IxBytes) (entries : BoundEntries ι) (signed : Option (CallSigner ι)) (p : Query.Cursor ι) (err : UInt64)
    {s t : SvmState} (run : invokeBoundExt target reserve ixReserve program ix entries signed p err s = .ok () t) :
    t.callerSlots = s.callerSlots :=
  (tables_invokeBoundExt target reserve ixReserve program ix entries signed p err s () t run).2

theorem linked_invokeBoundPassed {ι : Type} (target : TargetKey ι) (reserve ixReserve : UInt64)
    (program : AccountView) (ix : IxBytes) (entries : BoundEntries ι) (signed : Option (CallSigner ι))
    (p : Query.Cursor ι) (max : Nat) (err : UInt64) :
    KeepsLinked (invokeBoundPassed target reserve ixReserve program ix entries signed p max err) := fun s v t run =>
  (tables_invokeBoundPassed target reserve ixReserve program ix entries signed p max err s v t run).1

theorem lens_invokeBoundPassed {ι : Type} (target : TargetKey ι) (reserve ixReserve : UInt64)
    (program : AccountView) (ix : IxBytes) (entries : BoundEntries ι) (signed : Option (CallSigner ι))
    (p : Query.Cursor ι) (max : Nat) (err : UInt64)
    {s t : SvmState} (run : invokeBoundPassed target reserve ixReserve program ix entries signed p max err s =
      .ok () t) :
    t.callerSlots = s.callerSlots :=
  (tables_invokeBoundPassed target reserve ixReserve program ix entries signed p max err s () t run).2

end LeanSVM.Verify.CallLinked
