import LeanSVM.Verify.CallAccepted
import LeanSVM.Verify.CallRecordAccounts
import LeanSVM.Verify.CallStages
import LeanSVM.Verify.CpiPolicyNestedTest
import LeanSVM.Verify.Hygiene

/-!
# One instruction that makes one call

* `entry_calls`: a program calls another one with 9 bytes of data, the instruction succeeds, and its entry in the
  history of transactions carries exactly that call.
* `other_account_kept`: the bytes of an account that the call was not given are the same after it.
* `entry_stages`: the state in which that call was made, and the same run with another model of the called program.
* `after_calls`: the same call made by `BoundCpiSpecExt.toAfter`, as a DSL handler makes it.
* `byHand_records`: a call whose tables the program wrote itself, at addresses of its own choice.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.CallRecordTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.DslBoundCpiExt
open LeanSVM.Verify.CallRecord LeanSVM.Verify.CallAccepted
open LeanSVM.Verify.CpiPolicyNestedTest (progId calleeId tokenKey tokenAccount)

/-- For examples only: SPL Token and System as the model has them, every other program accepts and changes nothing. -/
def othersAccept : VerifyCpiHandler := fun mem inv =>
  if isSplTokenV1Inv mem inv ∨ isSystemProgInv mem inv then defaultCpiHandler mem inv else (0, mem)

theorem othersAccept_allowed (progId : Pubkey) : CpiPolicyNested progId othersAccept := by
  refine ⟨fun mem inv known => ?_, fun mem mem' inv other _ run => ?_⟩
  · have builtin : isSplTokenV1Inv mem inv ∨ isSystemProgInv mem inv :=
      known.elim (fun k => Or.inr k.1) (fun k => Or.inl k.1)
    simp [othersAccept, builtin]
  have builtin : ¬ (isSplTokenV1Inv mem inv ∨ isSystemProgInv mem inv) := fun known => by
    have fails := defaultCpiHandler_unmodelled_fails known other
    have same : othersAccept mem inv = defaultCpiHandler mem inv := by simp [othersAccept, known]
    rw [← same, run] at fails
    exact absurd (show (0 : UInt64) = 1 from fails) (by decide)
  simp only [othersAccept, builtin, ↓reduceIte, Prod.mk.injEq, true_and] at run
  subst run
  exact ⟨fun _ _ => rfl, fun _ _ _ _ _ _ _ => Nat.le_refl _, fun _ _ _ _ => rfl,
    fun _ _ _ notOurs ours _ _ => absurd ours notOurs⟩

def otherKey : Pubkey := ⟨6, 0, 0, 0⟩

def chain : Chain :=
  { accts := fun k =>
      if k = tokenKey then some tokenAccount
      else if k = otherKey then some { tokenAccount with key := otherKey } else none
    keysConsistent := fun _ _ h => by
      split at h
      · cases h
        simp [tokenAccount, *]
      · split at h
        · cases h
          simp [*]
        · cases h }

/-- The passed account, the called program, and an account that the call does not get. -/
def metas : List TxAccMeta :=
  [{ key := tokenKey, isWritable := true }, { key := calleeId, isWritable := false },
    { key := otherKey, isWritable := true }]

theorem bounds : AgaveTxBounds chain metas [] ByteArray.empty := by
  refine ⟨by decide, fun m member => ?_, by decide +kernel⟩
  simp only [metas, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  all_goals decide +kernel

def slots : TxSlotBundle chain metas [] ByteArray.empty progId metas.length where
  hB := bounds
  hLen := Nat.le_refl _
  hNonDup := by decide +kernel

abbrev cursor : Query.Cursor (Fin 3) := Query.slotCursor slots id

def payload : IxBytes := IxBytes.u8 7 (IxBytes.u64 42000 IxBytes.nil)

def passed : BoundEntries (Fin 3) := BoundEntries.cons 0 true false BoundEntries.nil

/-- The whole program: one call. -/
def entry (_ : Ptr) : SolanaM Unit :=
  invokeBoundExt (.const calleeId) 128 16 (slots.slotPtr 1) payload passed none cursor

def before : SvmState := serializeTxWithCpi chain metas [] ByteArray.empty progId othersAccept

theorem fresh : Caller slots before where
  top := Nat.le_refl _
  layout := fun _ _ => rfl
  privileges := rfl
  lens := rfl
  linked := rfl
  baseline := rfl
  allocated := rfl

theorem not_builtin (mem : UInt64 → UInt8) (inv : CpiInvocation) (h : memReadPubkey mem inv.progKeyPtr = calleeId) :
    othersAccept mem inv = (0, mem) := by
  have word : memReadU64 mem inv.progKeyPtr = 1 := congrArg Pubkey.w0 h
  have spl : ¬ isSplTokenV1Inv mem inv := fun known => absurd (word.symm.trans known.1) (by decide)
  have sys : ¬ isSystemProgInv mem inv := fun known => by
    unfold isSystemProgInv memIsZero32 at known
    simp only [beq_iff_eq, word, UInt64.or_eq_zero_iff] at known
    exact absurd known.1.1.1 (by decide)
  simp [othersAccept, spl, sys]

theorem passed_key : accKey before (slots.slotPtr 0) = tokenKey :=
  (fresh.slot (i := (⟨0, by decide⟩ : Fin metas.length)) rfl).1

theorem program_key : accKey before (slots.slotPtr 1) = calleeId :=
  (fresh.slot (i := (⟨1, by decide⟩ : Fin metas.length)) rfl).1

theorem window (i : Nat) (h : i < metas.length) : AccWindow (slots.slotPtr i) :=
  (fresh.slot (i := ⟨i, h⟩) rfl).2.2.2

theorem allowed : ∀ e ∈ passed.list, Granted slots (id e.1) e.2.1 e.2.2 := fun e member => by
  cases List.mem_singleton.mp member
  exact ⟨rfl, by decide +kernel, fun _ => ⟨by decide, by decide +kernel⟩, fun h => by cases h⟩

theorem entry_succeeds : ∃ post, entry ACC_MEM_LO before = .ok () post := by
  refine call_accepted (b := slots) (idx := id) (j := (⟨1, by decide⟩ : Fin metas.length)) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) fresh rfl program_key not_builtin (by decide) allowed

theorem headers : ∀ e ∈ passed.list, ACC_MEM_LO.toNat ≤ (cursor.slot e.1).toNat ∧ (cursor.slot e.1).toNat + 88 +
    (before.readU64 (cursor.slot e.1 + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 := by
  simp only [passed, BoundEntries.cons, BoundEntries.nil, List.mem_singleton, forall_eq]
  decide +kernel

/-- The instruction succeeds, and the history says which call it made: the program, the one account with its flags,
    and the 9 bytes. -/
theorem entry_calls : ∃ c' call,
    EntryStep (Deployment.anyone progId entry (fun _ => False) (fun _ => False)) chain
      (.ours metas [] ByteArray.empty [call]) c' ∧
    call.Is calleeId [(tokenKey, true, false)] [7, 16, 164, 0, 0, 0, 0, 0, 0] := by
  obtain ⟨post, run⟩ := entry_succeeds
  obtain ⟨call, recorded, is⟩ := call_recorded (by decide) (by decide) (by decide) (by decide)
    ⟨by decide, by decide⟩ (fun e member => by
      have := headers e member
      omega) ⟨by decide +kernel, by decide +kernel⟩ run
  have key : accKey before (cursor.slot 0) = tokenKey := passed_key
  have data : payload.toBytes = [7, 16, 164, 0, 0, 0, 0, 0, 0] := by decide
  simp only [passed, BoundEntries.cons, BoundEntries.nil, List.map_cons, List.map_nil, key, data] at is
  refine ⟨_, call, .ours (linked := []) (returns := fun _ _ => none) (othersAccept_allowed progId)
    (fun _ member => absurd member List.not_mem_nil) bounds (by
      unfold PinnedUnlinked
      decide) run recorded (EndAccepted.of_step (by decide +kernel) run), is⟩

/-- The account that was not passed keeps its data, whatever the called program does. -/
theorem other_account_kept {post : SvmState} (run : entry ACC_MEM_LO before = .ok () post) (n : Fin 165) :
    post.mem (AccountView.dataPtr (slots.slotPtr 2) + UInt64.ofNat n) =
      before.mem (AccountView.dataPtr (slots.slotPtr 2) + UInt64.ofNat n) := by
  refine call_keeps (by decide) (by decide) (by decide) (by decide) ⟨by decide, by decide⟩ headers
    ⟨by decide +kernel, by decide +kernel⟩ run ?_ ?_
  · revert n
    decide +kernel
  · simp only [OffAccounts, passed, BoundEntries.cons, BoundEntries.nil, List.mem_singleton, forall_eq]
    revert n
    decide +kernel

/-- The states inside the same call. Any program model under which the call itself succeeds from `u` gives a run of the
    whole program. -/
theorem entry_stages {post : SvmState} (run : entry ACC_MEM_LO before = .ok () post) : ∃ u call,
    CpiStep call 0 u post ∧ memReadPubkey u.mem (call.inv u).progKeyPtr = calleeId ∧
    ∀ cpi linked post', CpiStep call 0 (LinkedCpiAuto.swapCpi cpi linked u) post' →
      entry ACC_MEM_LO (LinkedCpiAuto.swapCpi cpi linked before) = .ok () post' := by
  obtain ⟨m, u, call, S⟩ := CallStages.stages (by decide) (by decide) (by decide) (by decide)
    ⟨by decide, by decide⟩ (fun e member => by
      have := headers e member
      omega) run
  have sp : m.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [S.sp]
    decide
  refine ⟨u, call, S.signed.run, ?_, fun cpi linked post' step => S.resume cpi linked _ post' step⟩
  exact (S.wire.programKey_window (window 1 (by decide)) sp).trans
    ((readPubkey_eq_of_memEqRange (by decide +kernel) fun x inside => S.above x
      (Nat.le_trans (by decide +kernel) inside.1)).trans program_key)

/-! ### The call of a DSL handler -/

def spec : BoundCpiSpecExt (Fin 3) Unit Unit :=
  .unsigned (.const calleeId) 1 128 16 (fun _ _ _ => payload) (fun _ _ _ => passed)

/-- A handler that has read the clock and written nothing, at the place of its call. -/
def atCall : SvmState := { before with stackSp := STACK_MEM_HI - 40 }

theorem after_calls : ∃ post call, spec.toAfter () 0 () cursor atCall = .ok () post ∧ post.cpiCalls = [call] ∧
    call.Is calleeId [(tokenKey, true, false)] [7, 16, 164, 0, 0, 0, 0, 0, 0] := by
  have still : Caller slots atCall :=
    ⟨by decide, fresh.layout, fresh.privileges, fresh.lens, fresh.linked, fresh.baseline, fresh.allocated⟩
  have key : accKey atCall (slots.slotPtr 1) = calleeId :=
    (still.slot (i := (⟨1, by decide⟩ : Fin metas.length)) rfl).1
  obtain ⟨post, run⟩ : ∃ post, spec.toAfter () 0 () cursor atCall = .ok () post := call_accepted (b := slots)
    (idx := id) (target := .const calleeId) (reserve := 128)
    (ixReserve := 16) (ix := payload) (entries := passed) (err := Err.incorrectProgramId)
    (j := (⟨1, by decide⟩ : Fin metas.length)) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) still rfl key not_builtin (by decide)
    allowed
  have low : atCall.stackSp = STACK_MEM_HI - 40 := rfl
  have same : MemStackOr slots.sPre atCall (TxCommitFrame.dirtyData slots []) := fun x _ =>
    show before.mem x = slots.sPre.mem x from rfl
  obtain ⟨call, recorded, is⟩ := call_of_after (spec := spec) (a := ()) (slot := 0) (r := ()) (b := slots) (idx := id)
    (dirty := []) (fun _ => rfl) (by decide) (by decide) (by decide) (by decide) (by decide) same low run
  have data : payload.toBytes = [7, 16, 164, 0, 0, 0, 0, 0, 0] := by decide
  exact ⟨post, call, run, recorded, data ▸ is⟩

/-! ### Tables at addresses of our own choice -/

def lo : Ptr := STACK_MEM_HI - 512

/-- The account table in front, then a gap, the list of accounts, and the header of the call last. -/
def layout : CpiBufLayout :=
  { ixPtr := lo + 400, metasPtr := lo + 200, infosPtr := lo, entries := [(slots.slotPtr 0, 1, 0)],
    views := [slots.slotPtr 0, slots.slotPtr 1] }

def reserved : SvmState := { before with stackSp := lo }

/-- Writes the tables, then calls without data. -/
def byHand : SolanaM UInt64 := do
  marshalLayout .infosFirst layout (slots.slotPtr 1) ⟨lo + 480, 0⟩
  sysInvokeSignedC layout.ixPtr layout.infosPtr 2 0 0

def succeeds : Bool :=
  match byHand reserved with
  | .ok rc _ => rc == 0
  | .err _ _ => false

theorem byHand_succeeds : ∃ post, byHand reserved = .ok 0 post := by
  have yes : succeeds = true := by decide +kernel
  unfold succeeds at yes
  split at yes
  · rename_i post run
    exact ⟨post, beq_iff_eq.mp yes ▸ run⟩
  · cases yes

theorem byHand_records : ∃ post call, byHand reserved = .ok 0 post ∧ post.cpiCalls = [call] ∧
    call.Is calleeId [(tokenKey, true, false)] [] := by
  obtain ⟨post, run⟩ := byHand_succeeds
  obtain ⟨⟨⟩, u, write, step⟩ := (bind_ok_iff ..).mp run
  have fit : layout.Fits lo STACK_MEM_HI := by
    constructor
    all_goals decide
  have scratch : CpiScratchFrame lo STACK_MEM_HI before reserved :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, rfl⟩
  have windows : ∀ a ∈ layout.views, AccWindow a := List.forall_mem_cons.mpr
    ⟨window 0 (by decide), List.forall_mem_cons.mpr ⟨window 1 (by decide), fun _ none => by cases none⟩⟩
  have liveProgram : STACK_MEM_HI.toNat ≤ (AccountView.keyPtr (slots.slotPtr 1)).toNat ∧
      (AccountView.keyPtr (slots.slotPtr 1)).toNat + 32 ≤ 2 ^ 64 := by decide +kernel
  have liveEntry : STACK_MEM_HI.toNat ≤ (slots.slotPtr 0).toNat ∧ (slots.slotPtr 0).toNat + 40 ≤ 2 ^ 64 := by
    decide +kernel
  obtain ⟨call, recorded, is, -⟩ := recorded_of_tables (data := []) fit scratch (Nat.le_refl _) windows write step rfl
    liveProgram (List.forall_mem_cons.mpr ⟨liveEntry, fun _ none => by cases none⟩)
  have named : (layout.entries.map fun e => (accKey before e.1, e.2.1 != 0, e.2.2 != 0)) = [(tokenKey, true, false)] :=
    congrArg (fun key => [(key, true, false)]) passed_key
  rw [named, program_key] at is
  exact ⟨post, call, run, recorded, is⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CallRecord."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CallAccepted."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CallStages."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CallRecordTest."

end LeanSVM.Verify.CallRecordTest
