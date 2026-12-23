import LeanSVM.Verify.DslPassedTest
import LeanSVM.Verify.TransactionHandlerCall
import LeanSVM.Verify.PromiseWords

/-!
`Handler.works_call` for a call that passes accounts on (`lean-svm#216`): the handler of `DslPassedTest` succeeds with
no account after its four, and with sixteen, the most a call may pass. It does not succeed with seventeen, or when
one of the accounts after the four is one of the four again.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslPassedWorksTest

open LeanSVM LeanSVM.Verify ConstructiveChainAuto TxForward HandlerContract
open LeanSVM.Verify.Query LeanSVM.Verify.CallRecord LeanSVM.Verify.DslBoundCpiExt
open LeanSVM.Verify.VerifiedHandler (prefixIndex)
open LeanSVM.Verify.DslPassedTest

private def programId : Pubkey := ⟨1, 0, 0, 0⟩
private def calleeId : Pubkey := ⟨99, 0, 0, 0⟩
private def recordKey : Pubkey := ⟨10, 0, 0, 0⟩
private def authorityKey : Pubkey := ⟨11, 0, 0, 0⟩
private def destinationKey : Pubkey := ⟨12, 0, 0, 0⟩

/-- What the called program does: it accepts every call of its own and changes nothing. -/
def callee : VerifyCpiHandler := fun mem inv =>
  if memReadBytes mem inv.progKeyPtr 32 = pubkeyToBytes calleeId then (0, mem) else defaultCpiHandler mem inv

private theorem word (mem : UInt64 → UInt8) (p : UInt64) (same : memReadBytes mem p 32 = pubkeyToBytes calleeId) :
    memReadU64 mem p = 99 ∧ memReadU64 mem (p + 8) = 0 ∧ memReadU64 mem (p + 16) = 0 ∧
      memReadU64 mem (p + 24) = 0 := by
  rw [memReadBytes_32_eq_pubkeyToBytes_mem] at same
  have key := pubkeyToBytes_injective same
  exact ⟨congrArg Pubkey.w0 key, congrArg Pubkey.w1 key, congrArg Pubkey.w2 key, congrArg Pubkey.w3 key⟩

theorem callee_policy (pid : Pubkey) : CpiPolicyNested pid callee := by
  refine ⟨fun mem inv known => ?_, fun mem mem' inv other self run => ?_⟩
  · refine ite_eq_right fun accepted => ?_
    obtain ⟨w0, w1, w2, w3⟩ := word mem _ accepted
    rcases known with ⟨system, -⟩ | ⟨spl, -⟩
    · have zero : memIsZero32 mem inv.progKeyPtr = true := system
      simp only [memIsZero32, w0, w1, w2, w3] at zero
      exact absurd zero (by decide)
    · exact absurd (spl.1.symm.trans w0) (by decide)
  unfold callee at run
  split at run
  · cases run
    exact ⟨fun _ _ => rfl, fun _ _ _ _ _ _ _ => Nat.le_refl _, fun _ _ _ _ => rfl,
      fun _ _ _ notOurs ours _ _ => absurd ours notOurs⟩
  · exfalso
    have fails : (defaultCpiHandler mem inv).1 = 1 := by
      by_cases builtin : isSplTokenV1Inv mem inv ∨ isSystemProgInv mem inv
      · exact defaultCpiHandler_unmodelled_fails builtin other
      have system : ((memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
          memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0) = false := by
        refine Bool.eq_false_iff.mpr fun yes => builtin (Or.inr ?_)
        exact yes
      have spl : (memReadU64 mem inv.progKeyPtr == 0x93a165d7e1f6dd06 &&
          memReadU64 mem (inv.progKeyPtr + 8) == 0xac79ebce46e1cbd9 &&
          memReadU64 mem (inv.progKeyPtr + 16) == 0x91375b5fed85b41c &&
          memReadU64 mem (inv.progKeyPtr + 24) == 0xa900ff7e85f58c3a) = false := by
        refine Bool.eq_false_iff.mpr fun yes => builtin (Or.inl ?_)
        simp only [Bool.and_eq_true, beq_iff_eq] at yes
        exact ⟨yes.1.1.1, yes.1.1.2, yes.1.2, yes.2⟩
      unfold defaultCpiHandler
      split
      · rfl
      simp only [system, spl, Bool.false_eq_true, ↓reduceIte]
    rw [run] at fails
    exact absurd (show (0 : UInt64) = 1 from fails) (by decide)

/-- The called program accepts any data with accounts that are all read-only, so it meets the `accepts` premise. -/
private theorem callee_accepts (c : Chain) (data : List UInt8) (accounts : List (Pubkey × Bool × Bool))
    (readonly : ∀ a ∈ accounts, a.2.1 = false) : Accepts callee calleeId data accounts c := by
  intro mem inv shown
  have run : callee mem inv = (0, mem) := ite_eq_left shown.program
  refine ⟨mem, run, Presents.within_limits shown (fun info _ allows => ?_) (fun _ _ => rfl)⟩
  have none_ : cpiMetaAllowsWrite mem inv info = false := by
    unfold cpiMetaAllowsWrite
    split
    · rfl
    refine List.any_eq_false.mpr fun m member => ?_
    have listed : (memReadBytes mem m.pubkeyPtr 32, m.isWritable, m.isSigner) ∈
        accounts.map fun a => (pubkeyToBytes a.1, a.2) := shown.metas ▸ List.mem_map.mpr ⟨m, member, rfl⟩
    obtain ⟨a, among, same⟩ := List.mem_map.mp listed
    have flag : m.isWritable = false := (congrArg (fun t => t.2.1) same).symm.trans (readonly a among)
    simp [flag]
  rw [none_] at allows
  cases allows

private def recorded : ChainAcct :=
  { key := recordKey, owner := programId, lamports := 1, data := ByteArray.mk (Array.replicate 32 0),
    executable := false }

private def program : ChainAcct :=
  { key := calleeId, owner := ⟨2, 0, 0, 0⟩, lamports := 1, data := ByteArray.empty, executable := true }

private def start : Chain :=
  { slot := 100
    accts := fun k => [recorded, program].find? (·.key == k)
    keysConsistent := fun k a found => by
      have := List.find?_some found
      exact beq_iff_eq.mp this }

/-- The amount 5. -/
private def packet : ByteArray := ByteArray.mk #[5, 0, 0, 0, 0, 0, 0, 0]

private def metas (passed : Nat) : List TxAccMeta :=
  [⟨recordKey, true⟩, ⟨authorityKey, false⟩, ⟨destinationKey, true⟩, ⟨calleeId, false⟩] ++
    (List.range passed).map fun i => ⟨⟨UInt64.ofNat (100 + i), 0, 0, 0⟩, false⟩

private def deployment : Deployment :=
  { progId := programId,
    entrypoint := Handler.entry recordAndForward getClockSlot Err.invalidAccountData,
    isOffCurve := fun _ => False, isProgPda := fun _ => False, userSigns := fun _ => True,
    pdaSigns := fun _ => False }

/-- One instruction with `passed` accounts after the four, and the authority as signer. -/
private theorem works_with (passed : Nat) (long : 4 ≤ (metas passed).length)
    (bounds : AgaveTxBounds start (metas passed) [authorityKey] packet)
    (count : (metas passed).length - 4 ≤ 16) (distinct : ((metas passed).map TxAccMeta.key).Nodup)
    (facts : (∀ p ∈ (recordAndForward 100).specs, p.2.Sat (trailingInputs start (metas passed) [authorityKey] packet
          programId (prefixIndex 4 long) 4) p.1) ∧
      (trailingInputs start (metas passed) [authorityKey] packet programId (prefixIndex 4 long) 4).key 3 = calleeId ∧
      (trailingInputs start (metas passed) [authorityKey] packet programId (prefixIndex 4 long) 4).key 1 ≠ calleeId ∧
      (trailingInputs start (metas passed) [authorityKey] packet programId (prefixIndex 4 long) 4).key 1 =
        authorityKey)
    (unique : (((metas passed).take 4).map TxAccMeta.key).Nodup) :
    ∃ made c', EntryStep deployment start (.ours (metas passed) [authorityKey] packet [made]) c' := by
  have signed : ExtendedSignerOk deployment.isOffCurve deployment.userSigns deployment.pdaSigns [authorityKey] :=
    fun _ _ => Or.inl ⟨trivial, not_false⟩
  obtain ⟨sat, target, apart, holder⟩ := facts
  have done := Handler.works_call (c := start) (ms := metas passed) (sg := [authorityKey]) (ix := packet)
    recordAndForward (record_safe _) (record_bounded _) (spec := forward) (when_ := fun a _ _ => a != 0)
    forward_sized (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (dupErr := Err.invalidAccountData) deployment
    (cpi := callee) (linked := []) (returns := fun _ _ => none) (callee_policy _) unlinked_nil rfl signed bounds long
    unique (by decide) (v := 5) (new := ()) sat (fun _ no => nomatch no) (by
      change Except.ok (byteArrayReadU64 packet 0) = _
      exact congrArg Except.ok (by decide +kernel)) rfl
    (fun _ => {
      program := target
      different := by
        change [_, _].Nodup
        refine List.nodup_cons.mpr ⟨fun member => apart (by
          rw [List.mem_singleton] at member
          exact member.trans target), List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩⟩
      writable := fun e member flag => by
        change e ∈ [((1 : Fin 4), false, true), (3, false, false)] at member
        rcases List.mem_cons.mp member with rfl | member
        · cases flag
        · rw [List.mem_singleton] at member
          subst member
          cases flag
      signed := fun e member flag => by
        change (trailingInputs start (metas passed) [authorityKey] packet programId (prefixIndex 4 long) 4).key e.1 ∈
          [authorityKey]
        change e ∈ [((1 : Fin 4), false, true), (3, false, false)] at member
        rcases List.mem_cons.mp member with rfl | member
        · rw [holder]
          exact List.Mem.head _
        · rw [List.mem_singleton] at member
          subst member
          cases flag })
    (fun _ c₁ _ => by
      change Accepts callee ((trailingInputs start (metas passed) [authorityKey] packet programId
        (prefixIndex 4 long) 4).key 3) _ (Handler.calledWith (trailingInputs start (metas passed) [authorityKey] packet
        programId (prefixIndex 4 long) 4) forward 5 start.slot ()) c₁
      rw [target]
      refine callee_accepts c₁ _ _ fun a member => ?_
      change a ∈ _ ++ _ at member
      rcases List.mem_append.mp member with declared | rest_
      · change a ∈ [(_, false, true), (_, false, false)] at declared
        rcases List.mem_cons.mp declared with rfl | declared
        · rfl
        · rw [List.mem_singleton] at declared
          subst declared
          rfl
      · obtain ⟨e, -, rfl⟩ := List.mem_map.mp rest_
        rfl)
    (passed := fun _ => Handler.passedFits_of_distinct distinct fun max is => by
      obtain rfl := Option.some.inj is
      exact count)
  obtain ⟨calls, c', step, called, -⟩ := done
  obtain ⟨made, one, -⟩ := called
  exact ⟨made, c', one ▸ step⟩

/-- With no account after the four. -/
theorem works_none : ∃ made c', EntryStep deployment start (.ours (metas 0) [authorityKey] packet [made]) c' := by
  refine works_with 0 (by decide) (by
    unfold AgaveTxBounds
    decide +kernel) (by decide) (by decide +kernel) ?_ (by decide)
  refine ⟨fun p member => ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  simp only [recordAndForward, record, List.mem_singleton] at member
  subst member
  refine ⟨fun _ => (by decide +kernel), fun no => (nomatch no), by decide +kernel, fun _ => by decide +kernel,
    fun _ _ no => (nomatch no), fun _ _ no => (nomatch no), fun _ => by decide +kernel, fun _ no => (nomatch no)⟩

/-- With sixteen accounts after the four. -/
theorem works_sixteen : ∃ made c', EntryStep deployment start (.ours (metas 16) [authorityKey] packet [made]) c' := by
  refine works_with 16 (by decide) (by
    unfold AgaveTxBounds
    decide +kernel) (by decide) (by decide +kernel) ?_ (by decide)
  refine ⟨fun p member => ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  simp only [recordAndForward, record, List.mem_singleton] at member
  subst member
  refine ⟨fun _ => (by decide +kernel), fun no => (nomatch no), by decide +kernel, fun _ => by decide +kernel,
    fun _ _ no => (nomatch no), fun _ _ no => (nomatch no), fun _ => by decide +kernel, fun _ no => (nomatch no)⟩

/-! ### Refused -/

/-- What a successful instruction with the amount 5 says about the accounts after the four. -/
private theorem passed_fit {ms : List TxAccMeta} {c' : Chain} {calls : List CpiCall}
    (bounds : AgaveTxBounds start ms [authorityKey] packet)
    (ran : RanCalling (Handler.entry recordAndForward getClockSlot Err.invalidAccountData) start ms [authorityKey]
      packet programId c' calls) :
    ∃ count : 4 ≤ ms.length,
      Handler.PassedFits (trailingInputs start ms [authorityKey] packet programId (prefixIndex 4 count) 4) forward := by
  obtain ⟨count, v, new, _, _, read, _, _, _, _, _, fit⟩ :=
    Handler.ran_call (spec := forward) (when_ := fun a _ _ => a != 0) recordAndForward (record_safe _)
      (record_bounded _) forward_sized (fun _ _ _ _ => rfl) bounds ran
  have five : (5 : UInt64) = v := Except.ok.inj (Eq.trans (by
    change _ = Except.ok (byteArrayReadU64 packet 0)
    exact congrArg Except.ok (by decide +kernel)) read)
  subst five
  exact ⟨count, fit rfl⟩

/-- Seventeen accounts after the four. -/
theorem refused_seventeen (c' : Chain) (calls : List CpiCall) :
    ¬ RanCalling (Handler.entry recordAndForward getClockSlot Err.invalidAccountData) start (metas 17) [authorityKey]
      packet programId c' calls := by
  intro ran
  obtain ⟨count, fit⟩ := passed_fit (by
    unfold AgaveTxBounds
    decide +kernel) ran
  have many : (trailingInputs start (metas 17) [authorityKey] packet programId (prefixIndex 4 count) 4).rest.length =
      17 := by
    clear fit
    decide +kernel +revert
  have few := (fit 16 rfl).1
  rw [many] at few
  exact absurd few (by decide)

/-- The record is passed again, after the four. -/
private def repeated : List TxAccMeta := metas 0 ++ [⟨recordKey, false⟩]

theorem refused_repeated (c' : Chain) (calls : List CpiCall) :
    ¬ RanCalling (Handler.entry recordAndForward getClockSlot Err.invalidAccountData) start repeated [authorityKey]
      packet programId c' calls := by
  intro ran
  obtain ⟨count, fit⟩ := passed_fit (by
    unfold AgaveTxBounds
    decide +kernel) ran
  have again : (trailingInputs start repeated [authorityKey] packet programId (prefixIndex 4 count) 4).rest.any
      (·.dup) = true := by
    clear fit
    decide +kernel +revert
  obtain ⟨e, listed, dup⟩ := List.any_eq_true.mp again
  rw [(fit 16 rfl).2 e listed] at dup
  cases dup

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslPassedWorksTest."

end LeanSVM.Verify.DslPassedWorksTest
