import LeanSVM.Verify.CpiInvokeClear
import LeanSVM.Compiler.CpiPriv
import LeanSVM.Compiler.CpiSafe
import LeanSVM.Verify.CalleeLink

/-!
# The call of OfferCall under the guard (`lean-svm#173`)

`invokeSigned_stack`: one unsigned call whose instruction data lies on the stack, as `send` makes it. It asks nothing
about the account headers or their length words: the runtime refuses a call whose lengths do not fit before the callee
runs (`lensChecked`).
-/
set_option autoImplicit false

namespace LeanSVM.Verify.CpiSafeOffer

open LeanSVM LeanSVM.Verify
open LeanSVM.Compiler LeanSVM.Compiler.CpiClear LeanSVM.Compiler.CpiContract LeanSVM.Compiler.CpiSafe
open LeanSVM.Compiler.LowerStackCell LeanSVM.Verify.CpiInvokeClear LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.MathSpecs
open LeanSVM.Compiler.RuntimeCpiPrivacy LeanSVM.Compiler.LowerSyscallFraming

/-- No info of a recorded account says that it grew by more than a call allows. -/
def LensFit (slots : List CpiCallerSlot) (infos : List CpiAccountInfo) : Prop :=
  ∀ info ∈ infos, ∀ cs, cpiSlotAt slots info.lamportsPtr = some cs →
    info.dataLen.toNat ≤ cs.info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat

/-- The runtime refuses a call whose lengths do not fit, whatever its handler is. -/
theorem lensChecked (ix infos n seeds k : UInt64) (s : SvmState)
    (bad : ¬ LensFit s.callerSlots (decodeCpiInfos s.mem infos n.toNat)) :
    sysInvokeSignedC ix infos n seeds k s = .err 1 s := by
  refine LeanSVM.Compiler.RuntimeHostSafety.rejected_err (a := (ix, infos, n, seeds, k)) (s := s) ?_
  have refused : cpiInfoLensValid s.callerSlots (decodeCpiInfos s.mem infos n.toNat) = false := by
    refine Bool.eq_false_iff.2 fun fits => bad fun info member cs found => ?_
    have := List.all_eq_true.1 fits info member
    simpa only [found, decide_eq_true_eq] using this
  unfold LeanSVM.Compiler.RuntimeHostSafety.Rejected
  change (_ || _ || _ || !cpiInfoLensValid s.callerSlots (decodeCpiInfos s.mem infos n.toNat)) = true
  rw [refused]
  simp

/-- An account of the input that the runtime recorded, with room for what it may grow by. -/
structure Recorded (s : SvmState) (a : AccountView) : Prop where
  low : ACC_MEM_LO.toNat ≤ a.toNat
  slot : ∃ cs, cpiSlotAt s.callerSlots (a + ABI.accLamportsOffset) = some cs ∧
    a.toNat + 88 + cs.info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat ≤ 2 ^ 64

private theorem member_of (s : SvmState) (info : CpiAccountInfo) :
    ∀ (p : Ptr) (views : List AccountView), info ∈ expectedCpiInfosList s p views →
      ∃ a ∈ views, ∃ q, info = expectedCpiInfo s q a
  | _, [], h => nomatch h
  | p, b :: rest, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨b, List.mem_cons_self, p, rfl⟩
    · obtain ⟨a, member, q, is⟩ := member_of s info (p + 56) rest h
      exact ⟨a, List.mem_cons_of_mem _ member, q, is⟩

/-- The info the program writes for a recorded account whose length fits lies in the input. -/
private theorem built {s : SvmState} {a : AccountView} {cs : CpiCallerSlot} (low : ACC_MEM_LO.toNat ≤ a.toNat)
    (_found : cpiSlotAt s.callerSlots (a + ABI.accLamportsOffset) = some cs)
    (high : a.toNat + 88 + cs.info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat ≤ 2 ^ 64)
    {q : Ptr} (length : (expectedCpiInfo s q a).dataLen.toNat ≤
      cs.info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat) : Account (expectedCpiInfo s q a) := by
  have n72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have small : a.toNat + 88 ≤ 2 ^ 64 := by omega
  have lamports : (a + ABI.accLamportsOffset).toNat = a.toNat + 72 := by
    rw [UInt64.toNat_add, n72]
    exact Nat.mod_eq_of_lt (by have : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl; omega)
  have back : ∀ off more : UInt64, off + more = ABI.accLamportsOffset →
      a + off = a + ABI.accLamportsOffset - more := fun off more h => by
    rw [← h, ← UInt64.add_assoc, UInt64.add_sub_cancel]
  refine ⟨?_, ?_, back _ _ (by decide), back _ _ (by decide), ?_⟩
  · change _ ≤ (a + ABI.accLamportsOffset).toNat
    omega
  · change (a + ABI.accLamportsOffset).toNat + 16 + (expectedCpiInfo s q a).dataLen.toNat ≤ _
    omega
  · change a + ABI.accDataOffset = a + ABI.accLamportsOffset + 16
    rw [UInt64.add_assoc]
    rfl

variable [GuardCode] {C : Clear}

/-- **One unsigned call with its data on the stack.** -/
theorem invokeSigned_stack (covers : ∀ m inv, Seen cpiPriv m inv → C m inv)
    {reserve : UInt64} {program : AccountView} {ix : ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    {s : SvmState} (aligned : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve)
    (fit : 40 + 16 * entries.length + 56 * views.length ≤ reserve.toNat)
    (top : s.stackSp.toNat ≤ stackCell.toNat)
    (floor : AllocBound.frameTop callDepthCpi + reserve.toNat ≤ s.stackSp.toNat)
    (slots : ∀ cs ∈ s.callerSlots, Slot cs) (programAt : Recorded s program)
    (entriesAt : ∀ e ∈ entries, Recorded s e.1) (viewsAt : ∀ a ∈ views, Recorded s a)
    (dataLow : s.stackSp.toNat ≤ ix.ptr.toNat) (dataHi : ix.ptr.toNat + ix.len.toNat ≤ stackCell.toNat) :
    invokeSigned reserve program ix entries views 0 0 { s with cpiHandler := guardHandler C s.cpiHandler } =
      setHandler (guardHandler C s.cpiHandler) (invokeSigned reserve program ix entries views 0 0 s) := by
  unfold invokeSigned
  change SolanaM.bind _ _ _ = setHandler _ (SolanaM.bind _ _ s)
  unfold SolanaM.bind
  rw [stackAlloc_blind reserve _ s]
  cases alloc : stackAlloc reserve s with
  | err c t => rfl
  | ok buf t =>
    dsimp only
    change SolanaM.bind _ _ _ = setHandler _ (SolanaM.bind _ _ t)
    unfold SolanaM.bind
    rw [marshal_blind _ _ _ _ _ _ t]
    cases wrote : marshal (callArgs buf entries views 0 0) program ix entries views t with
    | err c u => rfl
    | ok a u =>
      dsimp only [setHandler]
      have kept : u.cpiHandler = s.cpiHandler :=
        ((marshal_blind _ _ _ _ _).kept wrote).trans ((stackAlloc_blind reserve).kept alloc)
      have eq := (stackAlloc_ok_iff ..).mp alloc
      obtain rfl : t = { s with stackSp := buf } := eq.2
      obtain rfl : buf = s.stackSp - reserve := eq.1.trans (by rw [aligned])
      have cellTop : stackCell.toNat ≤ STACK_MEM_HI.toNat := by decide
      have cellAcc : stackCell.toNat + 8 ≤ ACC_MEM_LO.toNat := by decide
      have room : StackRoom s reserve.toNat := ⟨by omega, by omega⟩
      have spec' := (marshal_spec (gap := 0) (s := s) (u := u) (buf := s.stackSp - reserve) (groups := 0)
        (count := 0) (program := program) (ix := ix) (entries := entries) (views := views)
        (by
          have := UInt64.toNat_sub_of_le s.stackSp reserve (UInt64.le_iff_toNat_le.2 (by omega))
          omega) room.2 (fun a h => by
          obtain ⟨cs, _, high⟩ := (viewsAt a h).slot
          exact ⟨(viewsAt a h).low, by omega⟩) wrote).1
      simp only [Nat.add_zero] at spec'
      have header : u.readU64 (s.stackSp - reserve + 8) = s.stackSp - reserve + 40 ∧
          u.readU64 (s.stackSp - reserve + 16) = UInt64.ofNat entries.length := by
        obtain ⟨⟨⟩, v', _, run⟩ := (bind_ok_iff ..).mp wrote
        obtain ⟨⟨⟩, w', _, instr⟩ := (bind_ok_iff ..).mp run
        have := room.2
        obtain ⟨_, _, _, _, _, mp, num, _⟩ := LeanSVM.Verify.writeInstruction_ok_spec _ _ _ _ _ _ w' u (by
          have : STACK_MEM_HI.toNat < 2 ^ 63 := by decide
          have := UInt64.toNat_sub_of_le s.stackSp reserve (UInt64.le_iff_toNat_le.2 (by omega))
          change (s.stackSp - reserve).toNat + 40 ≤ 2 ^ 64
          omega) instr
        exact ⟨mp, num⟩
      have wire : CpiInvokeSpec s u (callArgs (s.stackSp - reserve) entries views 0 0) program ix entries views := spec'
      change SolanaM.bind _ _ _ = setHandler _ (SolanaM.bind _ _ u)
      unfold SolanaM.bind
      by_cases fits : LensFit u.callerSlots
          (decodeCpiInfos u.mem (callArgs (s.stackSp - reserve) entries views 0 0).infosPtr
            (callArgs (s.stackSp - reserve) entries views 0 0).infosLen.toNat)
      rotate_left
      · rw [lensChecked _ _ _ _ _ u fits, lensChecked _ _ _ _ _ { u with cpiHandler := guardHandler C s.cpiHandler } fits]
        rfl
      have slotsKept : u.callerSlots = s.callerSlots := wire.origDataLens
      have account : ∀ info ∈ expectedCpiInfosList s (callArgs (s.stackSp - reserve) entries views 0 0).infosPtr views,
          Account info ∧ ∃ cs, cpiSlotAt s.callerSlots info.lamportsPtr = some cs := by
        intro info inside
        obtain ⟨a, member, q, rfl⟩ := member_of s info _ views inside
        have at_ := viewsAt a member
        obtain ⟨cs, found, high⟩ := at_.slot
        have decoded : expectedCpiInfo s q a ∈ ((callArgs (s.stackSp - reserve) entries views 0 0).inv u).infos :=
          (congrArg (expectedCpiInfo s q a ∈ ·) wire.infos).mpr inside
        exact ⟨built at_.low found high (fits _ decoded cs (slotsKept ▸ found)), cs, found⟩
      have clear : Seen cpiPriv u.mem ((callArgs (s.stackSp - reserve) entries views 0 0).inv u) := by
        have low : ∀ a : Ptr, cpiPriv a → a.toNat < ACC_MEM_LO.toNat := cpiPriv_below_acc
        have bufNat : (s.stackSp - reserve).toNat = s.stackSp.toNat - reserve.toNat :=
          UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega))
        have stackVis : ∀ (q : Ptr) (n : Nat), AllocBound.frameTop callDepthCpi ≤ q.toNat →
            q.toNat + n ≤ stackCell.toNat → SpanVis cpiPriv q n := by
          intro q n high small off h no
          have : (q + UInt64.ofNat off).toNat = q.toNat + off :=
            u64_add_ofNat_toNat_noWrap (by have := stackCell.toNat_lt; omega)
          have floorLow : STACK_MEM_LO.toNat ≤ AllocBound.frameTop callDepthCpi := by decide
          rcases no with frames | cell
          · omega
          · have := cell.2.1
            omega
        have key : ∀ a : AccountView, Recorded s a → SpanVis cpiPriv (AccountView.keyPtr a) 32 := fun a at_ => by
          obtain ⟨cs, _, high⟩ := at_.slot
          have lo := at_.low
          have eq : (AccountView.keyPtr a).toNat = a.toNat + 8 := u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
          exact input_vis low (by omega) (by omega)
        have slotsAt : ((callArgs (s.stackSp - reserve) entries views 0 0).inv u).callerSlots = s.callerSlots :=
          wire.origDataLens
        have metasAt : ((callArgs (s.stackSp - reserve) entries views 0 0).inv u).metasPtr =
            s.stackSp - reserve + 40 := header.1
        have metasNum : ((callArgs (s.stackSp - reserve) entries views 0 0).inv u).metasLen =
            UInt64.ofNat entries.length := header.2
        have few : entries.length < 2 ^ 64 := by have := reserve.toNat_lt; omega
        have at40 : (s.stackSp - reserve + 40).toNat = (s.stackSp - reserve).toNat + 40 := by
          have := s.stackSp.toNat_lt
          exact u64_add_ofNat_toNat_noWrap (k := 40) (by omega)
        refine ⟨?_, ?_, ?_, fun m h => ?_, fun info h => ?_, fun info h => ?_, fun cs h => ?_,
          ⟨Nat.zero_le _, trivial⟩⟩
        · rw [wire.programPtr]
          exact key program programAt
        · rw [wire.dataPtr, wire.dataLen]
          exact stackVis _ _ (by omega) dataHi
        · rw [metasAt, metasNum, show (UInt64.ofNat entries.length).toNat = entries.length from Nat.mod_eq_of_lt few]
          exact stackVis _ _ (by omega) (by omega)
        · rw [wire.metas] at h
          obtain ⟨e, inside, eq⟩ := metas_keys entries m h
          exact eq ▸ key e.1 (entriesAt e inside)
        · exact (account info (Eq.mp (congrArg (info ∈ ·) wire.infos) h)).1
        · rw [slotsAt]
          exact (account info (Eq.mp (congrArg (info ∈ ·) wire.infos) h)).2
        · rw [slotsAt] at h
          exact slots cs h
      have same := invoke_same (s.stackSp - reserve) (callArgs (s.stackSp - reserve) entries views 0 0).infosPtr
        (callArgs (s.stackSp - reserve) entries views 0 0).infosLen 0 0 (guardHandler C s.cpiHandler) u (by
          rw [kept]
          exact ite_eq_left (covers _ _ clear))
      rw [same]
      cases sysInvokeSignedC (s.stackSp - reserve) (callArgs (s.stackSp - reserve) entries views 0 0).infosPtr
          (callArgs (s.stackSp - reserve) entries views 0 0).infosLen 0 0 u with
      | err c w => rfl
      | ok rc w =>
        simp only [setHandler, SolanaM.require]
        split <;> rfl

end LeanSVM.Verify.CpiSafeOffer
