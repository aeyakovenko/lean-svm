import LeanSVM.Verify.CpiSafeCalm
import LeanSVM.Verify.Layout
import LeanSVM.Verify.CpiSafeEntry
import LeanSVM.Verify.CpiSafeOffer

/-!
# A whole OfferCall entry under the guard (`lean-svm#173`)

`main_runsSame`: the entry that asks a quoter once. Its premises say which call it makes and which pieces of the
program's own make none; `calm` proves those.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.CpiSafeOfferCall

open LeanSVM LeanSVM.Verify LeanSVM.Verify.OfferCall LeanSVM.Verify.PassedWalk
open LeanSVM.Verify.CpiSafeCalm (Calm)
open LeanSVM.Verify.CpiSafeOffer (Recorded)
open LeanSVM.Verify.CpiInvokeClear LeanSVM.Verify.CpiSafeEntry LeanSVM.Verify.CpiSafeParse
open LeanSVM.Compiler LeanSVM.Compiler.CpiClear LeanSVM.Compiler.CpiContract LeanSVM.Compiler.CpiSafe
open LeanSVM.Compiler.LowerStackCell LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.MathSpecs
open LeanSVM.Compiler.RuntimeCpiPrivacy LeanSVM.Compiler.LowerSyscallFraming LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.ExecutionContract LeanSVM.Verify.HandlerContract
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.EntrypointSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.LowerSemantics

/-! ## One state after the other -/

/-- At `s`, `act` runs the same under the handler `g`. -/
def Same {α : Type} (g : LeanSVM.Compiler.StackHostFree.Handler) (s : SvmState) (act : SolanaM α) : Prop :=
  act { s with cpiHandler := g } = setHandler g (act s)

theorem Calm.keeps {α : Type} {act : SolanaM α} (calm : Calm act) {s t : SvmState} {a : α} (run : act s = .ok a t) :
    t.stackSp = s.stackSp ∧ t.callerSlots = s.callerSlots ∧ t.cpiHandler = s.cpiHandler := by
  have own : act s = CpiSafeCalm.patch s.cpiHandler s.callerSlots (act s) := calm.quiet s.cpiHandler s.callerSlots s
  rw [run] at own
  have same := (SvmStep.ok.inj own).2
  have slots := congrArg SvmState.callerSlots same
  have handler := congrArg SvmState.cpiHandler same
  exact ⟨calm.stack s a t run, slots, handler⟩

theorem Same.calm {α β : Type} {g : LeanSVM.Compiler.StackHostFree.Handler} {s : SvmState} {act : SolanaM α}
    {next : α → SolanaM β} (first : Calm act)
    (rest : ∀ a t, act s = .ok a t → t.stackSp = s.stackSp → t.callerSlots = s.callerSlots →
      t.cpiHandler = s.cpiHandler → Same g t (next a)) : Same g s (act >>= next) := by
  change SolanaM.bind act next { s with cpiHandler := g } = setHandler g (SolanaM.bind act next s)
  unfold SolanaM.bind
  rw [first.blind g s]
  cases run : act s with
  | ok a t =>
    obtain ⟨stack, slots, handler⟩ := Calm.keeps first run
    exact rest a t run stack slots handler
  | err c t => rfl

theorem Same.require {β : Type} {g : LeanSVM.Compiler.StackHostFree.Handler} {s : SvmState} {b : Bool}
    {code : UInt64} {next : Unit → SolanaM β} (rest : b = true → Same g s (next ())) :
    Same g s (SolanaM.require b code >>= next) := by
  cases b with
  | false => rfl
  | true => exact rest rfl

theorem Same.then_blind {α β : Type} {g : LeanSVM.Compiler.StackHostFree.Handler} {s : SvmState} {act : SolanaM α}
    {next : α → SolanaM β} (first : Same g s act) (rest : ∀ a, Blind (next a)) : Same g s (act >>= next) := by
  change SolanaM.bind act next { s with cpiHandler := g } = setHandler g (SolanaM.bind act next s)
  unfold SolanaM.bind
  rw [first]
  cases act s with
  | ok a t => exact rest a g t
  | err c t => rfl

theorem saveKeys_calm {n : Nat} (slot : Fin n → AccountView) :
    ∀ (refs : List (UInt64 × Fin n)) (at_ run : UInt64), Calm (saveKeys slot refs at_ run) := by
  intro refs
  induction refs with
  | nil => exact fun _ _ => CpiSafeCalm.Calm.pure ()
  | cons r rest ih =>
    intro at_ run
    obtain ⟨o, i⟩ := r
    unfold saveKeys
    calm

/-! ## The entry -/

variable {n : Nat} {len : UInt64} {la lr lm ll : Nat} {α M P L A γ σ o ρ τ φ π μ κ : Type}
  [InMemory α] [InMemory σ] [InMemory γ] (h : OfferCall n len la lr lm ll α M P L A γ σ o ρ τ φ π μ κ)

/-- What `mainWith` does after the answer. -/
def tail (step top : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → SolanaM Unit) (a : α) (cur : Query.Cursor (Fin n))
    (taker maker firstT firstM run : UInt64) : SolanaM Unit := do
  storeU64 run 32 0
  step cur.rest.start firstT firstM run 0
  let g ← InMemory.load (α := γ) (run + 288)
  let s ← (h.atEnd.settle (← InMemory.load (run + 192)) a g).run
  InMemory.store (run + 192) s
  match h.atEnd.topUp with
  | Option.none => pure ()
  | Option.some _ => top cur.rest.start firstT firstM run 0
  finish h a g taker maker firstT firstM run

/-- What `send` does with the quoter's answer. -/
def answered (a : α) (cur : Query.Cursor (Fin n)) (run : UInt64) : SolanaM Unit := do
  let g ← (VerifiedHandler.guardedRead h.asks.answerSpecs Err.invalidAccountData [] (h.asks.answer a)).run cur
  InMemory.store (run + 288) g

/-- What the call of an entry declares, and that its tables fit. `calls_clear` fills it from the call's compiled code;
nobody writes one by hand. -/
structure Quoter (call : (Fin n → AccountView) → UInt64 → UInt64 → SolanaM Unit) (room : Nat) where
  reserve : UInt64
  program : (Fin n → AccountView) → AccountView
  entries : (Fin n → AccountView) → List MetaEntry
  views : (Fin n → AccountView) → List AccountView
  isCall : ∀ slot data len,
    call slot data len = invokeSigned reserve (program slot) { ptr := data, len := len } (entries slot) (views slot) 0 0
  aligned : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve
  fit : ∀ slot, 40 + 16 * (entries slot).length + 56 * (views slot).length ≤ reserve.toNat
  ofProgram : ∀ slot : Fin n → AccountView, ∃ i, program slot = slot i
  ofEntries : ∀ slot : Fin n → AccountView, ∀ e ∈ entries slot, ∃ i, e.1 = slot i
  ofViews : ∀ slot : Fin n → AccountView, ∀ a ∈ views slot, ∃ i, a = slot i

/-- The sizes of the frame: the request lies in it, and the call's tables fit below it. `calls_clear` proves it from the
entry's numbers; nobody writes it by hand. -/
structure Frame (room : Nat) (reserve : UInt64) : Prop where
  holds : 384 + h.asks.headSize + maxOffers * h.asks.offerSize ≤ stackSize h + room
  size : stackSize h + room + reserve.toNat ≤ 8192
  deep : AllocBound.frameTop callDepthCpi + reserve.toNat + 8192 + 48 ≤ STACK_MEM_HI.toNat

omit [InMemory α] [InMemory σ] in
theorem send_same {C : Clear} [GuardCode] (covers : ∀ m inv, Seen cpiPriv m inv → C m inv)
    {call : (Fin n → AccountView) → UInt64 → UInt64 → SolanaM Unit} {room : Nat} (q : Quoter call room)
    (frame : Frame h room q.reserve)
    (headCalm : ∀ (a : α) (slot offers : UInt64) (data : UInt64),
      Calm ((h.asks.head a slot offers).emit data (pure ())))
    (after : ∀ (a : α) cur run, Blind (answered h a cur run))
    {slot : UInt64} {a : α} {cur : Query.Cursor (Fin n)} {run : UInt64} {s : SvmState}
    (at_ : s.stackSp = run) (above : run.toNat + (stackSize h + room) ≤ stackCell.toNat)
    (below : AllocBound.frameTop callDepthCpi + q.reserve.toNat ≤ run.toNat)
    (recorded : ∀ cs ∈ s.callerSlots, Slot cs) (accounts : ∀ i, Recorded s (cur.slot i)) :
    Same (guardHandler C s.cpiHandler) s (send h call slot a cur run) := by
  unfold send
  refine Same.calm (by calm) fun offers t1 _ sp1 sl1 cpi1 => ?_
  refine Same.require fun few => ?_
  dsimp only
  refine Same.calm (headCalm a slot offers _) fun _ t2 _ sp2 sl2 cpi2 => ?_
  refine Same.calm (by calm) fun same t3 _ sp3 sl3 cpi3 => ?_
  refine Same.require fun _ => ?_
  have slots : t3.callerSlots = s.callerSlots := (sl3.trans sl2).trans sl1
  have stack : t3.stackSp = run := ((sp3.trans sp2).trans sp1).trans at_
  have handler : t3.cpiHandler = s.cpiHandler := (cpi3.trans cpi2).trans cpi1
  have kept : ∀ i, Recorded t3 (cur.slot i) := fun i =>
    ⟨(accounts i).low, by rw [slots]; exact (accounts i).slot⟩
  have count : offers.toNat ≤ maxOffers := by
    have := UInt64.le_iff_toNat_le.mp (of_decide_eq_true few)
    exact this
  have cell : stackCell.toNat < 2 ^ 63 := by decide
  have small := frame.holds
  have data : (run + 384).toNat = run.toNat + 384 := by
    rw [UInt64.toNat_add]
    have : (384 : UInt64).toNat = 384 := rfl
    exact Nat.mod_eq_of_lt (by omega)
  have size : stackSize h + room ≤ 8192 := by have := frame.size; omega
  have asked : (UInt64.ofNat h.asks.headSize + offers * UInt64.ofNat h.asks.offerSize).toNat ≤
      h.asks.headSize + maxOffers * h.asks.offerSize := by
    have part : offers.toNat * h.asks.offerSize ≤ maxOffers * h.asks.offerSize :=
      Nat.mul_le_mul_right _ count
    have head : h.asks.headSize < 2 ^ 64 := by omega
    have each : h.asks.offerSize < 2 ^ 64 := by
      have : h.asks.offerSize ≤ maxOffers * h.asks.offerSize := Nat.le_mul_of_pos_left _ (by decide)
      omega
    rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat_of_lt' head, UInt64.toNat_ofNat_of_lt' each]
    exact Nat.le_trans (Nat.mod_le _ _) (Nat.add_le_add_left (Nat.le_trans (Nat.mod_le _ _) part) _)
  rw [q.isCall]
  refine Same.then_blind ?_ fun _ => after a cur run
  unfold Same
  rw [show guardHandler C s.cpiHandler = guardHandler C t3.cpiHandler by rw [handler]]
  refine CpiSafeOffer.invokeSigned_stack covers q.aligned (q.fit _) ?_ ?_ (by rw [slots]; exact recorded)
    ?_ ?_ ?_ ?_ ?_
  · rw [stack]; omega
  · rw [stack]; exact below
  · obtain ⟨i, same⟩ := q.ofProgram cur.slot
    rw [same]; exact kept i
  · intro e member
    obtain ⟨i, same⟩ := q.ofEntries cur.slot e member
    rw [same]; exact kept i
  · intro view member
    obtain ⟨i, same⟩ := q.ofViews cur.slot view member
    rw [same]; exact kept i
  · rw [stack]; change run.toNat ≤ (run + 384).toNat; omega
  · change (run + 384).toNat + (UInt64.ofNat h.asks.headSize + offers * UInt64.ofNat h.asks.offerSize).toNat ≤ _
    omega

/-- **An entry that asks a quoter once.** -/
theorem main_runsSame (C : Input → Clear) (covers : ∀ x m inv, Seen cpiPriv m inv → C x m inv)
    (ask step top : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → SolanaM Unit)
    (call : (Fin n → AccountView) → UInt64 → UInt64 → SolanaM Unit) (room : Nat) (small : n < 2 ^ 64)
    (q : Quoter call room) (frame : Frame h room q.reserve)
    (readCalm : ∀ cur : Query.Cursor (Fin n), Calm
      ((VerifiedHandler.guardedRead h.reads.specs Err.invalidAccountData h.reads.distinct h.reads.read).run cur))
    (inputCalm : ∀ (p : UInt64) (a : α), Calm (InMemory.store p a))
    (stateCalm : ∀ (p : UInt64) (s : σ), Calm (InMemory.store p s))
    (askCalm : ∀ a b c d e, Calm (ask a b c d e))
    (headCalm : ∀ (a : α) (slot offers data : UInt64), Calm ((h.asks.head a slot offers).emit data (pure ())))
    (after : ∀ (a : α) cur run, Blind (answered h a cur run))
    (rest : ∀ (a : α) cur taker maker firstT firstM run, Blind (tail h step top a cur taker maker firstT firstM run)) :
    RunsSameGuarded C (OfferCall.main h ask step top call room getClockSlot) := by
  intro x s contract _ _
  obtain ⟨specs, ixLen, valid, records⟩ := contract.callerSlotsValid
  rw [contract.ptrEq] at valid records
  have slots : s.callerSlots = callerSlotsOfSpecs ACC_MEM_LO specs :=
    (congrArg SvmMeta.callerSlots contract.inputRep.2.symm).trans records
  have recordedAll : ∀ cs ∈ s.callerSlots, Slot cs := fun cs inside => slot_of_valid valid cs (slots ▸ inside)
  generalize guarded : guardHandler (C x) s.cpiHandler = g
  have finish : ∀ step : SvmStep Unit, setHandler g step = setHandler g step := fun step => by cases step <;> rfl
  rw [finish]
  unfold OfferCall.main mainWith
  rcases parsed valid n small h.reads.err with fails | ⟨count, fresh, goes⟩
  · rw [fails { s with cpiHandler := g } rfl, fails s rfl]
    rfl
  rw [goes { s with cpiHandler := g } rfl, goes s rfl]
  generalize cursor : parsedCursor specs ixLen n = p
  obtain ⟨now, w, clock, stack, _⟩ := clock_run contract.modelStackStart (by decide) (by decide) (by decide)
  have kept := clock_quiet.kept clock
  have clockGuarded : getClockSlot { s with cpiHandler := g } = .ok now { w with cpiHandler := g } := by
    have run : getClockSlot { s with cpiHandler := g } = CpiSafeBound.patch g s.callerSlots (getClockSlot s) :=
      clock_quiet g s.callerSlots s
    rw [run, clock, ← kept.2]
    rfl
  rw [CheckedDispatch.bind_ok clockGuarded, CheckedDispatch.bind_ok clock]
  have slotsW : w.callerSlots = callerSlotsOfSpecs ACC_MEM_LO specs := kept.2.trans slots
  have accountsW : ∀ i, Recorded w (p.slot i) := fun i => by
    have inside : i.val < specs.length := Nat.lt_of_lt_of_le i.isLt count
    have at_ := (parsed_account (ixLen := ixLen) (s := { s with }) valid inside (fresh i) slots).1
    subst cursor
    obtain ⟨cs, found, fits, _⟩ := at_.recorded
    exact ⟨at_.low, cs, by rw [kept.2]; exact found, fits⟩
  have handlerW : w.cpiHandler = s.cpiHandler := kept.1
  have recordedW : ∀ cs ∈ w.callerSlots, Slot cs := by rw [kept.2]; exact recordedAll
  change Same g w _
  refine Same.require fun _ => ?_
  refine Same.calm (readCalm p) fun a t1 _ sp1 sl1 cpi1 => ?_
  dsimp only
  refine Same.require fun _ => ?_
  refine Same.require fun _ => ?_
  generalize sizeIs : UInt64.ofNat (stackSize h + room) = size
  have total : stackSize h + room ≤ 8192 := by have := frame.size; omega
  have sizeNat : size.toNat = stackSize h + room := by
    rw [← sizeIs]; exact UInt64.toNat_ofNat_of_lt' (show stackSize h + room < 2 ^ 64 by omega)
  -- the frame
  generalize buf : t1.stackSp - ((size + 7) &&& 0xfffffffffffffff8) = run
  generalize after1 : ({ t1 with stackSp := run } : SvmState) = t2
  have alloc : ∀ g', stackAlloc size { t1 with cpiHandler := g' } = .ok run { t2 with cpiHandler := g' } := by
    intro g'
    subst after1 buf
    rfl
  have allocPlain : stackAlloc size t1 = .ok run t2 := by
    subst after1 buf
    rfl
  have enter : ∀ (next : UInt64 → SolanaM Unit), Same g t2 (next run) → Same g t1 (stackAlloc size >>= next) := by
    intro next same
    unfold Same
    rw [CheckedDispatch.bind_ok (alloc g), CheckedDispatch.bind_ok allocPlain]
    exact same
  refine enter _ ?_
  have aligned : ((size + 7) &&& 0xfffffffffffffff8).toNat ≤ stackSize h + room + 7 ∧
      stackSize h + room ≤ ((size + 7) &&& 0xfffffffffffffff8).toNat := by
    have sum : (size + 7).toNat = stackSize h + room + 7 := by
      rw [UInt64.toNat_add]
      have : (7 : UInt64).toNat = 7 := rfl
      rw [this, sizeNat]
      exact Nat.mod_eq_of_lt (by omega)
    have down := align8Mask_toNat (size + 7)
    change ((size + 7) &&& 0xfffffffffffffff8).toNat = _ at down
    omega
  have topNat : t1.stackSp.toNat = STACK_MEM_HI.toNat - 40 := by
    rw [sp1, stack]
    decide
  have runNat : run.toNat = t1.stackSp.toNat - ((size + 7) &&& 0xfffffffffffffff8).toNat := by
    rw [← buf]
    refine UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr ?_)
    have := frame.deep
    have := frame.size
    omega
  have hi : STACK_MEM_HI.toNat - 40 ≤ stackCell.toNat + 0 := by decide
  have above : run.toNat + (stackSize h + room) ≤ stackCell.toNat := by
    have := frame.deep
    have := frame.size
    omega
  have below : AllocBound.frameTop callDepthCpi + q.reserve.toNat ≤ run.toNat := by
    have := frame.deep
    have := frame.size
    omega
  have slots2 : t2.callerSlots = w.callerSlots := by subst after1; exact sl1
  have handler2 : t2.cpiHandler = s.cpiHandler := by subst after1; exact cpi1.trans handlerW
  have stack2 : t2.stackSp = run := by subst after1; rfl
  -- what stands before the call
  have call_ : ∀ (t : SvmState) (slot : UInt64), t.stackSp = run → t.callerSlots = w.callerSlots →
      t.cpiHandler = s.cpiHandler → ∀ (next : Unit → SolanaM Unit), (∀ u, Blind (next u)) →
      Same g t (send h call slot a p run >>= next) := by
    intro t slot sp sl cpi next blind
    refine Same.then_blind ?_ blind
    rw [show g = guardHandler (C x) t.cpiHandler by rw [cpi]; exact guarded.symm]
    exact send_same h (covers x) q frame headCalm after sp above below (by rw [sl]; exact recordedW)
      fun i => ⟨(accountsW i).low, by rw [sl]; exact (accountsW i).slot⟩
  refine Same.calm (by calm) fun _ t3 _ sp3 sl3 cpi3 => ?_
  refine Same.calm (by calm) fun _ t4 _ sp4 sl4 cpi4 => ?_
  refine Same.calm (by calm) fun _ t5 _ sp5 sl5 cpi5 => ?_
  refine Same.calm (by calm) fun _ t6 _ sp6 sl6 cpi6 => ?_
  refine Same.calm (by calm) fun _ t7 _ sp7 sl7 cpi7 => ?_
  refine Same.calm (saveKeys_calm _ _ _ _) fun _ t8 _ sp8 sl8 cpi8 => ?_
  refine Same.calm (inputCalm _ _) fun _ t9 _ sp9 sl9 cpi9 => ?_
  refine Same.calm (stateCalm _ _) fun _ t10 _ sp10 sl10 cpi10 => ?_
  refine Same.calm (askCalm _ _ _ _ _) fun _ t11 _ sp11 sl11 cpi11 => ?_
  have sp : t11.stackSp = run := by
    rw [sp11, sp10, sp9, sp8, sp7, sp6, sp5, sp4, sp3, stack2]
  have sl : t11.callerSlots = w.callerSlots := by
    rw [sl11, sl10, sl9, sl8, sl7, sl6, sl5, sl4, sl3, slots2]
  have cpi : t11.cpiHandler = s.cpiHandler := by
    rw [cpi11, cpi10, cpi9, cpi8, cpi7, cpi6, cpi5, cpi4, cpi3, handler2]
  cases takerAll : h.reads.takerAll <;> cases makerAll : h.reads.makerAll <;>
    simp only [Bool.false_eq_true, ite_eq_right, ite_eq_left, not_false_eq_true]
  all_goals
    repeat' first
      | exact call_ _ _ (by assumption) (by assumption) (by assumption) _ fun _ => rest a p _ _ _ _ _
      | (refine Same.require fun _ => ?_)
      | (refine Same.calm (by calm) fun _ t _ sp' sl' cpi' => ?_
         replace sp := sp'.trans sp
         replace sl := sl'.trans sl
         replace cpi := cpi'.trans cpi)

end LeanSVM.Verify.CpiSafeOfferCall
