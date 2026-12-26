/-
  An accepted rewrite runs like the raw program (lean-svm#173).

  `checkNormal facts raw norm = true`: every step of `raw`, calls included, is a step of `norm` from the same IR state
  to the same IR state. So what a check says about the addresses `norm` touches holds for `raw`.
-/
import LeanSVM.Compiler.CellNormal
import LeanSVM.Compiler.LowerIRBridge
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.Compiler.CellNormal

open LeanSVM LeanSVM.SBPF LeanSVM.Compiler Proofs LowerProofs LowerIRBridge ProgramRefinement CompileProofs
open LowerObservation

private instance : LawfulBEq BinOp where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

private instance : LawfulBEq CmpOp where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

private instance : LawfulBEq MemSize where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

/-! ## What the facts say about a state -/

structure FactsHold (f : Facts) (st : IRState) : Prop where
  consts : ∀ e ∈ f.consts, st.vregs e.1 = e.2
  adds : ∀ e ∈ f.adds, st.vregs e.1 = st.vregs e.2.1 + e.2.2
  cmps : ∀ e ∈ f.cmps, st.vregs e.1 = if e.2.1.evalU64 (st.vregs e.2.2.1) (st.vregs e.2.2.2) then 1 else 0

theorem FactsHold.of_le_empty {f : Facts} (h : f.le {} = true) (st : IRState) : FactsHold f st := by
  obtain ⟨consts, adds, cmps⟩ := f
  simp only [Facts.le, Bool.and_eq_true, List.all_eq_true, List.contains_nil, Bool.false_eq_true] at h
  exact ⟨fun e he => (h.1.1 e he).elim, fun e he => (h.1.2 e he).elim, fun e he => (h.2 e he).elim⟩

theorem FactsHold.of_le {f g : Facts} {st : IRState} (h : f.le g = true) (hg : FactsHold g st) : FactsHold f st := by
  simp only [Facts.le, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨fun e he => hg.consts e (by simpa using h.1.1 e he), fun e he => hg.adds e (by simpa using h.1.2 e he),
    fun e he => hg.cmps e (by simpa using h.2 e he)⟩

theorem FactsHold.kill {f : Facts} {st st' : IRState} {d : VReg} (h : FactsHold f st)
    (same : ∀ r, r ≠ d → st'.vregs r = st.vregs r) : FactsHold (f.kill d) st' := by
  refine ⟨fun e he => ?_, fun e he => ?_, fun e he => ?_⟩ <;>
    simp only [Facts.kill, List.mem_filter, Bool.and_eq_true, bne_iff_ne] at he
  · rw [same _ he.2, h.consts e he.1]
  · rw [same _ he.2.1, same _ he.2.2, h.adds e he.1]
  · rw [same _ he.2.1.1, same _ he.2.1.2, same _ he.2.2, h.cmps e he.1]

/-- Forgetting every register that changed. -/
theorem FactsHold.killAll : ∀ (ds : List VReg) {f : Facts} {st st' : IRState}, FactsHold f st →
    (∀ r, r ∉ ds → st'.vregs r = st.vregs r) → FactsHold (ds.foldl Facts.kill f) st'
  | [], f, st, st', h, same => by
    exact ⟨fun e he => by rw [same _ (by simp), h.consts e he],
      fun e he => by rw [same _ (by simp), same _ (by simp), h.adds e he],
      fun e he => by rw [same _ (by simp), same _ (by simp), same _ (by simp), h.cmps e he]⟩
  | d :: ds, f, st, st', h, same => by
    -- the state with `d` alone changed
    let mid : IRState := { st with vregs := fun r => if r = d then st'.vregs r else st.vregs r }
    have h1 : FactsHold (f.kill d) mid := h.kill fun r hr => ite_eq_right hr
    refine FactsHold.killAll ds h1 fun r hr => ?_
    by_cases e : r = d
    · exact (ite_eq_left e).symm
    · exact (same r (by simp [e, hr])).trans (ite_eq_right e).symm

theorem setVReg_same {st : IRState} {d : VReg} {v : UInt64} : (st.setVReg d v).vregs d = v := by
  simp [IRState.setVReg]

theorem setVReg_other {st : IRState} {d r : VReg} {v : UInt64} (h : r ≠ d) : (st.setVReg d v).vregs r = st.vregs r := by
  simp [IRState.setVReg, h]

theorem bindParallelVals_other : ∀ (bs : List (VReg × UInt64)) (st : IRState) {r : VReg}, r ∉ bs.map (·.1) →
    (bindParallelVals st bs).vregs r = st.vregs r
  | [], _, _, _ => rfl
  | (p, v) :: bs, st, r, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    exact (bindParallelVals_other bs (st.setVReg p v) h.2).trans (setVReg_other h.1)

theorem FactsHold.enter {f : Facts} {st : IRState} {ps args : Array VReg} (h : FactsHold f st) :
    FactsHold (f.enter ps) (LowerProofs.bindBlockParams ps args st) := by
  unfold Facts.enter LowerProofs.bindBlockParams
  rw [← Array.foldl_toList]
  refine h.killAll _ fun r hr => bindParallelVals_other _ _ fun mem => hr ?_
  obtain ⟨⟨p, v⟩, hp, rfl⟩ := List.mem_map.1 mem
  exact (List.of_mem_zip hp).1

/-! ## One statement -/

/-- A plain statement changes no register but the ones it defines. -/
theorem evalIRStmt_other {s : Stmt} {st st' : IRState} (h : evalIRStmt s st = some st') (r : VReg)
    (hr : r ∉ s.defRegs) : st'.vregs r = st.vregs r := by
  cases s <;> simp only [evalIRStmt, Stmt.defRegs, List.mem_singleton, reduceCtorEq] at h hr
  all_goals (try split at h)
  all_goals (try split at h)
  all_goals (try cases h)
  all_goals first
    | rfl
    | exact setVReg_other hr

theorem FactsHold.addBase {g : Facts} {st : IRState} {d l : VReg} {k : UInt64} (h : FactsHold g st)
    (value : st.vregs d = st.vregs l + k) : FactsHold (g.addBase d l k) st := by
  have extend : ∀ (b : VReg) (j : UInt64), st.vregs d = st.vregs b + j →
      FactsHold { g with adds := (d, b, j) :: g.adds } st := fun b j e => by
    refine ⟨h.consts, fun x hx => ?_, h.cmps⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact e
    · exact h.adds x hx
  unfold Facts.addBase
  split
  case h_2 => exact extend l k value
  case h_1 b j found =>
    split
    case isFalse => exact h
    refine extend b (j + k) ?_
    obtain ⟨e, he, eq⟩ := Option.map_eq_some_iff.1 found
    have key : e.1 = l := by simpa using List.find?_some he
    have := h.adds e (List.mem_of_find?_eq_some he)
    rw [key, eq] at this
    rw [value, this, UInt64.add_assoc]

private theorem const_of {f : Facts} {st : IRState} {r : VReg} {k : UInt64} (h : FactsHold f st)
    (found : f.const? r = some k) : st.vregs r = k := by
  obtain ⟨e, he, eq⟩ := Option.map_eq_some_iff.1 found
  have key : e.1 = r := by simpa using List.find?_some he
  rw [← key, ← eq]
  exact h.consts e (List.mem_of_find?_eq_some he)

private theorem add_of {f : Facts} {st : IRState} {r b : VReg} {k : UInt64} (h : FactsHold f st)
    (found : f.add? r = some (b, k)) : st.vregs r = st.vregs b + k := by
  obtain ⟨e, he, eq⟩ := Option.map_eq_some_iff.1 found
  have key : e.1 = r := by simpa using List.find?_some he
  have := h.adds e (List.mem_of_find?_eq_some he)
  rwa [key, eq] at this

private theorem cmp_of {f : Facts} {st : IRState} {r l r' : VReg} {op : CmpOp} (h : FactsHold f st)
    (found : f.cmp? r = some (op, l, r')) :
    st.vregs r = if op.evalU64 (st.vregs l) (st.vregs r') then 1 else 0 := by
  obtain ⟨e, he, eq⟩ := Option.map_eq_some_iff.1 found
  have key : e.1 = r := by simpa using List.find?_some he
  have := h.cmps e (List.mem_of_find?_eq_some he)
  rwa [key, eq] at this

/-- The facts after a plain statement hold after it. -/
theorem FactsHold.step_plain {f : Facts} {s : Stmt} {st st' : IRState} (h : FactsHold f st)
    (run : evalIRStmt s st = some st') : FactsHold (f.step s) st' := by
  unfold Facts.step
  split
  case h_1 none_ => 
    exact h.killAll [] fun r _ => evalIRStmt_other run r (by simp [none_])
  case h_2 d more defs =>
    have killed : FactsHold (more.foldl Facts.kill (f.kill d)) st' :=
      h.killAll (d :: more) fun r hr => evalIRStmt_other run r (defs ▸ hr)
    cases s
    case constImm d' k =>
      cases defs; cases run
      dsimp only
      refine ⟨fun e he => ?_, killed.adds, killed.cmps⟩
      rcases List.mem_cons.1 he with rfl | he
      · exact setVReg_same
      · exact killed.consts e he
    case binOp op d' l r =>
      cases op
      case add64 =>
        cases defs
        simp only [evalIRStmt, show (BinOp.add64 == BinOp.div64 || BinOp.add64 == BinOp.mod64) = false from rfl,
          show (BinOp.add64 == BinOp.div32 || BinOp.add64 == BinOp.mod32) = false from rfl, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at run
        subst run
        have value : (st.setVReg d (evalBinOp .add64 (st.vregs l) (st.vregs r))).vregs d =
            st.vregs l + st.vregs r := setVReg_same
        dsimp only
        split
        case h_1 k found =>
          split
          case isFalse => exact killed
          case isTrue ne =>
            refine killed.addBase ?_
            rw [value, const_of h found, setVReg_other (by simpa using ne)]
        case h_2 =>
          split
          case h_2 => exact killed
          case h_1 k found =>
            split
            case isFalse => exact killed
            case isTrue ne =>
              refine killed.addBase ?_
              rw [value, const_of h found, setVReg_other (by simpa using ne), UInt64.add_comm]
      all_goals exact killed
    case binImm op d' l i =>
      cases op
      case add64 =>
        cases defs
        simp only [evalIRStmt, show (BinOp.add64 == BinOp.div64 || BinOp.add64 == BinOp.mod64) = false from rfl,
          show (BinOp.add64 == BinOp.div32 || BinOp.add64 == BinOp.mod32) = false from rfl, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at run
        subst run
        dsimp only
        split
        case isFalse => exact killed
        case isTrue ne =>
          refine killed.addBase ?_
          rw [setVReg_same, setVReg_other (by simpa using ne)]
          rfl
      all_goals exact killed
    case cmp op d' l r =>
      cases defs
      simp only [evalIRStmt, Option.some.injEq] at run
      subst run
      dsimp only
      split
      case isFalse => exact killed
      case isTrue ne =>
        simp only [Bool.and_eq_true, bne_iff_ne] at ne
        refine ⟨killed.consts, killed.adds, fun e he => ?_⟩
        rcases List.mem_cons.1 he with rfl | he
        · simp only [setVReg_same, setVReg_other ne.1, setVReg_other ne.2]
        · exact killed.cmps e he
    all_goals exact killed

/-- A statement that is not plain only forgets. -/
theorem FactsHold.step_other {f : Facts} {s : Stmt} {st st' : IRState} (h : FactsHold f st)
    (other : isPlainStmt s = false) (same : ∀ r, r ∉ s.defRegs → st'.vregs r = st.vregs r) :
    FactsHold (f.step s) st' := by
  unfold Facts.step
  split
  case h_1 none_ => exact h.killAll [] fun r _ => same r (by simp [none_])
  case h_2 d more defs =>
    have killed : FactsHold (more.foldl Facts.kill (f.kill d)) st' :=
      h.killAll (d :: more) fun r hr => same r (defs ▸ hr)
    cases s <;> simp only [isPlainStmt, Bool.true_eq_false] at other
    all_goals exact killed

/-- Where the facts hold, a rewritten statement does what the raw one does, at the same addresses. -/
theorem checkStmt_sound {f : Facts} {s t : Stmt} {st : IRState} (h : FactsHold f st)
    (ok : checkStmt f s t = true) :
    t = s ∨ isPlainStmt s = true ∧ isPlainStmt t = true ∧ evalIRStmt t st = evalIRStmt s st ∧
      (∀ S : UInt64 → Prop, stmtMemDisjointFromSpills S st t → stmtMemDisjointFromSpills S st s) ∧
      (∀ d n, s ≠ .alloc d n) ∧ (∀ d n, t ≠ .alloc d n) := by
  unfold checkStmt at ok
  rw [Bool.or_eq_true] at ok
  rcases ok with same | ok
  · exact .inl (of_decide_eq_true same).symm
  have addr : ∀ {b b' : VReg} {o o' : Int16}, checkAddr f b o b' o' = true →
      st.vregs b' + signExt16 o' = st.vregs b + signExt16 o := by
    intro b b' o o' c
    unfold checkAddr at c
    rw [Bool.or_eq_true] at c
    rcases c with c | c
    · simp only [Bool.and_eq_true, beq_iff_eq] at c
      rw [c.1, c.2]
    · split at c
      case h_2 => cases c
      case h_1 b0 k found =>
        simp only [Bool.and_eq_true, beq_iff_eq] at c
        rw [c.1, c.2, add_of h found, UInt64.add_assoc]
  split at ok
  case h_5 => cases ok
  case h_1 op d l r op' d' x i =>
    refine .inr (And.intro rfl (And.intro rfl (And.intro ?_ (And.intro (fun _ _ => trivial)
      (And.intro (fun _ _ => Stmt.noConfusion) (fun _ _ => Stmt.noConfusion))))))
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ok
    obtain ⟨rfl, ok⟩ := ok
    rcases ok with ⟨rfl, ok⟩ | ⟨⟨⟨rfl, comm⟩, rfl⟩, found⟩
    · split at ok
      case h_2 => cases ok
      case h_1 k found =>
        have value := const_of h found
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ok
        rcases ok with ⟨⟨imm, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, hi⟩
        · cases op' <;> simp only [immOp, Bool.false_eq_true] at imm <;>
            simp [evalIRStmt, evalBinImm, evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, value]
        · simp [evalIRStmt, evalBinImm, evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, value, hi, UInt64.sub_eq_add_neg]
    · have value := const_of h found
      cases op' <;> simp only [commOp, Bool.false_eq_true] at comm <;>
        simp [evalIRStmt, evalBinImm, evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, value, UInt64.add_comm,
          UInt64.mul_comm, UInt64.and_comm, UInt64.or_comm, UInt64.xor_comm]
  case h_2 sz d b o sz' d' b' o' =>
    simp only [Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨rfl, rfl⟩, c⟩ := ok
    refine .inr ⟨rfl, rfl, by simp only [evalIRStmt, addr c], fun S dis => ?_, fun _ _ => Stmt.noConfusion,
      fun _ _ => Stmt.noConfusion⟩
    simpa only [stmtMemDisjointFromSpills, addr c] using dis
  case h_3 sz b o v sz' b' o' v' =>
    simp only [Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨rfl, rfl⟩, c⟩ := ok
    refine .inr ⟨rfl, rfl, by simp only [evalIRStmt, addr c], fun S dis => ?_, fun _ _ => Stmt.noConfusion,
      fun _ _ => Stmt.noConfusion⟩
    simpa only [stmtMemDisjointFromSpills, addr c] using dis
  case h_4 sz b o v sz' b' o' v' =>
    simp only [Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨rfl, rfl⟩, c⟩ := ok
    refine .inr ⟨rfl, rfl, by simp only [evalIRStmt, addr c], fun S dis => ?_, fun _ _ => Stmt.noConfusion,
      fun _ _ => Stmt.noConfusion⟩
    simpa only [stmtMemDisjointFromSpills, addr c] using dis

/-! ## Terminators -/

private theorem negCmp_eval (op : CmpOp) (a b : UInt64) : (negCmp op).evalU64 a b = !(op.evalU64 a b) := by
  cases op <;> simp [negCmp, CmpOp.evalU64, bne, UInt64.not_lt, UInt64.not_le, Int64.not_lt, Int64.not_le,
    ← decide_not]

private theorem swapCmp_eval (op : CmpOp) (a b : UInt64) : (swapCmp op).evalU64 b a = op.evalU64 a b := by
  cases op <;> simp [swapCmp, CmpOp.evalU64, bne, BEq.comm (a := a)]

theorem checkFused_sound {f : Facts} {st : IRState} {op : CmpOp} {l r : VReg} {tB eB : BlockId}
    {tA eA : Array VReg} {u : Term} (h : FactsHold f st) (ok : checkFused f op l r tB tA eB eA u = true) :
    evalIRTerm u st =
      if op.evalU64 (st.vregs l) (st.vregs r) then .jump tB tA else .jump eB eA := by
  unfold checkFused at ok
  split at ok
  case h_3 => cases ok
  case h_1 op' l' r' tB' tA' eB' eA' =>
    simp only [Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := ok
    rfl
  case h_2 op' x i tB' tA' eB' eA' =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨side, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := ok
    have cond : op'.evalU64 (st.vregs x) (signExt32 i) = op.evalU64 (st.vregs l) (st.vregs r) := by
      rcases side with ⟨⟨rfl, rfl⟩, found⟩ | ⟨⟨rfl, rfl⟩, found⟩
      · rw [const_of h found]
      · rw [const_of h found, swapCmp_eval]
    simp only [evalIRTerm, cond]

theorem checkTerm_sound {f : Facts} {st : IRState} {t u : Term} (h : FactsHold f st)
    (ok : checkTerm f t u = true) : evalIRTerm u st = evalIRTerm t st := by
  unfold checkTerm at ok
  rw [Bool.or_eq_true] at ok
  rcases ok with same | ok
  · rw [of_decide_eq_true same]
  split at ok
  case h_2 => cases ok
  case h_1 bop c imm tB tA eB eA =>
    rw [Bool.and_eq_true] at ok
    obtain ⟨zero, ok⟩ := ok
    have zero : imm = 0 := by simpa using zero
    split at ok
    case h_2 => cases ok
    case h_1 op l r found =>
      have value := cmp_of h found
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ok
      have ext : signExt32 (0 : Int32) = 0 := by decide
      rcases ok with ⟨rfl, ok⟩ | ⟨rfl, ok⟩ <;> rw [checkFused_sound h ok] <;>
        simp only [evalIRTerm, zero, ext, value, negCmp_eval] <;>
        cases op.evalU64 (st.vregs l) (st.vregs r) <;> simp [CmpOp.evalU64]

/-! ## The run -/

/-- Raw cursor `a` and rewritten cursor `a'`: same place, same state. -/
structure Rel (a a' : IRCursor) : Prop where
  st : a'.st = a.st
  env : a'.env = a.env
  bid : a'.bid = a.bid
  code : ∃ (c : FuncFacts) (f fend : Facts) (A B : Block), checkFunc c a.func a'.func = true ∧
    findBlock? a.func.blocks.toList a.bid = some A ∧ findBlock? a'.func.blocks.toList a.bid = some B ∧
    A.params = B.params ∧ FactsHold f a.st ∧ checkStmts f a.stmts a'.stmts = some fend ∧
    checkTerm fend A.term B.term = true ∧
    ∀ t ∈ succs B.term, ∃ tb, findBlock? a'.func.blocks.toList t = some tb ∧ (c.at t).le (fend.enter tb.params) = true

private theorem checkFunc_parts {c : FuncFacts} {F G : Func} (h : checkFunc c F G = true) :
    F.params = G.params ∧ (c.at 0).le {} = true ∧ (findBlock? G.blocks.toList 0).isSome = true ∧
      ∀ B ∈ G.blocks.toList, ∃ A, findBlock? F.blocks.toList B.id = some A ∧
        checkBlock c G.blocks.toList A B = true := by
  unfold checkFunc at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, params⟩, _⟩, zero⟩, entry⟩, _⟩, all⟩ := h
  refine ⟨by simpa using params, zero, entry, fun B hB => ?_⟩
  have := List.all_eq_true.1 (by simpa only [Array.all_toList] using all) B hB
  split at this
  case h_2 => cases this
  case h_1 A found => exact ⟨A, found, this⟩

private theorem findBlock_mem {blocks : List Block} {id : BlockId} {b : Block} (h : findBlock? blocks id = some b) :
    b ∈ blocks ∧ b.id = id :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- Entering a block of an accepted pair. -/
theorem Rel.enter {c : FuncFacts} {F G : Func} {id : BlockId} {B : Block} {st : IRState} {env : SvmMeta}
    (ok : checkFunc c F G = true) (found : findBlock? G.blocks.toList id = some B) (facts : FactsHold (c.at id) st) :
    ∃ A, findBlock? F.blocks.toList id = some A ∧ A.params = B.params ∧
      Rel { func := F, bid := id, stmts := A.stmts.toList, st := st, env := env }
        { func := G, bid := id, stmts := B.stmts.toList, st := st, env := env } := by
  obtain ⟨mem, rfl⟩ := findBlock_mem found
  obtain ⟨A, hA, block⟩ := (checkFunc_parts ok).2.2.2 B mem
  unfold checkBlock at block
  simp only [Bool.and_eq_true] at block
  obtain ⟨⟨_, params⟩, rest⟩ := block
  have params : A.params = B.params := by simpa using params
  split at rest
  case h_2 => cases rest
  case h_1 fend run =>
    simp only [Bool.and_eq_true, List.all_eq_true] at rest
    refine ⟨A, hA, params, rfl, rfl, rfl, c, c.at B.id, fend, A, B, ok, hA, found, params, facts, run, rest.1,
      fun t ht => ?_⟩
    have := rest.2 t ht
    split at this
    case h_2 => cases this
    case h_1 tb htb => exact ⟨tb, htb, this⟩

private theorem succs_jump {t : Term} {st : IRState} {tgt : BlockId} {args : Array VReg}
    (h : evalIRTerm t st = .jump tgt args) : tgt ∈ succs t := by
  cases t <;> simp only [evalIRTerm, reduceCtorEq] at h
  all_goals (try split at h)
  all_goals (cases h; simp [succs])

/-- The first statement of the two lists, and what is left. -/
private theorem checkStmts_cons {f fend : Facts} {s : Stmt} {rest ts : List Stmt}
    (h : checkStmts f (s :: rest) ts = some fend) :
    ∃ t ts', ts = t :: ts' ∧ checkStmt f s t = true ∧ checkStmts (f.step s) rest ts' = some fend := by
  cases ts with
  | nil => simp [checkStmts] at h
  | cons t ts' =>
    simp only [checkStmts] at h
    split at h
    case isFalse => cases h
    case isTrue ok => exact ⟨t, ts', rfl, ok, h⟩

private theorem checkStmts_nil {f fend : Facts} {ts : List Stmt} (h : checkStmts f [] ts = some fend) :
    ts = [] ∧ fend = f := by
  cases ts with
  | nil => simp [checkStmts] at h; exact ⟨rfl, h.symm⟩
  | cons => simp [checkStmts] at h

/-- After the first statement, with any state the facts allow. -/
theorem Rel.next {a a' : IRCursor} (h : Rel a a') {s : Stmt} {rest : List Stmt} (head : a.stmts = s :: rest) :
    ∃ t ts' f, a'.stmts = t :: ts' ∧ checkStmt f s t = true ∧ FactsHold f a.st ∧
      ∀ (st' : IRState) (env' : SvmMeta), FactsHold (f.step s) st' →
        Rel { a with stmts := rest, st := st', env := env' } { a' with stmts := ts', st := st', env := env' } := by
  obtain ⟨_, _, bid, c, f, fend, A, B, ok, hA, hB, params, facts, run, term, out⟩ := h
  rw [head] at run
  obtain ⟨t, ts', e, one, run⟩ := checkStmts_cons run
  exact ⟨t, ts', f, e, one, facts, fun st' env' holds =>
    ⟨rfl, rfl, bid, c, f.step s, fend, A, B, ok, hA, hB, params, holds, run, term, out⟩⟩

/-- At the end of a block the rewritten terminator does the same. -/
theorem Rel.term {a a' : IRCursor} (h : Rel a a') (done : a.stmts = []) {A : Block}
    (found : findBlock? a.func.blocks.toList a.bid = some A) :
    a'.stmts = [] ∧ ∃ B, findBlock? a'.func.blocks.toList a'.bid = some B ∧
      evalIRTerm B.term a'.st = evalIRTerm A.term a.st := by
  obtain ⟨st, _, bid, c, f, fend, A', B, _, hA, hB, _, facts, run, term, _⟩ := h
  rw [done] at run
  obtain ⟨e, rfl⟩ := checkStmts_nil run
  rw [found] at hA
  cases hA
  exact ⟨e, B, bid ▸ hB, by rw [st]; exact checkTerm_sound facts term⟩

private theorem helper_pair : ∀ (facts : List FuncFacts) (fs gs : List Func) {lbl : String} {hf : Func},
    checkFuncs facts fs gs = true → findHelper? fs lbl = some hf →
    ∃ c hg, findHelper? gs lbl = some hg ∧ checkFunc c hf hg = true
  | _, [], _, _, _, _, found => by simp [findHelper?] at found
  | [], _ :: _, [], _, _, h, _ => by simp [checkFuncs] at h
  | [], _ :: _, _ :: _, _, _, h, _ => by simp [checkFuncs] at h
  | _ :: _, _ :: _, [], _, _, h, _ => by simp [checkFuncs] at h
  | c :: cs, f :: fs, g :: gs, lbl, hf, h, found => by
    simp only [checkFuncs, Bool.and_eq_true] at h
    have label : f.labelPrefix = g.labelPrefix := by
      have := h.1
      unfold checkFunc at this
      simp only [Bool.and_eq_true] at this
      simpa using this.1.1.1.1.1.1.1.2
    by_cases e : f.labelPrefix = lbl
    · have : f = hf := by simpa [findHelper?, e] using found
      subst this
      exact ⟨c, g, by simp [findHelper?, ← label, e], h.1⟩
    · have found' : findHelper? fs lbl = some hf := by simpa [findHelper?, e] using found
      obtain ⟨c', hg, a, b⟩ := helper_pair cs fs gs h.2 found'
      refine ⟨c', hg, ?_, b⟩
      have e' : g.labelPrefix ≠ lbl := label ▸ e
      simpa [findHelper?, e'] using a

section Programs

variable {facts : List FuncFacts} {raw norm : Program} (ok : checkNormal facts raw norm = true)
include ok

/-- A call of `raw` enters the rewritten helper with the same registers. -/
theorem Rel.call {name : String} {hf : Func} {blk : Block} {vals : List UInt64} {mem : UInt64 → UInt8}
    {sp ro : UInt64} {bytes : ByteArray} {env : SvmMeta}
    (helper : findHelper? raw.helpers.toList name = some hf) (entry : findBlock? hf.blocks.toList 0 = some blk) :
    ∃ hg blk', findHelper? norm.helpers.toList name = some hg ∧ findBlock? hg.blocks.toList 0 = some blk' ∧
      hg.params = hf.params ∧
      Rel { func := hf, bid := 0, stmts := blk.stmts.toList, st := initFuncIRState hf vals mem sp ro bytes, env := env }
        { func := hg, bid := 0, stmts := blk'.stmts.toList, st := initFuncIRState hg vals mem sp ro bytes,
          env := env } := by
  unfold checkNormal at ok
  rw [Bool.and_eq_true] at ok
  cases facts with
  | nil => simp at ok
  | cons c cs =>
    have helpers := (Bool.and_eq_true _ _ ▸ ok.1 : _ ∧ _).2
    obtain ⟨c', hg, found, pair⟩ := helper_pair cs _ _ helpers helper
    obtain ⟨params, zero, some0, _⟩ := checkFunc_parts pair
    obtain ⟨blk', entry'⟩ := Option.isSome_iff_exists.1 some0
    have same : initFuncIRState hg vals mem sp ro bytes = initFuncIRState hf vals mem sp ro bytes := by
      simp only [initFuncIRState, params]
    obtain ⟨A, hA, _, rel⟩ := Rel.enter (env := env) (st := initFuncIRState hf vals mem sp ro bytes) pair entry'
      (FactsHold.of_le_empty zero _)
    rw [entry] at hA
    cases hA
    exact ⟨hg, blk', found, entry', params.symm, same ▸ rel⟩

/-- The rewritten program starts where `raw` starts. -/
theorem Rel.init {x : Input} {blk : Block} (entry : findBlock? raw.entry.blocks.toList 0 = some blk) :
    ∃ blk', findBlock? norm.entry.blocks.toList 0 = some blk' ∧ Rel (initCursor raw x blk) (initCursor norm x blk') := by
  unfold checkNormal at ok
  rw [Bool.and_eq_true] at ok
  obtain ⟨funcs, data⟩ := ok
  have rodata : norm.rodata = raw.rodata := by
    have : raw.rodata.data = norm.rodata.data := by simpa using data
    exact (ByteArray.ext this).symm
  cases facts with
  | nil => cases funcs
  | cons c cs =>
    have pair := (Bool.and_eq_true _ _ ▸ funcs : _ ∧ _).1
    obtain ⟨params, zero, some0, _⟩ := checkFunc_parts pair
    obtain ⟨blk', entry'⟩ := Option.isSome_iff_exists.1 some0
    have same : (initCursor norm x blk').st = (initCursor raw x blk).st := by
      simp only [initCursor, initFuncIRState, params, rodata]
    obtain ⟨A, hA, _, rel⟩ := Rel.enter (env := x.hostState) (st := (initCursor raw x blk).st) pair entry'
      (FactsHold.of_le_empty zero _)
    rw [entry] at hA
    cases hA
    refine ⟨blk', entry', ?_⟩
    have : initCursor norm x blk' =
        IRCursor.mk norm.entry 0 blk'.stmts.toList (initCursor raw x blk).st x.hostState := by
      rw [← same]
      rfl
    rw [this]
    exact rel

set_option linter.unusedSectionVars false in
mutual

/-- A step of `raw` is a step of `norm`. -/
theorem sim_step {a a' b : IRCursor} (h : Rel a a') : IRStep raw a b → ∃ b', IRStep norm a' b' ∧ Rel b b'
  | .plain (s := s) (st1 := st1) head plain run => by
    obtain ⟨t, ts', f, e, one, holds, next⟩ := h.next head
    have same : isPlainStmt t = true ∧ evalIRStmt t a'.st = some st1 := by
      rw [h.st]
      rcases checkStmt_sound holds one with rfl | ⟨_, p, eq, _⟩
      · exact ⟨plain, run⟩
      · exact ⟨p, eq.trans run⟩
    exact ⟨_, .plain e same.1 same.2, next st1 _ (holds.step_plain run) |> fun r => h.env ▸ r⟩
  | .syscall (dst? := dst?) (rv := rv) (mem' := mem') (env' := env') head run => by
    obtain ⟨t, ts', f, e, one, holds, next⟩ := h.next head
    obtain rfl : t = _ := (checkStmt_sound holds one).resolve_right fun w => by cases w.1
    refine ⟨_, .syscall e (by rw [h.st, h.env]; exact run), ?_⟩
    rw [h.st]
    refine next _ _ (holds.step_other rfl fun r hr => ?_)
    cases dst? with
    | none => rfl
    | some d => exact setVReg_other (by simpa [Stmt.defRegs] using hr)
  | .call (dst? := dst?) (args := args) (hf := hf) (blk0 := blk0) (rv := rv) (mem' := mem') head helper size entry
      body done => by
    obtain ⟨t, ts', f, e, one, holds, next⟩ := h.next head
    obtain rfl : t = _ := (checkStmt_sound holds one).resolve_right fun w => by cases w.1
    obtain ⟨hg, blk', helper', entry', params, rel⟩ := Rel.call ok (vals := args.toList.map a.st.vregs)
      (mem := a.st.mem) (sp := a.st.stackPtr + 4096) (ro := a.st.rodataBase) (bytes := a.st.rodataBytes)
      (env := a.env) helper entry
    obtain ⟨ce', body', rel'⟩ := sim_segs rel body
    obtain ⟨dstmts, blkA, found, value, memory, host⟩ := done
    obtain ⟨dstmts', B, found', value'⟩ := rel'.term dstmts found
    have done' : ce'.Ret rv mem' _ := ⟨dstmts', B, found', value'.trans value, rel'.st ▸ memory, rel'.env.trans host⟩
    refine ⟨_, .call e helper' (params ▸ size) entry' (by rw [h.st, h.env]; exact body') done', ?_⟩
    rw [h.st]
    refine next _ _ (holds.step_other rfl fun r hr => ?_)
    cases dst? with
    | none => rfl
    | some d => exact setVReg_other (by simpa [Stmt.defRegs] using hr)
  | .callTagWord (t := tag) (w := word) (args := args) (hf := hf) (blk0 := blk0) (a := x) (b := y) (mem' := mem')
      head helper size entry body done => by
    obtain ⟨t, ts', f, e, one, holds, next⟩ := h.next head
    obtain rfl : t = _ := (checkStmt_sound holds one).resolve_right fun w => by cases w.1
    obtain ⟨hg, blk', helper', entry', params, rel⟩ := Rel.call ok (vals := args.toList.map a.st.vregs)
      (mem := a.st.mem) (sp := a.st.stackPtr + 4096) (ro := a.st.rodataBase) (bytes := a.st.rodataBytes)
      (env := a.env) helper entry
    obtain ⟨ce', body', rel'⟩ := sim_segs rel body
    obtain ⟨dstmts, blkA, found, value, memory, host⟩ := done
    obtain ⟨dstmts', B, found', value'⟩ := rel'.term dstmts found
    have done' : ce'.RetTagWord x y mem' _ :=
      ⟨dstmts', B, found', value'.trans value, rel'.st ▸ memory, rel'.env.trans host⟩
    refine ⟨_, .callTagWord e helper' (params ▸ size) entry' (by rw [h.st, h.env]; exact body') done', ?_⟩
    rw [h.st]
    exact next _ _ (holds.step_other rfl fun r hr => tagWordResult_vreg_ne _ _ _ _ _ _ r hr)
  | .jump (blk := blk) (tb := tb) (tgt := tgt) (args := args) done found value target size => by
    obtain ⟨st, env, bid, c, f, fend, A, B, pair, hA, hB, params, facts, run, term, out⟩ := h
    rw [done] at run
    obtain ⟨dstmts', rfl⟩ := checkStmts_nil run
    rw [found] at hA
    cases hA
    have value' : evalIRTerm B.term a.st = .jump tgt args := (checkTerm_sound facts term).trans value
    obtain ⟨tb', target', le⟩ := out tgt (succs_jump value')
    obtain ⟨A2, hA2, params2, rel⟩ := Rel.enter (env := a.env) (st := LowerProofs.bindBlockParams tb'.params args a.st)
      pair target' (FactsHold.of_le le facts.enter)
    rw [target] at hA2
    cases hA2
    have step : IRStep norm a' { a' with bid := tgt, stmts := tb'.stmts.toList,
                                          st := LowerProofs.bindBlockParams tb'.params args a'.st } :=
      .jump dstmts' (bid ▸ hB) (st ▸ value') target' (params2 ▸ size)
    refine ⟨_, step, ?_⟩
    rw [st, env, params2]
    exact rel

theorem sim_segs {a a' b : IRCursor} (h : Rel a a') : IRSegs raw a b → ∃ b', IRSegs norm a' b' ∧ Rel b b'
  | .refl _ => ⟨a', .refl _, h⟩
  | .step one rest => by
    obtain ⟨m, step, rel⟩ := sim_step h one
    obtain ⟨b', segs, rel'⟩ := sim_segs rel rest
    exact ⟨b', .step step segs, rel'⟩

end

omit ok in
/-- What stays away from `S` at a rewritten statement stays away at the raw one. -/
theorem Rel.disjoint {a a' : IRCursor} (h : Rel a a') {s : Stmt} {rest : List Stmt} (head : a.stmts = s :: rest) :
    ∃ t ts', a'.stmts = t :: ts' ∧ ((∀ d n, s ≠ .alloc d n) → ∀ d n, t ≠ .alloc d n) ∧
      ∀ S : UInt64 → Prop, stmtMemDisjointFromSpills S a'.st t → stmtMemDisjointFromSpills S a.st s := by
  obtain ⟨t, ts', f, e, one, holds, _⟩ := h.next head
  rcases checkStmt_sound holds one with rfl | ⟨_, _, _, dis, _, noAlloc⟩
  · exact ⟨t, ts', e, id, fun _ d => h.st ▸ d⟩
  · exact ⟨t, ts', e, fun _ => noAlloc, fun S d => dis S (h.st ▸ d)⟩

end Programs

/-! ## Backward: a run of the rewrite is a run of `raw`

Each rewritten statement and terminator evaluates as the raw one does, so the two runs go step by step both ways. -/

private theorem checkStmts_cons_back {f fend : Facts} {t : Stmt} {ss ts : List Stmt}
    (h : checkStmts f ss (t :: ts) = some fend) :
    ∃ s rest, ss = s :: rest ∧ checkStmt f s t = true ∧ checkStmts (f.step s) rest ts = some fend := by
  cases ss with
  | nil => cases (checkStmts_nil h).1
  | cons s rest =>
    obtain ⟨t', ts', same, one, run⟩ := checkStmts_cons h
    cases same
    exact ⟨s, rest, rfl, one, run⟩

private theorem checkStmts_nil_back {f fend : Facts} {ss : List Stmt} (h : checkStmts f ss [] = some fend) :
    ss = [] ∧ fend = f := by
  cases ss with
  | nil => exact ⟨rfl, (checkStmts_nil h).2⟩
  | cons s rest =>
    obtain ⟨_, _, same, _⟩ := checkStmts_cons h
    cases same

/-- `Rel.next`, from the rewritten side. -/
theorem Rel.next_back {a a' : IRCursor} (h : Rel a a') {t : Stmt} {ts : List Stmt} (head : a'.stmts = t :: ts) :
    ∃ s rest f, a.stmts = s :: rest ∧ checkStmt f s t = true ∧ FactsHold f a.st ∧
      ∀ (st' : IRState) (env' : SvmMeta), FactsHold (f.step s) st' →
        Rel { a with stmts := rest, st := st', env := env' } { a' with stmts := ts, st := st', env := env' } := by
  obtain ⟨_, _, bid, c, f, fend, A, B, ok, hA, hB, params, facts, run, term, out⟩ := h
  rw [head] at run
  obtain ⟨s, rest, e, one, run⟩ := checkStmts_cons_back run
  exact ⟨s, rest, f, e, one, facts, fun st' env' holds =>
    ⟨rfl, rfl, bid, c, f.step s, fend, A, B, ok, hA, hB, params, holds, run, term, out⟩⟩

private theorem helper_pair_back : ∀ (facts : List FuncFacts) (fs gs : List Func) {lbl : String} {hg : Func},
    checkFuncs facts fs gs = true → findHelper? gs lbl = some hg →
    ∃ c hf, findHelper? fs lbl = some hf ∧ checkFunc c hf hg = true
  | _, _, [], _, _, _, found => by simp [findHelper?] at found
  | [], [], _ :: _, _, _, h, _ => by simp [checkFuncs] at h
  | [], _ :: _, _ :: _, _, _, h, _ => by simp [checkFuncs] at h
  | _ :: _, [], _ :: _, _, _, h, _ => by simp [checkFuncs] at h
  | c :: cs, f :: fs, g :: gs, lbl, hg, h, found => by
    simp only [checkFuncs, Bool.and_eq_true] at h
    have label : f.labelPrefix = g.labelPrefix := by
      have := h.1
      unfold checkFunc at this
      simp only [Bool.and_eq_true] at this
      simpa using this.1.1.1.1.1.1.1.2
    by_cases e : g.labelPrefix = lbl
    · have : g = hg := by simpa [findHelper?, e] using found
      subst this
      exact ⟨c, f, by simp [findHelper?, label, e], h.1⟩
    · have found' : findHelper? gs lbl = some hg := by simpa [findHelper?, e] using found
      obtain ⟨c', hf, a, b⟩ := helper_pair_back cs fs gs h.2 found'
      refine ⟨c', hf, ?_, b⟩
      have e' : f.labelPrefix ≠ lbl := label ▸ e
      simpa [findHelper?, e'] using a

section Back

variable {facts : List FuncFacts} {raw norm : Program} (ok : checkNormal facts raw norm = true)
include ok

theorem Rel.call_back {name : String} {hg : Func} {blk' : Block} {vals : List UInt64} {mem : UInt64 → UInt8}
    {sp ro : UInt64} {bytes : ByteArray} {env : SvmMeta}
    (helper : findHelper? norm.helpers.toList name = some hg) (entry : findBlock? hg.blocks.toList 0 = some blk') :
    ∃ hf blk, findHelper? raw.helpers.toList name = some hf ∧ findBlock? hf.blocks.toList 0 = some blk ∧
      hg.params = hf.params ∧
      Rel { func := hf, bid := 0, stmts := blk.stmts.toList, st := initFuncIRState hf vals mem sp ro bytes, env := env }
        { func := hg, bid := 0, stmts := blk'.stmts.toList, st := initFuncIRState hg vals mem sp ro bytes,
          env := env } := by
  unfold checkNormal at ok
  rw [Bool.and_eq_true] at ok
  cases facts with
  | nil => simp at ok
  | cons c cs =>
    have helpers := (Bool.and_eq_true _ _ ▸ ok.1 : _ ∧ _).2
    obtain ⟨c', hf, found, pair⟩ := helper_pair_back cs _ _ helpers helper
    obtain ⟨params, zero, _, _⟩ := checkFunc_parts pair
    have same : initFuncIRState hg vals mem sp ro bytes = initFuncIRState hf vals mem sp ro bytes := by
      simp only [initFuncIRState, params]
    obtain ⟨A, hA, _, rel⟩ := Rel.enter (env := env) (st := initFuncIRState hf vals mem sp ro bytes) pair entry
      (FactsHold.of_le_empty zero _)
    exact ⟨hf, A, found, hA, params.symm, same ▸ rel⟩

theorem Rel.init_back {x : Input} {blk' : Block} (entry : findBlock? norm.entry.blocks.toList 0 = some blk') :
    ∃ blk, findBlock? raw.entry.blocks.toList 0 = some blk ∧ Rel (initCursor raw x blk) (initCursor norm x blk') := by
  unfold checkNormal at ok
  rw [Bool.and_eq_true] at ok
  obtain ⟨funcs, data⟩ := ok
  have rodata : norm.rodata = raw.rodata := by
    have : raw.rodata.data = norm.rodata.data := by simpa using data
    exact (ByteArray.ext this).symm
  cases facts with
  | nil => cases funcs
  | cons c cs =>
    have pair := (Bool.and_eq_true _ _ ▸ funcs : _ ∧ _).1
    obtain ⟨params, zero, _, _⟩ := checkFunc_parts pair
    have same : (initCursor norm x blk').st = (initCursor raw x blk').st := by
      simp only [initCursor, initFuncIRState, params, rodata]
    obtain ⟨A, hA, _, rel⟩ := Rel.enter (env := x.hostState) (st := (initCursor raw x blk').st) pair entry
      (FactsHold.of_le_empty zero _)
    refine ⟨A, hA, ?_⟩
    have : initCursor norm x blk' =
        IRCursor.mk norm.entry 0 blk'.stmts.toList (initCursor raw x blk').st x.hostState := by
      rw [← same]
      rfl
    rw [this]
    exact rel

set_option linter.unusedSectionVars false in
mutual

/-- A step of `norm` is a step of `raw`. -/
theorem sim_step_back {a a' b' : IRCursor} (h : Rel a a') : IRStep norm a' b' → ∃ b, IRStep raw a b ∧ Rel b b'
  | .plain (s := t) (st1 := st1) head plain run => by
    obtain ⟨s, rest, f, e, one, holds, next⟩ := h.next_back head
    have same : isPlainStmt s = true ∧ evalIRStmt s a.st = some st1 := by
      rw [h.st] at run
      rcases checkStmt_sound holds one with rfl | ⟨p, _, eq, _⟩
      · exact ⟨plain, run⟩
      · exact ⟨p, eq ▸ run⟩
    exact ⟨_, .plain e same.1 same.2, next st1 _ (holds.step_plain same.2) |> fun r => h.env.symm ▸ r⟩
  | .syscall (dst? := dst?) (rv := rv) (mem' := mem') (env' := env') head run => by
    obtain ⟨s, rest, f, e, one, holds, next⟩ := h.next_back head
    obtain rfl : _ = s := (checkStmt_sound holds one).resolve_right fun w => by cases w.2.1
    refine ⟨_, .syscall e (by rw [h.st, h.env] at run; exact run), ?_⟩
    rw [h.st]
    refine next _ _ (holds.step_other rfl fun r hr => ?_)
    cases dst? with
    | none => rfl
    | some d => exact setVReg_other (by simpa [Stmt.defRegs] using hr)
  | .call (dst? := dst?) (args := args) (hf := hg) (blk0 := blk') (rv := rv) (mem' := mem') head helper size entry
      body done => by
    obtain ⟨s, rest, f, e, one, holds, next⟩ := h.next_back head
    obtain rfl : _ = s := (checkStmt_sound holds one).resolve_right fun w => by cases w.2.1
    obtain ⟨hf, blk, helper', entry', params, rel⟩ := Rel.call_back ok (vals := args.toList.map a'.st.vregs)
      (mem := a'.st.mem) (sp := a'.st.stackPtr + 4096) (ro := a'.st.rodataBase) (bytes := a'.st.rodataBytes)
      (env := a'.env) helper entry
    obtain ⟨ce, body', rel'⟩ := sim_segs_back rel body
    rw [h.st, h.env] at body'
    obtain ⟨dstmts', B, found', value, memory, host⟩ := done
    obtain ⟨c, fc, fend, A, B', _, hA, hB, _, facts', run, term, _⟩ := rel'.code
    rw [dstmts'] at run
    obtain ⟨dstmts, rfl⟩ := checkStmts_nil_back run
    rw [rel'.bid] at found'
    rw [found'] at hB
    cases hB
    have done' : ce.Ret rv mem' _ := ⟨dstmts, A, hA, (rel'.st ▸ (checkTerm_sound facts' term).symm.trans
      (by rw [← rel'.st]; exact value)), rel'.st ▸ memory, rel'.env.symm.trans host⟩
    refine ⟨_, .call e helper' (params ▸ size) entry' body' done', ?_⟩
    rw [h.st]
    refine next _ _ (holds.step_other rfl fun r hr => ?_)
    cases dst? with
    | none => rfl
    | some d => exact setVReg_other (by simpa [Stmt.defRegs] using hr)
  | .callTagWord (t := tag) (w := word) (args := args) (hf := hg) (blk0 := blk') (a := x) (b := y) (mem' := mem')
      head helper size entry body done => by
    obtain ⟨s, rest, f, e, one, holds, next⟩ := h.next_back head
    obtain rfl : _ = s := (checkStmt_sound holds one).resolve_right fun w => by cases w.2.1
    obtain ⟨hf, blk, helper', entry', params, rel⟩ := Rel.call_back ok (vals := args.toList.map a'.st.vregs)
      (mem := a'.st.mem) (sp := a'.st.stackPtr + 4096) (ro := a'.st.rodataBase) (bytes := a'.st.rodataBytes)
      (env := a'.env) helper entry
    obtain ⟨ce, body', rel'⟩ := sim_segs_back rel body
    rw [h.st, h.env] at body'
    obtain ⟨dstmts', B, found', value, memory, host⟩ := done
    obtain ⟨c, fc, fend, A, B', _, hA, hB, _, facts', run, term, _⟩ := rel'.code
    rw [dstmts'] at run
    obtain ⟨dstmts, rfl⟩ := checkStmts_nil_back run
    rw [rel'.bid] at found'
    rw [found'] at hB
    cases hB
    have done' : ce.RetTagWord x y mem' _ := ⟨dstmts, A, hA, (rel'.st ▸ (checkTerm_sound facts' term).symm.trans
      (by rw [← rel'.st]; exact value)), rel'.st ▸ memory, rel'.env.symm.trans host⟩
    refine ⟨_, .callTagWord e helper' (params ▸ size) entry' body' done', ?_⟩
    rw [h.st]
    exact next _ _ (holds.step_other rfl fun r hr => tagWordResult_vreg_ne _ _ _ _ _ _ r hr)
  | .jump (blk := B') (tb := tb') (tgt := tgt) (args := args) done found value target size => by
    obtain ⟨st, env, bid, c, f, fend, A, B, pair, hA, hB, params, facts, run, term, out⟩ := h
    rw [done] at run
    obtain ⟨dstmts, rfl⟩ := checkStmts_nil_back run
    rw [bid] at found
    rw [found] at hB
    cases hB
    rw [st] at value
    have value' : evalIRTerm A.term a.st = .jump tgt args := (checkTerm_sound facts term).symm.trans value
    obtain ⟨tb'', target', le⟩ := out tgt (succs_jump value)
    rw [target] at target'
    cases target'
    obtain ⟨A2, hA2, params2, rel⟩ := Rel.enter (env := a.env) (st := LowerProofs.bindBlockParams tb'.params args a.st)
      pair target (FactsHold.of_le le facts.enter)
    have step : IRStep raw a { a with bid := tgt, stmts := A2.stmts.toList,
                                      st := LowerProofs.bindBlockParams A2.params args a.st } :=
      .jump dstmts hA value' hA2 (params2 ▸ size)
    refine ⟨_, step, ?_⟩
    rw [st, env, params2]
    exact rel

theorem sim_segs_back {a a' b' : IRCursor} (h : Rel a a') : IRSegs norm a' b' → ∃ b, IRSegs raw a b ∧ Rel b b'
  | .refl _ => ⟨a, .refl _, h⟩
  | .step one rest => by
    obtain ⟨m, step, rel⟩ := sim_step_back h one
    obtain ⟨b, segs, rel'⟩ := sim_segs_back rel rest
    exact ⟨b, .step step segs, rel'⟩

end

end Back

end LeanSVM.Compiler.CellNormal

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.CellNormal."
