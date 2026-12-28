/-
  LeanSVM.Compiler.MachineReplayWalk (`lean-svm#173`): the machine replay check in one pass.

  `checkFunctionReplayFast` finds each block's terminator by generating the whole function once
  per block. Here the blocks are walked in order, each emitted once, and the terminator position
  is where the walk stands. `checkFunctionReplayFast_of_walk` shows that this is enough.
-/
import LeanSVM.Compiler.CodeTree
import LeanSVM.Compiler.MachineReplayFast
import LeanSVM.Compiler.EmitAppend

set_option autoImplicit false

deriving instance DecidableEq for LeanSVM.Compiler.Func

namespace LeanSVM.Compiler.MachineReplayWalk

open LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.Proofs LeanSVM.Compiler.MachineReplayFast
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.ProgramEdgeRefinement
open LeanSVM.Compiler.ProgramBlockRefinement LeanSVM.Compiler.ProgramCallRefinement
open LeanSVM.Compiler.ProgramEndToEnd LeanSVM.Compiler.MachineReplay

/-! ### Emission only appends -/

def Extends (a b : Array Insn) : Prop := a.toList <+: b.toList

theorem ext_refl (a : Array Insn) : Extends a a := List.prefix_refl _

theorem ext_trans {a b c : Array Insn} (h1 : Extends a b) (h2 : Extends b c) : Extends a c :=
  List.IsPrefix.trans h1 h2

theorem ext_push {o x : Array Insn} (i : Insn) (h : Extends o x) : Extends o (x.push i) := by
  unfold Extends at *
  rw [Array.toList_push]
  exact h.trans (List.prefix_append _ _)

theorem ext_const {o x : Array Insn} (r : Reg) (v : UInt64) (h : Extends o x) :
    Extends o (emitConst64 r v x) := by
  unfold emitConst64
  repeat' split
  all_goals exact ext_push _ h

theorem ext_load {o x : Array Insn} (ls : List (VReg × Loc)) (v : VReg) (r : Reg)
    (h : Extends o x) : Extends o (loadVRegL ls v r x).2 := by
  unfold loadVRegL loadVRegG
  split
  · exact h
  · exact ext_push _ h
  · exact ext_const _ _ h

theorem ext_store {o x : Array Insn} (ls : List (VReg × Loc)) (v : VReg) (r : Reg)
    (h : Extends o x) : Extends o (storeVRegL ls v r x) := by
  unfold storeVRegL storeVRegG
  repeat' split
  all_goals first
    | exact h
    | exact ext_push _ h

theorem ext_moves {o x : Array Insn} (m : Array (Loc × Loc)) (c t : Reg) (h : Extends o x) :
    Extends o (emitParallelLocMoves m c t x) := by
  rw [emitParallelLocMoves_append]
  unfold Extends at *
  rw [Array.toList_append]
  exact h.trans (List.prefix_append _ _)

theorem ext_single {o x : Array Insn} (d src : Loc) (t : Reg) (h : Extends o x) :
    Extends o (emitSingleLocMove d src t x) := by
  unfold emitSingleLocMove
  repeat' first
    | assumption
    | apply ext_push
    | apply ext_const
    | split

theorem ext_scale {o x : Array Insn} (sz : MemSize) (r : Reg) (h : Extends o x) :
    Extends o (emitRodataScale sz r x) := by
  unfold emitRodataScale
  repeat' split
  all_goals first
    | exact h
    | exact ext_push _ h

local macro "ext_tac" : tactic => `(tactic| repeat' first
  | assumption
  | apply ext_push
  | apply ext_const
  | apply ext_load
  | apply ext_store
  | apply ext_moves
  | apply ext_scale
  | split
  | dsimp only)

-- Without this a lemma about one of the two is tried on the other by unfolding both.
attribute [local irreducible] loadVRegL storeVRegL in
theorem ext_stmt {o x : Array Insn} (f : Func) (ls : List (VReg × Loc)) (s : Stmt) (c : Nat)
    (h : Extends o x) : Extends o (emitStmtL f ls s c x).1 := by
  unfold emitStmtL emitStmtWith
  cases s
  all_goals dsimp only
  all_goals ext_tac

theorem forIn_inv {α β : Type} (P : β → Prop) (g : α → β → Id (ForInStep β))
    (h : ∀ a b, P b → P (ForInStep.value (g a b))) :
    ∀ (l : List α) (b : β), P b → P (forIn (m := Id) l b g) := by
  intro l
  induction l with
  | nil => exact fun _ hb => hb
  | cons a rest ih =>
    intro b hb
    have hv := h a b hb
    rw [List.forIn_cons]
    show P (match g a b with
      | .done b' => b'
      | .yield b' => forIn (m := Id) rest b' g)
    cases hg : g a b with
    | done b' =>
      rw [hg] at hv
      exact hv
    | yield b' =>
      rw [hg] at hv
      exact ih b' hv

/-! ### Blocks -/

abbrev St := Array Insn × Nat

def headL (f : Func) (ls : List (VReg × Loc)) (b : Block) (s : St) : St :=
  emitHeadWith f (getLocL ls) (loadVRegL ls) (storeVRegL ls) (callArgMovesL ls) b s

def termL (f : Func) (ls : List (VReg × Loc)) (find : BlockId → Option Block) (t : Term)
    (next : Option BlockId) (s : St) : St :=
  emitTermWith f (getLocL ls) (loadVRegL ls) find t next s

def blocksL (f : Func) (ls : List (VReg × Loc)) (find : BlockId → Option Block)
    (l : List Block) (s : St) : St :=
  emitBlocksWith f (getLocL ls) (loadVRegL ls) (storeVRegL ls) (callArgMovesL ls) find l s

/-- The blocks `l`, the last one told that `after` follows it. -/
def walkTo (f : Func) (ls : List (VReg × Loc)) (find : BlockId → Option Block)
    (after : Option BlockId) : List Block → St → St
  | [], s => s
  | b :: rest, s =>
    walkTo f ls find after rest
      (termL f ls find b.term ((rest.head?.map (·.id)).or after) (headL f ls b s))

theorem blocksL_cons (f : Func) (ls : List (VReg × Loc)) (find : BlockId → Option Block)
    (b : Block) (rest : List Block) (s : St) :
    blocksL f ls find (b :: rest) s =
      blocksL f ls find rest
        (termL f ls find b.term (rest.head?.map (·.id)) (headL f ls b s)) := rfl

theorem blocksL_split (f : Func) (ls : List (VReg × Loc)) (find : BlockId → Option Block)
    (b : Block) (post : List Block) (pre : List Block) (s : St) :
    blocksL f ls find (pre ++ b :: post) s =
      blocksL f ls find (b :: post) (walkTo f ls find (some b.id) pre s) := by
  induction pre generalizing s with
  | nil => rfl
  | cons a rest ih =>
    have hn : ((rest ++ b :: post).head?.map (·.id)) =
        (rest.head?.map (·.id)).or (some b.id) := by
      cases rest
      all_goals rfl
    rw [List.cons_append, blocksL_cons, hn, ih]
    rfl

theorem ext_head {o : Array Insn} (f : Func) (ls : List (VReg × Loc)) (b : Block) (s : St)
    (h : Extends o (s.1.push (.label (blkLabel f b.id)))) : Extends o (headL f ls b s).1 := by
  unfold headL emitHeadWith
  simp only [Id.run, bind, pure, ← Array.forIn_toList]
  split
  all_goals
    refine forIn_inv (fun r : Array Insn × Nat => Extends o r.1) _ ?_ _ _ ?_
    · intro a r hr
      exact ext_stmt f ls a r.2 hr
  · exact ext_moves _ _ _ h
  · exact h

theorem ext_edge {o x : Array Insn} (ls : List (VReg × Loc)) (find : BlockId → Option Block)
    (t : BlockId) (args : Array VReg) (h : Extends o x) :
    Extends o (emitEdgeMovesWith (getLocL ls) find t args x) := by
  unfold emitEdgeMovesWith
  split
  · exact h
  · dsimp only
    split
    · exact h
    · exact ext_moves _ _ _ h

theorem ext_term {o : Array Insn} (f : Func) (ls : List (VReg × Loc))
    (find : BlockId → Option Block) (t : Term) (next : Option BlockId) (s : St)
    (h : Extends o s.1) : Extends o (termL f ls find t next s).1 := by
  unfold termL emitTermWith
  cases t
  all_goals simp only [Id.run, pure]
  all_goals repeat' first
    | assumption
    | apply ext_push
    | apply ext_load
    | apply ext_edge
    | apply ext_single
    | split
    | dsimp only

theorem ext_block {o : Array Insn} (f : Func) (ls : List (VReg × Loc))
    (find : BlockId → Option Block) (b : Block) (next : Option BlockId) (s : St)
    (h : Extends o (s.1.push (.label (blkLabel f b.id)))) :
    Extends o (termL f ls find b.term next (headL f ls b s)).1 :=
  ext_term f ls find _ _ _ (ext_head f ls b s h)

theorem ext_blocks {o : Array Insn} (f : Func) (ls : List (VReg × Loc))
    (find : BlockId → Option Block) (l : List Block) (s : St) (h : Extends o s.1) :
    Extends o (blocksL f ls find l s).1 := by
  induction l generalizing s with
  | nil => exact h
  | cons b rest ih =>
    rw [blocksL_cons]
    exact ih _ (ext_block f ls find b _ s (ext_push _ h))

/-! ### A function with one terminator replaced -/

theorem edge_congr (getL : VReg → Loc) (F G : BlockId → Option Block)
    (h : ∀ t, (F t).map (·.params) = (G t).map (·.params)) :
    isNoopEdgeWith getL F = isNoopEdgeWith getL G ∧
      emitEdgeMovesWith getL F = emitEdgeMovesWith getL G := by
  constructor
  · funext t args
    have ht := h t
    unfold isNoopEdgeWith
    cases hF : F t
    all_goals
      cases hG : G t
      all_goals simp_all
  · funext t args out
    have ht := h t
    unfold emitEdgeMovesWith
    cases hF : F t
    all_goals
      cases hG : G t
      all_goals simp_all

theorem walkTo_congr (f : Func) (ls : List (VReg × Loc)) (F G : BlockId → Option Block)
    (h : ∀ t, (F t).map (·.params) = (G t).map (·.params)) (after : Option BlockId)
    (l : List Block) (s : St) : walkTo f ls F after l s = walkTo f ls G after l s := by
  have ht : termL f ls F = termL f ls G := by
    funext t next st
    unfold termL emitTermWith
    rw [(edge_congr (getLocL ls) F G h).1, (edge_congr (getLocL ls) F G h).2]
  induction l generalizing s with
  | nil => rfl
  | cons b rest ih =>
    simp only [walkTo, ht]
    exact ih _

def findIn (l : List Block) : BlockId → Option Block :=
  fun t => ((l.map (fun b => (b.id, b))).reverse).lookup t

theorem lookup_params (g : Block → Block) (hid : ∀ b, (g b).id = b.id)
    (hp : ∀ b, (g b).params = b.params) (t : BlockId) (l : List Block) :
    (((l.map g).map (fun b => (b.id, b))).lookup t).map (·.params) =
      ((l.map (fun b => (b.id, b))).lookup t).map (·.params) := by
  induction l with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.map_cons, List.lookup_cons, hid]
    cases t == b.id
    · exact ih
    · simp [hp]

theorem findIn_params (g : Block → Block) (hid : ∀ b, (g b).id = b.id)
    (hp : ∀ b, (g b).params = b.params) (l : List Block) (t : BlockId) :
    (findIn l t).map (·.params) = (findIn (l.map g) t).map (·.params) := by
  unfold findIn
  rw [← List.map_reverse, ← List.map_reverse, ← List.map_reverse]
  exact (lookup_params g hid hp t l.reverse).symm

theorem generate_eq (f : Func) (blocks : Array Block) (ls : List (VReg × Loc)) :
    generateFuncCodeL f blocks ls = (blocksL f ls (findIn blocks.toList) blocks.toList (#[], 0)).1 :=
  rfl

/-! ### The terminator position -/

/-- No label of `code` occurs twice (what `checkLabels` gives). -/
def Unique (code : Array Insn) : Prop :=
  ∀ (i j : Nat) (n : String),
    code.toList[i]? = some (.label n) → code.toList[j]? = some (.label n) → i = j

theorem unique_of_checkLabels (whole code : Array Insn) (offset : Nat)
    (h : checkLabels whole code offset = true) : Unique code := by
  intro i j n hi hj
  have h1 : code[i]? = some (.label n) := by simpa using hi
  have h2 : code[j]? = some (.label n) := by simpa using hj
  have a := checkLabels_sound whole code offset h i n h1
  have b := checkLabels_sound whole code offset h j n h2
  rw [a] at b
  exact Nat.add_left_cancel (Option.some.inj b)

theorem findLabelList_at (n : String) (pre rest : List Insn) (h : Insn.label n ∉ pre) :
    findLabelList n (pre ++ .label n :: rest) = some pre.length := by
  induction pre with
  | nil => simp [findLabelList]
  | cons a t ih =>
    rw [List.mem_cons, not_or] at h
    have hr := ih h.2
    cases a
    case label m =>
      have hm : ¬ m = n := fun e => h.1 (by rw [e])
      simp [findLabelList, hr, hm]
    all_goals simp [findLabelList, hr]

theorem get_of_prefix {a b : List Insn} (h : a <+: b) (i : Nat) (x : Insn)
    (hx : a[i]? = some x) : b[i]? = some x := by
  obtain ⟨t, rfl⟩ := h
  have hi : i < a.length := (List.getElem?_eq_some_iff.mp hx).1
  rwa [List.getElem?_append_left hi]

def mark (id : BlockId) (blk : Block) : Block :=
  if blk.id == id then { blk with term := .unreach } else blk

theorem mark_id (id : BlockId) (b : Block) : (mark id b).id = b.id := by
  unfold mark
  split
  all_goals rfl

theorem mark_params (id : BlockId) (b : Block) : (mark id b).params = b.params := by
  unfold mark
  split
  all_goals rfl

theorem blockLabel_eq (f : Func) (id : BlockId) : blockLabel f id = blkLabel f id := rfl

/-- What the walk knows when it stands at `b`. -/
theorem termPc_at (f : Func) (ob : Array Block) (ls : List (VReg × Loc)) (pre post : List Block)
    (b : Block) (hsplit : ob.toList = pre ++ b :: post)
    (hpre : ∀ a ∈ pre, (a.id == b.id) = false) (hpost : ∀ a ∈ post, (a.id == b.id) = false)
    (hu : Unique (generateFuncCodeL f ob ls)) :
    let st := walkTo f ls (findIn ob.toList) (some b.id) pre (#[], 0)
    let h := (headL f ls b st).1
    termPcL f ob ls b = h.size ∧
      (generateFuncCodeL f ob ls).toList.take h.size =
        (markedCodeL f ob ls b).toList.take h.size := by
  intro st h
  have hcode : generateFuncCodeL f ob ls =
      (blocksL f ls (findIn ob.toList) post
        (termL f ls (findIn ob.toList) b.term (post.head?.map (·.id)) (headL f ls b st))).1 := by
    rw [generate_eq]
    conv =>
      lhs
      rw [show blocksL f ls (findIn ob.toList) ob.toList (#[], 0) =
      blocksL f ls (findIn ob.toList) (pre ++ b :: post) (#[], 0) by rw [← hsplit]]
    rw [blocksL_split, blocksL_cons]
  -- the marked function
  have hmapfix : ∀ l : List Block, (∀ a ∈ l, (a.id == b.id) = false) → l.map (mark b.id) = l := by
    intro l hl
    induction l with
    | nil => rfl
    | cons a t ih =>
      have ha : mark b.id a = a := by simp [mark, hl a (List.mem_cons_self ..)]
      rw [List.map_cons, ha, ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
  have hmb : mark b.id b = { b with term := .unreach } := by simp [mark]
  have hmarked : markedCodeL f ob ls b =
      (blocksL f ls (findIn (ob.toList.map (mark b.id))) post
        (termL f ls (findIn (ob.toList.map (mark b.id))) .unreach (post.head?.map (·.id))
          (headL f ls b st))).1 := by
    have h0 : markedCodeL f ob ls b = generateFuncCodeL f (ob.map (mark b.id)) ls := rfl
    have hl : (ob.map (mark b.id)).toList = pre ++ mark b.id b :: post := by
      rw [Array.toList_map, hsplit, List.map_append, List.map_cons, hmapfix pre hpre,
        hmapfix post hpost]
    have hst : walkTo f ls (findIn (ob.toList.map (mark b.id))) (some b.id) pre (#[], 0) = st :=
      (walkTo_congr f ls _ _
        (findIn_params (mark b.id) (mark_id b.id) (mark_params b.id) ob.toList) _ _ _).symm
    rw [h0, generate_eq]
    have hf : findIn (ob.map (mark b.id)).toList = findIn (ob.toList.map (mark b.id)) := by
      rw [Array.toList_map]
    rw [hf, hl]
    have hid : (mark b.id b).id = b.id := mark_id b.id b
    rw [blocksL_split, hid, hst, blocksL_cons, hmb]
    rfl
  -- both extend the head
  have hhc : Extends h (generateFuncCodeL f ob ls) := by
    rw [hcode]
    exact ext_blocks _ _ _ _ _ (ext_term _ _ _ _ _ _ (ext_refl h))
  have h2 : (termL f ls (findIn (ob.toList.map (mark b.id))) .unreach (post.head?.map (·.id))
      (headL f ls b st)).1 = (h.push (.alu64Imm .mov .r0 1)).push .exit := rfl
  have hhm : Extends ((h.push (.alu64Imm .mov .r0 1)).push .exit) (markedCodeL f ob ls b) := by
    rw [hmarked]
    refine ext_blocks _ _ _ _ _ ?_
    rw [h2]
    exact ext_refl _
  have hhm' : Extends h (markedCodeL f ob ls b) :=
    ext_trans (ext_push _ (ext_push _ (ext_refl h))) hhm
  refine ⟨?_, ?_⟩
  rotate_left
  · have e1 := List.prefix_iff_eq_take.mp hhc
    have e2 := List.prefix_iff_eq_take.mp hhm'
    rw [Array.length_toList] at e1 e2
    rw [← e1, ← e2]
  have hdrop : ob.toList.dropWhile (fun blk => blk.id != b.id) = b :: post := by
    rw [hsplit, List.dropWhile_append_of_pos (fun a ha => by simp [bne, hpre a ha]),
      List.dropWhile_cons_of_neg (by simp)]
  unfold termPcL termPcOfL
  rw [hdrop]
  cases post with
  | nil =>
    have hm : markedCodeL f ob ls b = (h.push (.alu64Imm .mov .r0 1)).push .exit := by
      rw [hmarked]
      exact h2
    dsimp only
    rw [hm, Array.size_push, Array.size_push]
    omega
  | cons nb rest =>
    dsimp only
    have hlab : Extends (((h.push (.alu64Imm .mov .r0 1)).push .exit).push
        (.label (blockLabel f nb.id))) (markedCodeL f ob ls b) := by
      rw [hmarked, blocksL_cons]
      refine ext_blocks _ _ _ _ _ (ext_block _ _ _ _ _ _ ?_)
      rw [h2]
      exact ext_refl _
    have hnot : Insn.label (blockLabel f nb.id) ∉ h.toList := by
      intro hmem
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmem
      have hilt : i < h.toList.length := (List.getElem?_eq_some_iff.mp hi).1
      let full := (termL f ls (findIn ob.toList) b.term (some nb.id) (headL f ls b st)).1
      have hfull : Extends h full := ext_term _ _ _ _ _ _ (ext_refl h)
      have hnext : Extends (full.push (.label (blockLabel f nb.id)))
          (generateFuncCodeL f ob ls) := by
        rw [hcode, blocksL_cons]
        exact ext_blocks _ _ _ _ _ (ext_block _ _ _ _ _ _ (ext_refl _))
      have hj : (generateFuncCodeL f ob ls).toList[full.toList.length]? =
          some (.label (blockLabel f nb.id)) := by
        refine get_of_prefix hnext _ _ ?_
        rw [Array.toList_push, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        rfl
      have hij := hu i full.toList.length _ (get_of_prefix hhc i _ hi) hj
      have hle := List.IsPrefix.length_le hfull
      omega
    have hfind : findLabelIdx (markedCodeL f ob ls b) (blockLabel f nb.id) = some (h.size + 2) := by
      obtain ⟨t, ht⟩ := hlab
      have hl : (markedCodeL f ob ls b).toList =
          (h.toList ++ [.alu64Imm .mov .r0 1, .exit]) ++ .label (blockLabel f nb.id) :: t := by
        rw [← ht]
        simp
      unfold findLabelIdx
      rw [hl, findLabelList_at]
      · simp
      · simp [hnot]
    rw [hfind]
    simp

/-! ### The walk -/

/-- What the walk reads from an array of instructions. -/
structure View where
  get : Nat → Option Insn
  find : String → Option Nat
  size : Nat

/-- The array read as the checks define it. -/
def View.ofArray (code : Array Insn) : View :=
  ⟨fun i => code[i]?, findLabelIdx code, code.size⟩

/-- The same through a tree and a label table, which the kernel reads in less than linear time. -/
def View.fast (code : Array Insn) : View :=
  let tree := CodeTree.build 10 code.toList
  let table := CodeTree.labelsFrom 0 code.toList
  ⟨fun i => tree.get i, CodeTree.findIn table, code.size⟩

theorem View.fast_eq (code : Array Insn) : View.fast code = View.ofArray code := by
  have hget : (fun i => (CodeTree.build 10 code.toList).get i) = fun i => code[i]? := by
    funext i
    rw [CodeTree.get_build, Array.getElem?_toList]
  have hfind : CodeTree.findIn (CodeTree.labelsFrom 0 code.toList) = findLabelIdx code := by
    funext name
    exact CodeTree.findIn_labelsOf code name
  simp only [View.fast, View.ofArray, hget, hfind]

/-- The checks of one block, given its compare counter and terminator position. -/
def blockOk (prog : Program) (whole code : View) (f : Func) (ob : Array Block) (total : Nat)
    (inCert outCert : List (BlockId × List VReg)) (ls : List (VReg × Loc))
    (bEquiv noDup : Bool) (offset : Nat) (b : Block) (c tpc : Nat) : Bool :=
  let L := blockCodeL f ls b c
  let a := bodyPcLWith whole.find whole.size f ls offset b
  let opCode := operandCodeL ls b.term
  let dpc := tpc + opCode.length
  decide (c ≤ code.size) &&
  decide (a + L.length = offset + tpc) &&
  checkPlacedWith whole.get (fun i => L.toArray[i]?) L.toArray.size a &&
  checkLabelsWith whole.find (fun i => L.toArray[i]?) L.toArray.size a &&
  checkBlockWithCallsL prog f ob total outCert ls b &&
  checkDataRefinementLWith f code.find total inCert outCert ls b &&
  bEquiv && noDup &&
  (findBlock? f.blocks.toList b.id == some b) &&
  checkPathWith code.get code.find (code.size + 1) tpc opCode dpc &&
  (termArms b.term).all (checkArmAtLWith code.get code.find code.size f ls b dpc) &&
  (match b.term with
   | .ret _ | .retTagWord _ _ => decide (code.get dpc = some .exit)
   | .unreach => false
   | _ => true)

def walk (prog : Program) (whole code : View) (f : Func) (ob : Array Block) (total : Nat)
    (inCert outCert : List (BlockId × List VReg)) (ls : List (VReg × Loc))
    (bEquiv noDup : Bool) (offset : Nat) (after : Option BlockId) : List Block → St → Bool
  | [], _ => true
  | b :: rest, st =>
    let h := headL f ls b st
    blockOk prog whole code f ob total inCert outCert ls bEquiv noDup offset b st.2 h.1.size &&
    walk prog whole code f ob total inCert outCert ls bEquiv noDup offset after rest
      (termL f ls (findIn ob.toList) b.term ((rest.head?.map (·.id)).or after) h)

theorem ids_apart (ob pre post : List Block) (b : Block) (h : ob = pre ++ b :: post)
    (hn : listNoDup (ob.map (·.id)) = true) :
    (∀ a ∈ pre, (a.id == b.id) = false) ∧ (∀ a ∈ post, (a.id == b.id) = false) := by
  subst h
  induction pre with
  | nil =>
    refine ⟨fun _ h => (nomatch h), fun a ha => ?_⟩
    simp only [List.nil_append, List.map_cons, listNoDup, Bool.and_eq_true,
      Bool.not_eq_true'] at hn
    cases hc : a.id == b.id with
    | false => rfl
    | true =>
      have : (post.map (·.id)).contains b.id = true := by
        rw [List.contains_iff_mem, ← eq_of_beq hc]
        exact List.mem_map_of_mem ha
      rw [this] at hn
      exact (nomatch hn.1)
  | cons x t ih =>
    simp only [List.cons_append, List.map_cons, listNoDup, Bool.and_eq_true,
      Bool.not_eq_true'] at hn
    have r := ih hn.2
    refine ⟨fun a ha => ?_, r.2⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · cases hc : a.id == b.id with
      | false => rfl
      | true =>
        have : ((t ++ b :: post).map (·.id)).contains a.id = true := by
          rw [List.contains_iff_mem, eq_of_beq hc]
          exact List.mem_map_of_mem (List.mem_append_right _ (List.mem_cons_self ..))
        rw [this] at hn
        exact (nomatch hn.1)
    · exact r.1 a ha

theorem walkTo_snoc (f : Func) (ls : List (VReg × Loc)) (find : BlockId → Option Block)
    (b : Block) (after : Option BlockId) (pre : List Block) (s : St) :
    walkTo f ls find after (pre ++ [b]) s =
      termL f ls find b.term after (headL f ls b (walkTo f ls find (some b.id) pre s)) := by
  induction pre generalizing s with
  | nil => rfl
  | cons a rest ih =>
    have hn : (((rest ++ [b]).head?.map (·.id)).or after) =
        (rest.head?.map (·.id)).or (some b.id) := by
      cases rest
      all_goals rfl
    simp only [List.cons_append, walkTo]
    rw [hn, ih]

theorem blocks_of_walk (prog : Program) (whole : Array Insn) (f : Func) (ob : Array Block)
    (total : Nat) (inCert outCert : List (BlockId × List VReg)) (ls : List (VReg × Loc))
    (bEquiv : Bool) (offset : Nat)
    (hn : listNoDup (ob.toList.map (·.id)) = true)
    (hu : Unique (generateFuncCodeL f ob ls)) (rest pre : List Block)
    (hsplit : ob.toList = pre ++ rest) (st : St)
    (hst : st = walkTo f ls (findIn ob.toList) (rest.head?.map (·.id)) pre (#[], 0))
    (hw : walk prog (.ofArray whole) (.ofArray (generateFuncCodeL f ob ls)) f ob total inCert outCert
      ls bEquiv (listNoDup (ob.toList.map (·.id))) offset none rest st = true) :
    ∀ b ∈ rest, checkBlockReplayFast prog whole f ob total inCert outCert ls
      (generateFuncCodeL f ob ls) bEquiv (listNoDup (ob.toList.map (·.id))) offset b = true := by
  induction rest generalizing pre st with
  | nil => exact fun _ h => (nomatch h)
  | cons b t ih =>
    have hw' := Bool.and_eq_true_iff.mp hw
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · have hst' : st = walkTo f ls (findIn ob.toList) (some x.id) pre (#[], 0) := hst
      have hap := ids_apart ob.toList pre t x hsplit hn
      have hpc := termPc_at f ob ls pre t x hsplit hap.1 hap.2 hu
      rw [← hst'] at hpc
      obtain ⟨htpc, htake⟩ := hpc
      have hb := hw'.1
      unfold blockOk View.ofArray at hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ := hb
      unfold checkBlockReplayFast
      simp only [Bool.and_eq_true]
      refine ⟨⟨?_, h5⟩, ?_⟩
      · unfold findBlockCounterL
        rw [List.find?_isSome]
        refine ⟨st.2, List.mem_append_right _ (List.mem_range.mpr (Nat.lt_succ_of_le h1)), ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        rw [htpc]
        exact ⟨⟨h2, h3⟩, h4⟩
      · unfold checkEdgeRefinementL emittedChecksAtL
        have htpc' : termPcOfL f ob x (markedCodeL f ob ls x) = (headL f ls x st).1.size := htpc
        simp only [htpc', Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨h6, ⟨⟨⟨⟨⟨⟨h7, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, htake⟩⟩
    · have hs : ob.toList = (pre ++ [b]) ++ t := by
        rw [hsplit]
        simp
      refine ih (pre ++ [b]) hs _ ?_ hw'.2 x hx
      rw [walkTo_snoc, hst, Option.or_none]
      rfl

/-- `checkFunctionReplayFast` with the blocks checked by one walk. -/
def checkFunctionWalk (prog : Program) (whole : Array Insn)
    (func fcFunc : Func) (ob : Array Block) (total : Nat)
    (inCert outCert : List (BlockId × List VReg)) (ls : List (VReg × Loc))
    (offset : Nat) : Bool :=
  let code := generateFuncCodeL fcFunc ob ls
  let bEquiv := blocksLookupEquiv fcFunc.blocks.toList ob.toList
  let noDup := listNoDup (ob.toList.map (·.id))
  decide (fcFunc.name = func.name) &&
  decide (fcFunc.labelPrefix = func.labelPrefix) &&
  decide (fcFunc.params = func.params) &&
  blocksLookupEquiv fcFunc.blocks.toList func.blocks.toList &&
  decide (fcFunc.stackAllocBytes = func.stackAllocBytes) &&
  validateFuncRefinementFullL prog.helpers.toList func ob total ls inCert outCert &&
  decide (generateFuncCodeL func ob ls = code) &&
  (if func.isEntry then checkEntryPrologueL fcFunc code ls
   else checkHelperPrologueL fcFunc total code ls) &&
  checkParametersL fcFunc total ls &&
  checkPlacedWith (View.fast whole).get (View.fast code).get (View.fast code).size offset &&
  checkLabelsWith (View.fast whole).find (View.fast code).get (View.fast code).size offset &&
  fcFunc.blocks.toList.all (fun b => ob.toList.any (fun b' => decide (b = b'))) &&
  noDup &&
  walk prog (.fast whole) (.fast code) fcFunc ob total inCert outCert ls bEquiv noDup offset none
    ob.toList (#[], 0)

theorem checkFunctionReplayFast_of_walk (prog : Program) (whole : Array Insn)
    (func fcFunc : Func) (ob : Array Block) (total : Nat)
    (inCert outCert : List (BlockId × List VReg)) (ls : List (VReg × Loc)) (offset : Nat)
    (h : checkFunctionWalk prog whole func fcFunc ob total inCert outCert ls offset = true) :
    checkFunctionReplayFast prog whole func fcFunc ob total inCert outCert ls offset = true := by
  unfold checkFunctionWalk at h
  unfold checkFunctionReplayFast
  simp only [View.fast_eq] at h
  simp only [Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, hn⟩, hw⟩ := h
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, ?_⟩
  rw [List.all_eq_true]
  refine blocks_of_walk prog whole fcFunc ob total inCert outCert ls _ offset hn
    (unique_of_checkLabels whole _ offset h11) ob.toList [] rfl (#[], 0) rfl hw

/-- The walk, stated for a certificate's `FuncCertSpec`. -/
theorem checkFast_of_walk (s : FuncCertSpec) (prog : Program) (whole : Array Insn)
    (func : Func) (offset : Nat)
    (h : checkFunctionWalk prog whole func s.func s.orderedBlocks s.totalStackBytes s.inCert
      s.outCert s.locs.reverse offset = true) :
    s.checkFast prog whole func offset = true :=
  checkFunctionReplayFast_of_walk _ _ _ _ _ _ _ _ _ _ h

/-! ### The walk in pieces

Each piece of a function's blocks is a theorem of its own, so that no declaration grows with the
function. A piece starts from the state the pieces before it reach. -/

theorem walk_append (prog : Program) (whole code : View) (f : Func) (ob : Array Block)
    (total : Nat) (inCert outCert : List (BlockId × List VReg)) (ls : List (VReg × Loc))
    (bEquiv noDup : Bool) (offset : Nat) (pre post : List Block) (st : St)
    (hpre : walk prog whole code f ob total inCert outCert ls bEquiv noDup offset
      (post.head?.map (·.id)) pre st = true)
    (hpost : walk prog whole code f ob total inCert outCert ls bEquiv noDup offset none post
      (walkTo f ls (findIn ob.toList) (post.head?.map (·.id)) pre st) = true) :
    walk prog whole code f ob total inCert outCert ls bEquiv noDup offset none (pre ++ post) st =
      true := by
  induction pre generalizing st with
  | nil => exact hpost
  | cons b rest ih =>
    have hn : (((rest ++ post).head?.map (·.id)).or none) =
        (rest.head?.map (·.id)).or (post.head?.map (·.id)) := by
      cases rest
      all_goals simp
    have hsplit := Bool.and_eq_true_iff.mp hpre
    rw [List.cons_append, walk, hn]
    exact Bool.and_eq_true_iff.mpr ⟨hsplit.1, ih _ hsplit.2 hpost⟩

/-- The code of one function, cut out of the whole program. -/
def codeAt (whole : Array Insn) (offset size : Nat) : Array Insn :=
  ((whole.toList.drop offset).take size).toArray

/-! ### Tables, so that a number is found without walking a list -/

/-- A list of numbered entries as a tree: the first entry of a number stays, as in `List.lookup`. -/
def assocTable {β : Type} (l : List (Nat × β)) : OptimizeProofs.NatTrie β :=
  .ofList Prod.fst Prod.snd l

theorem assocTable_get {β : Type} (l : List (Nat × β)) (k : Nat) : (assocTable l).get k = l.lookup k := by
  rw [assocTable, OptimizeProofs.NatTrie.get_ofList]
  induction l with
  | nil => rfl
  | cons p t ih =>
    rw [List.find?_cons, List.lookup_cons]
    by_cases h : k = p.1
    · simp [h]
    · simp only [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
      exact ih

/-- A list of registers as a number with their bits set. -/
def maskOf : List VReg → Nat
  | [] => 0
  | v :: rest => maskOf rest ||| (1 <<< v)

theorem testBit_maskOf (l : List VReg) (v : VReg) : (maskOf l).testBit v = l.contains v := by
  induction l with
  | nil => exact Nat.zero_testBit v
  | cons a t ih =>
    rw [maskOf, Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow, List.contains_cons, Bool.or_comm]
    by_cases h : a = v
    · subst h
      simp
    · simp [h, Ne.symm h]

/-- The function refines into its ordered blocks. -/
def checkFrameRefine (s : FuncCertSpec) (prog : Program) (func : Func) : Bool :=
  let locs := assocTable s.locs.reverse
  let liveIn := assocTable s.inCert
  let liveOut := assocTable s.outCert
  let ordered := blockTable s.orderedBlocks.toList
  let blocks := blockTable func.blocks.toList
  validateFuncRefinementFullG prog.helpers.toList func s.orderedBlocks s.totalStackBytes
    (fun v => locs.get v) (fun b => (liveIn.get b).getD []) (fun b => (liveOut.get b).getD [])
    (fun b => ordered.get b) (fun b => blocks.get b) (fun l => let m := maskOf l; fun v => m.testBit v)

theorem checkFrameRefine_eq (s : FuncCertSpec) (prog : Program) (func : Func) :
    checkFrameRefine s prog func = validateFuncRefinementFullL prog.helpers.toList func s.orderedBlocks
      s.totalStackBytes s.locs.reverse s.inCert s.outCert := by
  have hl : (assocTable s.locs.reverse).get = fun v => s.locs.reverse.lookup v :=
    funext (assocTable_get _)
  have hlive : ∀ cert : List (BlockId × List VReg),
      (fun b => ((assocTable cert).get b).getD []) = lookupLive cert := by
    intro cert
    funext b
    rw [assocTable_get]
    unfold lookupLive
    induction cert with
    | nil => rfl
    | cons p t ih =>
      rw [List.lookup_cons, List.find?_cons]
      by_cases h : b = p.1
      · simp [h]
      · simp only [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
        exact ih
  have hfind : ∀ blocks : List Block, (blockTable blocks).get = findBlock? blocks :=
    fun blocks => funext (blockTable_get blocks)
  have hmem : (fun (l : List VReg) => let m := maskOf l; fun v => m.testBit v) = fun l v => l.contains v :=
    funext fun l => funext fun v => testBit_maskOf l v
  simp only [checkFrameRefine, validateFuncRefinementFullL, hl, hlive, hfind, hmem]

/-- The function's code and labels are where the whole program has them. -/
def checkFramePlaced (whole : Array Insn) (offset size : Nat) : Bool :=
  let code := codeAt whole offset size
  checkPlacedWith (View.fast whole).get (View.fast code).get (View.fast code).size offset &&
  checkLabelsWith (View.fast whole).find (View.fast code).get (View.fast code).size offset

/-- Two lists of blocks element by element, the rest of the list in tail position. -/
def sameBlocks : List Block → List Block → Bool
  | [], [] => true
  | a :: as, b :: bs => if a = b then sameBlocks as bs else false
  | _, _ => false

theorem eq_of_sameBlocks : ∀ a b : List Block, sameBlocks a b = true → a = b
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [sameBlocks] at h
    split at h
    · next hab => rw [hab, eq_of_sameBlocks as bs h]
    · exact (nomatch h)
  | [], _ :: _, h => (nomatch h)
  | _ :: _, [], h => (nomatch h)

/-- Equality of two functions with the arrays compared as lists: the derived one reads an array by index, from
    the start each time. -/
def sameFunc (a b : Func) : Bool :=
  decide (a.name = b.name) && decide (a.labelPrefix = b.labelPrefix) && decide (a.isEntry = b.isEntry) &&
  decide (a.params.toList = b.params.toList) && sameBlocks a.blocks.toList b.blocks.toList &&
  decide (a.stackAllocBytes = b.stackAllocBytes) && decide (a.nextVReg = b.nextVReg)

theorem eq_of_sameFunc (a b : Func) (h : sameFunc a b = true) : a = b := by
  unfold sameFunc at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  have h4' := Array.toList_inj.mp h4
  have h5' := Array.toList_inj.mp (eq_of_sameBlocks _ _ h5)
  cases a
  cases b
  simp_all

/-- `blocksLookupEquiv` with each list's blocks in a tree. -/
def sameLookups (bs1 bs2 : List Block) : Bool :=
  let t1 := blockTable bs1
  let t2 := blockTable bs2
  blocksLookupEquivAt (fun b => t1.get b) (fun b => t2.get b) bs1 bs2

theorem sameLookups_eq (bs1 bs2 : List Block) : sameLookups bs1 bs2 = blocksLookupEquiv bs1 bs2 := by
  have h : ∀ bs : List Block, (blockTable bs).get = findBlock? bs := fun bs => funext (blockTable_get bs)
  simp only [sameLookups, h]
  rfl

theorem all_mem_of_blocksLookupEquiv (bs1 bs2 : List Block) (h : blocksLookupEquiv bs1 bs2 = true) :
    bs1.all (fun b => bs2.any (fun b' => decide (b = b'))) = true := by
  unfold blocksLookupEquiv at h
  simp only [Bool.and_eq_true] at h
  apply List.all_eq_true.mpr
  intro b hb
  have hf := eq_of_beq (List.all_eq_true.mp h.1.2 b hb)
  exact List.any_eq_true.mpr ⟨b, List.mem_of_find?_eq_some hf, decide_eq_true rfl⟩

/-- The rest of what `checkFunctionWalk` checks apart from the blocks. -/
def checkFrameShape (s : FuncCertSpec) (whole : Array Insn) (func : Func) (offset size : Nat) :
    Bool :=
  let code := codeAt whole offset size
  let ob := s.orderedBlocks
  let ls := s.locs.reverse
  let total := s.totalStackBytes
  sameLookups s.func.blocks.toList ob.toList &&
  sameFunc s.func func &&
  sameLookups s.func.blocks.toList func.blocks.toList &&
  (if func.isEntry then checkEntryPrologueL s.func code ls
   else checkHelperPrologueL s.func total code ls) &&
  checkParametersL s.func total ls &&
  listNoDupBits (ob.toList.map (·.id))

/-- The blocks from number `first` on, walked from `st`. -/
def blocksFrom (s : FuncCertSpec) (prog : Program) (whole : Array Insn) (offset size first : Nat)
    (st : St) : Bool :=
  walk prog (.fast whole) (.fast (codeAt whole offset size)) s.func s.orderedBlocks
    s.totalStackBytes s.inCert s.outCert s.locs.reverse true true offset none
    (s.orderedBlocks.toList.drop first) st

/-- The `count` blocks from number `first` on pass, and take the walk from `st` to `st'`. -/
def pieceOk (s : FuncCertSpec) (prog : Program) (whole : Array Insn)
    (offset size first count : Nat) (st st' : St) : Bool :=
  let blocks := (s.orderedBlocks.toList.drop first).take count
  let after := (s.orderedBlocks.toList.drop (first + count)).head?.map (·.id)
  walk prog (.fast whole) (.fast (codeAt whole offset size)) s.func s.orderedBlocks
      s.totalStackBytes s.inCert s.outCert s.locs.reverse true true offset after blocks st &&
    decide (walkTo s.func s.locs.reverse (findIn s.orderedBlocks.toList) after blocks st = st')

theorem blocksFrom_piece {s : FuncCertSpec} {prog : Program} {whole : Array Insn}
    {offset size first count : Nat} {st st' : St}
    (h : pieceOk s prog whole offset size first count st st' = true)
    (hrest : blocksFrom s prog whole offset size (first + count) st' = true) :
    blocksFrom s prog whole offset size first st = true := by
  unfold pieceOk at h
  unfold blocksFrom at hrest ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hsplit : s.orderedBlocks.toList.drop first =
      (s.orderedBlocks.toList.drop first).take count ++
        s.orderedBlocks.toList.drop (first + count) := by
    rw [← List.drop_drop, List.take_append_drop]
  rw [hsplit]
  refine walk_append _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h.1 ?_
  rw [h.2]
  exact hrest

/-! ### The walk that keeps only the length of the code

The kernel copies an array on each push, so a walk that carries the code is quadratic in the function.
The emitters only append (`EmitAppend`): each block is emitted from the empty array. The certificate
proves its pieces with `pieceOk2`, which implies `pieceOk`. -/

theorem loadVRegL_appends (ls : List (VReg × Loc)) : EmitAppend.LoadAppends (loadVRegL ls) := by
  intro v r p a
  unfold loadVRegL loadVRegG
  split
  all_goals simp only [EmitAppend.push_append, EmitAppend.emitConst64_append]

theorem storeVRegL_appends (ls : List (VReg × Loc)) : EmitAppend.StoreAppends (storeVRegL ls) := by
  intro v r p a
  unfold storeVRegL storeVRegG
  repeat' split
  all_goals simp only [EmitAppend.push_append]

/-! ### The function's code against the program, one block at a time -/

/-- What is left of `l` after the list `p` at its head. -/
def afterPrefix {α : Type} [DecidableEq α] : List α → List α → Option (List α)
  | [], l => some l
  | a :: as, b :: bs => if a = b then afterPrefix as bs else none
  | _ :: _, [] => none

theorem eq_of_afterPrefix {α : Type} [DecidableEq α] :
    ∀ p l r : List α, afterPrefix p l = some r → l = p ++ r
  | [], l, r, h => Option.some.inj h
  | a :: as, b :: bs, r, h => by
    simp only [afterPrefix] at h
    split at h
    · next hab => rw [hab, eq_of_afterPrefix as bs r h, List.cons_append]
    · exact (nomatch h)
  | _ :: _, [], _, h => (nomatch h)

/-- The blocks generate exactly `rest`. Each block is generated into an empty array and compared before the next
    one: the kernel nests once for each push onto an array it has not read yet, so the whole function in one
    array is more than its recursion allows. The test on the compare counter makes the kernel read it here
    and not as one chain of additions at the end. -/
def codeWalk (f : Func) (lk : VReg → Option Loc) (find : BlockId → Option Block) :
    List Block → Nat → List Insn → Bool
  | [], _, rest => rest.isEmpty
  | b :: bs, c, rest =>
    let s := emitTermWith f (getLocG lk) (loadVRegG lk) find b.term (bs.head?.map (·.id))
      (emitHeadWith f (getLocG lk) (loadVRegG lk) (storeVRegG lk) (callArgMovesG lk) b (#[], c))
    Nat.ble s.2 s.2 &&
      match afterPrefix s.1.toList rest with
      | some rest' => codeWalk f lk find bs s.2 rest'
      | none => false

theorem eq_of_codeWalk (f : Func) (ls : List (VReg × Loc)) (find : BlockId → Option Block)
    (l : List Block) (c : Nat) (rest : List Insn) (p : Array Insn)
    (h : codeWalk f (fun x => ls.lookup x) find l c rest = true) :
    (blocksL f ls find l (p, c)).1.toList = p.toList ++ rest := by
  induction l generalizing c rest p with
  | nil =>
    rw [List.isEmpty_iff.mp h, List.append_nil]
    rfl
  | cons b bs ih =>
    have hstep : termL f ls find b.term (bs.head?.map (·.id)) (headL f ls b (p, c)) =
        (p ++ (termL f ls find b.term (bs.head?.map (·.id)) (headL f ls b (#[], c))).1,
          (termL f ls find b.term (bs.head?.map (·.id)) (headL f ls b (#[], c))).2) := by
      have hh := EmitAppend.emitHeadWith_append f (getLocL ls) (callArgMovesL ls) (loadVRegL_appends ls)
        (storeVRegL_appends ls) b p #[] c
      rw [Array.append_empty] at hh
      unfold termL headL
      rw [hh]
      exact EmitAppend.emitTermWith_append f (getLocL ls) find (loadVRegL_appends ls) _ _ _ _ _
    rw [blocksL_cons, hstep]
    simp only [codeWalk, Bool.and_eq_true] at h
    have hm : (match afterPrefix (termL f ls find b.term (bs.head?.map (·.id)) (headL f ls b (#[], c))).1.toList
          rest with
        | some rest' => codeWalk f (fun x => ls.lookup x) find bs
            (termL f ls find b.term (bs.head?.map (·.id)) (headL f ls b (#[], c))).2 rest'
        | none => false) = true := h.2
    split at hm
    · next rest' hr =>
      rw [ih _ rest' _ hm, Array.toList_append, eq_of_afterPrefix _ _ _ hr, List.append_assoc]
    · exact (nomatch hm)

/-- The function's code, read from the whole program, is the code generated for it. -/
def checkFrameCode (s : FuncCertSpec) (whole : Array Insn) (offset size : Nat) : Bool :=
  let locs := assocTable s.locs.reverse
  let blocks := assocTable (s.orderedBlocks.toList.map (fun b => (b.id, b))).reverse
  codeWalk s.func (fun v => locs.get v) (fun t => blocks.get t) s.orderedBlocks.toList 0
    (codeAt whole offset size).toList

theorem generate_eq_of_checkFrameCode (s : FuncCertSpec) (whole : Array Insn) (offset size : Nat)
    (h : checkFrameCode s whole offset size = true) :
    generateFuncCodeL s.func s.orderedBlocks s.locs.reverse = codeAt whole offset size := by
  apply Array.toList_inj.mp
  rw [generate_eq]
  have hl : (assocTable s.locs.reverse).get = fun v => s.locs.reverse.lookup v :=
    funext (assocTable_get _)
  have hb : (assocTable (s.orderedBlocks.toList.map (fun b => (b.id, b))).reverse).get =
      findIn s.orderedBlocks.toList :=
    funext (assocTable_get _)
  unfold checkFrameCode at h
  simp only [hl, hb] at h
  exact eq_of_codeWalk _ _ _ _ _ _ #[] h

/-- The size of a function's code follows from the comparison with the program, so it is not generated again to
    be counted: the kernel copies an array on each push. -/
theorem size_of_checkFrameCode (s : FuncCertSpec) (whole : Array Insn) (offset size : Nat)
    (h : checkFrameCode s whole offset size = true) (hs : (codeAt whole offset size).size = size) :
    (generateFuncCodeWithAlloc s.toFuncCert.func s.toFuncCert.alloc).size = size := by
  rw [s.code_eq_codeL]
  exact (congrArg Array.size (generate_eq_of_checkFrameCode s whole offset size h)).trans hs

theorem headL_append (f : Func) (ls : List (VReg × Loc)) (b : Block) (pre : Array Insn) (c : Nat) :
    headL f ls b (pre, c) = (pre ++ (headL f ls b (#[], c)).1, (headL f ls b (#[], c)).2) := by
  have h := EmitAppend.emitHeadWith_append f (getLocL ls) (callArgMovesL ls) (loadVRegL_appends ls)
    (storeVRegL_appends ls) b pre #[] c
  rwa [Array.append_empty] at h

theorem termL_append (f : Func) (ls : List (VReg × Loc)) (find : BlockId → Option Block) (t : Term)
    (next : Option BlockId) (pre a : Array Insn) (c : Nat) :
    termL f ls find t next (pre ++ a, c) =
      (pre ++ (termL f ls find t next (a, c)).1, (termL f ls find t next (a, c)).2) :=
  EmitAppend.emitTermWith_append f (getLocL ls) find (loadVRegL_appends ls) t next pre a c

/-- The function's label stands where its code starts: the comparison of the code says so, and the text is not
    walked to the offset to read it. -/
theorem label_of_checkFrameCode (s : FuncCertSpec) (whole : Array Insn) (offset size : Nat) (name : String)
    (h : checkFrameCode s whole offset size = true)
    (head : s.orderedBlocks.toList.head?.map (fun b => blkLabel s.func b.id) = some name) :
    whole[offset]? = some (.label name) := by
  have code := generate_eq_of_checkFrameCode s whole offset size h
  rw [generate_eq] at code
  cases blocks : s.orderedBlocks.toList with
  | nil => rw [blocks] at head; cases head
  | cons b bs =>
    rw [blocks] at head code
    have named : blkLabel s.func b.id = name := Option.some.inj head
    obtain ⟨rest, first⟩ := EmitAppend.emitHeadWith_first s.func (getLocL s.locs.reverse)
      (callArgMovesL s.locs.reverse) (loadVRegL_appends s.locs.reverse) (storeVRegL_appends s.locs.reverse) b 0
    have starts : ∃ tail, (blocksL s.func s.locs.reverse (findIn (b :: bs)) (b :: bs) (#[], 0)).1 =
        #[.label name] ++ tail := by
      unfold blocksL emitBlocksWith emitBlockWith
      rw [← Prod.eta (emitHeadWith _ _ _ _ _ _ _), first, named,
        EmitAppend.emitTermWith_append _ _ _ (loadVRegL_appends s.locs.reverse),
        EmitAppend.emitBlocksWith_append _ _ _ (loadVRegL_appends s.locs.reverse)
          (storeVRegL_appends s.locs.reverse)]
      exact ⟨_, rfl⟩
    obtain ⟨tail, starts⟩ := starts
    rw [starts] at code
    have at_ := congrArg (fun a : Array Insn => a.toList[0]?) code
    simp only [codeAt, Array.toList_append, List.cons_append, List.nil_append, List.getElem?_cons_zero,
      List.getElem?_take, List.getElem?_drop, Nat.add_zero] at at_
    split at at_
    · rw [← Array.getElem?_toList]
      exact at_.symm
    · cases at_

/-- Each label of the code is found where it stands: no label is there twice. -/
def LabelsFound (find : String → Option Nat) (get : Nat → Option Insn) : Prop :=
  ∀ i name, get i = some (.label name) → find name = some i

/-- `blockOk` without a search for a label. The walk knows where the block's code must be; the block's
label is read just before that place, and the labels of the block are where the block's code is. -/
def blockOkAt (prog : Program) (whole code : View) (f : Func) (ob : Array Block) (total : Nat)
    (inCert outCert : List (BlockId × List VReg)) (ls : List (VReg × Loc))
    (bEquiv noDup : Bool) (offset : Nat) (b : Block) (c tpc : Nat) : Bool :=
  let L := blockCodeL f ls b c
  let a := Nat.sub (offset + tpc) L.length
  let opCode := operandCodeL ls b.term
  let dpc := tpc + opCode.length
  decide (c ≤ code.size) &&
  decide (L.length ≤ offset + tpc) &&
  (if b.id == 0 then Nat.beq (bodyPcLWith whole.find whole.size f ls offset b) a
    else match a with
      | 0 => false
      | k + 1 => decide (whole.get k = some (.label (blockLabel f b.id)))) &&
  checkPlacedWith whole.get (fun i => L.toArray[i]?) L.toArray.size a &&
  checkBlockWithCallsL prog f ob total outCert ls b &&
  checkDataRefinementLWith f code.find total inCert outCert ls b &&
  bEquiv && noDup &&
  (findBlock? f.blocks.toList b.id == some b) &&
  checkPathWith code.get code.find (code.size + 1) tpc opCode dpc &&
  (termArms b.term).all (checkArmAtLWith code.get code.find code.size f ls b dpc) &&
  (match b.term with
   | .ret _ | .retTagWord _ _ => decide (code.get dpc = some .exit)
   | .unreach => false
   | _ => true)

theorem blockOk_of_blockOkAt {prog : Program} {whole code : View} {f : Func} {ob : Array Block}
    {total : Nat} {inCert outCert : List (BlockId × List VReg)} {ls : List (VReg × Loc)}
    {bEquiv noDup : Bool} {offset : Nat} {b : Block} {c tpc : Nat}
    (found : LabelsFound whole.find whole.get)
    (h : blockOkAt prog whole code f ob total inCert outCert ls bEquiv noDup offset b c tpc = true) :
    blockOk prog whole code f ob total inCert outCert ls bEquiv noDup offset b c tpc = true := by
  unfold blockOkAt at h
  unfold blockOk
  simp only [Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc, hlen⟩, hat⟩, hplaced⟩, hcalls⟩, hdata⟩, hb⟩, hn⟩, hfind⟩, hpath⟩, harms⟩, hterm⟩ := h
  have hlen := of_decide_eq_true hlen
  have ha : bodyPcLWith whole.find whole.size f ls offset b
      = Nat.sub (offset + tpc) (blockCodeL f ls b c).length := by
    by_cases h0 : (b.id == 0) = true
    · rw [ite_eq_left h0] at hat
      exact Nat.eq_of_beq_eq_true hat
    · rw [ite_eq_right h0] at hat
      split at hat
      · exact absurd hat Bool.false_ne_true
      · rename_i k hk
        unfold bodyPcLWith
        rw [ite_eq_right h0, found _ _ (of_decide_eq_true hat), hk]
        rfl
  rw [ha]
  have hlabels : checkLabelsWith whole.find (fun i => (blockCodeL f ls b c).toArray[i]?)
      (blockCodeL f ls b c).toArray.size
      (Nat.sub (offset + tpc) (blockCodeL f ls b c).length) = true := by
    unfold checkLabelsWith
    refine List.all_eq_true.mpr fun i hi => ?_
    have hat := of_decide_eq_true (List.all_eq_true.mp hplaced i hi)
    split
    · rename_i name hname
      exact decide_eq_true (found _ _ (hat.trans hname))
    · rfl
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc, decide_eq_true (by simp only [Nat.sub_eq]; omega)⟩, hplaced⟩, hlabels⟩, hcalls⟩, hdata⟩,
    hb⟩, hn⟩, hfind⟩, hpath⟩, harms⟩, hterm⟩

/-- `walk` from a code of length `st.1` and counter `st.2`, which must end at `last`. -/
def walk2 (prog : Program) (whole code : View) (f : Func) (ob : Array Block) (total : Nat)
    (inCert outCert : List (BlockId × List VReg)) (ls : List (VReg × Loc))
    (bEquiv noDup : Bool) (offset : Nat) (after : Option BlockId) (last : Nat × Nat) :
    List Block → Nat × Nat → Bool
  | [], st => Nat.beq st.1 last.1 && Nat.beq st.2 last.2
  | b :: rest, st =>
    let h := headL f ls b (#[], st.2)
    blockOkAt prog whole code f ob total inCert outCert ls bEquiv noDup offset b st.2
      (Nat.add st.1 h.1.size) &&
    (let t := termL f ls (findIn ob.toList) b.term ((rest.head?.map (·.id)).or after) h
     walk2 prog whole code f ob total inCert outCert ls bEquiv noDup offset after last rest
       (Nat.add st.1 t.1.size, t.2))

theorem walk_of_walk2 (prog : Program) (whole code : View) (f : Func) (ob : Array Block) (total : Nat)
    (inCert outCert : List (BlockId × List VReg)) (ls : List (VReg × Loc))
    (bEquiv noDup : Bool) (offset : Nat) (after : Option BlockId) (last : Nat × Nat)
    (l : List Block) (st : Nat × Nat)
    (found : LabelsFound whole.find whole.get)
    (h : walk2 prog whole code f ob total inCert outCert ls bEquiv noDup offset after last l st = true)
    (pre : Array Insn) (hpre : pre.size = st.1) :
    walk prog whole code f ob total inCert outCert ls bEquiv noDup offset after l (pre, st.2) = true ∧
      ∃ code' : Array Insn, code'.size = last.1 ∧
        walkTo f ls (findIn ob.toList) after l (pre, st.2) = (code', last.2) := by
  induction l generalizing st pre with
  | nil =>
    simp only [walk2, Bool.and_eq_true] at h
    refine ⟨rfl, pre, hpre.trans (Nat.eq_of_beq_eq_true h.1), ?_⟩
    rw [walkTo, Nat.eq_of_beq_eq_true h.2]
  | cons b rest ih =>
    simp only [walk2, Bool.and_eq_true] at h
    have hhead := headL_append f ls b pre st.2
    have hterm := termL_append f ls (findIn ob.toList) b.term ((rest.head?.map (·.id)).or after) pre
      (headL f ls b (#[], st.2)).1 (headL f ls b (#[], st.2)).2
    have hrest := ih _ h.2 (pre ++ (termL f ls (findIn ob.toList) b.term
      ((rest.head?.map (·.id)).or after) (headL f ls b (#[], st.2))).1)
      (by rw [Array.size_append, hpre]; rfl)
    refine ⟨?_, ?_⟩
    · simp only [walk, Bool.and_eq_true]
      rw [hhead]
      refine ⟨?_, ?_⟩
      · rw [Array.size_append, hpre]
        exact blockOk_of_blockOkAt found h.1
      · rw [hterm]
        exact hrest.1
    · rw [walkTo, hhead, hterm]
      exact hrest.2

/-- `pieceOk` with the lengths of the code in place of the code. -/
def pieceOk2 (s : FuncCertSpec) (prog : Program) (whole : Array Insn)
    (offset size first count : Nat) (st st' : Nat × Nat) : Bool :=
  let blocks := (s.orderedBlocks.toList.drop first).take count
  let after := (s.orderedBlocks.toList.drop (first + count)).head?.map (·.id)
  walk2 prog (.fast whole) (.fast (codeAt whole offset size)) s.func s.orderedBlocks
    s.totalStackBytes s.inCert s.outCert s.locs.reverse true true offset after st' blocks st

theorem pieceOk_of_pieceOk2 {s : FuncCertSpec} {prog : Program} {whole : Array Insn}
    {offset size first count : Nat} {st st' : Nat × Nat}
    (found : LabelsFound (findLabelIdx whole) (fun i => whole[i]?))
    (h : pieceOk2 s prog whole offset size first count st st' = true)
    (pre : Array Insn) (hpre : pre.size = st.1) :
    ∃ code' : Array Insn, code'.size = st'.1 ∧
      pieceOk s prog whole offset size first count (pre, st.2) (code', st'.2) = true := by
  obtain ⟨hwalk, code', hsize, hto⟩ := walk_of_walk2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by rw [View.fast_eq]; exact found) h pre hpre
  refine ⟨code', hsize, ?_⟩
  unfold pieceOk
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hwalk, hto⟩

theorem blocksFrom_piece2 {s : FuncCertSpec} {prog : Program} {whole : Array Insn}
    {offset size first count : Nat} {st st' : Nat × Nat}
    (found : LabelsFound (findLabelIdx whole) (fun i => whole[i]?))
    (h : pieceOk2 s prog whole offset size first count st st' = true)
    (hrest : ∀ code : Array Insn, code.size = st'.1 →
      blocksFrom s prog whole offset size (first + count) (code, st'.2) = true)
    (pre : Array Insn) (hpre : pre.size = st.1) :
    blocksFrom s prog whole offset size first (pre, st.2) = true := by
  obtain ⟨code', hsize, hpiece⟩ := pieceOk_of_pieceOk2 found h pre hpre
  exact blocksFrom_piece hpiece (hrest code' hsize)

theorem blocksFrom_end (s : FuncCertSpec) (prog : Program) (whole : Array Insn)
    (offset size first : Nat) (st : St) (h : s.orderedBlocks.size ≤ first) :
    blocksFrom s prog whole offset size first st = true := by
  unfold blocksFrom
  rw [List.drop_of_length_le (Array.length_toList ▸ h)]
  rfl

theorem checkFast_of_pieces (s : FuncCertSpec) (prog : Program) (whole : Array Insn)
    (func : Func) (offset size : Nat)
    (hcode : checkFrameCode s whole offset size = true)
    (hrefine : checkFrameRefine s prog func = true)
    (hplace : checkFramePlaced whole offset size = true)
    (hshape : checkFrameShape s whole func offset size = true)
    (hblocks : blocksFrom s prog whole offset size 0 (#[], 0) = true) :
    s.checkFast prog whole func offset = true := by
  apply checkFast_of_walk
  unfold blocksFrom at hblocks
  unfold checkFramePlaced at hplace
  unfold checkFrameShape at hshape
  simp only [Bool.and_eq_true] at hplace hshape
  obtain ⟨hplaced, hlabels⟩ := hplace
  obtain ⟨⟨⟨⟨⟨hequiv, hfunc⟩, hsame⟩, hpro⟩, hparams⟩, hnodup⟩ := hshape
  rw [sameLookups_eq] at hequiv hsame
  have hall := all_mem_of_blocksLookupEquiv _ _ hequiv
  rw [listNoDupBits_eq] at hnodup
  have hcode' := generate_eq_of_checkFrameCode s whole offset size hcode
  have hfunc' := eq_of_sameFunc _ _ hfunc
  subst hfunc'
  rw [checkFrameRefine_eq] at hrefine
  unfold checkFunctionWalk
  simp only [hcode', hequiv, hnodup, decide_true, Bool.and_eq_true]
  repeat' apply And.intro
  all_goals first
    | trivial
    | assumption

end LeanSVM.Compiler.MachineReplayWalk

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.MachineReplayWalk."
