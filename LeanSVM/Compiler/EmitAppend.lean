/-
  LeanSVM.Compiler.EmitAppend (`lean-svm#173`): the instruction emitters only append.

  What an emitter adds does not depend on the instructions before it, so the machine walk of the
  certificate emits each block from the empty array and keeps only the length of the code so far.
-/
import LeanSVM.Compiler.CodeGen
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.Compiler.EmitAppend

open LeanSVM.SBPF LeanSVM.Compiler

/-- `f` appends to its input, whatever the input holds. -/
def Appends (f : Array Insn → Array Insn) : Prop := ∀ p a, f (p ++ a) = p ++ f a

/-- The same for an emitter that also returns a value. -/
def AppendsWith {α : Type} (f : Array Insn → Array Insn × α) : Prop :=
  ∀ p a, f (p ++ a) = (p ++ (f a).1, (f a).2)

/-- The loads of `loadV` only append, and the register returned does not depend on the code. -/
def LoadAppends (loadV : VReg → Reg → Array Insn → Reg × Array Insn) : Prop :=
  ∀ v r p a, loadV v r (p ++ a) = ((loadV v r a).1, p ++ (loadV v r a).2)

def StoreAppends (storeV : VReg → Reg → Array Insn → Array Insn) : Prop :=
  ∀ v r p a, storeV v r (p ++ a) = p ++ storeV v r a

theorem push_append (p a : Array Insn) (x : Insn) : (p ++ a).push x = p ++ a.push x :=
  Array.append_push.symm

theorem emitConst64_append (dst : Reg) (val : UInt64) (p a : Array Insn) :
    emitConst64 dst val (p ++ a) = p ++ emitConst64 dst val a := by
  unfold emitConst64
  repeat' split
  all_goals exact push_append ..

theorem emitSingleLocMove_append (dst src : Loc) (tmp : Reg) (p a : Array Insn) :
    emitSingleLocMove dst src tmp (p ++ a) = p ++ emitSingleLocMove dst src tmp a := by
  unfold emitSingleLocMove
  repeat' split
  all_goals simp only [push_append, emitConst64_append]

theorem emitParallelLocMovesLoop_append (fuel : Nat) (pending : Array (Loc × Loc)) (cycleTmp tmp : Reg)
    (p a : Array Insn) :
    emitParallelLocMovesLoop fuel pending cycleTmp tmp (p ++ a) =
      p ++ emitParallelLocMovesLoop fuel pending cycleTmp tmp a := by
  induction fuel generalizing pending a with
  | zero => rfl
  | succ fuel ih =>
    simp only [emitParallelLocMovesLoop]
    split
    · rfl
    · split
      · simp only [emitSingleLocMove_append, ih]
      · rename_i h
        cases hd : (pending[0]!).1
        all_goals simp only [push_append, emitSingleLocMove_append, ih]

theorem emitParallelLocMoves_append (moves : Array (Loc × Loc)) (cycleTmp tmp : Reg) (p a : Array Insn) :
    emitParallelLocMoves moves cycleTmp tmp (p ++ a) = p ++ emitParallelLocMoves moves cycleTmp tmp a :=
  emitParallelLocMovesLoop_append ..

theorem emitEdgeMovesWith_append (getL : VReg → Loc) (findBlk : BlockId → Option Block) (target : BlockId)
    (args : Array VReg) (p a : Array Insn) :
    emitEdgeMovesWith getL findBlk target args (p ++ a) =
      p ++ emitEdgeMovesWith getL findBlk target args a := by
  unfold emitEdgeMovesWith
  cases findBlk target with
  | none => rfl
  | some tgtBlk =>
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl, pure_bind,
      Id.run_pure]
    split
    · rfl
    · exact emitParallelLocMoves_append ..

theorem emitRodataScale_append (sz : MemSize) (d : Reg) (p a : Array Insn) :
    emitRodataScale sz d (p ++ a) = p ++ emitRodataScale sz d a := by
  unfold emitRodataScale
  split
  all_goals simp only [push_append]

theorem emitStmtWith_append (f : Func) (getL : VReg → Loc) {loadV storeV}
    (callArgs : Array VReg → Array (Loc × Loc)) (hl : LoadAppends loadV) (hs : StoreAppends storeV)
    (stmt : Stmt) (c : Nat) :
    AppendsWith (emitStmtWith f getL loadV storeV callArgs stmt c) := by
  intro p a
  cases stmt
  all_goals simp only [emitStmtWith, hl _ _ _ _, hs _ _ _ _, push_append, emitConst64_append,
    emitParallelLocMoves_append]
  all_goals repeat' split
  all_goals simp only [hs _ _ _ _, push_append, emitRodataScale_append]
  all_goals repeat' split
  all_goals try simp only [hl _ _ _ _, hs _ _ _ _, push_append, emitConst64_append, emitParallelLocMoves_append,
    emitRodataScale_append]

private theorem foldl_append {β : Type} (step : Array Insn × Nat → β → Array Insn × Nat)
    (h : ∀ x c p a, step (p ++ a, c) x = (p ++ (step (a, c) x).1, (step (a, c) x).2))
    (l : List β) (p a : Array Insn) (c : Nat) :
    l.foldl step (p ++ a, c) = (p ++ (l.foldl step (a, c)).1, (l.foldl step (a, c)).2) := by
  induction l generalizing a c with
  | nil => rfl
  | cons x rest ih =>
    rw [List.foldl_cons, List.foldl_cons, h, ih]

theorem emitHeadWith_append (f : Func) (getL : VReg → Loc) {loadV storeV}
    (callArgs : Array VReg → Array (Loc × Loc)) (hl : LoadAppends loadV) (hs : StoreAppends storeV)
    (blk : Block) (p a : Array Insn) (c : Nat) :
    emitHeadWith f getL loadV storeV callArgs blk (p ++ a, c) =
      (p ++ (emitHeadWith f getL loadV storeV callArgs blk (a, c)).1,
        (emitHeadWith f getL loadV storeV callArgs blk (a, c)).2) := by
  have hstmts : ∀ (l : List Stmt) (a : Array Insn) (c : Nat),
      l.foldl (fun (s : Array Insn × Nat) stmt => emitStmtWith f getL loadV storeV callArgs stmt s.2 s.1)
          (p ++ a, c) =
        (p ++ (l.foldl (fun s stmt => emitStmtWith f getL loadV storeV callArgs stmt s.2 s.1) (a, c)).1,
          (l.foldl (fun s stmt => emitStmtWith f getL loadV storeV callArgs stmt s.2 s.1) (a, c)).2) :=
    fun l a c => foldl_append _ (fun x c p a => emitStmtWith_append f getL callArgs hl hs x c p a) l p a c
  simp only [emitHeadWith, push_append, Std.Legacy.Range.forIn_eq_forIn_range', ← Array.forIn_toList,
    List.forIn_pure_yield_eq_foldl, pure_bind, Prod.eta]
  split
  all_goals simp only [Id.run_pure, emitParallelLocMoves_append, hstmts]

theorem emitTermWith_append (f : Func) (getL : VReg → Loc) {loadV}
    (findBlk : BlockId → Option Block) (hl : LoadAppends loadV) (term : Term) (next : Option BlockId)
    (p a : Array Insn) (c : Nat) :
    emitTermWith f getL loadV findBlk term next (p ++ a, c) =
      (p ++ (emitTermWith f getL loadV findBlk term next (a, c)).1,
        (emitTermWith f getL loadV findBlk term next (a, c)).2) := by
  cases term
  all_goals simp only [emitTermWith, hl _ _ _ _, push_append, emitSingleLocMove_append,
    emitEdgeMovesWith_append, Id.run_pure]
  all_goals repeat' split
  all_goals try simp only [push_append, Id.run_pure]

/-- The code of blocks only adds to what is there. -/
theorem emitBlocksWith_append (f : Func) (getL : VReg → Loc) {loadV storeV}
    (callArgs : Array VReg → Array (Loc × Loc)) (hl : LoadAppends loadV) (hs : StoreAppends storeV)
    (findBlk : BlockId → Option Block) (l : List Block) (p a : Array Insn) (c : Nat) :
    emitBlocksWith f getL loadV storeV callArgs findBlk l (p ++ a, c) =
      (p ++ (emitBlocksWith f getL loadV storeV callArgs findBlk l (a, c)).1,
        (emitBlocksWith f getL loadV storeV callArgs findBlk l (a, c)).2) := by
  induction l generalizing a c with
  | nil => rfl
  | cons b rest ih =>
    simp only [emitBlocksWith, emitBlockWith, emitHeadWith_append f getL callArgs hl hs,
      emitTermWith_append f getL findBlk hl, ih]

/-- A block's code starts with the block's label. -/
theorem emitHeadWith_first (f : Func) (getL : VReg → Loc) {loadV storeV}
    (callArgs : Array VReg → Array (Loc × Loc)) (hl : LoadAppends loadV) (hs : StoreAppends storeV)
    (blk : Block) (c : Nat) :
    ∃ rest, (emitHeadWith f getL loadV storeV callArgs blk (#[], c)).1 =
      #[.label (blkLabel f blk.id)] ++ rest := by
  have hstmts : ∀ (l : List Stmt) (p a : Array Insn) (c : Nat),
      l.foldl (fun (s : Array Insn × Nat) stmt => emitStmtWith f getL loadV storeV callArgs stmt s.2 s.1)
          (p ++ a, c) =
        (p ++ (l.foldl (fun s stmt => emitStmtWith f getL loadV storeV callArgs stmt s.2 s.1) (a, c)).1,
          (l.foldl (fun s stmt => emitStmtWith f getL loadV storeV callArgs stmt s.2 s.1) (a, c)).2) :=
    fun l p a c => foldl_append _ (fun x c p a => emitStmtWith_append f getL callArgs hl hs x c p a) l p a c
  have start : (#[] : Array Insn).push (.label (blkLabel f blk.id)) =
      #[.label (blkLabel f blk.id)] ++ #[] := by
    rw [Array.append_empty, List.push_toArray, List.nil_append]
  simp only [emitHeadWith, start, Std.Legacy.Range.forIn_eq_forIn_range', ← Array.forIn_toList,
    List.forIn_pure_yield_eq_foldl, pure_bind, Prod.eta]
  split
  all_goals simp only [Id.run_pure, emitParallelLocMoves_append, hstmts]
  all_goals exact ⟨_, rfl⟩

end LeanSVM.Compiler.EmitAppend

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.EmitAppend."
