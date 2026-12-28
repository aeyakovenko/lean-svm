/-
  LeanSVM.Compiler.LabelTree (`lean-svm#173`): the targets of jumps and calls, looked up in a search tree.

  `findLabelPc` walks the label table and compares strings, which for a large program costs the kernel more than
  the rest of encoding. Here the labels go into a tree once, by the number of their name, and a certificate
  looks each target up there. `findLabelPc_of_tree` says that the tree answers as the table does.
-/
import LeanSVM.Compiler.ElfReplayCore
import LeanSVM.SBPF.UniqueLabels

set_option autoImplicit false

namespace LeanSVM.Compiler.ElfReplay

open LeanSVM LeanSVM.SBPF
open LeanSVM.SBPF.AssembleBridge (nameCode nameCode_injective collectLabelsFrom callOffsetOk callOffsetsFitInt32)

/-- A search tree on `h`, with a label's name as the number `key` and its place `pc`. -/
inductive LabelTree where
  | leaf
  | node (h key pc : Nat) (l r : LabelTree)

namespace LabelTree

/-- Spreads the numbers of names, so that a tree built in program order stays shallow. Nothing is proved of it. -/
def mix (k : Nat) : Nat := k % 2305843009213693951 * 0x9E3779B97F4A7C15 % 0x10000000000000000

def get (h k : Nat) : LabelTree → Option Nat
  | .leaf => none
  | .node h' k' pc l r => if k = k' then some pc else if h < h' then get h k l else get h k r

/-- A new name is added; a name that is there keeps its place. -/
def insert (h k pc : Nat) : LabelTree → LabelTree
  | .leaf => .node h k pc .leaf .leaf
  | .node h' k' pc' l r =>
    if k = k' then .node h' k' pc' l r
    else if h < h' then .node h' k' pc' (insert h k pc l) r
    else .node h' k' pc' l (insert h k pc r)

/-- `insert`, then `next`. The new tree is a constructor when `next` gets it, so the kernel piles up no
    unevaluated insertions. -/
def insertThen {α : Type} (h k pc : Nat) : LabelTree → (LabelTree → α) → α
  | .leaf, next => next (.node h k pc .leaf .leaf)
  | .node h' k' pc' l r, next =>
    if k = k' then next (.node h' k' pc' l r)
    else if h < h' then insertThen h k pc l (fun l' => next (.node h' k' pc' l' r))
    else insertThen h k pc r (fun r' => next (.node h' k' pc' l r'))

/-- The entries are `(mix key, key, pc)`. -/
def build : List (Nat × Nat × Nat) → LabelTree → LabelTree
  | [], t => t
  | e :: es, t => insertThen e.1 e.2.1 e.2.2 t (build es)

/-- The entry of a label. -/
def entry (p : List Char × Nat) : Nat × Nat × Nat := (mix (nameCode p.1), nameCode p.1, p.2)

/-- `findLabelPc`, from the tree. -/
def find (t : LabelTree) (name : String) : Except String Nat :=
  match t.get (mix (nameCode name.toList)) (nameCode name.toList) with
  | some pc => .ok pc
  | none => .error s!"undefined sBPF label: {name}"

private theorem insertThen_eq {α : Type} (h k pc : Nat) (t : LabelTree) (next : LabelTree → α) :
    insertThen h k pc t next = next (insert h k pc t) := by
  induction t generalizing next with
  | leaf => rfl
  | node h' k' pc' l r ihl ihr =>
    simp only [insertThen, insert]
    split
    · rfl
    · split
      · rw [ihl]
      · rw [ihr]

private theorem get_insert (h k h' k' pc' : Nat) (same : k = k' → h = h') (t : LabelTree) :
    get h k (insert h' k' pc' t) = (get h k t).or (if k = k' then some pc' else none) := by
  induction t with
  | leaf =>
    simp only [insert, get, ite_self, Option.none_or]
  | node h0 k0 p0 l r ihl ihr =>
    simp only [insert]
    by_cases added : k' = k0
    · rw [ite_eq_left added]
      by_cases hk : k = k'
      · have hk0 : k = k0 := hk.trans added
        simp only [get, ite_eq_left hk0, Option.some_or]
      · simp only [ite_eq_right hk, Option.or_none]
    · rw [ite_eq_right added]
      by_cases hk0 : k = k0
      · split <;> simp only [get, ite_eq_left hk0, Option.some_or]
      · by_cases down : h' < h0
        · rw [ite_eq_left down]
          simp only [get, ite_eq_right hk0]
          split
          · exact ihl
          · rename_i up
            have hk : k ≠ k' := fun e => up (same e ▸ down)
            simp only [ite_eq_right hk, Option.or_none]
        · rw [ite_eq_right down]
          simp only [get, ite_eq_right hk0]
          split
          · rename_i up
            have hk : k ≠ k' := fun e => down (same e ▸ up)
            simp only [ite_eq_right hk, Option.or_none]
          · exact ihr

private theorem get_build (k : Nat) :
    ∀ (es : List (Nat × Nat × Nat)) (t : LabelTree), (∀ e ∈ es, e.1 = mix e.2.1) →
      get (mix k) k (build es t) = (get (mix k) k t).or ((es.find? fun e => k = e.2.1).map (·.2.2))
  | [], t, _ => by simp only [build, List.find?_nil, Option.map_none, Option.or_none]
  | e :: es, t, mixed => by
    have he := mixed e (List.mem_cons_self ..)
    simp only [build, insertThen_eq]
    rw [get_build k es _ (fun x hx => mixed x (List.mem_cons_of_mem _ hx)),
      get_insert _ _ _ _ _ (fun hk => by rw [hk, he]), Option.or_assoc]
    congr 1
    by_cases hk : k = e.2.1
    · simp [hk]
    · simp [hk]

/-- The tree built from the numbers of the labels' names answers as the table does. A name may occur twice:
    `findLabelPc` takes the first entry, and so does the tree, since `insert` leaves a name that is there. The names
    are written as lists of characters: the kernel takes `String.ofList` in its stride and `String.toList` very slowly. -/
theorem findLabelPc_of_tree (table : List (String × Nat)) (names : List (List Char × Nat))
    (t : LabelTree)
    (written : sameList table (names.map fun p => (String.ofList p.1, p.2)) = true)
    (built : build (names.map entry) .leaf = t) :
    ∀ name pc, find t name = .ok pc → findLabelPc table name = .ok pc := by
  intro name pc h
  have htable := eq_of_sameList _ _ written
  subst built htable
  have mixed : ∀ e ∈ names.map entry, e.1 = mix e.2.1 := by
    intro e he
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp he
    rfl
  have found : ((names.map entry).find? fun e => nameCode name.toList = e.2.1).map (·.2.2)
      = ((names.map fun p => (String.ofList p.1, p.2)).find? fun p => p.1 == name).map (·.2) := by
    rw [List.find?_map, List.find?_map, Option.map_map, Option.map_map]
    have same : ((fun e : Nat × Nat × Nat => decide (nameCode name.toList = e.2.1)) ∘ entry)
        = ((fun p : String × Nat => p.1 == name) ∘ fun p : List Char × Nat => (String.ofList p.1, p.2)) := by
      funext p
      simp only [Function.comp_apply, entry]
      have both : nameCode name.toList = nameCode p.1 ↔ String.ofList p.1 = name := by
        constructor
        · intro e
          rw [← nameCode_injective _ _ e, String.ofList_toList]
        · intro e
          rw [← e, String.toList_ofList]
      exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (both.trans beq_iff_eq.symm))
    rw [same]
    rfl
  simp only [find, get_build _ _ _ mixed, get, Option.none_or, found] at h
  unfold findLabelPc
  revert h
  cases (names.map fun p => (String.ofList p.1, p.2)).find? fun p => p.1 == name with
  | none => intro h; cases h
  | some p => exact id

end LabelTree

private theorem encodeInsnAt_mono (look : String → Except String Nat) (lp : List (String × Nat))
    (agrees : ∀ name pc, look name = .ok pc → findLabelPc lp name = .ok pc) (roBase : UInt64) (roSize curPc : Nat)
    (i : Insn) (b : ByteArray) (h : encodeInsnAt look roBase roSize curPc i = .ok b) :
    encodeInsn lp roBase roSize curPc i = .ok b := by
  have step : ∀ (tgt : String) (f : Nat → Except String ByteArray),
      (look tgt >>= f) = .ok b → (findLabelPc lp tgt >>= f) = .ok b := by
    intro tgt f hf
    cases found : look tgt with
    | error e => rw [found] at hf; cases hf
    | ok pc => rw [found] at hf; rw [agrees _ _ found]; exact hf
  unfold encodeInsn
  cases i with
  | ja tgt => exact step _ _ h
  | jccReg c d s tgt => exact step _ _ h
  | jccImm c d i tgt => exact step _ _ h
  | callLocal tgt => exact step _ _ h
  | _ => exact h

/-- What is encoded with a lookup that agrees with the table is the encoding with the table. -/
theorem encodeList_of_encodeListAt (look : String → Except String Nat) (lp : List (String × Nat))
    (agrees : ∀ name pc, look name = .ok pc → findLabelPc lp name = .ok pc) (roBase : UInt64) (roSize : Nat) :
    ∀ (insns : List Insn) (startPc : Nat) (r : List UInt8 × Nat),
      encodeListAt look roBase roSize startPc insns = .ok r → encodeList lp roBase roSize startPc insns = .ok r
  | [], _, _, h => h
  | insn :: rest, startPc, r, h => by
    simp only [encodeListAt] at h
    split at h
    · cases h
    · rename_i b hb
      split at h
      · cases h
      · rename_i bs endPc hrest
        simp only [encodeList_cons]
        rw [encodeInsnAt_mono look lp agrees _ _ _ _ _ hb,
          encodeList_of_encodeListAt look lp agrees roBase roSize rest _ _ hrest]
        exact h

/-! ### Call offsets, from the encoding

`AssembleBridge.callOffsetsFitInt32` looks each call's target up in the table by its name, which costs the kernel
the number of calls times the number of labels. The encoder has looked every target up already, and no label stands
after the last slot: a text of fewer than 2^31 slots has no offset that does not fit. -/

private theorem collected_places :
    ∀ (xs : List Insn) (acc : List (String × Nat)) (pc : Nat), ∀ e ∈ (collectLabelsFrom xs acc pc).1,
      e ∈ acc ∨ e.2 ≤ pc + (xs.map Insn.slotCount).sum
  | [], acc, pc, e, h => .inl h
  | i :: xs, acc, pc, e, h => by
    have step : collectLabelsFrom (i :: xs) acc pc =
        match i with
        | .label n => collectLabelsFrom xs ((n, pc) :: acc) pc
        | _ => collectLabelsFrom xs acc (pc + i.slotCount) := by cases i <;> rfl
    rw [step] at h
    simp only [List.map_cons, List.sum_cons]
    cases i
    case label n =>
      rcases collected_places xs _ _ e h with old | le
      · rcases List.mem_cons.mp old with new | old
        · right; rw [new]; exact Nat.le_add_right _ _
        · exact .inl old
      · right; simp only [Insn.slotCount]; omega
    all_goals
      rcases collected_places xs _ _ e h with old | le
      · exact .inl old
      · right; omega

private theorem callOffsets_of_encoded (lp : List (String × Nat)) (roBase : UInt64) (roSize endPc : Nat)
    (places : ∀ e ∈ lp, e.2 ≤ endPc) (short : endPc ≤ 2147483647) :
    ∀ (xs : List Insn) (pc : Nat) (bytes : ByteArray), encodeSegment lp roBase roSize pc xs = .ok (bytes, endPc) →
      pc ≤ endPc ∧ callOffsetsFitInt32 lp xs pc = true
  | [], pc, bytes, h => by
    simp only [encodeSegment, Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨by omega, rfl⟩
  | i :: xs, pc, bytes, h => by
    unfold encodeSegment at h
    cases head : encodeInsn lp roBase roSize pc i with
    | error e => rw [head] at h; cases h
    | ok b =>
      rw [head] at h
      cases tail : encodeSegment lp roBase roSize (pc + i.slotCount) xs with
      | error e => rw [tail] at h; cases h
      | ok r =>
        obtain ⟨bs, last⟩ := r
        rw [tail] at h
        have same : last = endPc := by cases h; rfl
        subst same
        have ⟨below, rest⟩ := callOffsets_of_encoded lp roBase roSize last places short xs _ _ tail
        refine ⟨by omega, ?_⟩
        simp only [callOffsetsFitInt32, rest, Bool.and_true]
        cases i
        case callLocal tgt =>
          simp only [encodeInsn, encodeInsnAt, findLabelPc] at head
          simp only [callOffsetOk]
          cases found : lp.find? (fun p => p.1 == tgt) with
          | none => rw [found] at head; cases head
          | some e =>
            have le := places e (List.mem_of_find?_eq_some found)
            simp only [Insn.slotCount] at below
            simp only [Option.elim_some, Bool.and_eq_true, decide_eq_true_eq]
            omega
        all_goals rfl

/-- The offsets of the calls fit, for a text that was encoded and is short enough. -/
theorem callOffsetsFitInt32_of_replay {insns : Array Insn} {rodata elfBytes : ByteArray}
    (r : ElfReplay insns rodata elfBytes) (short : r.textChunk.endPc ≤ 2147483647) :
    callOffsetsFitInt32 (collectLabelsFrom insns.toList [] 0).1 insns.toList 0 = true := by
  have table : collectLabelsFrom insns.toList [] 0 = (r.labelTable.finalLabels, r.labelTable.finalPc) := by
    rw [← r.hLabelInsns, ← r.hLabelInit, ← r.hLabelPc]
    exact r.labelTable.hStep
  have encoded := r.textChunk.hEncode
  rw [r.hTextStart, r.hTextInsns] at encoded
  have end_eq : r.textChunk.endPc = (insns.toList.map Insn.slotCount).sum := by
    have slots : ∀ (xs : List Insn) (pc last : Nat) (lp : List (String × Nat)) (roBase : UInt64) (roSize : Nat)
        (bytes : ByteArray), encodeSegment lp roBase roSize pc xs = .ok (bytes, last) →
          last = pc + (xs.map Insn.slotCount).sum := by
      intro xs
      induction xs with
      | nil =>
        intro pc last lp roBase roSize bytes h
        simp only [encodeSegment, Except.ok.injEq, Prod.mk.injEq] at h
        simp [h.2]
      | cons i xs ih =>
        intro pc last lp roBase roSize bytes h
        unfold encodeSegment at h
        cases head : encodeInsn lp roBase roSize pc i with
        | error e => rw [head] at h; cases h
        | ok b =>
          rw [head] at h
          cases tail : encodeSegment lp roBase roSize (pc + i.slotCount) xs with
          | error e => rw [tail] at h; cases h
          | ok p =>
            obtain ⟨bs, l⟩ := p
            rw [tail] at h
            have same : l = last := by cases h; rfl
            rw [← same, ih _ _ _ _ _ _ tail, List.map_cons, List.sum_cons, Nat.add_assoc]
    simpa using slots _ _ _ _ _ _ _ encoded
  rw [table]
  refine (callOffsets_of_encoded _ _ _ _ (fun e he => ?_) short _ _ _ encoded).2
  rcases collected_places insns.toList [] 0 e (by rw [table]; exact he) with none | le
  · cases none
  · omega

end LeanSVM.Compiler.ElfReplay

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.ElfReplay.LabelTree."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.ElfReplay.callOffsetsFitInt32_of_replay"
