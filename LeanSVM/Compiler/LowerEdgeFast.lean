/-
  LeanSVM.Compiler.LowerEdgeFast
  One-pass join-point protection for IR jump edges (`aeyakovenko/lean-svm#91`).

  `LowerControl.edgeCheck` requires `jpProtected ctx pr s.jpMap` for every block parameter `pr`
  of the jump target. Decided parameter by parameter, each parameter recomputes the join-point
  closure of `s.jpMap`, rebuilds its membership set and rewalks every closure node. Only the
  `avoids pr` test depends on the parameter, so `jpProtectedAllBool` computes the closure and its
  membership set once and walks the closure nodes once, testing all parameters at each captured
  representation. `jpProtectedAllBool_eq` proves it equal to the per-parameter decision, which
  lets `LowerControl` install it behind a `@[csimp]` equation without changing `edgeCheck`.
-/
import LeanSVM.Compiler.LowerCertificate
import LeanSVM.Verify.Hygiene

namespace LeanSVM.Compiler.LowerEdgeFast

open LeanSVM.Compiler LeanSVM.Compiler.LowerSource LeanSVM.Compiler.LowerCertificate

/-- Membership test for a `Nat` list: a `Std.HashSet` built up front for long lists, linear scan
    for short ones. -/
def natSetMem (ids : List Nat) : Nat → Bool :=
  if ids.length > 8 then
    let s : Std.HashSet Nat := Std.HashSet.ofList ids
    fun j => s.contains j
  else
    fun j => ids.contains j

theorem natSetMem_iff (ids : List Nat) (j : Nat) : natSetMem ids j = true ↔ j ∈ ids := by
  unfold natSetMem
  split
  · simp only [Std.HashSet.contains_ofList, List.contains_iff_mem]
  · exact List.contains_iff_mem

/-- Membership test for a closure: one `Std.HashSet` built up front for long closures, a linear
    scan for short ones (the same threshold as `jpProtectedBool`). -/
def closureMem (ids : List Nat) : Nat → Bool :=
  if ids.length > 16 then
    let s : Std.HashSet Nat := Std.HashSet.ofList ids
    fun j => s.contains j
  else
    fun j => ids.contains j

theorem closureMem_iff (ids : List Nat) (j : Nat) : closureMem ids j = true ↔ j ∈ ids := by
  unfold closureMem
  split
  · simp only [Std.HashSet.contains_ofList, List.contains_iff_mem]
  · exact List.contains_iff_mem

mutual
/-- `Std.HashSet`-backed version of `avoids`: checks that no register occurring in a `VarRep`
    appears in `s`, in one walk over the representation. -/
def avoidsSet (s : Std.HashSet VReg) : VarRep → Bool
  | .joinedStep tag payload => !s.contains tag && !s.contains payload
  | .joinedPair tag v1 v2 => !s.contains tag && !s.contains v1 && !s.contains v2
  | .joinedStruct tag okRep errReg => !s.contains tag && !s.contains errReg && avoidsSet s okRep
  | .reg r | .boolReg r => !s.contains r
  | .ctorTag _ fs => avoidsSetFields s fs
  | _ => true
def avoidsSetFields (s : Std.HashSet VReg) : List VarRep → Bool
  | [] => true
  | f :: fs => avoidsSet s f && avoidsSetFields s fs
end

private theorem not_contains_ofList_iff (params : List VReg) (r : VReg) :
    (!(Std.HashSet.ofList params).contains r) = true ↔ ∀ x ∈ params, (x != r) = true := by
  simp only [Bool.not_eq_true', Std.HashSet.contains_ofList, Bool.eq_false_iff,
    List.contains_iff_mem, bne_iff_ne, ne_eq]
  constructor
  · intro h x hx heq
    subst heq
    exact h hx
  · intro h hr
    exact h r hr rfl

mutual
theorem avoidsSet_iff (params : List VReg) : ∀ rep : VarRep,
    avoidsSet (Std.HashSet.ofList params) rep = true ↔ ∀ r ∈ params, avoids r rep = true
  | .joinedStep tag payload => by
    simp only [avoidsSet, avoids, Bool.and_eq_true, not_contains_ofList_iff]
    constructor
    · rintro ⟨h1, h2⟩ r hr
      exact ⟨h1 r hr, h2 r hr⟩
    · intro h
      exact ⟨fun r hr => (h r hr).1, fun r hr => (h r hr).2⟩
  | .joinedPair tag v1 v2 => by
    simp only [avoidsSet, avoids, Bool.and_eq_true, not_contains_ofList_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩ r hr
      exact ⟨⟨h1 r hr, h2 r hr⟩, h3 r hr⟩
    · intro h
      exact ⟨⟨fun r hr => (h r hr).1.1, fun r hr => (h r hr).1.2⟩, fun r hr => (h r hr).2⟩
  | .joinedStruct tag okRep errReg => by
    simp only [avoidsSet, avoids, Bool.and_eq_true, not_contains_ofList_iff, avoidsSet_iff params okRep]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩ r hr
      exact ⟨⟨h1 r hr, h2 r hr⟩, h3 r hr⟩
    · intro h
      exact ⟨⟨fun r hr => (h r hr).1.1, fun r hr => (h r hr).1.2⟩, fun r hr => (h r hr).2⟩
  | .reg s => by
    simp only [avoidsSet, avoids, not_contains_ofList_iff]
  | .boolReg s => by
    simp only [avoidsSet, avoids, not_contains_ofList_iff]
  | .ctorTag _ fs => by
    simp only [avoidsSet, avoids, avoidsSetFields_iff params fs]
  | .constScalar _ | .constNat _ | .erased | .unitAny => by
    simp only [avoidsSet, avoids, implies_true]

theorem avoidsSetFields_iff (params : List VReg) : ∀ fs : List VarRep,
    avoidsSetFields (Std.HashSet.ofList params) fs = true ↔ ∀ r ∈ params, avoidsFields r fs = true
  | [] => by
    simp only [avoidsSetFields, avoidsFields, implies_true]
  | f :: fs => by
    simp only [avoidsSetFields, avoidsFields, Bool.and_eq_true,
      avoidsSet_iff params f, avoidsSetFields_iff params fs]
    constructor
    · rintro ⟨h1, h2⟩ r hr
      exact ⟨h1 r hr, h2 r hr⟩
    · intro h
      exact ⟨fun r hr => (h r hr).1, fun r hr => (h r hr).2⟩
end

/-- Precompiled predicate testing whether a `VarRep` avoids every register in `params`.
    Specializes empty and singleton parameter lists with zero allocation, and builds one
    `Std.HashSet` up front for 2+ parameters. -/
def avoidsParams (params : List VReg) : VarRep → Bool :=
  match params with
  | [] => fun _ => true
  | [r] => avoids r
  | _ =>
    let ps := Std.HashSet.ofList params
    avoidsSet ps

theorem avoidsParams_eq (params : List VReg) (rep : VarRep) :
    avoidsParams params rep = params.all (fun r => avoids r rep) := by
  cases params with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp only [avoidsParams, List.all_cons, List.all_nil, Bool.and_true]
    | cons b t' =>
      rw [Bool.eq_iff_iff, List.all_eq_true]
      exact avoidsSet_iff (a :: b :: t') rep

/-- Protection of all `params` against the closed join set `ids`, in one walk over `ids`. -/
def protectedAllFor (ctx : LowerCtx) (params : List VReg) (roots : List (MonoVar × Nat))
    (ids : List Nat) : Bool :=
  let mem := closureMem ids
  roots.all (fun q => mem q.2) &&
    ids.all (fun i => match ctx.cert.nodes[i]? with
      | none => false
      | some n =>
        n.varMap.all (fun p => params.all (fun r => avoids r p.2)) &&
          n.jpMap.all (fun q => mem q.2))

/-- Runtime form of `protectedAllFor`: builds the parameter register set once outside the
    closure-node and `varMap` loops so each `VarRep` is walked once instead of `|params|` times. -/
def protectedAllForSet (ctx : LowerCtx) (params : List VReg) (roots : List (MonoVar × Nat))
    (ids : List Nat) : Bool :=
  let mem := closureMem ids
  let avoid := avoidsParams params
  roots.all (fun q => mem q.2) &&
    ids.all (fun i => match ctx.cert.nodes[i]? with
      | none => false
      | some n =>
        n.varMap.all (fun p => avoid p.2) &&
          n.jpMap.all (fun q => mem q.2))

@[csimp] theorem protectedAllFor_eq_set : @protectedAllFor = @protectedAllForSet := by
  funext ctx params roots ids
  unfold protectedAllFor protectedAllForSet
  have hAvoid : ∀ rep, avoidsParams params rep = params.all (fun r => avoids r rep) :=
    avoidsParams_eq params
  simp only [hAvoid]

/-- Index a `VarMap` by `MonoVar` (`Nat`) for O(1)-key membership queries without hashing `VarRep`. -/
def varMapIndex (ys : VarMap) : Std.HashMap MonoVar (List VarRep) :=
  ys.foldl (fun m p => m.insert p.1 (p.2 :: (m[p.1]?.getD []))) {}

private theorem varMapIndex_foldl_mem (ys : VarMap) (m : Std.HashMap MonoVar (List VarRep))
    (p : MonoVar × VarRep) :
    p.2 ∈ (ys.foldl (fun acc q => acc.insert q.1 (q.2 :: (acc[q.1]?.getD []))) m)[p.1]?.getD [] ↔
      p ∈ ys ∨ p.2 ∈ m[p.1]?.getD [] := by
  induction ys generalizing m with
  | nil => simp
  | cons q rest ih =>
    simp only [List.foldl_cons, ih, List.mem_cons]
    by_cases hq : q.1 = p.1
    · rw [hq, Std.HashMap.getElem?_insert_self]
      simp only [Option.getD_some, List.mem_cons]
      cases p with
      | mk pv pr =>
        cases q with
        | mk qv qr =>
          simp only at hq ⊢
          subst hq
          simp only [Prod.mk.injEq, true_and]
          constructor
          · rintro (h | h | h)
            · exact Or.inl (Or.inr h)
            · exact Or.inl (Or.inl h)
            · exact Or.inr h
          · rintro ((h | h) | h)
            · exact Or.inr (Or.inl h)
            · exact Or.inl h
            · exact Or.inr (Or.inr h)
    · have hne : (q.1 == p.1) = false := beq_false_of_ne hq
      rw [Std.HashMap.getElem?_insert, hne]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hpq : p ≠ q := fun heq => hq (congrArg Prod.fst heq).symm
      simp only [hpq, false_or]

theorem varMapIndex_mem (ys : VarMap) (p : MonoVar × VarRep) :
    p.2 ∈ (varMapIndex ys)[p.1]?.getD [] ↔ p ∈ ys := by
  have h := varMapIndex_foldl_mem ys {} p
  simpa [varMapIndex] using h

/-- Precompiled membership test for `VarMap`: linear scan for short maps, `MonoVar`-indexed
    `Std.HashMap` lookup for longer maps. -/
def varMapMem [DecidableEq VarRep] (ys : VarMap) : MonoVar × VarRep → Bool :=
  if ys.length > 8 then
    let idx := varMapIndex ys
    fun p => match idx[p.1]? with
      | none => false
      | some reps => decide (p.2 ∈ reps)
  else
    fun p => decide (p ∈ ys)

theorem varMapMem_iff [DecidableEq VarRep] (ys : VarMap) (p : MonoVar × VarRep) :
    varMapMem ys p = true ↔ p ∈ ys := by
  unfold varMapMem
  split
  · dsimp only
    have hmem := varMapIndex_mem ys p
    cases h : (varMapIndex ys)[p.1]? with
    | none =>
      rw [h] at hmem
      simp only [Option.getD_none, List.not_mem_nil, false_iff] at hmem
      simp only [Bool.false_eq_true, false_iff]
      exact hmem
    | some reps =>
      rw [h] at hmem
      simp only [Option.getD_some] at hmem
      simp only [decide_eq_true_eq]
      exact hmem
  · simp only [decide_eq_true_eq]

/-- Linear-time `VarMap` subset check with an O(n) identity fast path. -/
def varMapSubsetFast [DecidableEq VarRep] (xs ys : VarMap) : Bool :=
  if decide (xs = ys) then true
  else
    let mem := varMapMem ys
    xs.all mem

theorem varMapSubsetFast_eq [DecidableEq VarRep] (xs ys : VarMap) :
    varMapSubsetFast xs ys = decide (∀ p ∈ xs, p ∈ ys) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  unfold varMapSubsetFast
  split
  · rename_i heq
    have h : xs = ys := of_decide_eq_true heq
    subst h
    simp
  · simp only [List.all_eq_true, varMapMem_iff]

/-- Precompiled membership test for `jpMap` (`List (MonoVar × Nat)`). -/
def jpMapMem (ys : List (MonoVar × Nat)) : MonoVar × Nat → Bool :=
  if ys.length > 8 then
    let s : Std.HashSet (MonoVar × Nat) := Std.HashSet.ofList ys
    fun q => s.contains q
  else
    fun q => decide (q ∈ ys)

theorem jpMapMem_iff (ys : List (MonoVar × Nat)) (q : MonoVar × Nat) :
    jpMapMem ys q = true ↔ q ∈ ys := by
  unfold jpMapMem
  split
  · simp only [Std.HashSet.contains_ofList, List.contains_iff_mem]
  · simp only [decide_eq_true_eq]

/-- Linear-time `jpMap` subset check with an O(n) identity fast path. -/
def jpMapSubsetFast (xs ys : List (MonoVar × Nat)) : Bool :=
  if decide (xs = ys) then true
  else
    let mem := jpMapMem ys
    xs.all mem

theorem jpMapSubsetFast_eq (xs ys : List (MonoVar × Nat)) :
    jpMapSubsetFast xs ys = decide (∀ q ∈ xs, q ∈ ys) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  unfold jpMapSubsetFast
  split
  · rename_i heq
    have h : xs = ys := of_decide_eq_true heq
    subst h
    simp
  · simp only [List.all_eq_true, jpMapMem_iff]

/-- Linear-time check that every `(v, rep) ∈ xs` either has `v ∈ ps` or `(v, rep) ∈ ys`. -/
def varMapMemOrPsFast [DecidableEq VarRep] (ps : List MonoVar) (xs ys : VarMap) : Bool :=
  let inPs := natSetMem ps
  let inYs := varMapMem ys
  xs.all (fun p => inPs p.1 || inYs p)

theorem varMapMemOrPsFast_eq [DecidableEq VarRep] (ps : List MonoVar) (xs ys : VarMap) :
    varMapMemOrPsFast ps xs ys = xs.all (fun p => decide (p.1 ∈ ps) || decide (p ∈ ys)) := by
  rw [Bool.eq_iff_iff]
  unfold varMapMemOrPsFast
  simp only [List.all_eq_true, Bool.or_eq_true, natSetMem_iff, varMapMem_iff, decide_eq_true_eq]

/-- Linear-time check for dropped `varMap` entries on jump edges: hoists both `takeNames`
    membership and `params` avoidance outside the scan over `dropped`. -/
def dropAvoidsFast (takeNames : List MonoVar) (params : List VReg) (dropped : VarMap) : Bool :=
  let inTake := natSetMem takeNames
  let avoid := avoidsParams params
  dropped.all (fun p => !inTake p.1 && avoid p.2)

theorem dropAvoidsFast_eq (takeNames : List MonoVar) (params : List VReg) (dropped : VarMap) :
    dropAvoidsFast takeNames params dropped =
      dropped.all (fun p => decide (p.1 ∉ takeNames) && params.all (fun pr => avoids pr p.2)) := by
  rw [Bool.eq_iff_iff]
  unfold dropAvoidsFast
  simp only [List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    avoidsParams_eq]
  constructor
  · intro h p hp
    have ⟨h1, h2⟩ := h p hp
    refine ⟨fun hmem => ?_, h2⟩
    have ht := (natSetMem_iff takeNames p.1).mpr hmem
    rw [h1] at ht
    contradiction
  · intro h p hp
    have ⟨h1, h2⟩ := h p hp
    refine ⟨?_, h2⟩
    cases hm : natSetMem takeNames p.1 with
    | false => rfl
    | true => exact absurd ((natSetMem_iff takeNames p.1).mp hm) h1

/-- Linear-time check for dropped `varMap` entries on zero-step jump edges. -/
def dropNotInFast (takeNames : List MonoVar) (dropped : VarMap) : Bool :=
  let inTake := natSetMem takeNames
  dropped.all (fun p => !inTake p.1)

theorem dropNotInFast_eq (takeNames : List MonoVar) (dropped : VarMap) :
    dropNotInFast takeNames dropped =
      dropped.all (fun p => decide (p.1 ∉ takeNames)) := by
  rw [Bool.eq_iff_iff]
  unfold dropNotInFast
  simp only [List.all_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · intro h p hp hmem
    have ht := (natSetMem_iff takeNames p.1).mpr hmem
    rw [h p hp] at ht
    contradiction
  · intro h p hp
    cases hm : natSetMem takeNames p.1 with
    | false => rfl
    | true => exact absurd ((natSetMem_iff takeNames p.1).mp hm) (h p hp)

/-- Linear-time check for branch arms binding `ps` to `fields` while preserving live entries of `ys`. -/
def varMapBindOrMemFast [DecidableEq VarRep] (ps : List MonoVar) (fields : List VarRep)
    (xs ys : VarMap) : Bool :=
  let inPs := natSetMem ps
  let inYs := varMapMem ys
  let bound := ps.zip fields
  xs.all (fun p => if inPs p.1 then decide (p ∈ bound) else inYs p)

theorem varMapBindOrMemFast_eq [DecidableEq VarRep] (ps : List MonoVar) (fields : List VarRep)
    (xs ys : VarMap) :
    varMapBindOrMemFast ps fields xs ys =
      xs.all (fun p => if p.1 ∈ ps then decide (p ∈ ps.zip fields) else decide (p ∈ ys)) := by
  rw [Bool.eq_iff_iff]
  unfold varMapBindOrMemFast
  simp only [List.all_eq_true]
  constructor
  · intro h p hp
    have h1 := h p hp
    by_cases hmem : p.1 ∈ ps
    · have ht : natSetMem ps p.1 = true := (natSetMem_iff ps p.1).mpr hmem
      simp only [ht, ↓reduceIte] at h1
      simp only [hmem, ↓reduceIte, h1]
    · have hf : natSetMem ps p.1 = false := by
        cases hm : natSetMem ps p.1 with
        | false => rfl
        | true => exact absurd ((natSetMem_iff ps p.1).mp hm) hmem
      simp only [hf, Bool.false_eq_true, ↓reduceIte, varMapMem_iff] at h1
      simp only [hmem, ↓reduceIte, decide_eq_true_eq, h1]
  · intro h p hp
    have h1 := h p hp
    by_cases hmem : p.1 ∈ ps
    · have ht : natSetMem ps p.1 = true := (natSetMem_iff ps p.1).mpr hmem
      simp only [hmem, ↓reduceIte] at h1
      simp only [ht, ↓reduceIte, h1]
    · have hf : natSetMem ps p.1 = false := by
        cases hm : natSetMem ps p.1 with
        | false => rfl
        | true => exact absurd ((natSetMem_iff ps p.1).mp hm) hmem
      simp only [hmem, ↓reduceIte, decide_eq_true_eq] at h1
      simp only [hf, Bool.false_eq_true, ↓reduceIte, varMapMem_iff, h1]

/-- Linear-time check for error arms binding `ps` to `fields` while preserving `ys` or `extra`. -/
def varMapBindOrMemExtraFast [DecidableEq VarRep] (ps : List MonoVar) (fields : List VarRep)
    (extra : MonoVar × VarRep) (xs ys : VarMap) : Bool :=
  let inPs := natSetMem ps
  let inYs := varMapMem ys
  let bound := ps.zip fields
  xs.all (fun p => if inPs p.1 then decide (p ∈ bound) else inYs p || decide (p = extra))

theorem varMapBindOrMemExtraFast_eq [DecidableEq VarRep] (ps : List MonoVar) (fields : List VarRep)
    (extra : MonoVar × VarRep) (xs ys : VarMap) :
    varMapBindOrMemExtraFast ps fields extra xs ys =
      xs.all (fun p =>
        if p.1 ∈ ps then decide (p ∈ ps.zip fields) else decide (p ∈ ys ∨ p = extra)) := by
  rw [Bool.eq_iff_iff]
  unfold varMapBindOrMemExtraFast
  simp only [List.all_eq_true]
  constructor
  · intro h p hp
    have h1 := h p hp
    by_cases hmem : p.1 ∈ ps
    · have ht : natSetMem ps p.1 = true := (natSetMem_iff ps p.1).mpr hmem
      simp only [ht, ↓reduceIte] at h1
      simp only [hmem, ↓reduceIte, h1]
    · have hf : natSetMem ps p.1 = false := by
        cases hm : natSetMem ps p.1 with
        | false => rfl
        | true => exact absurd ((natSetMem_iff ps p.1).mp hm) hmem
      simp only [hf, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, varMapMem_iff,
        decide_eq_true_eq] at h1
      simp only [hmem, ↓reduceIte, decide_eq_true_eq, h1]
  · intro h p hp
    have h1 := h p hp
    by_cases hmem : p.1 ∈ ps
    · have ht : natSetMem ps p.1 = true := (natSetMem_iff ps p.1).mpr hmem
      simp only [hmem, ↓reduceIte] at h1
      simp only [ht, ↓reduceIte, h1]
    · have hf : natSetMem ps p.1 = false := by
        cases hm : natSetMem ps p.1 with
        | false => rfl
        | true => exact absurd ((natSetMem_iff ps p.1).mp hm) hmem
      simp only [hmem, ↓reduceIte, decide_eq_true_eq] at h1
      simp only [hf, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, varMapMem_iff,
        decide_eq_true_eq, h1]

/-- Linear-time check for dynamic branch arm `varMap` preservation: hoists `varMapMem`,
    `avoidsParams`, and `params.zip args` outside the scan over `xs`. -/
def armVarsFast [DecidableEq VarRep] (params args : List VReg) (xs ys : VarMap) : Bool :=
  let inYs := varMapMem ys
  let avoid := avoidsParams params
  let pairs := params.zip args
  xs.all (fun p =>
    (inYs p && avoid p.2) ||
    pairs.any (fun q => decide (p.2 = .reg q.1) && inYs (p.1, VarRep.reg q.2)))

theorem armVarsFast_eq [DecidableEq VarRep] (params args : List VReg) (xs ys : VarMap) :
    armVarsFast params args xs ys =
      xs.all (fun p =>
        (decide (p ∈ ys) && params.all (fun pr => avoids pr p.2)) ||
        (params.zip args).any (fun q =>
          decide (p.2 = .reg q.1) && decide ((p.1, VarRep.reg q.2) ∈ ys))) := by
  rw [Bool.eq_iff_iff]
  unfold armVarsFast
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true,
    varMapMem_iff, avoidsParams_eq, decide_eq_true_eq]

theorem protectedAllFor_iff (ctx : LowerCtx) (params : List VReg) (roots : List (MonoVar × Nat))
    (ids : List Nat) :
    protectedAllFor ctx params roots ids = true ↔
      (∀ q ∈ roots, q.2 ∈ ids) ∧ ∀ i ∈ ids, ∃ n, ctx.cert.nodes[i]? = some n ∧
        (∀ p ∈ n.varMap, ∀ r ∈ params, avoids r p.2 = true) ∧ ∀ q ∈ n.jpMap, q.2 ∈ ids := by
  unfold protectedAllFor
  simp only [Bool.and_eq_true, List.all_eq_true, closureMem_iff]
  constructor
  · rintro ⟨hroots, hids⟩
    refine ⟨hroots, ?_⟩
    intro i hi
    have hi' := hids i hi
    cases hnode : ctx.cert.nodes[i]? with
    | none =>
      rw [hnode] at hi'
      exact absurd hi' (by simp)
    | some n =>
      rw [hnode] at hi'
      simp only [Bool.and_eq_true, List.all_eq_true, closureMem_iff] at hi'
      exact ⟨n, rfl, hi'.1, hi'.2⟩
  · rintro ⟨hroots, hids⟩
    refine ⟨hroots, ?_⟩
    intro i hi
    obtain ⟨n, hnode, hvar, hjp⟩ := hids i hi
    rw [hnode]
    simp only [Bool.and_eq_true, List.all_eq_true, closureMem_iff]
    exact ⟨hvar, hjp⟩

/-- One-pass decision of `jpProtected ctx pr roots` for every `pr ∈ params`. With no parameters
    nothing is computed, exactly like the per-parameter decision. -/
def jpProtectedAllBool (ctx : LowerCtx) (params : List VReg) (roots : List (MonoVar × Nat)) :
    Bool :=
  params.isEmpty || protectedAllFor ctx params roots (jpClosure ctx roots)

theorem jpProtectedAllBool_iff (ctx : LowerCtx) (params : List VReg)
    (roots : List (MonoVar × Nat)) :
    jpProtectedAllBool ctx params roots = true ↔ ∀ pr ∈ params, jpProtected ctx pr roots := by
  unfold jpProtectedAllBool
  cases params with
  | nil => simp
  | cons a t =>
    simp only [List.isEmpty_cons, Bool.false_or, protectedAllFor_iff]
    unfold jpProtected
    constructor
    · rintro ⟨hroots, hids⟩ pr hpr
      refine ⟨hroots, ?_⟩
      intro i hi
      obtain ⟨n, hnode, hvar, hjp⟩ := hids i hi
      exact ⟨n, hnode, fun p hp => hvar p hp pr hpr, hjp⟩
    · intro h
      have h0 := h a List.mem_cons_self
      refine ⟨h0.1, ?_⟩
      intro i hi
      obtain ⟨n, hnode, _, hjp⟩ := h0.2 i hi
      refine ⟨n, hnode, ?_, hjp⟩
      intro p hp r hr
      obtain ⟨n', hnode', hvar', _⟩ := (h r hr).2 i hi
      have hn : n' = n := Option.some.inj (hnode'.symm.trans hnode)
      subst hn
      exact hvar' p hp

/-- The one-pass decision equals the per-parameter decision used by `edgeCheck`. -/
theorem jpProtectedAllBool_eq (ctx : LowerCtx) (params : List VReg)
    (roots : List (MonoVar × Nat)) :
    jpProtectedAllBool ctx params roots =
      params.all (fun pr => decide (jpProtected ctx pr roots)) := by
  rw [Bool.eq_iff_iff, jpProtectedAllBool_iff]
  simp only [List.all_eq_true, decide_eq_true_eq]

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerEdgeFast."

end LeanSVM.Compiler.LowerEdgeFast
