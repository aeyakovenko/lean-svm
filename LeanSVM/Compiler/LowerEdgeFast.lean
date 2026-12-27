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

/-- Build a `Std.HashSet Nat` once for long lists (`> 8`), or `none` for short lists.
    Returning data (not a closure) prevents Lean's arity-2 eta-expansion from rebuilding
    the `HashSet` inside callers' `.all` loops. -/
def mkNatSet? (ids : List Nat) : Option (Std.HashSet Nat) :=
  if ids.length > 8 then some (Std.HashSet.ofList ids) else none

def natSetContains (ids : List Nat) (s? : Option (Std.HashSet Nat)) (j : Nat) : Bool :=
  match s? with
  | some s => s.contains j
  | none => ids.contains j

theorem natSetContains_iff (ids : List Nat) (j : Nat) :
    natSetContains ids (mkNatSet? ids) j = true ↔ j ∈ ids := by
  unfold natSetContains mkNatSet?
  by_cases h : ids.length > 8
  · simp only [h, ↓reduceIte, Std.HashSet.contains_ofList, List.contains_iff_mem]
  · simp only [h, ↓reduceIte, List.contains_iff_mem]

/-- Build a `Std.HashSet Nat` once for long closures (`> 16`), or `none` for short ones. -/
def mkClosureSet? (ids : List Nat) : Option (Std.HashSet Nat) :=
  if ids.length > 16 then some (Std.HashSet.ofList ids) else none

theorem closureContains_iff (ids : List Nat) (j : Nat) :
    natSetContains ids (mkClosureSet? ids) j = true ↔ j ∈ ids := by
  unfold natSetContains mkClosureSet?
  by_cases h : ids.length > 16
  · simp only [h, ↓reduceIte, Std.HashSet.contains_ofList, List.contains_iff_mem]
  · simp only [h, ↓reduceIte, List.contains_iff_mem]

/-- Membership test for a closure (kept for API compatibility). -/
def closureMem (ids : List Nat) : Nat → Bool :=
  let s? := mkClosureSet? ids
  fun j => natSetContains ids s? j

theorem closureMem_iff (ids : List Nat) (j : Nat) : closureMem ids j = true ↔ j ∈ ids :=
  closureContains_iff ids j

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

/-- Build a `Std.HashSet VReg` once for 2+ parameters, or `none` for empty/singleton lists. -/
def mkParamSet? (params : List VReg) : Option (Std.HashSet VReg) :=
  match params with
  | [] | [_] => none
  | _ => some (Std.HashSet.ofList params)

/-- Check that `rep` avoids every register in `params`, reusing a prebuilt `paramSet?`. -/
def avoidsWithSet (params : List VReg) (paramSet? : Option (Std.HashSet VReg)) (rep : VarRep) :
    Bool :=
  match paramSet? with
  | some ps => avoidsSet ps rep
  | none =>
    match params with
    | [] => true
    | [r] => avoids r rep
    | _ => params.all (fun r => avoids r rep)

theorem avoidsWithSet_eq (params : List VReg) (rep : VarRep) :
    avoidsWithSet params (mkParamSet? params) rep = params.all (fun r => avoids r rep) := by
  cases params with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp only [avoidsWithSet, mkParamSet?, List.all_cons, List.all_nil, Bool.and_true]
    | cons b t' =>
      simp only [avoidsWithSet, mkParamSet?]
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

/-- Runtime form of `protectedAllFor`: builds both the closure membership set and the parameter
    register set once as data outside all loops. -/
def protectedAllForSet (ctx : LowerCtx) (params : List VReg) (roots : List (MonoVar × Nat))
    (ids : List Nat) : Bool :=
  let cSet? := mkClosureSet? ids
  let pSet? := mkParamSet? params
  roots.all (fun q => natSetContains ids cSet? q.2) &&
    ids.all (fun i => match ctx.cert.nodes[i]? with
      | none => false
      | some n =>
        n.varMap.all (fun p => avoidsWithSet params pSet? p.2) &&
          n.jpMap.all (fun q => natSetContains ids cSet? q.2))

@[csimp] theorem protectedAllFor_eq_set : @protectedAllFor = @protectedAllForSet := by
  funext ctx params roots ids
  unfold protectedAllFor protectedAllForSet
  have hAvoid : ∀ rep, avoidsWithSet params (mkParamSet? params) rep =
      params.all (fun r => avoids r rep) := avoidsWithSet_eq params
  have hMem : ∀ j, closureMem ids j = natSetContains ids (mkClosureSet? ids) j := fun _ => rfl
  simp only [hAvoid, hMem]

/-- Zero-allocation O(|xs| + |ys|) ordered-subsequence check. Covers both equality (`xs = ys`)
    and any filtered/dropped tail without allocating a `HashMap`. -/
def isSubseq [DecidableEq α] : List α → List α → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys =>
    if x = y then isSubseq xs ys else isSubseq (x :: xs) ys

theorem isSubseq_subset [DecidableEq α] : ∀ (xs ys : List α),
    isSubseq xs ys = true → ∀ p ∈ xs, p ∈ ys
  | [], _, _, _, hp => nomatch hp
  | _ :: _, [], h, _, _ => nomatch h
  | x :: xs, y :: ys, h, p, hp => by
    unfold isSubseq at h
    split at h
    · rename_i heq
      rcases List.mem_cons.mp hp with rfl | hxs
      · exact List.mem_cons.mpr (Or.inl heq)
      · exact List.mem_cons.mpr (Or.inr (isSubseq_subset xs ys h p hxs))
    · exact List.mem_cons.mpr (Or.inr (isSubseq_subset (x :: xs) ys h p hp))

/-- Index a `VarMap` by `MonoVar` (`Nat`) in-place via `Std.HashMap.alter` (O(V), zero array
    cloning) for O(1)-key membership queries without hashing `VarRep`. -/
def varMapIndex (ys : VarMap) : Std.HashMap MonoVar (List VarRep) :=
  ys.foldl (fun m p => m.alter p.1 (fun cur => some (p.2 :: cur.getD []))) {}

private theorem varMapIndex_foldl_mem (ys : VarMap) (m : Std.HashMap MonoVar (List VarRep))
    (p : MonoVar × VarRep) :
    p.2 ∈ (ys.foldl (fun acc q =>
      acc.alter q.1 (fun cur => some (q.2 :: cur.getD []))) m)[p.1]?.getD [] ↔
      p ∈ ys ∨ p.2 ∈ m[p.1]?.getD [] := by
  induction ys generalizing m with
  | nil => simp
  | cons q rest ih =>
    simp only [List.foldl_cons, ih, List.mem_cons]
    by_cases hq : q.1 = p.1
    · rw [hq, Std.HashMap.getElem?_alter_self]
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
      rw [Std.HashMap.getElem?_alter, hne]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hpq : p ≠ q := fun heq => hq (congrArg Prod.fst heq).symm
      simp only [hpq, false_or]

theorem varMapIndex_mem (ys : VarMap) (p : MonoVar × VarRep) :
    p.2 ∈ (varMapIndex ys)[p.1]?.getD [] ↔ p ∈ ys := by
  have h := varMapIndex_foldl_mem ys {} p
  simpa [varMapIndex] using h

/-- Build a `MonoVar`-indexed `Std.HashMap` once for long `VarMap`s (`> 8`). -/
def mkVarMapIndex? (ys : VarMap) : Option (Std.HashMap MonoVar (List VarRep)) :=
  if ys.length > 8 then some (varMapIndex ys) else none

def varMapContains [DecidableEq VarRep] (ys : VarMap)
    (idx? : Option (Std.HashMap MonoVar (List VarRep))) (p : MonoVar × VarRep) : Bool :=
  match idx? with
  | some idx =>
    match idx[p.1]? with
    | none => false
    | some reps => decide (p.2 ∈ reps)
  | none => decide (p ∈ ys)

theorem varMapContains_iff [DecidableEq VarRep] (ys : VarMap) (p : MonoVar × VarRep) :
    varMapContains ys (mkVarMapIndex? ys) p = true ↔ p ∈ ys := by
  unfold varMapContains mkVarMapIndex?
  by_cases hlen : ys.length > 8
  · simp only [hlen, ↓reduceIte]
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
  · simp only [hlen, ↓reduceIte, decide_eq_true_eq]

/-- Linear-time `VarMap` subset check with a zero-allocation ordered-subsequence fast path
    (covering both `xs = ys` and any filtered subsequence) and O(V) `HashMap` fallback. -/
def varMapSubsetFast [DecidableEq VarRep] (xs ys : VarMap) : Bool :=
  if isSubseq xs ys then true
  else
    let idx? := mkVarMapIndex? ys
    xs.all (fun p => varMapContains ys idx? p)

theorem varMapSubsetFast_eq [DecidableEq VarRep] (xs ys : VarMap) :
    varMapSubsetFast xs ys = decide (∀ p ∈ xs, p ∈ ys) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  unfold varMapSubsetFast
  split
  · rename_i hsub
    simp only [true_iff]
    exact isSubseq_subset xs ys hsub
  · simp only [List.all_eq_true, varMapContains_iff]

/-- Build a `Std.HashSet` once for long `jpMap`s (`> 8`). -/
def mkJpMapSet? (ys : List (MonoVar × Nat)) : Option (Std.HashSet (MonoVar × Nat)) :=
  if ys.length > 8 then some (Std.HashSet.ofList ys) else none

def jpMapContains (ys : List (MonoVar × Nat)) (s? : Option (Std.HashSet (MonoVar × Nat)))
    (q : MonoVar × Nat) : Bool :=
  match s? with
  | some s => s.contains q
  | none => decide (q ∈ ys)

theorem jpMapContains_iff (ys : List (MonoVar × Nat)) (q : MonoVar × Nat) :
    jpMapContains ys (mkJpMapSet? ys) q = true ↔ q ∈ ys := by
  unfold jpMapContains mkJpMapSet?
  by_cases h : ys.length > 8
  · simp only [h, ↓reduceIte, Std.HashSet.contains_ofList, List.contains_iff_mem]
  · simp only [h, ↓reduceIte, decide_eq_true_eq]

/-- Linear-time `jpMap` subset check with a zero-allocation ordered-subsequence fast path. -/
def jpMapSubsetFast (xs ys : List (MonoVar × Nat)) : Bool :=
  if isSubseq xs ys then true
  else
    let s? := mkJpMapSet? ys
    xs.all (fun q => jpMapContains ys s? q)

theorem jpMapSubsetFast_eq (xs ys : List (MonoVar × Nat)) :
    jpMapSubsetFast xs ys = decide (∀ q ∈ xs, q ∈ ys) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  unfold jpMapSubsetFast
  split
  · rename_i hsub
    simp only [true_iff]
    exact isSubseq_subset xs ys hsub
  · simp only [List.all_eq_true, jpMapContains_iff]

/-- Zero-allocation ordered-subsequence check skipping entries whose key satisfies `skip`. -/
def isSubseqOrPred [DecidableEq α] (skip : α → Bool) : List α → List α → Bool
  | [], _ => true
  | x :: xs, ys =>
    if skip x then isSubseqOrPred skip xs ys
    else match ys with
      | [] => false
      | y :: ys' =>
        if x = y then isSubseqOrPred skip xs ys' else isSubseqOrPred skip (x :: xs) ys'

theorem isSubseqOrPred_sound [DecidableEq α] (skip : α → Bool) : ∀ (xs ys : List α),
    isSubseqOrPred skip xs ys = true → ∀ p ∈ xs, skip p = true ∨ p ∈ ys
  | [], _, _, _, hp => nomatch hp
  | x :: xs, ys, h, p, hp => by
    unfold isSubseqOrPred at h
    split at h
    · rename_i hsk
      rcases List.mem_cons.mp hp with rfl | hxs
      · exact Or.inl hsk
      · exact isSubseqOrPred_sound skip xs ys h p hxs
    · cases ys with
      | nil => nomatch h
      | cons y ys' =>
        dsimp only at h
        split at h
        · rename_i heq
          rcases List.mem_cons.mp hp with rfl | hxs
          · exact Or.inr (List.mem_cons.mpr (Or.inl heq))
          · rcases isSubseqOrPred_sound skip xs ys' h p hxs with h1 | h2
            · exact Or.inl h1
            · exact Or.inr (List.mem_cons.mpr (Or.inr h2))
        · rcases isSubseqOrPred_sound skip (x :: xs) ys' h p hp with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (List.mem_cons.mpr (Or.inr h2))

/-- Linear-time check that every `(v, rep) ∈ xs` either has `v ∈ ps` or `(v, rep) ∈ ys`.
    Uses a zero-allocation subsequence fast path for `ps.zip reps ++ captured` maps, falling
    back to O(V) `varMapIndex` when reordered. -/
def varMapMemOrPsFast [DecidableEq VarRep] (ps : List MonoVar) (xs ys : VarMap) : Bool :=
  let psSet? := mkNatSet? ps
  if isSubseqOrPred (fun p => natSetContains ps psSet? p.1) xs ys then true
  else
    let idx? := mkVarMapIndex? ys
    xs.all (fun p => natSetContains ps psSet? p.1 || varMapContains ys idx? p)

theorem varMapMemOrPsFast_eq [DecidableEq VarRep] (ps : List MonoVar) (xs ys : VarMap) :
    varMapMemOrPsFast ps xs ys = xs.all (fun p => decide (p.1 ∈ ps) || decide (p ∈ ys)) := by
  rw [Bool.eq_iff_iff]
  unfold varMapMemOrPsFast
  dsimp only
  split
  · rename_i hsub
    simp only [true_iff, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    intro p hp
    rcases isSubseqOrPred_sound (fun q => natSetContains ps (mkNatSet? ps) q.1)
        xs ys hsub p hp with h1 | h2
    · exact Or.inl ((natSetContains_iff ps p.1).mp h1)
    · exact Or.inr h2
  · simp only [List.all_eq_true, Bool.or_eq_true, natSetContains_iff, varMapContains_iff,
      decide_eq_true_eq]

/-- Linear-time check for dropped `varMap` entries on jump edges: builds both `takeNames`
    and `params` sets once as data outside the scan over `dropped`. -/
def dropAvoidsFast (takeNames : List MonoVar) (params : List VReg) (dropped : VarMap) : Bool :=
  let tnSet? := mkNatSet? takeNames
  let pSet? := mkParamSet? params
  dropped.all (fun p => !natSetContains takeNames tnSet? p.1 && avoidsWithSet params pSet? p.2)

theorem dropAvoidsFast_eq (takeNames : List MonoVar) (params : List VReg) (dropped : VarMap) :
    dropAvoidsFast takeNames params dropped =
      dropped.all (fun p => decide (p.1 ∉ takeNames) && params.all (fun pr => avoids pr p.2)) := by
  rw [Bool.eq_iff_iff]
  unfold dropAvoidsFast
  simp only [List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    avoidsWithSet_eq]
  constructor
  · intro h p hp
    have ⟨h1, h2⟩ := h p hp
    refine ⟨fun hmem => ?_, h2⟩
    have ht := (natSetContains_iff takeNames p.1).mpr hmem
    rw [h1] at ht
    contradiction
  · intro h p hp
    have ⟨h1, h2⟩ := h p hp
    refine ⟨?_, h2⟩
    cases hm : natSetContains takeNames (mkNatSet? takeNames) p.1 with
    | false => rfl
    | true => exact absurd ((natSetContains_iff takeNames p.1).mp hm) h1

/-- Linear-time check for dropped `varMap` entries on zero-step jump edges. -/
def dropNotInFast (takeNames : List MonoVar) (dropped : VarMap) : Bool :=
  let tnSet? := mkNatSet? takeNames
  dropped.all (fun p => !natSetContains takeNames tnSet? p.1)

theorem dropNotInFast_eq (takeNames : List MonoVar) (dropped : VarMap) :
    dropNotInFast takeNames dropped =
      dropped.all (fun p => decide (p.1 ∉ takeNames)) := by
  rw [Bool.eq_iff_iff]
  unfold dropNotInFast
  simp only [List.all_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · intro h p hp hmem
    have ht := (natSetContains_iff takeNames p.1).mpr hmem
    rw [h p hp] at ht
    contradiction
  · intro h p hp
    cases hm : natSetContains takeNames (mkNatSet? takeNames) p.1 with
    | false => rfl
    | true => exact absurd ((natSetContains_iff takeNames p.1).mp hm) (h p hp)

/-- Zero-allocation ordered-subsequence check for branch arms: entries matching `inPs` must
    satisfy `inBound`, while remaining entries must match `ys` in order (or satisfy `isExtra`). -/
def isSubseqBind [DecidableEq VarRep] (inPs : MonoVar → Bool)
    (inBound isExtra : MonoVar × VarRep → Bool) : VarMap → VarMap → Bool
  | [], _ => true
  | p :: xs, ys =>
    if inPs p.1 then
      if inBound p then isSubseqBind inPs inBound isExtra xs ys else false
    else if isExtra p then isSubseqBind inPs inBound isExtra xs ys
    else match ys with
      | [] => false
      | y :: ys' =>
        if p = y then isSubseqBind inPs inBound isExtra xs ys'
        else isSubseqBind inPs inBound isExtra (p :: xs) ys'

theorem isSubseqBind_sound [DecidableEq VarRep] (inPs : MonoVar → Bool)
    (inBound isExtra : MonoVar × VarRep → Bool) : ∀ (xs ys : VarMap),
    isSubseqBind inPs inBound isExtra xs ys = true →
      ∀ p ∈ xs, if inPs p.1 = true then inBound p = true else p ∈ ys ∨ isExtra p = true
  | [], _, _, _, hp => nomatch hp
  | x :: xs, ys, h, p, hp => by
    unfold isSubseqBind at h
    split at h
    · rename_i hps
      split at h
      · rename_i hbd
        rcases List.mem_cons.mp hp with rfl | hxs
        · simp only [hps, ↓reduceIte, hbd]
        · exact isSubseqBind_sound inPs inBound isExtra xs ys h p hxs
      · nomatch h
    · rename_i hnps
      split at h
      · rename_i hex
        rcases List.mem_cons.mp hp with rfl | hxs
        · simp only [hnps]
          exact Or.inr hex
        · exact isSubseqBind_sound inPs inBound isExtra xs ys h p hxs
      · cases ys with
        | nil => nomatch h
        | cons y ys' =>
          dsimp only at h
          split at h
          · rename_i heq
            rcases List.mem_cons.mp hp with rfl | hxs
            · simp only [hnps]
              exact Or.inl (List.mem_cons.mpr (Or.inl heq))
            · have ih := isSubseqBind_sound inPs inBound isExtra xs ys' h p hxs
              by_cases hp1 : inPs p.1 = true
              · simp only [hp1, ↓reduceIte] at ih ⊢
                exact ih
              · simp only [hp1] at ih ⊢
                rcases ih with h1 | h2
                · exact Or.inl (List.mem_cons.mpr (Or.inr h1))
                · exact Or.inr h2
          · have ih := isSubseqBind_sound inPs inBound isExtra (x :: xs) ys' h p hp
            by_cases hp1 : inPs p.1 = true
            · simp only [hp1, ↓reduceIte] at ih ⊢
              exact ih
            · simp only [hp1] at ih ⊢
              rcases ih with h1 | h2
              · exact Or.inl (List.mem_cons.mpr (Or.inr h1))
              · exact Or.inr h2

/-- Linear-time check for branch arms binding `ps` to `fields` while preserving live entries of `ys`.
    Uses a zero-allocation subsequence fast path with O(V) `HashMap` fallback. -/
def varMapBindOrMemFast [DecidableEq VarRep] (ps : List MonoVar) (fields : List VarRep)
    (xs ys : VarMap) : Bool :=
  let psSet? := mkNatSet? ps
  let bound := ps.zip fields
  if isSubseqBind (fun v => natSetContains ps psSet? v)
      (fun p => decide (p ∈ bound)) (fun _ => false) xs ys then true
  else
    let idx? := mkVarMapIndex? ys
    xs.all (fun p => if natSetContains ps psSet? p.1 then decide (p ∈ bound) else varMapContains ys idx? p)

theorem varMapBindOrMemFast_eq [DecidableEq VarRep] (ps : List MonoVar) (fields : List VarRep)
    (xs ys : VarMap) :
    varMapBindOrMemFast ps fields xs ys =
      xs.all (fun p => if p.1 ∈ ps then decide (p ∈ ps.zip fields) else decide (p ∈ ys)) := by
  rw [Bool.eq_iff_iff]
  unfold varMapBindOrMemFast
  dsimp only
  split
  · rename_i hsub
    simp only [true_iff, List.all_eq_true]
    intro p hp
    have h1 := isSubseqBind_sound (fun v => natSetContains ps (mkNatSet? ps) v)
      (fun q => decide (q ∈ ps.zip fields)) (fun _ => false) xs ys hsub p hp
    by_cases hmem : p.1 ∈ ps
    · have ht : natSetContains ps (mkNatSet? ps) p.1 = true := (natSetContains_iff ps p.1).mpr hmem
      simp only [ht, ↓reduceIte] at h1
      simp only [hmem, ↓reduceIte, h1]
    · have hf : natSetContains ps (mkNatSet? ps) p.1 = false := by
        cases hm : natSetContains ps (mkNatSet? ps) p.1 with
        | false => rfl
        | true => exact absurd ((natSetContains_iff ps p.1).mp hm) hmem
      simp only [hf, Bool.false_eq_true, ↓reduceIte, or_false] at h1
      simp only [hmem, ↓reduceIte, decide_eq_true_eq, h1]
  · simp only [List.all_eq_true]
    constructor
    · intro h p hp
      have h1 := h p hp
      by_cases hmem : p.1 ∈ ps
      · have ht : natSetContains ps (mkNatSet? ps) p.1 = true := (natSetContains_iff ps p.1).mpr hmem
        simp only [ht, ↓reduceIte] at h1
        simp only [hmem, ↓reduceIte, h1]
      · have hf : natSetContains ps (mkNatSet? ps) p.1 = false := by
          cases hm : natSetContains ps (mkNatSet? ps) p.1 with
          | false => rfl
          | true => exact absurd ((natSetContains_iff ps p.1).mp hm) hmem
        simp only [hf, Bool.false_eq_true, ↓reduceIte, varMapContains_iff] at h1
        simp only [hmem, ↓reduceIte, decide_eq_true_eq, h1]
    · intro h p hp
      have h1 := h p hp
      by_cases hmem : p.1 ∈ ps
      · have ht : natSetContains ps (mkNatSet? ps) p.1 = true := (natSetContains_iff ps p.1).mpr hmem
        simp only [hmem, ↓reduceIte] at h1
        simp only [ht, ↓reduceIte, h1]
      · have hf : natSetContains ps (mkNatSet? ps) p.1 = false := by
          cases hm : natSetContains ps (mkNatSet? ps) p.1 with
          | false => rfl
          | true => exact absurd ((natSetContains_iff ps p.1).mp hm) hmem
        simp only [hmem, ↓reduceIte, decide_eq_true_eq] at h1
        simp only [hf, Bool.false_eq_true, ↓reduceIte, varMapContains_iff, h1]

/-- Linear-time check for error arms binding `ps` to `fields` while preserving `ys` or `extra`.
    Uses a zero-allocation subsequence fast path with O(V) `HashMap` fallback. -/
def varMapBindOrMemExtraFast [DecidableEq VarRep] (ps : List MonoVar) (fields : List VarRep)
    (extra : MonoVar × VarRep) (xs ys : VarMap) : Bool :=
  let psSet? := mkNatSet? ps
  let bound := ps.zip fields
  if isSubseqBind (fun v => natSetContains ps psSet? v)
      (fun p => decide (p ∈ bound)) (fun p => decide (p = extra)) xs ys then true
  else
    let idx? := mkVarMapIndex? ys
    xs.all (fun p => if natSetContains ps psSet? p.1 then decide (p ∈ bound)
      else varMapContains ys idx? p || decide (p = extra))

theorem varMapBindOrMemExtraFast_eq [DecidableEq VarRep] (ps : List MonoVar) (fields : List VarRep)
    (extra : MonoVar × VarRep) (xs ys : VarMap) :
    varMapBindOrMemExtraFast ps fields extra xs ys =
      xs.all (fun p =>
        if p.1 ∈ ps then decide (p ∈ ps.zip fields) else decide (p ∈ ys ∨ p = extra)) := by
  rw [Bool.eq_iff_iff]
  unfold varMapBindOrMemExtraFast
  dsimp only
  split
  · rename_i hsub
    simp only [true_iff, List.all_eq_true]
    intro p hp
    have h1 := isSubseqBind_sound (fun v => natSetContains ps (mkNatSet? ps) v)
      (fun q => decide (q ∈ ps.zip fields)) (fun q => decide (q = extra)) xs ys hsub p hp
    by_cases hmem : p.1 ∈ ps
    · have ht : natSetContains ps (mkNatSet? ps) p.1 = true := (natSetContains_iff ps p.1).mpr hmem
      simp only [ht, ↓reduceIte] at h1
      simp only [hmem, ↓reduceIte, h1]
    · have hf : natSetContains ps (mkNatSet? ps) p.1 = false := by
        cases hm : natSetContains ps (mkNatSet? ps) p.1 with
        | false => rfl
        | true => exact absurd ((natSetContains_iff ps p.1).mp hm) hmem
      simp only [hf, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h1
      simp only [hmem, ↓reduceIte, decide_eq_true_eq, h1]
  · simp only [List.all_eq_true]
    constructor
    · intro h p hp
      have h1 := h p hp
      by_cases hmem : p.1 ∈ ps
      · have ht : natSetContains ps (mkNatSet? ps) p.1 = true := (natSetContains_iff ps p.1).mpr hmem
        simp only [ht, ↓reduceIte] at h1
        simp only [hmem, ↓reduceIte, h1]
      · have hf : natSetContains ps (mkNatSet? ps) p.1 = false := by
          cases hm : natSetContains ps (mkNatSet? ps) p.1 with
          | false => rfl
          | true => exact absurd ((natSetContains_iff ps p.1).mp hm) hmem
        simp only [hf, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, varMapContains_iff,
          decide_eq_true_eq] at h1
        simp only [hmem, ↓reduceIte, decide_eq_true_eq, h1]
    · intro h p hp
      have h1 := h p hp
      by_cases hmem : p.1 ∈ ps
      · have ht : natSetContains ps (mkNatSet? ps) p.1 = true := (natSetContains_iff ps p.1).mpr hmem
        simp only [hmem, ↓reduceIte] at h1
        simp only [ht, ↓reduceIte, h1]
      · have hf : natSetContains ps (mkNatSet? ps) p.1 = false := by
          cases hm : natSetContains ps (mkNatSet? ps) p.1 with
          | false => rfl
          | true => exact absurd ((natSetContains_iff ps p.1).mp hm) hmem
        simp only [hmem, ↓reduceIte, decide_eq_true_eq] at h1
        simp only [hf, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, varMapContains_iff,
          decide_eq_true_eq, h1]

/-- Linear-time check for dynamic branch arm `varMap` preservation: builds `varMapIndex`,
    `paramSet`, and `params.zip args` once as data outside the scan over `xs`. -/
def armVarsFast [DecidableEq VarRep] (params args : List VReg) (xs ys : VarMap) : Bool :=
  let idx? := mkVarMapIndex? ys
  let pSet? := mkParamSet? params
  let pairs := params.zip args
  xs.all (fun p =>
    (varMapContains ys idx? p && avoidsWithSet params pSet? p.2) ||
    pairs.any (fun q => decide (p.2 = .reg q.1) && varMapContains ys idx? (p.1, VarRep.reg q.2)))

theorem armVarsFast_eq [DecidableEq VarRep] (params args : List VReg) (xs ys : VarMap) :
    armVarsFast params args xs ys =
      xs.all (fun p =>
        (decide (p ∈ ys) && params.all (fun pr => avoids pr p.2)) ||
        (params.zip args).any (fun q =>
          decide (p.2 = .reg q.1) && decide ((p.1, VarRep.reg q.2) ∈ ys))) := by
  rw [Bool.eq_iff_iff]
  unfold armVarsFast
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true,
    varMapContains_iff, avoidsWithSet_eq, decide_eq_true_eq]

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

/-! ### The one-pass form for the kernel, with sets as the bits of a `Nat` -/

mutual
/-- No register of the representation has its bit in `regs`. -/
def avoidsMask (regs : Nat) : VarRep → Bool
  | .joinedStep tag payload => !hasBit regs tag && !hasBit regs payload
  | .joinedPair tag v1 v2 => !hasBit regs tag && !hasBit regs v1 && !hasBit regs v2
  | .joinedStruct tag okRep errReg =>
    !hasBit regs tag && !hasBit regs errReg && avoidsMask regs okRep
  | .reg r | .boolReg r => !hasBit regs r
  | .ctorTag _ fs => avoidsMaskFields regs fs
  | _ => true
def avoidsMaskFields (regs : Nat) : List VarRep → Bool
  | [] => true
  | f :: fs => avoidsMask regs f && avoidsMaskFields regs fs
end

private theorem not_hasBit_iff (params : List VReg) (r : VReg) :
    (!hasBit (addBits 0 params) r) = true ↔ ∀ x ∈ params, (x != r) = true := by
  rw [hasBit_addBits_zero]
  simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.contains_iff_mem, bne_iff_ne]
  constructor
  · intro h x hx heq
    subst heq
    exact h hx
  · intro h hr
    exact h r hr rfl

mutual
theorem avoidsMask_iff (params : List VReg) : ∀ rep : VarRep,
    avoidsMask (addBits 0 params) rep = true ↔ ∀ r ∈ params, avoids r rep = true
  | .joinedStep tag payload => by
    simp only [avoidsMask, avoids, Bool.and_eq_true, not_hasBit_iff]
    constructor
    · rintro ⟨h1, h2⟩ r hr
      exact ⟨h1 r hr, h2 r hr⟩
    · intro h
      exact ⟨fun r hr => (h r hr).1, fun r hr => (h r hr).2⟩
  | .joinedPair tag v1 v2 => by
    simp only [avoidsMask, avoids, Bool.and_eq_true, not_hasBit_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩ r hr
      exact ⟨⟨h1 r hr, h2 r hr⟩, h3 r hr⟩
    · intro h
      exact ⟨⟨fun r hr => (h r hr).1.1, fun r hr => (h r hr).1.2⟩, fun r hr => (h r hr).2⟩
  | .joinedStruct tag okRep errReg => by
    simp only [avoidsMask, avoids, Bool.and_eq_true, not_hasBit_iff, avoidsMask_iff params okRep]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩ r hr
      exact ⟨⟨h1 r hr, h2 r hr⟩, h3 r hr⟩
    · intro h
      exact ⟨⟨fun r hr => (h r hr).1.1, fun r hr => (h r hr).1.2⟩, fun r hr => (h r hr).2⟩
  | .reg s => by
    simp only [avoidsMask, avoids, not_hasBit_iff]
  | .boolReg s => by
    simp only [avoidsMask, avoids, not_hasBit_iff]
  | .ctorTag _ fs => by
    simp only [avoidsMask, avoids, avoidsMaskFields_iff params fs]
  | .constScalar _ | .constNat _ | .erased | .unitAny => by
    simp only [avoidsMask, avoids, implies_true]

theorem avoidsMaskFields_iff (params : List VReg) : ∀ fs : List VarRep,
    avoidsMaskFields (addBits 0 params) fs = true ↔ ∀ r ∈ params, avoidsFields r fs = true
  | [] => by
    simp only [avoidsMaskFields, avoidsFields, implies_true]
  | f :: fs => by
    simp only [avoidsMaskFields, avoidsFields, Bool.and_eq_true,
      avoidsMask_iff params f, avoidsMaskFields_iff params fs]
    constructor
    · rintro ⟨h1, h2⟩ r hr
      exact ⟨h1 r hr, h2 r hr⟩
    · intro h
      exact ⟨fun r hr => (h r hr).1, fun r hr => (h r hr).2⟩
end

/-- `protectedAllFor` as the kernel runs it: the closure and the parameters are sets of bits. -/
def protectedAllMask (ctx : LowerCtx) (params : List VReg) (roots : List (MonoVar × Nat))
    (ids : List Nat) : Bool :=
  let mem := addBits 0 ids
  let regs := addBits 0 params
  roots.all (fun q => hasBit mem q.2) &&
    ids.all (fun i => match ctx.cert.nodes[i]? with
      | none => false
      | some n =>
        n.varMap.all (fun p => avoidsMask regs p.2) && n.jpMap.all (fun q => hasBit mem q.2))

theorem protectedAllMask_eq (ctx : LowerCtx) (params : List VReg) (roots : List (MonoVar × Nat))
    (ids : List Nat) :
    protectedAllMask ctx params roots ids = protectedAllFor ctx params roots ids := by
  have hAvoid : ∀ rep, avoidsMask (addBits 0 params) rep =
      params.all (fun r => avoids r rep) := by
    intro rep
    rw [Bool.eq_iff_iff, List.all_eq_true]
    exact avoidsMask_iff params rep
  have hMem : ∀ j, hasBit (addBits 0 ids) j = closureMem ids j := by
    intro j
    rw [hasBit_addBits_zero, Bool.eq_iff_iff, closureMem_iff, List.contains_iff_mem]
  unfold protectedAllMask protectedAllFor
  simp only [hAvoid, hMem]

/-- `jpProtectedAllBool` as the kernel runs it. -/
def jpProtectedAllMask (ctx : LowerCtx) (params : List VReg) (roots : List (MonoVar × Nat)) :
    Bool :=
  params.isEmpty || protectedAllMask ctx params roots (jpClosureMask ctx roots)

theorem jpProtectedAllMask_eq (ctx : LowerCtx) (params : List VReg)
    (roots : List (MonoVar × Nat)) :
    jpProtectedAllMask ctx params roots =
      params.all (fun pr => decide (jpProtected ctx pr roots)) := by
  rw [← jpProtectedAllBool_eq]
  unfold jpProtectedAllMask jpProtectedAllBool
  rw [protectedAllMask_eq, jpClosureMask_eq]

/-- Zero-allocation block lookup directly on `Array Block`, avoiding `blocks.toList`. -/
def findBlockArr (blocks : Array Block) (bid : BlockId) : Option Block :=
  blocks.find? (fun b => b.id == bid)

theorem findBlockArr_eq (blocks : Array Block) (bid : BlockId) :
    findBlockArr blocks bid = findBlock? blocks.toList bid := by
  unfold findBlockArr findBlock?
  rw [← List.find?_toArray]

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerEdgeFast."

end LeanSVM.Compiler.LowerEdgeFast
