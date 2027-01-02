/-
  LeanSVM.Compiler.LowerJoinOrder (`lean-svm#228`): the order of `JoinOrder` for the source that `certify` reads.

  `orderProgram` puts the parameters of each join point in the order of first use, and the arguments of each jump with
  them. `orderProgram_halts` says that the program means the same: for every program, also one that is not well formed.
-/
import LeanSVM.Compiler.JoinOrder
import LeanSVM.Compiler.SourceRefuses

set_option autoImplicit false

namespace LeanSVM.Compiler.LowerJoinOrder

open LeanSVM.Compiler.JoinOrder (places permute)
open LeanSVM.Compiler.LowerSource LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation

/-! ## The order -/

/-- The variables used so far, each with its rank, and the next rank. -/
structure Uses where
  ranks : Std.HashMap MonoVar Nat := {}
  next : Nat := 0

def use (u : Uses) (v : MonoVar) : Uses :=
  if u.ranks.contains v then u else ⟨u.ranks.insert v u.next, u.next + 1⟩

/-- Variable numbers repeat between branches: what was used under the numbers `vs` before were other variables. -/
def bindNew (u : Uses) (vs : List MonoVar) : Uses := { u with ranks := vs.foldl (·.erase ·) u.ranks }

def useAtom (u : Uses) : MonoAtom → Uses
  | .var v => use u v
  | .lit _ | .erased => u

def useRhs (u : Uses) : MonoRhs → Uses
  | .atom a => useAtom u a
  | .proj _ v => use u v
  | .ctor _ args | .app _ args | .externCall _ args => args.foldl useAtom u

/-- The places of the parameters `ps` by first use. Parameters with a name twice stay as they are. -/
def orderOf (u : Uses) (ps : List MonoVar) : List Nat :=
  if allDistinct ps then places (ps.map fun p => u.ranks.getD p u.next) else []

/-- The order of each join point in scope, innermost first. -/
abbrev Orders := List (MonoVar × List Nat)

mutual
def orderCode (jps : Orders) (u : Uses) : MonoCode → MonoCode × Uses
  | .letBind v rhs body =>
    let rest := orderCode jps (useRhs u rhs) body
    (.letBind v rhs rest.1, rest.2)
  | .jp j ps jb body =>
    let value := orderCode jps (bindNew u ps) jb
    let order := orderOf value.2 ps
    let rest := orderCode ((j, order) :: jps) value.2 body
    (.jp j (permute order ps) value.1 rest.1, rest.2)
  | .jmp j args =>
    let args := permute ((jps.lookup j).getD []) args
    (.jmp j args, args.foldl useAtom u)
  | .cases s alts dflt =>
    let alts := orderAlts jps (use u s) alts
    let dflt := orderDefault jps alts.2 dflt
    (.cases s alts.1 dflt.1, dflt.2)
  | .ret v => (.ret v, use u v)
  | .unreach => (.unreach, u)

def orderAlts (jps : Orders) (u : Uses) :
    List (Nat × List MonoVar × MonoCode) → List (Nat × List MonoVar × MonoCode) × Uses
  | [] => ([], u)
  | (tag, ps, body) :: alts =>
    let body := orderCode jps u body
    let rest := orderAlts jps body.2 alts
    ((tag, ps, body.1) :: rest.1, rest.2)

def orderDefault (jps : Orders) (u : Uses) : Option MonoCode → Option MonoCode × Uses
  | none => (none, u)
  | some body =>
    let body := orderCode jps u body
    (some body.1, body.2)
end

def orderDecl (d : MonoDecl) : MonoDecl := { d with body := (orderCode [] {} d.body).1 }

def orderProgram (m : MonoProgram) : MonoProgram := { m with decls := m.decls.map orderDecl }

/-! ## Permuted parameters with permuted arguments -/

/-- `order` leaves lists of `n` elements as they are, or names each of their places once. -/
def Fits (order : List Nat) (n : Nat) : Prop := order = [] ∨ order.Perm (List.range n)

theorem places_perm (keys : List Nat) : (places keys).Perm (List.range keys.length) := by
  unfold places
  have h := (List.mergeSort_perm keys.zipIdx fun a b => decide (a.1 ≤ b.1)).map (·.2)
  rwa [List.zipIdx_map_snd, ← List.range_eq_range'] at h

theorem orderOf_fits (u : Uses) (ps : List MonoVar) : Fits (orderOf u ps) ps.length := by
  unfold orderOf
  split
  · exact .inr (by simpa using places_perm (ps.map fun p => u.ranks.getD p u.next))
  · exact .inl rfl

theorem orderOf_nodup {u : Uses} {ps : List MonoVar} (h : orderOf u ps ≠ []) : ps.Nodup := by
  unfold orderOf at h
  split at h
  · exact allDistinct_sound ps ‹_›
  · exact absurd rfl h

section
variable {α β : Type}

theorem permute_nil (xs : List α) : permute [] xs = xs := by
  cases xs <;> rfl

private theorem range_get (xs : List α) : (List.range xs.length).filterMap (xs[·]?) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map]
    simpa [Function.comp_def] using ih

theorem permute_perm {order : List Nat} {n : Nat} (h : Fits order n) (xs : List α) : (permute order xs).Perm xs := by
  rcases h with rfl | h
  · rw [permute_nil]
  · unfold permute
    split
    · rename_i len
      have hn : n = xs.length := by rw [← len, h.length_eq, List.length_range]
      subst hn
      exact (h.filterMap _).trans (.of_eq (range_get xs))
    · exact .refl _

theorem permute_map (f : α → β) (order : List Nat) (xs : List α) :
    permute order (xs.map f) = (permute order xs).map f := by
  unfold permute
  rw [List.length_map]
  split
  · simp [List.map_filterMap]
  · rfl

private theorem zip_places (xs : List α) (ys : List β) (len : xs.length = ys.length) (order : List Nat)
    (h : ∀ i ∈ order, i < xs.length) :
    (order.filterMap (xs[·]?)).zip (order.filterMap (ys[·]?)) = order.filterMap ((xs.zip ys)[·]?) := by
  induction order with
  | nil => rfl
  | cons i order ih =>
    have hi := h i List.mem_cons_self
    have hi' : i < ys.length := len ▸ hi
    have hz : i < (xs.zip ys).length := by rw [List.length_zip]; omega
    simp only [List.filterMap_cons, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi',
      List.getElem?_eq_getElem hz, List.zip_cons_cons, List.getElem_zip,
      ih fun i hm => h i (List.mem_cons_of_mem _ hm)]

private theorem same_key {l : List (α × β)} (nodup : (l.map (·.1)).Nodup) {x y : α × β} (hx : x ∈ l) (hy : y ∈ l)
    (key : x.1 = y.1) : x = y := by
  induction l with
  | nil => cases hx
  | cons z l ih =>
    rw [List.map_cons, List.nodup_cons] at nodup
    rcases List.mem_cons.mp hx with rfl | inX <;> rcases List.mem_cons.mp hy with rfl | inY
    · rfl
    · exact absurd (key ▸ List.mem_map_of_mem inY) nodup.1
    · exact absurd (key ▸ List.mem_map_of_mem inX) nodup.1
    · exact ih nodup.2 inX inY

end

private theorem bindAll_zip (e : MonoEnv) (ps : List MonoVar) (xs : List MonoVal) (len : ps.length = xs.length) :
    bindAll e ps xs = some ((ps.zip xs).foldl (fun e p => e.bind p.1 p.2) e) := by
  induction ps generalizing e xs with
  | nil => cases xs with
    | nil => rfl
    | cons _ _ => cases len
  | cons p ps ih => cases xs with
    | nil => cases len
    | cons x xs => exact ih (e.bind p x) xs (Nat.succ.inj len)

private theorem bindAll_length (e : MonoEnv) (ps : List MonoVar) (xs : List MonoVal) (len : ps.length ≠ xs.length) :
    bindAll e ps xs = none := by
  induction ps generalizing e xs with
  | nil => cases xs with
    | nil => exact absurd rfl len
    | cons _ _ => rfl
  | cons p ps ih => cases xs with
    | nil => rfl
    | cons x xs => exact ih (e.bind p x) xs fun h => len (congrArg Nat.succ h)

private theorem bind_comm (e : MonoEnv) {v w : MonoVar} (x y : MonoVal) (ne : v ≠ w) :
    (e.bind v x).bind w y = (e.bind w y).bind v x := by
  simp only [MonoEnv.bind, MonoEnv.mk.injEq, and_true]
  funext z
  by_cases h1 : z = v
  · subst h1; simp [ne]
  · simp [h1]

/-- The environment of a join point does not depend on the order, if parameters and arguments have the same one. -/
theorem bindAll_permute (e : MonoEnv) {order : List Nat} {ps : List MonoVar} (fits : Fits order ps.length)
    (nodup : order ≠ [] → ps.Nodup) (xs : List MonoVal) :
    bindAll e (permute order ps) (permute order xs) = bindAll e ps xs := by
  rcases fits with rfl | perm
  · rw [permute_nil, permute_nil]
  by_cases empty : order = []
  · subst empty; rw [permute_nil, permute_nil]
  have len : order.length = ps.length := by rw [perm.length_eq, List.length_range]
  by_cases same : ps.length = xs.length
  · have inside : ∀ i ∈ order, i < ps.length := fun i hi => List.mem_range.mp (perm.mem_iff.mp hi)
    have fits : Fits order ps.length := .inr perm
    rw [bindAll_zip _ _ _ ((permute_perm fits ps).length_eq.trans (same.trans (permute_perm fits xs).length_eq.symm)),
      bindAll_zip _ _ _ same]
    unfold permute
    rw [ite_eq_left len, ite_eq_left (len.trans same), zip_places ps xs same order inside]
    have zipped : (order.filterMap ((ps.zip xs)[·]?)).Perm (ps.zip xs) := by
      have hn : ps.length = (ps.zip xs).length := by rw [List.length_zip]; omega
      exact (perm.filterMap _).trans (.of_eq (hn ▸ range_get (ps.zip xs)))
    have keys : ((ps.zip xs).map (·.1)).Nodup := by
      rw [List.map_fst_zip (Nat.le_of_eq same)]; exact nodup empty
    congr 1
    refine zipped.foldl_eq' (fun x hx y hy z => ?_) e
    by_cases key : x.1 = y.1
    · rw [same_key keys (zipped.mem_iff.mp hx) (zipped.mem_iff.mp hy) key]
    · exact bind_comm z x.2 y.2 key
  · have hx : permute order xs = xs := by
      unfold permute; exact ite_eq_right fun h => same (len.symm.trans h)
    rw [hx, bindAll_length _ _ _ same, bindAll_length]
    rw [(permute_perm (.inr perm) ps).length_eq]
    exact same

private theorem evalAtoms_some {e : MonoEnv} {args : List MonoAtom} {xs : List MonoVal} :
    evalAtoms e args = some xs ↔ args.map (evalAtom e) = xs.map some := by
  induction args generalizing xs with
  | nil => cases xs <;> simp [evalAtoms]
  | cons a args ih =>
    cases ha : evalAtom e a with
    | none => cases xs <;> simp [evalAtoms, ha]
    | some x =>
      cases hs : evalAtoms e args with
      | none =>
        cases xs with
        | nil => simp [evalAtoms, ha, hs]
        | cons y ys =>
          have := (not_congr (ih (xs := ys))).mp (by simp [hs])
          simp [evalAtoms, ha, hs, this]
      | some zs =>
        cases xs with
        | nil => simp [evalAtoms, ha, hs]
        | cons y ys =>
          have := ih (xs := ys)
          rw [hs] at this
          simp [evalAtoms, ha, hs, ← this]

private theorem evalAtoms_total {e : MonoEnv} {args : List MonoAtom} (h : ∀ a ∈ args, (evalAtom e a).isSome) :
    ∃ xs, evalAtoms e args = some xs := by
  refine ⟨args.filterMap (evalAtom e), evalAtoms_some.mpr ?_⟩
  induction args with
  | nil => rfl
  | cons a args ih =>
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (h a List.mem_cons_self)
    simp [hx, ih fun a hm => h a (List.mem_cons_of_mem _ hm)]

theorem evalAtoms_permute (e : MonoEnv) {order : List Nat} {n : Nat} (fits : Fits order n) (args : List MonoAtom) :
    evalAtoms e (permute order args) = (evalAtoms e args).map (permute order) := by
  cases h : evalAtoms e args with
  | some xs => exact evalAtoms_some.mpr (by rw [← permute_map, evalAtoms_some.mp h, permute_map])
  | none =>
    cases h' : evalAtoms e (permute order args) with
    | none => rfl
    | some ys =>
      have all := evalAtoms_some.mp h'
      obtain ⟨xs, hx⟩ := evalAtoms_total (e := e) (args := args) fun a ha => by
        have := List.mem_map_of_mem (f := evalAtom e) ((permute_perm fits args).mem_iff.mpr ha)
        rw [all] at this
        obtain ⟨y, _, hy⟩ := List.mem_map.mp this
        rw [← hy]; rfl
      cases h.symm.trans hx

/-! ## The ordered program runs in step with the written one -/

/-- Join points in scope: the same variables, the body ordered, the parameters permuted. -/
inductive JpsRel : Orders → List (MonoVar × MonoJp) → List (MonoVar × MonoJp) → Prop where
  | nil : JpsRel [] [] []
  | cons {os jps jps'} (j : MonoVar) (order : List Nat) (ps : List MonoVar) (body : MonoCode)
      (vars : MonoVar → Option MonoVal) (u : Uses) (fits : Fits order ps.length) (nodup : order ≠ [] → ps.Nodup)
      (rest : JpsRel os jps jps') :
      JpsRel ((j, order) :: os) ((j, ⟨ps, body, vars, jps⟩) :: jps)
        ((j, ⟨permute order ps, (orderCode os u body).1, vars, jps'⟩) :: jps')

structure EnvRel (os : Orders) (e e' : MonoEnv) : Prop where
  vars : e.vars = e'.vars
  jps : JpsRel os e.jps e'.jps

inductive KontRel : MonoKont → MonoKont → Prop where
  | nil : KontRel [] []
  | cons {os e e' k k'} (dst : MonoVar) (body : MonoCode) (u : Uses) (env : EnvRel os e e') (rest : KontRel k k') :
      KontRel (.call dst body e :: k) (.call dst (orderCode os u body).1 e' :: k')

inductive StateRel : MonoState → MonoState → Prop where
  | running {os e e' k k'} (code : MonoCode) (u : Uses) (mc : MonoMach) (env : EnvRel os e e') (kont : KontRel k k') :
      StateRel (.running code e k mc) (.running (orderCode os u code).1 e' k' mc)
  | halted (y : Output) : StateRel (.halted y) (.halted y)
  | trapped : StateRel .trapped .trapped

/-- The next code and its environment, or none on both sides. -/
inductive TargetRel : Option (MonoEnv × MonoCode) → Option (MonoEnv × MonoCode) → Prop where
  | none : TargetRel none none
  | some {os e e'} (code : MonoCode) (u : Uses) (env : EnvRel os e e') :
      TargetRel (some (e, code)) (some (e', (orderCode os u code).1))

theorem EnvRel.bind {os e e'} (h : EnvRel os e e') (v : MonoVar) (x : MonoVal) : EnvRel os (e.bind v x) (e'.bind v x) :=
  ⟨by simp only [MonoEnv.bind, h.vars], h.jps⟩

private theorem EnvRel.atom {os e e'} (h : EnvRel os e e') (a : MonoAtom) : evalAtom e' a = evalAtom e a := by
  cases a <;> simp only [evalAtom, h.vars]

private theorem EnvRel.atoms {os e e'} (h : EnvRel os e e') (args : List MonoAtom) :
    evalAtoms e' args = evalAtoms e args := by
  induction args with
  | nil => rfl
  | cons a args ih => simp only [evalAtoms, h.atom, ih]

private theorem EnvRel.bindAll {os e e'} (h : EnvRel os e e') (ps : List MonoVar) (xs : List MonoVal)
    (code : MonoCode) (u : Uses) :
    TargetRel ((LowerSemantics.bindAll e ps xs).map (·, code))
      ((LowerSemantics.bindAll e' ps xs).map (·, (orderCode os u code).1)) := by
  induction ps generalizing e e' xs with
  | nil => cases xs with
    | nil => exact .some code u h
    | cons _ _ => exact .none
  | cons p ps ih => cases xs with
    | nil => exact .none
    | cons x xs => exact ih (h.bind p x) xs

private theorem bindAll_jps {ps : List MonoVar} {xs : List MonoVal} {e e₁ : MonoEnv}
    (h : LowerSemantics.bindAll e ps xs = some e₁) (empty : e.jps = [] := by rfl) : JpsRel [] e₁.jps e₁.jps := by
  induction ps generalizing e xs with
  | nil => cases xs with
    | nil => cases h; rw [empty]; exact .nil
    | cons _ _ => cases h
  | cons p ps ih => cases xs with
    | nil => cases h
    | cons x xs => exact ih h empty

private theorem findJp_rel {os e e'} (h : EnvRel os e e') (j : MonoVar) :
    (e.findJp j = none ∧ e'.findJp j = none) ∨
      ∃ os' order ps body vars jps jps' u, os.lookup j = some order ∧ Fits order ps.length ∧
        (order ≠ [] → ps.Nodup) ∧ JpsRel os' jps jps' ∧ e.findJp j = some ⟨ps, body, vars, jps⟩ ∧
        e'.findJp j = some ⟨permute order ps, (orderCode os' u body).1, vars, jps'⟩ := by
  obtain ⟨_, h⟩ := h
  unfold MonoEnv.findJp
  generalize e.jps = l at h
  generalize e'.jps = l' at h
  induction h with
  | nil => exact .inl ⟨rfl, rfl⟩
  | @cons os jps jps' i order ps body vars u fits nodup rest ih =>
    by_cases hi : i = j
    · subst hi
      exact .inr ⟨os, order, ps, body, vars, jps, jps', u, by simp, fits, nodup, rest, by simp, by simp⟩
    · have hi' : (j == i) = false := by simpa using fun h => hi h.symm
      simpa [hi, List.lookup_cons, hi'] using ih

private theorem jmpTarget_rel {os e e'} (h : EnvRel os e e') (j : MonoVar) (args : List MonoAtom) :
    TargetRel (jmpTarget e j args) (jmpTarget e' j (permute ((os.lookup j).getD []) args)) := by
  unfold jmpTarget
  rcases findJp_rel h j with ⟨h1, h2⟩ | ⟨os', order, ps, body, vars, jps, jps', u, look, fits, nodup, rest, h1, h2⟩
  · rw [h1, h2]; exact .none
  · rw [h1, h2, look, Option.getD_some]
    dsimp only
    rw [evalAtoms_permute e' fits, h.atoms]
    cases evalAtoms e args with
    | none => exact .none
    | some xs =>
      simp only [Option.map_some]
      rw [bindAll_permute _ fits nodup]
      exact EnvRel.bindAll (e := ⟨vars, jps⟩) (e' := ⟨vars, jps'⟩) ⟨rfl, rest⟩ ps xs body u

private theorem orderAlts_find (os : Orders) (p : Nat → Bool) (alts : List (Nat × List MonoVar × MonoCode)) (u : Uses) :
    (alts.find? (fun a => p a.1) = none ∧ (orderAlts os u alts).1.find? (fun a => p a.1) = none) ∨
      ∃ tag ps body u', alts.find? (fun a => p a.1) = some (tag, ps, body) ∧
        (orderAlts os u alts).1.find? (fun a => p a.1) = some (tag, ps, (orderCode os u' body).1) := by
  induction alts generalizing u with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons a alts ih =>
    obtain ⟨tag, ps, body⟩ := a
    simp only [orderAlts, List.find?_cons]
    cases p tag with
    | true => exact .inr ⟨tag, ps, body, u, rfl, rfl⟩
    | false => exact ih _

private theorem default_rel {os e e'} (h : EnvRel os e e') (dflt : Option MonoCode) (u : Uses) :
    TargetRel (dflt.map (e, ·)) ((orderDefault os u dflt).1.map (e', ·)) := by
  cases dflt with
  | none => exact .none
  | some body => exact .some body u h

private theorem casesTarget_rel {os e e'} (h : EnvRel os e e') (s : MonoVar)
    (alts : List (Nat × List MonoVar × MonoCode)) (dflt : Option MonoCode) (u u' : Uses) :
    TargetRel (casesTarget e s alts dflt) (casesTarget e' s (orderAlts os u alts).1 (orderDefault os u' dflt).1) := by
  have pick (p : Nat → Bool) (fs : List MonoVal) :
      TargetRel
        (match alts.find? (fun a => p a.1) with
          | some (_, ps, b) => (LowerSemantics.bindAll e ps fs).map (·, b)
          | none => dflt.map (e, ·))
        (match (orderAlts os u alts).1.find? (fun a => p a.1) with
          | some (_, ps, b) => (LowerSemantics.bindAll e' ps fs).map (·, b)
          | none => (orderDefault os u' dflt).1.map (e', ·)) := by
    rcases orderAlts_find os p alts u with ⟨h1, h2⟩ | ⟨tag, ps, body, v, h1, h2⟩
    · rw [h1, h2]; exact default_rel h dflt u'
    · rw [h1, h2]; exact h.bindAll ps fs body v
  unfold casesTarget
  rw [← h.vars]
  cases e.vars s with
  | none => exact .none
  | some x =>
    cases x with
    | scalar v => exact pick (· == v.toNat) []
    | nat n => exact pick (· == n) []
    | ctor tag fs => exact pick (· == tag) fs
    | erased => exact default_rel h dflt u'

/-- A right-hand side gives the same value on both sides, or calls the same function. -/
inductive OutRel : RhsOut → RhsOut → Prop where
  | val (x : MonoVal) (mc : MonoMach) : OutRel (.val x mc) (.val x mc)
  | call {e e'} (body : MonoCode) (env : EnvRel [] e e') : OutRel (.call body e) (.call (orderCode [] {} body).1 e')
  | trap : OutRel .trap .trap

private theorem findDecl_order (m : MonoProgram) (n : Lean.Name) :
    findDecl (orderProgram m) n = (findDecl m n).map orderDecl := by
  unfold findDecl orderProgram
  rw [List.find?_map]
  rfl

private theorem OutRel.refl_of {r : RhsOut} (h : ∀ body e, r ≠ .call body e) : OutRel r r := by
  cases r with
  | val x mc => exact .val x mc
  | call body e => exact absurd rfl (h body e)
  | trap => exact .trap

private theorem evalMemPrim_no_call (ro : MonoRodata) (fn : Lean.Name) (xs : List MonoVal) (mc : MonoMach)
    (body : MonoCode) (e : MonoEnv) : evalMemPrim ro fn xs mc ≠ .call body e := by
  unfold evalMemPrim
  repeat' split
  all_goals exact RhsOut.noConfusion

private theorem evalPrim_no_call (ro : MonoRodata) (fn : Lean.Name) (xs : List MonoVal) (mc : MonoMach)
    (body : MonoCode) (e : MonoEnv) : evalPrim ro fn xs mc ≠ .call body e := by
  unfold evalPrim
  repeat' split
  all_goals first | exact RhsOut.noConfusion | exact evalMemPrim_no_call ro fn _ mc body e

private theorem evalRhs_rel (m : MonoProgram) (ro : MonoRodata) {os e e'} (h : EnvRel os e e') (mc : MonoMach)
    (rhs : MonoRhs) : OutRel (evalRhs m ro e mc rhs) (evalRhs (orderProgram m) ro e' mc rhs) := by
  cases rhs with
  | atom a =>
    simp only [evalRhs, h.atom]
    cases evalAtom e a <;> constructor
  | ctor tag args =>
    simp only [evalRhs, h.atoms]
    cases evalAtoms e args <;> constructor
  | proj i v =>
    simp only [evalRhs, ← h.vars]
    apply OutRel.refl_of
    intro body e₁
    repeat' split
    all_goals exact RhsOut.noConfusion
  | app fn args =>
    simp only [evalRhs, h.atoms, findDecl_order]
    cases evalAtoms e args with
    | none => exact .trap
    | some xs =>
      dsimp only
      cases findDecl m fn with
      | none => exact .refl_of (evalPrim_no_call ro fn xs mc)
      | some d =>
        simp only [Option.map_some, orderDecl]
        cases hb : bindAll MonoEnv.empty d.params xs with
        | none => exact .trap
        | some e₁ => exact .call d.body ⟨rfl, bindAll_jps hb⟩
  | externCall sym args =>
    simp only [evalRhs, h.atoms]
    apply OutRel.refl_of
    intro body e₁
    repeat' split
    all_goals exact RhsOut.noConfusion

/-- Each step of the written program is a step of the ordered one. -/
theorem step_rel {m : MonoProgram} {ro : MonoRodata} {a a' b : MonoState} (h : StateRel a a') (step : MonoStep m ro a b) :
    ∃ b', MonoStep (orderProgram m) ro a' b' ∧ StateRel b b' := by
  cases h with
  | halted y => cases step
  | trapped => cases step
  | @running os e e' k k' code u mc env kont =>
    cases code with
    | letBind v rhs body =>
      have out := evalRhs_rel m ro env mc rhs
      cases step with
      | letVal hr =>
        rw [hr] at out
        generalize hr' : evalRhs (orderProgram m) ro e' mc rhs = r at out
        cases out
        exact ⟨_, .letVal hr', .running body _ _ (env.bind v _) kont⟩
      | letCall hr =>
        rw [hr] at out
        generalize hr' : evalRhs (orderProgram m) ro e' mc rhs = r at out
        cases out with
        | call _ env' => exact ⟨_, .letCall hr', .running _ {} mc env' (.cons v body _ env kont)⟩
      | letTrap hr =>
        rw [hr] at out
        generalize hr' : evalRhs (orderProgram m) ro e' mc rhs = r at out
        cases out
        exact ⟨_, .letTrap hr', .trapped⟩
    | jp j ps jb body =>
      cases step
      exact ⟨_, .jpDef, .running body _ mc ⟨env.vars, by
        have := JpsRel.cons j (orderOf (orderCode os (bindNew u ps) jb).2 ps) ps jb e.vars (bindNew u ps)
          (orderOf_fits _ ps) orderOf_nodup env.jps
        simpa only [MonoEnv.bindJp, ← env.vars] using this⟩ kont⟩
    | jmp j args =>
      have target := jmpTarget_rel env j args
      cases step with
      | jmp hj =>
        rw [hj] at target
        generalize hj' : jmpTarget e' j (permute ((os.lookup j).getD []) args) = t at target
        cases target with
        | some _ v env' => exact ⟨_, .jmp hj', .running _ v mc env' kont⟩
      | jmpTrap hj =>
        rw [hj] at target
        generalize hj' : jmpTarget e' j (permute ((os.lookup j).getD []) args) = t at target
        cases target
        exact ⟨_, .jmpTrap hj', .trapped⟩
    | cases s alts dflt =>
      have target := casesTarget_rel env s alts dflt (use u s) (orderAlts os (use u s) alts).2
      cases step with
      | casesTake hc =>
        rw [hc] at target
        generalize hc' : casesTarget e' s _ _ = t at target
        cases target with
        | some _ v env' => exact ⟨_, .casesTake hc', .running _ v mc env' kont⟩
      | casesTrap hc =>
        rw [hc] at target
        generalize hc' : casesTarget e' s _ _ = t at target
        cases target
        exact ⟨_, .casesTrap hc', .trapped⟩
    | ret v =>
      cases step with
      | retTop hv =>
        cases kont
        exact ⟨_, .retTop (env.vars ▸ hv), .halted _⟩
      | retTopBad hv =>
        cases kont
        exact ⟨_, .retTopBad (env.vars ▸ hv), .trapped⟩
      | retFrame hv =>
        cases kont with
        | cons _ _ u' env₀ kont => exact ⟨_, .retFrame (env.vars ▸ hv), .running _ u' mc (env₀.bind _ _) kont⟩
      | retFrameBad hv =>
        cases kont with
        | cons => exact ⟨_, .retFrameBad (env.vars ▸ hv), .trapped⟩
    | unreach =>
      cases step
      exact ⟨_, .unreach, .trapped⟩

/-- A running state takes a step. -/
private theorem running_steps (m : MonoProgram) (ro : MonoRodata) (code : MonoCode) (e : MonoEnv) (k : MonoKont)
    (mc : MonoMach) : ∃ b, MonoStep m ro (.running code e k mc) b := by
  cases code with
  | letBind v rhs body =>
    cases h : evalRhs m ro e mc rhs with
    | val x mc' => exact ⟨_, .letVal h⟩
    | call cb e' => exact ⟨_, .letCall h⟩
    | trap => exact ⟨_, .letTrap h⟩
  | jp j ps jb body => exact ⟨_, .jpDef⟩
  | jmp j args =>
    cases h : jmpTarget e j args with
    | none => exact ⟨_, .jmpTrap h⟩
    | some t => exact ⟨_, .jmp (e' := t.1) (b := t.2) h⟩
  | cases s alts dflt =>
    cases h : casesTarget e s alts dflt with
    | none => exact ⟨_, .casesTrap h⟩
    | some t => exact ⟨_, .casesTake (e' := t.1) (b := t.2) h⟩
  | ret v =>
    cases k with
    | nil =>
      cases h : (e.vars v).bind entryCode with
      | none => exact ⟨_, .retTopBad h⟩
      | some r => exact ⟨_, .retTop h⟩
    | cons f k =>
      cases f
      cases h : e.vars v with
      | none => exact ⟨_, .retFrameBad h⟩
      | some x => exact ⟨_, .retFrame h⟩
  | unreach => exact ⟨_, .unreach⟩

/-- Each step of the ordered program is a step of the written one. -/
theorem step_rel_back {m : MonoProgram} {ro : MonoRodata} {a a' b' : MonoState} (h : StateRel a a')
    (step : MonoStep (orderProgram m) ro a' b') : ∃ b, MonoStep m ro a b ∧ StateRel b b' := by
  cases h with
  | halted y => cases step
  | trapped => cases step
  | @running os e e' k k' code u mc env kont =>
    obtain ⟨b, hb⟩ := running_steps m ro code e k mc
    obtain ⟨c, hc, rel⟩ := step_rel (.running code u mc env kont) hb
    exact ⟨b, hb, monoStep_deterministic hc step ▸ rel⟩

theorem star_rel {m : MonoProgram} {ro : MonoRodata} {a b : MonoState} (run : MonoStepStar m ro a b) :
    ∀ {a'}, StateRel a a' → ∃ b', MonoStepStar (orderProgram m) ro a' b' ∧ StateRel b b' := by
  induction run with
  | refl => exact fun h => ⟨_, .refl _, h⟩
  | step s _ ih =>
    intro a' h
    obtain ⟨c', hs, hc⟩ := step_rel h s
    obtain ⟨b', hr, hb⟩ := ih hc
    exact ⟨b', .step hs hr, hb⟩

theorem star_rel_back {m : MonoProgram} {ro : MonoRodata} {a' b' : MonoState}
    (run : MonoStepStar (orderProgram m) ro a' b') :
    ∀ {a}, StateRel a a' → ∃ b, MonoStepStar m ro a b ∧ StateRel b b' := by
  induction run with
  | refl => exact fun h => ⟨_, .refl _, h⟩
  | step s _ ih =>
    intro a h
    obtain ⟨c, hs, hc⟩ := step_rel_back h s
    obtain ⟨b, hr, hb⟩ := ih hc
    exact ⟨b, .step hs hr, hb⟩

theorem init_rel (m : MonoProgram) (x : Input) : StateRel (MonoState.init m x) (MonoState.init (orderProgram m) x) := by
  unfold MonoState.init
  rw [show (orderProgram m).entry = m.entry from rfl, findDecl_order]
  cases findDecl m m.entry with
  | none => exact .trapped
  | some d =>
    simp only [Option.map_some, orderDecl]
    cases h : bindAll MonoEnv.empty d.params [.scalar x.ptr] with
    | none => exact .trapped
    | some e => exact .running d.body {} _ ⟨rfl, bindAll_jps h⟩ .nil

/-- **The order of join point parameters does not change what a program does.** -/
theorem orderProgram_halts (m : MonoProgram) (ro : MonoRodata) (x : Input) (y : Output) :
    MonoHalts (orderProgram m) ro x y ↔ MonoHalts m ro x y := by
  constructor
  · intro run
    obtain ⟨b, hr, hb⟩ := star_rel_back run (init_rel m x)
    cases hb
    exact hr
  · intro run
    obtain ⟨b, hr, hb⟩ := star_rel run (init_rel m x)
    cases hb
    exact hr

/-- Nor whether a host call of it is refused. -/
theorem orderProgram_refuses (m : MonoProgram) (ro : MonoRodata) (x : Input) :
    SourceRefuses (orderProgram m) ro x ↔ SourceRefuses m ro x := by
  constructor
  · rintro ⟨v, sym, args, body, e', k', mc, run, trap⟩
    obtain ⟨b, hr, hb⟩ := star_rel_back run (init_rel m x)
    generalize hc : MonoCode.letBind v (.externCall sym args) body = c at hb
    cases hb with
    | @running os e _ k _ code u _ env kont =>
      cases code with
      | letBind w rhs rest =>
        simp only [orderCode, MonoCode.letBind.injEq] at hc
        obtain ⟨rfl, rfl, rfl⟩ := hc
        have out := evalRhs_rel m ro env mc (.externCall sym args)
        rw [trap] at out
        generalize hr' : evalRhs m ro e mc (.externCall sym args) = r at out
        cases out
        exact ⟨_, _, _, _, _, _, _, hr, hr'⟩
      | _ => simp [orderCode] at hc
  · rintro ⟨v, sym, args, body, e, k, mc, run, trap⟩
    obtain ⟨b, hr, hb⟩ := star_rel run (init_rel m x)
    cases hb with
    | @running os _ e' _ k' code u _ env kont =>
      have out := evalRhs_rel m ro env mc (.externCall sym args)
      rw [trap] at out
      generalize hr' : evalRhs (orderProgram m) ro e' mc (.externCall sym args) = r at out
      cases out
      exact ⟨_, _, _, _, _, _, _, hr, hr'⟩

end LeanSVM.Compiler.LowerJoinOrder

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerJoinOrder."
#print axioms LeanSVM.Compiler.LowerJoinOrder.orderProgram_halts
#print axioms LeanSVM.Compiler.LowerJoinOrder.orderProgram_refuses
