import LeanSVM.Compiler.Meaning

set_option autoImplicit false

/-!
The meaning of `Meaning.denote` over an arbitrary set of operations (lean-svm#173, spike).

A program's equations are proved for every such set, so their proofs only contain variables where
the source has memory and arithmetic, and the kernel has nothing to unfold there.
-/

namespace LeanSVM.Compiler.Meaning

open LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics

structure Iface where
  M : Type
  bind : M → (MonoVal → M) → M
  ret : MonoVal → M
  trap : M
  app : Lean.Name → List MonoVal → M
  other : Vars → MonoRhs → M

variable (I : Iface)

def grhs (l : Vars) : MonoRhs → I.M
  | .app fn args =>
    match atoms l args with
    | some xs => I.app fn xs
    | none => I.trap
  | .atom a =>
    match atom l a with
    | some x => I.ret x
    | none => I.trap
  | .ctor tag args =>
    match atoms l args with
    | some xs => I.ret (.ctor tag xs)
    | none => I.trap
  | rhs => I.other l rhs

abbrev GJps := List (MonoVar × (List MonoVal → I.M))

def glookup : GJps I → MonoVar → Option (List MonoVal → I.M)
  | [], _ => none
  | (k, f) :: rest, j => if k == j then some f else glookup rest j

mutual
def gdenote : MonoCode → Vars → GJps I → I.M
  | .letBind v rhs body, l, J => I.bind (grhs I l rhs) (fun x => gdenote body ((v, x) :: l) J)
  | .jp j ps jb body, l, J =>
    let f : List MonoVal → I.M := fun args =>
      match bindL l ps args with
      | some l' => gdenote jb l' J
      | none => I.trap
    gdenote body l ((j, f) :: J)
  | .jmp j args, l, J =>
    match glookup I J j, atoms l args with
    | some f, some xs => f xs
    | _, _ => I.trap
  | .cases s alts dflt, l, J =>
    match look l s with
    | some x => galts (scrutinee x) (gdflt dflt l J) alts l J
    | none => I.trap
  | .ret v, l, _ =>
    match look l v with
    | some x => I.ret x
    | none => I.trap
  | .unreach, _, _ => I.trap

def galts (sc : Option (Nat × List MonoVal)) (dflt : I.M) :
    List (Nat × List MonoVar × MonoCode) → Vars → GJps I → I.M
  | [], _, _ => dflt
  | (tag, ps, b) :: rest, l, J =>
    match sc with
    | some (t, fs) =>
      if tag == t then
        match bindL l ps fs with
        | some l' => gdenote b l' J
        | none => I.trap
      else galts sc dflt rest l J
    | none => galts sc dflt rest l J

def gdflt : Option MonoCode → Vars → GJps I → I.M
  | none, _, _ => I.trap
  | some b, l, J => gdenote b l J
end

/-- A join, as a name: what `gdenote` binds at a `jp`. -/
def gjoin (ps : List MonoVar) (jb : MonoCode) (l : Vars) (J : GJps I) : List MonoVal → I.M :=
  fun args =>
    match bindL l ps args with
    | some l' => gdenote I jb l' J
    | none => I.trap

theorem gdenote_jp (j : MonoVar) (ps : List MonoVar) (jb body : MonoCode) (l : Vars) (J : GJps I) :
    gdenote I (.jp j ps jb body) l J = gdenote I body l ((j, gjoin I ps jb l J) :: J) := by
  simp only [gdenote]
  rfl

/-- The operations `denote` uses. -/
def concrete (m : MonoProgram) (ro : MonoRodata) (call : Calls) : Iface :=
  { M := M, bind := M.bind, ret := fun v mc => some (v, mc), trap := fun _ => none,
    app := applyFn m ro call, other := denoteRhs m ro call }

section

variable (m : MonoProgram) (ro : MonoRodata) (call : Calls)

theorem grhs_concrete (l : Vars) (rhs : MonoRhs) :
    grhs (concrete m ro call) l rhs = denoteRhs m ro call l rhs := by
  funext mc
  cases rhs with
  | app fn args =>
    show (match atoms l args with
      | some xs => applyFn m ro call fn xs
      | none => fun _ => none) mc = (match atoms l args with
      | some xs => applyFn m ro call fn xs mc
      | none => none)
    cases atoms l args <;> rfl
  | atom a =>
    have h : evalAtom ⟨look l, []⟩ a = atom l a := atom_eq (e := ⟨look l, []⟩) (l := l) rfl a
    simp only [grhs, denoteRhs, evalRhs, h]
    cases atom l a <;> rfl
  | ctor tag args =>
    have h : evalAtoms ⟨look l, []⟩ args = atoms l args :=
      atoms_eq (e := ⟨look l, []⟩) (l := l) rfl args
    simp only [grhs, denoteRhs, evalRhs, h]
    cases atoms l args <;> rfl
  | proj i s => rfl
  | externCall sym args => rfl

theorem glookup_eq (J : Jps) (j : MonoVar) : glookup (concrete m ro call) J j = lookupJ J j := by
  induction J with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨k, f⟩ := p
    show (if k == j then some f else glookup (concrete m ro call) rest j)
      = if k == j then some f else lookupJ rest j
    rw [ih]

mutual
theorem gdenote_concrete : ∀ (code : MonoCode) (l : Vars) (J : Jps),
    gdenote (concrete m ro call) code l J = denote m ro call code l J
  | .letBind v rhs body, l, J => by
    simp only [gdenote, denote, grhs_concrete, fun l J => gdenote_concrete body l J]
    rfl
  | .jp j ps jb body, l, J => by
    refine (gdenote_jp (concrete m ro call) j ps jb body l J).trans ?_
    refine Eq.trans ?_ (denote_jp m ro call j ps jb body l J).symm
    have h : gjoin (concrete m ro call) ps jb l J = joinFn m ro call ps jb l J := by
      funext args mc
      unfold gjoin joinFn
      cases bindL l ps args with
      | none => rfl
      | some l' => exact congrFun (gdenote_concrete jb l' J) mc
    rw [h]
    exact gdenote_concrete body l _
  | .jmp j args, l, J => by
    funext mc
    simp only [gdenote, denote, glookup_eq]
    cases lookupJ J j <;> cases atoms l args <;> rfl
  | .cases s alts dflt, l, J => by
    funext mc
    simp only [gdenote, denote]
    cases look l s with
    | none => rfl
    | some x =>
      simp only [gdflt_concrete dflt l J]
      exact congrFun (galts_concrete (scrutinee x) _ alts l J) mc
  | .ret v, l, J => by
    funext mc
    simp only [gdenote, denote]
    cases look l v <;> rfl
  | .unreach, l, J => by
    simp only [gdenote, denote]
    rfl

theorem galts_concrete (sc : Option (Nat × List MonoVal)) (dflt : M) :
    ∀ (alts : List (Nat × List MonoVar × MonoCode)) (l : Vars) (J : Jps),
      galts (concrete m ro call) sc dflt alts l J = denoteAlts m ro call sc dflt alts l J
  | [], l, J => by
    simp only [galts, denoteAlts]
    rfl
  | (tag, ps, b) :: rest, l, J => by
    funext mc
    simp only [galts, denoteAlts]
    cases sc with
    | none => exact congrFun (galts_concrete none dflt rest l J) mc
    | some p =>
      obtain ⟨t, fs⟩ := p
      cases h : tag == t with
      | false =>
        simp only [h, Bool.false_eq_true, ite_false]
        exact congrFun (galts_concrete (some (t, fs)) dflt rest l J) mc
      | true =>
        simp only [h, ite_true]
        cases bindL l ps fs with
        | none => rfl
        | some l' => exact congrFun (gdenote_concrete b l' J) mc

theorem gdflt_concrete : ∀ (dflt : Option MonoCode) (l : Vars) (J : Jps),
    gdflt (concrete m ro call) dflt l J = denoteDflt m ro call dflt l J
  | none, l, J => by
    simp only [gdflt, denoteDflt]
    rfl
  | some b, l, J => by
    simp only [gdflt, denoteDflt]
    exact gdenote_concrete b l J
end

end

theorem galts_bool (b : Bool) (dflt : I.M) (B0 B1 : MonoCode) (l : Vars) (J : GJps I) :
    galts I (some ((boolW b).toNat, [])) dflt [(0, [], B0), (1, [], B1)] l J
      = if b then gdenote I B1 l J else gdenote I B0 l J := by
  cases b <;> simp [galts, bindL, boolW]

end LeanSVM.Compiler.Meaning
