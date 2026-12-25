import LeanSVM.Compiler.MeaningDecls
import LeanSVM.Compiler.MeaningNodes

/-!
The SDK functions that stay calls in compiled code, each proved once: the lowered body below
computes the SDK function itself (lean-svm#173). A program that calls one is checked against these
declarations by `rfl`, so a change in what the compiler emits for them shows here. The SDK's own
loop is proved here; a program's loops are not covered.
-/

set_option autoImplicit false

namespace LeanSVM.Compiler.Meaning

open LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics
open LeanSVM.Compiler.ExecutionContract
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.EntrypointSemantics

/-! ## What a caller knows of them -/

def NextCall (m : MonoProgram) (ro : MonoRodata) (call : Calls) : Prop :=
  ∀ c : UInt64, applyFn m ro call ``LeanSVM.AccountView.nextCursor [.scalar c, .erased]
    = liftStep .scalar (AccountView.nextCursor c)

def SkipCall (m : MonoProgram) (ro : MonoRodata) (call : Calls) : Prop :=
  ∀ c r : UInt64, applyFn m ro call ``LeanSVM.Input.skipAccounts [.scalar c, .scalar r, .erased]
    = liftStep .scalar (Input.skipAccounts c r)

/-- The lowered code writes `false` in two ways, so what `pubkeyEq` returns is stated by what a
    `cases` does with it. -/
def EqCall (m : MonoProgram) (ro : MonoRodata) (call : Calls) : Prop :=
  ∀ p q : UInt64, ∀ mc, ∃ v b, applyFn m ro call ``LeanSVM.pubkeyEq [.scalar p, .scalar q, .erased] mc
      = some (.ctor 0 [v, .erased], mc) ∧
    pubkeyEq p q (SvmState.ofMemMeta mc.mem mc.host) = .ok b (SvmState.ofMemMeta mc.mem mc.host) ∧
    scrutinee v = some (b.toNat, [])

/-- Names that must not be declarations of a program that uses the above. -/
structure Prims (m : MonoProgram) : Prop where
  load8 : findDecl m ``rawLoadU8 = none
  load64 : findDecl m ``rawLoadU64 = none
  decEq8 : findDecl m `UInt8.decEq = none
  decEq64 : findDecl m `UInt64.decEq = none
  add : findDecl m `UInt64.add = none
  sub : findDecl m `UInt64.sub = none
  land : findDecl m `UInt64.land = none

/-! ## Their equations -/

theorem next_eq (m : MonoProgram) (ro : MonoRodata) (hp : Prims m) (call : Calls) (acc : UInt64)
    (mc : MonoMach) :
    denote m ro call nextDecl.body [(1, .erased), (0, .scalar acc)] [] mc
      = liftStep .scalar (AccountView.nextCursor acc) mc := by
  have h255 : (255 : UInt8) = ABI.nonDupMarker := rfl
  have hn : AccountView.nextCursor acc = SolanaM.bind (rawLoadU8 acc) (fun dup =>
      if dup = 255 then
        SolanaM.bind (rawLoadU64 (acc + 80)) (fun dlen =>
          SolanaM.pure (acc + ((dlen + 10343) &&& 18446744073709551608)))
      else SolanaM.pure (acc + 8)) := by
    funext s
    unfold AccountView.nextCursor
    simp only [bind, SolanaM.bind, rawLoadU8, ← h255]
    by_cases e : s.readU8 acc = 255
    · simp only [e, beq_self_eq_true, ite_true]
      rfl
    · have : (s.readU8 acc == 255) = false := beq_false_of_ne e
      simp only [e, this, ite_false, Bool.false_eq_true]
      rfl
  rw [hn]
  dsimp only [nextDecl]
  refine node_load8 hp.load8 rfl rfl (fun _ _ => ?_)
  refine node_lit ?_
  refine node_ifEq8 hp.decEq8 rfl rfl (fun _ => ?_) (fun _ => ?_)
  · refine node_lit ?_
    refine node_add hp.add rfl rfl ?_
    refine node_load64 hp.load64 rfl rfl (fun _ _ => ?_)
    refine node_lit ?_
    refine node_add hp.add rfl rfl ?_
    refine node_lit ?_
    refine node_land hp.land rfl rfl ?_
    refine node_add hp.add rfl rfl ?_
    exact node_ok rfl rfl
  · refine node_lit ?_
    refine node_add hp.add rfl rfl ?_
    exact node_ok rfl rfl

theorem pubkeyEq_body (m : MonoProgram) (ro : MonoRodata) (hp : Prims m)
    (p q : UInt64) (mc : MonoMach) :
    ∃ v b, (∀ call, denote m ro call pubkeyEqDecl.body [(2, .erased), (1, .scalar q), (0, .scalar p)] [] mc
        = some (.ctor 0 [v, .erased], mc)) ∧
      pubkeyEq p q (SvmState.ofMemMeta mc.mem mc.host) = .ok b (SvmState.ofMemMeta mc.mem mc.host) ∧
      scrutinee v = some (b.toNat, []) := by
  have h0 : ∀ x : UInt64, x + 0 = x := fun x => by
    apply UInt64.toBitVec_inj.mp
    simp
  let s := SvmState.ofMemMeta mc.mem mc.host
  let val : SolanaM MonoVal :=
    SolanaM.bind (rawLoadU64 p) fun a0 => SolanaM.bind (rawLoadU64 q) fun b0 =>
    if a0 = b0 then
      SolanaM.bind (rawLoadU64 (p + 8)) fun a1 => SolanaM.bind (rawLoadU64 (q + 8)) fun b1 =>
      if a1 = b1 then
        SolanaM.bind (rawLoadU64 (p + 16)) fun a2 => SolanaM.bind (rawLoadU64 (q + 16)) fun b2 =>
        if a2 = b2 then
          SolanaM.bind (rawLoadU64 (p + 24)) fun a3 => SolanaM.bind (rawLoadU64 (q + 24)) fun b3 =>
          SolanaM.pure (.scalar (boolW (decide (a3 = b3))))
        else SolanaM.pure (.ctor 0 [])
      else SolanaM.pure (.ctor 0 [])
    else SolanaM.pure (.scalar (boolW false))
  have body : ∀ call, denote m ro call pubkeyEqDecl.body [(2, .erased), (1, .scalar q), (0, .scalar p)] [] mc
      = liftStep id val mc := fun call => by
    dsimp only [pubkeyEqDecl, val]
    repeat (any_goals (first
      | refine node_load64 hp.load64 rfl rfl (fun _ _ => ?_)
      | refine node_ifEq hp.decEq64 rfl rfl (fun _ => ?_) (fun _ => ?_)
      | exact node_retEq hp.decEq64 rfl rfl rfl rfl
      | exact node_ok rfl rfl
      | refine node_add hp.add rfl rfl ?_
      | refine node_lit ?_
      | refine node_ctor rfl ?_))
  have src : ∃ v b, val s = .ok v s ∧ pubkeyEq p q s = .ok b s ∧ scrutinee v = some (b.toNat, []) := by
    have src : pubkeyEq p q s =
        (if s.readU64 p = s.readU64 q then
          if s.readU64 (p + 8) = s.readU64 (q + 8) then
            if s.readU64 (p + 16) = s.readU64 (q + 16) then
              SvmStep.ok (s.readU64 (p + 24) == s.readU64 (q + 24)) s
            else .ok false s
          else .ok false s
        else .ok false s) := by
      unfold pubkeyEq
      by_cases e0 : s.readU64 p = s.readU64 q <;>
      by_cases e1 : s.readU64 (p + 8) = s.readU64 (q + 8) <;>
      by_cases e2 : s.readU64 (p + 16) = s.readU64 (q + 16) <;>
      simp [rawLoadU64, bind, SolanaM.bind, pure, SolanaM.pure, e0, e1, e2]
    rw [src]
    by_cases e0 : s.readU64 p = s.readU64 q
    · by_cases e1 : s.readU64 (p + 8) = s.readU64 (q + 8)
      · by_cases e2 : s.readU64 (p + 16) = s.readU64 (q + 16)
        · refine ⟨.scalar (boolW (decide (s.readU64 (p + 24) = s.readU64 (q + 24)))),
            s.readU64 (p + 24) == s.readU64 (q + 24), ?_, by simp [e0, e1, e2], ?_⟩
          · simp [val, SolanaM.bind, SolanaM.pure, rawLoadU64, e0, e1, e2]
          · by_cases e3 : s.readU64 (p + 24) = s.readU64 (q + 24)
            · simp [scrutinee, boolW, e3]
            · simp [scrutinee, boolW, e3, beq_false_of_ne e3]
        · refine ⟨.ctor 0 [], false, ?_, by simp [e0, e1, e2], rfl⟩
          simp [val, SolanaM.bind, SolanaM.pure, rawLoadU64, e0, e1, e2]
      · refine ⟨.ctor 0 [], false, ?_, by simp [e0, e1], rfl⟩
        simp [val, SolanaM.bind, SolanaM.pure, rawLoadU64, e0, e1]
    · refine ⟨.scalar (boolW false), false, ?_, by simp [e0], rfl⟩
      simp [val, SolanaM.bind, SolanaM.pure, rawLoadU64, e0]
  obtain ⟨v, b, hv, hb, hs⟩ := src
  refine ⟨v, b, fun call => ?_, hb, hs⟩
  rw [body call]
  have hm : SvmState.ofMemMeta mc.mem mc.host = s := rfl
  simp only [liftStep, hm, hv, id]
  cases mc with | mk mem host =>
  simp only [s, SvmState.toMeta_ofMemMeta]
  rfl

theorem next_total (acc : Ptr) (s : SvmState) :
    ∃ a s', AccountView.nextCursor acc s = SvmStep.ok a s' := by
  unfold AccountView.nextCursor
  simp only [bind, SolanaM.bind, rawLoadU8]
  split
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩

theorem skip_total (cursor : Ptr) (remaining : UInt64) (s : SvmState) :
    ∃ a s', Input.skipAccounts cursor remaining s = SvmStep.ok a s' := by
  induction h : remaining.toNat using Nat.strongRecOn generalizing cursor remaining s with
  | ind k ih =>
    rw [Input.skipAccounts]
    split
    · exact ⟨_, _, rfl⟩
    · rename_i hr
      obtain ⟨a, s', ha⟩ := next_total cursor s
      have : remaining.toNat ≠ 0 := fun e => hr (by simpa using UInt64.toNat_inj.mp (e.trans rfl))
      have : (remaining - 1).toNat = remaining.toNat - 1 := UInt64.toNat_sub_of_le _ _ (by
        rw [UInt64.le_iff_toNat_le, UInt64.toNat_one]; omega)
      simp only [bind, SolanaM.bind, ha]
      exact ih (remaining - 1).toNat (by omega) a (remaining - 1) s' rfl

/-- One round of the SDK's account walk. -/
theorem skip_eq (m : MonoProgram) (ro : MonoRodata) (hp : Prims m) (call : Calls)
    (cursor rem : UInt64) (mc : MonoMach) (hnext : NextCall m ro call)
    (hrec : rem ≠ 0 → ∀ c : UInt64,
      applyFn m ro call ``LeanSVM.Input.skipAccounts [.scalar c, .scalar (rem - 1), .erased]
        = liftStep .scalar (Input.skipAccounts c (rem - 1))) :
    denote m ro call skipDecl.body [(2, .erased), (1, .scalar rem), (0, .scalar cursor)] [] mc
      = liftStep .scalar (Input.skipAccounts cursor rem) mc := by
  have hs : Input.skipAccounts cursor rem = if rem = 0 then SolanaM.pure cursor else
      SolanaM.bind (AccountView.nextCursor cursor) (fun c => Input.skipAccounts c (rem - 1)) := by
    rw [Input.skipAccounts]
    split <;> rfl
  rw [hs]
  dsimp only [skipDecl]
  refine node_lit ?_
  refine node_ifEq hp.decEq64 rfl rfl (fun _ => ?_) (fun h => ?_)
  · refine node_ctor rfl ?_
    exact node_ret rfl
  · refine node_call (hnext cursor) ?_ (next_total cursor) (fun c _ => ?_)
    · rfl
    refine node_lit ?_
    refine node_sub hp.sub rfl rfl ?_
    exact node_tail (hrec h c) rfl

/-- A call of `pubkeyEq` and the match on its `Bool`. -/
theorem node_callEq {m : MonoProgram} {ro : MonoRodata} {call : Calls} {α : Type} {enc : α → MonoVal}
    {l : Vars} {J : Jps} {mc : MonoMach} {B0 B1 : MonoCode} {v x y : MonoVar} {args : List MonoAtom}
    {p q : UInt64} {g1 g0 : SolanaM α} {R : List (Nat × List MonoVar × MonoCode)}
    (hc : EqCall m ro call) (ha : atoms l args = some [.scalar p, .scalar q, .erased])
    (h1 : ∀ k mc', denote m ro call B1 ((y, .erased) :: (x, k) :: (v, .ctor 0 [k, .erased]) :: l) J mc'
      = liftStep enc g1 mc')
    (h0 : ∀ k mc', denote m ro call B0 ((y, .erased) :: (x, k) :: (v, .ctor 0 [k, .erased]) :: l) J mc'
      = liftStep enc g0 mc') (hxy : x ≠ y) :
    denote m ro call (.letBind v (.app ``LeanSVM.pubkeyEq args)
        (.cases v ((0, [x, y], .cases x [(0, [], B0), (1, [], B1)] none) :: R) none)) l J mc
      = liftStep enc (SolanaM.bind (pubkeyEq p q) fun k => if k = true then g1 else g0) mc := by
  obtain ⟨k, b, h, hb, hs⟩ := hc p q mc
  have hr : denoteRhs m ro call l (.app ``LeanSVM.pubkeyEq args) mc = some (.ctor 0 [k, .erased], mc) := by
    rw [rhs_app]
    simp only [ha]
    exact h
  have hk : ∀ z : MonoVal, look ((v, z) :: l) v = some z := fun z => by simp [look]
  have hx : look ((y, .erased) :: (x, k) :: (v, .ctor 0 [k, .erased]) :: l) x = some k := by
    simp [look, hxy]
  have hctor : scrutinee (.ctor 0 [k, .erased]) = some (0, [k, .erased]) := rfl
  rw [denote_let_at hr (fun c e => by cases e)]
  simp only [denote, denoteR, Meaning.R.out, hk, hctor, denoteAlts, beq_self_eq_true, ↓reduceIte, bindL, hx, hs]
  unfold liftStep SolanaM.bind
  simp only [hb]
  cases b
  · simp only [Bool.toNat_false, BEq.rfl, ite_true, Bool.false_eq_true, ite_false]
    exact h0 k mc
  · simp only [Bool.toNat_true, Nat.reduceBEq, Bool.false_eq_true, ite_false, BEq.rfl, ite_true]
    exact h1 k mc

/-! ## The table of a program's functions

One entry per declaration: what it computes, and a measure that goes down at every call. The entry
function is one of them. -/

structure Fn where
  name : Lean.Name
  decl : MonoDecl
  run : List MonoVal → M
  meas : List MonoVal → Nat

def table (fs : List Fn) : Table := fun n args mc =>
  match fs.find? (fun f => f.name == n) with
  | some f => f.run args mc
  | none => none

def measure (fs : List Fn) : Lean.Name → List MonoVal → Nat := fun n args =>
  match fs.find? (fun f => f.name == n) with
  | some f => f.meas args
  | none => 0

/-- What a function of measure `k` may assume of the calls of the lowered code. -/
def Agree (fs : List Fn) (call : Calls) (k : Nat) : Prop :=
  ∀ n args, (call n args).out = below (table fs) (measure fs) k n args

/-- One declaration computes what the table says, given the calls that go down. -/
def Fn.Sound (m : MonoProgram) (ro : MonoRodata) (fs : List Fn) (f : Fn) : Prop :=
  findDecl m f.name = some f.decl ∧
    ∀ args l mc r call, Agree fs call (f.meas args) → bindL [] f.decl.params args = some l →
      f.run args mc = some r → denote m ro call f.decl.body l [] mc = some r

theorem table_ok (m : MonoProgram) (ro : MonoRodata) (fs : List Fn)
    (h : ∀ f ∈ fs, Fn.Sound m ro fs f) : CallsOk m ro (table fs) := by
  refine sound m ro (table fs) (measure fs) (fun n d args l mc r call hc hfd hl hr => ?_)
  unfold table at hr
  split at hr
  · rename_i f hf
    have hn : f.name = n := eq_of_beq (List.find?_some hf :)
    obtain ⟨h1, h2⟩ := h f (List.mem_of_find?_eq_some hf)
    rw [hn, hfd] at h1
    cases h1
    have hm : measure fs n args = f.meas args := by simp only [measure, hf]
    exact h2 args l mc r call (hm ▸ hc) hl hr
  · cases hr

theorem apply_table (m : MonoProgram) (ro : MonoRodata) (fs : List Fn) (f : Fn) (k : Nat)
    (args : List MonoVal) (hf : fs.find? (fun g => g.name == f.name) = some f)
    (hd : findDecl m f.name = some f.decl) (hb : (bindAll MonoEnv.empty f.decl.params args).isSome = true)
    (hk : f.meas args < k) {call : Calls} (hc : Agree fs call k) :
    applyFn m ro call f.name args = f.run args := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hb
  rw [apply_call m ro call hd he, hc]
  funext mc
  have hm : measure fs f.name args = f.meas args := by simp only [measure, hf]
  simp only [below, hm, ite_eq_left hk, table, hf]

/-! ### The entries of the SDK functions -/

def nextFn : Fn where
  name := ``LeanSVM.AccountView.nextCursor
  decl := nextDecl
  run args := match args with
    | [.scalar c, .erased] => liftStep .scalar (AccountView.nextCursor c)
    | _ => fun _ => none
  meas _ := 0

def skipFn : Fn where
  name := ``LeanSVM.Input.skipAccounts
  decl := skipDecl
  run args := match args with
    | [.scalar c, .scalar r, .erased] => liftStep .scalar (Input.skipAccounts c r)
    | _ => fun _ => none
  meas args := match args with
    | [_, .scalar r, _] => r.toNat + 1
    | _ => 0

def pubkeyEqFn (m : MonoProgram) (ro : MonoRodata) : Fn where
  name := ``LeanSVM.pubkeyEq
  decl := pubkeyEqDecl
  run args := match args with
    | [.scalar p, .scalar q, .erased] =>
      denote m ro (fun _ _ _ => none) pubkeyEqDecl.body [(2, .erased), (1, .scalar q), (0, .scalar p)] []
    | _ => fun _ => none
  meas _ := 0

theorem next_call (m : MonoProgram) (ro : MonoRodata) (fs : List Fn) (k : Nat) (hk : 0 < k)
    (hf : fs.find? (fun g => g.name == nextFn.name) = some nextFn)
    (hd : findDecl m nextFn.name = some nextFn.decl) {call : Calls} (hc : Agree fs call k) :
    NextCall m ro call := fun _ => apply_table m ro fs nextFn k _ hf hd rfl hk hc

theorem skip_call (m : MonoProgram) (ro : MonoRodata) (fs : List Fn) (k : Nat) (c r : UInt64)
    (hk : r.toNat + 1 < k) (hf : fs.find? (fun g => g.name == skipFn.name) = some skipFn)
    (hd : findDecl m skipFn.name = some skipFn.decl) {call : Calls} (hc : Agree fs call k) :
    applyFn m ro call ``LeanSVM.Input.skipAccounts [.scalar c, .scalar r, .erased]
      = liftStep .scalar (Input.skipAccounts c r) :=
  apply_table m ro fs skipFn k [.scalar c, .scalar r, .erased] hf hd rfl hk hc

theorem eq_call (m : MonoProgram) (ro : MonoRodata) (hp : Prims m) (fs : List Fn) (k : Nat)
    (hk : 0 < k) (hf : fs.find? (fun g => g.name == (pubkeyEqFn m ro).name) = some (pubkeyEqFn m ro))
    (hd : findDecl m (pubkeyEqFn m ro).name = some (pubkeyEqFn m ro).decl) {call : Calls}
    (hc : Agree fs call k) : EqCall m ro call := by
  intro p q mc
  obtain ⟨v, b, h1, h2, h3⟩ := pubkeyEq_body m ro hp p q mc
  refine ⟨v, b, ?_, h2, h3⟩
  refine (congrFun (apply_table m ro fs (pubkeyEqFn m ro) k _ hf hd rfl hk hc) mc).trans ?_
  exact h1 _

theorem next_sound (m : MonoProgram) (ro : MonoRodata) (hp : Prims m) (fs : List Fn)
    (hd : findDecl m nextFn.name = some nextFn.decl) : Fn.Sound m ro fs nextFn := by
  refine ⟨hd, fun args l mc r call hc hl h => ?_⟩
  match args, h with
  | [.scalar c, .erased], h =>
    cases hl
    exact (next_eq m ro hp call c mc).trans h

theorem eq_sound (m : MonoProgram) (ro : MonoRodata) (hp : Prims m) (fs : List Fn)
    (hd : findDecl m (pubkeyEqFn m ro).name = some (pubkeyEqFn m ro).decl) :
    Fn.Sound m ro fs (pubkeyEqFn m ro) := by
  refine ⟨hd, fun args l mc r call hc hl h => ?_⟩
  match args, h with
  | [.scalar p, .scalar q, .erased], h =>
    cases hl
    change denote m ro (fun _ _ _ => none) pubkeyEqDecl.body _ [] mc = some r at h
    obtain ⟨v, b, h1, _, _⟩ := pubkeyEq_body m ro hp p q mc
    rw [h1] at h
    exact (h1 _).trans h

theorem skip_sound (m : MonoProgram) (ro : MonoRodata) (hp : Prims m) (fs : List Fn)
    (hf : fs.find? (fun g => g.name == skipFn.name) = some skipFn)
    (hd : findDecl m skipFn.name = some skipFn.decl)
    (hnf : fs.find? (fun g => g.name == nextFn.name) = some nextFn)
    (hnd : findDecl m nextFn.name = some nextFn.decl) : Fn.Sound m ro fs skipFn := by
  refine ⟨hd, fun args l mc r call hc hl h => ?_⟩
  match args, h with
  | [.scalar c, .scalar rem, .erased], h =>
    cases hl
    replace hc : Agree fs call (rem.toNat + 1) := hc
    have hrec : rem ≠ 0 → ∀ c' : UInt64,
        applyFn m ro call ``LeanSVM.Input.skipAccounts
            [.scalar c', .scalar (rem - 1), .erased]
          = liftStep .scalar (Input.skipAccounts c' (rem - 1)) := fun hr c' => by
      have : rem.toNat ≠ 0 := fun e => hr (UInt64.toNat_inj.mp e)
      have : (rem - 1).toNat = rem.toNat - 1 := UInt64.toNat_sub_of_le _ _ (by
        rw [UInt64.le_iff_toNat_le, UInt64.toNat_one]; omega)
      exact skip_call m ro fs _ c' (rem - 1) (by omega) hf hd hc
    exact (skip_eq m ro hp _ c rem mc (next_call m ro fs _ (by omega) hnf hnd hc) hrec).trans h

end LeanSVM.Compiler.Meaning
