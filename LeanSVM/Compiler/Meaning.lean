import LeanSVM.Compiler.LowerSemantics
import LeanSVM.Compiler.SyscallSemantics
import LeanSVM.Compiler.CompileProofs
import LeanSVM.Compiler.EntrypointSemantics
import LeanSVM.Compiler.ExecutionContract

set_option autoImplicit false

/-!
The lowered mono code read as a function of the machine state (lean-svm#173).

`denote` runs one declaration body; `none` means that nothing is claimed. Join points become
let-bound functions, and calls go to an oracle `call`, so a function stays a function. `sound` says,
once for all programs, that a table of function meanings satisfying each body's equation, with a
decreasing measure, is what the source machine computes. A generated module states each program's
equations against its own source functions, and `sourceCorrespondence` turns the entry's equation
into what the certificate asks for.
-/

namespace LeanSVM.Compiler.Meaning

open LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics
open LeanSVM.Compiler.ExecutionContract
open LeanSVM.Compiler.EntrypointSemantics
open LeanSVM.Compiler.LowerObservation

/-- A partial state transformer. `none` is the flag: nothing is claimed about this run. -/
abbrev M := MonoMach → Option (MonoVal × MonoMach)

abbrev Calls := Lean.Name → List MonoVal → M

abbrev Jps := List (MonoVar × (List MonoVal → M))

def M.bind (x : M) (f : MonoVal → M) : M := fun mc =>
  match x mc with
  | some (v, mc') => f v mc'
  | none => none

def lookupJ : Jps → MonoVar → Option (List MonoVal → M)
  | [], _ => none
  | (k, f) :: rest, j => if k == j then some f else lookupJ rest j

variable (m : MonoProgram) (ro : MonoRodata)

/-- The variables in scope, innermost first: data, so that a program's term stays small. -/
abbrev Vars := List (MonoVar × MonoVal)

def look : Vars → MonoVar → Option MonoVal
  | [], _ => none
  | (k, x) :: rest, v => if v = k then some x else look rest v

def atom (l : Vars) : MonoAtom → Option MonoVal
  | .var v => look l v
  | .lit c => some (litVal c)
  | .erased => some .erased

def atoms (l : Vars) : List MonoAtom → Option (List MonoVal)
  | [] => some []
  | a :: as =>
    match atom l a, atoms l as with
    | some x, some xs => some (x :: xs)
    | _, _ => none

def bindL (l : Vars) : List MonoVar → List MonoVal → Option Vars
  | [], [] => some l
  | p :: ps, x :: xs => bindL ((p, x) :: l) ps xs
  | _, _ => none

/-- The two syscalls that read memory have no meaning yet. -/
def externOk (sym : String) : Bool := !(sym == "sol_set_return_data" || sym == "sol_sha256")

def applyFn (call : Calls) (fn : Lean.Name) (xs : List MonoVal) : M := fun mc =>
  match findDecl m fn with
  | some d =>
    match bindAll MonoEnv.empty d.params xs with
    | some _ => call fn xs mc
    | none => none
  | none =>
    match evalPrim ro fn xs mc with
    | .val x mc' => some (x, mc')
    | _ => none

def denoteRhs (call : Calls) (l : Vars) : MonoRhs → M
  | .app fn args => fun mc =>
    match atoms l args with
    | some xs => applyFn m ro call fn xs mc
    | none => none
  | .externCall sym args => fun mc =>
    if externOk sym = false then none else
    match evalRhs m ro ⟨look l, []⟩ mc (.externCall sym args) with
    | .val x mc' => some (x, mc')
    | _ => none
  | rhs => fun mc =>
    match evalRhs m ro ⟨look l, []⟩ mc rhs with
    | .val x mc' => some (x, mc')
    | _ => none

/-- The tag and fields a `cases` dispatches on. -/
def scrutinee : MonoVal → Option (Nat × List MonoVal)
  | .scalar v => some (v.toNat, [])
  | .nat n => some (n, [])
  | .ctor tag fs => some (tag, fs)
  | .erased => none

mutual
def denote (call : Calls) : MonoCode → Vars → Jps → M
  | .letBind v rhs body, l, J =>
    M.bind (denoteRhs m ro call l rhs) (fun x => denote call body ((v, x) :: l) J)
  | .jp j ps jb body, l, J =>
    let f : List MonoVal → M := fun args mc =>
      match bindL l ps args with
      | some l' => denote call jb l' J mc
      | none => none
    denote call body l ((j, f) :: J)
  | .jmp j args, l, J => fun mc =>
    match lookupJ J j, atoms l args with
    | some f, some xs => f xs mc
    | _, _ => none
  | .cases s alts dflt, l, J => fun mc =>
    match look l s with
    | some x => denoteAlts call (scrutinee x) (denoteDflt call dflt l J) alts l J mc
    | none => none
  | .ret v, l, _ => fun mc =>
    match look l v with
    | some x => some (x, mc)
    | none => none
  | .unreach, _, _ => fun _ => none

def denoteAlts (call : Calls) (sc : Option (Nat × List MonoVal)) (dflt : M) :
    List (Nat × List MonoVar × MonoCode) → Vars → Jps → M
  | [], _, _ => dflt
  | (tag, ps, b) :: rest, l, J => fun mc =>
    match sc with
    | some (t, fs) =>
      if tag == t then
        match bindL l ps fs with
        | some l' => denote call b l' J mc
        | none => none
      else denoteAlts call sc dflt rest l J mc
    | none => denoteAlts call sc dflt rest l J mc

def denoteDflt (call : Calls) : Option MonoCode → Vars → Jps → M
  | none, _, _ => fun _ => none
  | some b, l, J => denote call b l J
end

/-! ## What a program's equations are stated with -/

/-- A source action as a meaning: the result as the machine's `SvmStep` constructor. -/
def liftStep {α : Type} (enc : α → MonoVal) (act : SolanaM α) : M := fun mc =>
  match act (SvmState.ofMemMeta mc.mem mc.host) with
  | .ok a s => some (.ctor 0 [enc a, .erased], ⟨s.mem, s.toMeta, mc.sp⟩)
  | .err c s => some (.ctor 1 [.scalar c, .erased], ⟨s.mem, s.toMeta, mc.sp⟩)

/-! ### Primitives, as source actions -/

section Prims

variable (m : MonoProgram) (ro : MonoRodata) (call : Calls) (e : Vars)

theorem apply_loadU64 {a : UInt64} (hd : findDecl m ``rawLoadU64 = none) :
    applyFn m ro call ``rawLoadU64 [.scalar a, .erased] = liftStep .scalar (rawLoadU64 a) := by
  funext mc
  have h : evalPrim ro ``rawLoadU64 [.scalar a, .erased] mc =
      .val (okVal (.scalar (LeanSVM.Compiler.Proofs.loadBytes mc.mem a .b8))) mc := rfl
  have hr : (SvmState.ofMemMeta mc.mem mc.host).readU64 a =
      LeanSVM.Compiler.Proofs.loadBytes mc.mem a .b8 :=
    CompileProofs.svmState_readU64_eq_loadBytes _ _
  simp only [applyFn, hd, h, liftStep, rawLoadU64, hr]
  cases mc
  rfl

theorem apply_loadU8 {a : UInt64} (hd : findDecl m ``rawLoadU8 = none) :
    applyFn m ro call ``rawLoadU8 [.scalar a, .erased]
      = liftStep (fun x : UInt8 => .scalar x.toUInt64) (rawLoadU8 a) := by
  funext mc
  have h : evalPrim ro ``rawLoadU8 [.scalar a, .erased] mc =
      .val (okVal (.scalar (LeanSVM.Compiler.Proofs.loadBytes mc.mem a .b1))) mc := rfl
  have hr : ((SvmState.ofMemMeta mc.mem mc.host).readU8 a).toUInt64 =
      LeanSVM.Compiler.Proofs.loadBytes mc.mem a .b1 :=
    CompileProofs.svmState_readU8_eq_loadBytes _ _
  simp only [applyFn, hd, h, liftStep, rawLoadU8, hr]
  cases mc
  rfl

theorem apply_storeU64 {a v : UInt64} (hd : findDecl m ``rawStoreU64 = none) :
    applyFn m ro call ``rawStoreU64 [.scalar a, .scalar v, .erased]
      = liftStep (fun _ => .erased) (rawStoreU64 a v) := by
  funext mc
  have h : evalPrim ro ``rawStoreU64 [.scalar a, .scalar v, .erased] mc = .val (okVal .erased)
      { mc with mem := LeanSVM.Compiler.Proofs.storeBytes mc.mem a .b8 v } := rfl
  have hw : ((SvmState.ofMemMeta mc.mem mc.host).writeU64 a v).mem =
      LeanSVM.Compiler.Proofs.storeBytes mc.mem a .b8 v :=
    CompileProofs.svmState_writeU64_eq_storeBytes _ _ _
  have hm : ((SvmState.ofMemMeta mc.mem mc.host).writeU64 a v).toMeta = mc.host := by
    cases mc with | mk mem host sp => cases host; rfl
  simp only [applyFn, hd, h, liftStep, rawStoreU64, hw, hm]
  rfl

theorem apply_loadU16 {a : UInt64} (hd : findDecl m ``rawLoadU16 = none) :
    applyFn m ro call ``rawLoadU16 [.scalar a, .erased]
      = liftStep (fun x : UInt16 => .scalar x.toUInt64) (rawLoadU16 a) := by
  funext mc
  have h : evalPrim ro ``rawLoadU16 [.scalar a, .erased] mc =
      .val (okVal (.scalar (LeanSVM.Compiler.Proofs.loadBytes mc.mem a .b2))) mc := rfl
  have hr : ((SvmState.ofMemMeta mc.mem mc.host).readU16 a).toUInt64 =
      LeanSVM.Compiler.Proofs.loadBytes mc.mem a .b2 :=
    CompileProofs.svmState_readU16_eq_loadBytes _ _
  simp only [applyFn, hd, h, liftStep, rawLoadU16, hr]
  cases mc
  rfl

theorem apply_loadU32 {a : UInt64} (hd : findDecl m ``rawLoadU32 = none) :
    applyFn m ro call ``rawLoadU32 [.scalar a, .erased]
      = liftStep (fun x : UInt32 => .scalar x.toUInt64) (rawLoadU32 a) := by
  funext mc
  have h : evalPrim ro ``rawLoadU32 [.scalar a, .erased] mc =
      .val (okVal (.scalar (LeanSVM.Compiler.Proofs.loadBytes mc.mem a .b4))) mc := rfl
  have hr : ((SvmState.ofMemMeta mc.mem mc.host).readU32 a).toUInt64 =
      LeanSVM.Compiler.Proofs.loadBytes mc.mem a .b4 :=
    CompileProofs.svmState_readU32_eq_loadBytes _ _
  simp only [applyFn, hd, h, liftStep, rawLoadU32, hr]
  cases mc
  rfl

theorem apply_storeU8 {a : UInt64} {v : UInt8} (hd : findDecl m ``rawStoreU8 = none) :
    applyFn m ro call ``rawStoreU8 [.scalar a, .scalar v.toUInt64, .erased]
      = liftStep (fun _ => .erased) (rawStoreU8 a v) := by
  funext mc
  have h : evalPrim ro ``rawStoreU8 [.scalar a, .scalar v.toUInt64, .erased] mc = .val (okVal .erased)
      { mc with mem := LeanSVM.Compiler.Proofs.storeBytes mc.mem a .b1 v.toUInt64 } := rfl
  have hw : ((SvmState.ofMemMeta mc.mem mc.host).writeU8 a v).mem =
      LeanSVM.Compiler.Proofs.storeBytes mc.mem a .b1 v.toUInt64 :=
    CompileProofs.svmState_writeU8_eq_storeBytes _ _ _
  have hm : ((SvmState.ofMemMeta mc.mem mc.host).writeU8 a v).toMeta = mc.host := by
    cases mc with | mk mem host sp => cases host; rfl
  simp only [applyFn, hd, h, liftStep, rawStoreU8, hw, hm]
  rfl

theorem apply_storeU16 {a : UInt64} {v : UInt16} (hd : findDecl m ``rawStoreU16 = none) :
    applyFn m ro call ``rawStoreU16 [.scalar a, .scalar v.toUInt64, .erased]
      = liftStep (fun _ => .erased) (rawStoreU16 a v) := by
  funext mc
  have h : evalPrim ro ``rawStoreU16 [.scalar a, .scalar v.toUInt64, .erased] mc = .val (okVal .erased)
      { mc with mem := LeanSVM.Compiler.Proofs.storeBytes mc.mem a .b2 v.toUInt64 } := rfl
  have hw : ((SvmState.ofMemMeta mc.mem mc.host).writeU16 a v).mem =
      LeanSVM.Compiler.Proofs.storeBytes mc.mem a .b2 v.toUInt64 :=
    CompileProofs.svmState_writeU16_eq_storeBytes _ _ _
  have hm : ((SvmState.ofMemMeta mc.mem mc.host).writeU16 a v).toMeta = mc.host := by
    cases mc with | mk mem host sp => cases host; rfl
  simp only [applyFn, hd, h, liftStep, rawStoreU16, hw, hm]
  rfl

theorem apply_storeU32 {a : UInt64} {v : UInt32} (hd : findDecl m ``rawStoreU32 = none) :
    applyFn m ro call ``rawStoreU32 [.scalar a, .scalar v.toUInt64, .erased]
      = liftStep (fun _ => .erased) (rawStoreU32 a v) := by
  funext mc
  have h : evalPrim ro ``rawStoreU32 [.scalar a, .scalar v.toUInt64, .erased] mc = .val (okVal .erased)
      { mc with mem := LeanSVM.Compiler.Proofs.storeBytes mc.mem a .b4 v.toUInt64 } := rfl
  have hw : ((SvmState.ofMemMeta mc.mem mc.host).writeU32 a v).mem =
      LeanSVM.Compiler.Proofs.storeBytes mc.mem a .b4 v.toUInt64 :=
    CompileProofs.svmState_writeU32_eq_storeBytes _ _ _
  have hm : ((SvmState.ofMemMeta mc.mem mc.host).writeU32 a v).toMeta = mc.host := by
    cases mc with | mk mem host sp => cases host; rfl
  simp only [applyFn, hd, h, liftStep, rawStoreU32, hw, hm]
  rfl

theorem apply_binop {fn : Lean.Name} {a b : UInt64} {f : UInt64 → UInt64 → UInt64}
    (hd : findDecl m fn = none)
    (hf : scalarBinOps.lookup fn = some f) :
    applyFn m ro call fn [.scalar a, .scalar b] = fun mc => some (.scalar (f a b), mc) := by
  funext mc
  simp only [applyFn, hd, evalPrim, hf]

theorem and_all_ones (x : UInt64) : x &&& 0xFFFFFFFFFFFFFFFF = x := by
  apply UInt64.toBitVec_inj.mp
  exact BitVec.and_allOnes

theorem apply_add {a b : UInt64} (hd : findDecl m `UInt64.add = none) :
    applyFn m ro call `UInt64.add [.scalar a, .scalar b] = fun mc => some (.scalar (a + b), mc) := by
  rw [apply_binop m ro call (f := fun x y => (x + y) &&& 0xFFFFFFFFFFFFFFFF) hd rfl]
  simp only [and_all_ones]

theorem apply_sub {a b : UInt64} (hd : findDecl m `UInt64.sub = none) :
    applyFn m ro call `UInt64.sub [.scalar a, .scalar b] = fun mc => some (.scalar (a - b), mc) := by
  rw [apply_binop m ro call (f := fun x y => (x - y) &&& 0xFFFFFFFFFFFFFFFF) hd rfl]
  simp only [and_all_ones]

theorem apply_land {a b : UInt64} (hd : findDecl m `UInt64.land = none) :
    applyFn m ro call `UInt64.land [.scalar a, .scalar b] = fun mc => some (.scalar (a &&& b), mc) := by
  rw [apply_binop m ro call (f := fun x y => x &&& y &&& 0xFFFFFFFFFFFFFFFF) hd rfl]
  simp only [and_all_ones]

theorem apply_decEq {a b : UInt64} (hd : findDecl m `UInt64.decEq = none) :
    applyFn m ro call `UInt64.decEq [.scalar a, .scalar b] = fun mc => some (.scalar (boolW (decide (a = b))), mc) := by
  rw [apply_binop m ro call (f := fun x y => boolW ((x &&& 0xFFFFFFFFFFFFFFFF) == (y &&& 0xFFFFFFFFFFFFFFFF))) hd
      rfl]
  simp only [and_all_ones]
  rfl

theorem apply_decLt {a b : UInt64} (hd : findDecl m `UInt64.decLt = none) :
    applyFn m ro call `UInt64.decLt [.scalar a, .scalar b] = fun mc => some (.scalar (boolW (decide (a < b))), mc) := by
  rw [apply_binop m ro call (f := fun x y => boolW (decide ((x &&& 0xFFFFFFFFFFFFFFFF) < (y &&&
      0xFFFFFFFFFFFFFFFF)))) hd rfl]
  simp only [and_all_ones]

theorem apply_decEq8 {a b : UInt8} (hd : findDecl m `UInt8.decEq = none) :
    applyFn m ro call `UInt8.decEq [.scalar a.toUInt64, .scalar b.toUInt64]
      = fun mc => some (.scalar (boolW (decide (a = b))), mc) := by
  rw [apply_binop m ro call
    (f := fun x y => boolW ((x &&& 0xFF) == (y &&& 0xFF))) hd rfl]
  have h : ∀ c : UInt8, c.toUInt64 &&& 0xFF = c.toUInt64 := by
    intro c
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, show (0xFF : UInt64).toNat = 2 ^ 8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, UInt8.toNat_toUInt64]
    exact Nat.mod_eq_of_lt c.toNat_lt
  have e : (a.toUInt64 == b.toUInt64) = decide (a = b) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    exact ⟨fun p => UInt8.toNat_inj.mp (by simpa using congrArg UInt64.toNat p), fun p => p ▸ rfl⟩
  simp only [h, e]

theorem apply_decLe {a b : UInt64} (hd : findDecl m `UInt64.decLe = none) :
    applyFn m ro call `UInt64.decLe [.scalar a, .scalar b] = fun mc => some (.scalar (boolW (decide (a ≤ b))), mc) := by
  rw [apply_binop m ro call (f := fun x y => boolW (decide ((x &&& 0xFFFFFFFFFFFFFFFF) ≤ (y &&&
      0xFFFFFFFFFFFFFFFF)))) hd rfl]
  simp only [and_all_ones]

theorem apply_call {fn : Lean.Name} {xs : List MonoVal} {d : MonoDecl}
    {e' : MonoEnv} (hd : findDecl m fn = some d)
    (hb : bindAll MonoEnv.empty d.params xs = some e') :
    applyFn m ro call fn xs = call fn xs := by
  funext mc
  simp only [applyFn, hd, hb]

theorem rhs_app (fn : Lean.Name) (args : List MonoAtom) :
    denoteRhs m ro call e (.app fn args) = fun mc =>
      match atoms e args with
      | some xs => applyFn m ro call fn xs mc
      | none => none := rfl

theorem rhs_lit (l : MonoLit) :
    denoteRhs m ro call e (.atom (.lit l)) = fun mc => some (litVal l, mc) := rfl

theorem rhs_erased : denoteRhs m ro call e (.atom .erased) = fun mc => some (.erased, mc) := rfl

theorem bind_some (v : MonoVal) (f : MonoVal → M) : M.bind (fun mc => some (v, mc)) f = f v := rfl

end Prims

/-- A source action followed by the lowered match on its result. -/
theorem bind_liftStep {α β : Type} {enc : α → MonoVal} {enc' : β → MonoVal} {act : SolanaM α}
    {f : α → SolanaM β} {K : MonoVal → M} {mc : MonoMach}
    (hok : ∀ a mc', K (.ctor 0 [enc a, .erased]) mc' = liftStep enc' (f a) mc')
    (herr : ∀ c mc', K (.ctor 1 [.scalar c, .erased]) mc'
      = some (.ctor 1 [.scalar c, .erased], mc')) :
    M.bind (liftStep enc act) K mc = liftStep enc' (SolanaM.bind act f) mc := by
  unfold M.bind liftStep SolanaM.bind
  cases h : act (SvmState.ofMemMeta mc.mem mc.host) with
  | ok a s =>
    simp only [hok, liftStep]
    rw [SvmState.ofMemMeta_toMeta]
  | err c s => simp only [herr]

/-- The end of a path of the source. -/
theorem liftStep_pure {α : Type} (enc : α → MonoVal) (a : α) (mc : MonoMach) :
    liftStep enc (pure a) mc = some (.ctor 0 [enc a, .erased], mc) := by
  cases mc with | mk mem host sp =>
  show some (MonoVal.ctor 0 [enc a, .erased], (⟨_, _, sp⟩ : MonoMach)) = _
  rw [SvmState.toMeta_ofMemMeta]
  rfl

/-- A call in tail position. -/
theorem bind_ret (x : M) : (M.bind x fun v mc => some (v, mc)) = x := by
  funext mc
  unfold M.bind
  cases x mc <;> rfl

/-- An action that never fails (a load, a store): the lowered error arm is never looked at. -/
theorem bind_total {α β : Type} {enc : α → MonoVal} {enc' : β → MonoVal} {act : SolanaM α}
    {f : α → SolanaM β} {K : MonoVal → M} {mc : MonoMach} (h : ∀ s, ∃ a s', act s = .ok a s')
    (hok : ∀ a mc', K (.ctor 0 [enc a, .erased]) mc' = liftStep enc' (f a) mc') :
    M.bind (liftStep enc act) K mc = liftStep enc' (SolanaM.bind act f) mc := by
  obtain ⟨a, s, e⟩ := h (SvmState.ofMemMeta mc.mem mc.host)
  unfold M.bind liftStep SolanaM.bind
  simp only [e, hok, liftStep]
  rw [SvmState.ofMemMeta_toMeta]

/-- A join point as a function of its arguments. It has a name so that a program's equations can
    say what it is once, and not look inside it at each jump. -/
def joinFn (m : MonoProgram) (ro : MonoRodata) (call : Calls) (ps : List MonoVar)
    (jb : MonoCode) (l : Vars) (J : Jps) : List MonoVal → M := fun args mc =>
  match bindL l ps args with
  | some l' => denote m ro call jb l' J mc
  | none => none

theorem denote_jp (m : MonoProgram) (ro : MonoRodata) (call : Calls) (j : MonoVar)
    (ps : List MonoVar) (jb body : MonoCode) (l : Vars) (J : Jps) :
    denote m ro call (.jp j ps jb body) l J
      = denote m ro call body l ((j, joinFn m ro call ps jb l J) :: J) := rfl

/-- A `Bool` match in the lowered code. -/
theorem alts_bool (m : MonoProgram) (ro : MonoRodata) (call : Calls) (b : Bool) (dflt : M)
    (B0 B1 : MonoCode) (e : Vars) (J : Jps) :
    denoteAlts m ro call (some ((boolW b).toNat, [])) dflt [(0, [], B0), (1, [], B1)] e J
      = if b then denote m ro call B1 e J else denote m ro call B0 e J := by
  funext mc
  cases b <;> simp [denoteAlts, bindL, boolW]

/-! ## Proved once: the meaning is what the source machine computes -/

/-- From `code` the machine reaches a `ret` of `v`, under any continuation. -/
def Reaches (code : MonoCode) (e : MonoEnv) (mc : MonoMach) (v : MonoVal) (mc' : MonoMach) : Prop :=
  ∀ k, ∃ r e', MonoStepStar m ro (.running code e k mc) (.running (.ret r) e' k mc') ∧
    e'.vars r = some v

theorem stepStar_trans {a b c : MonoState} (h1 : MonoStepStar m ro a b) (h2 : MonoStepStar m ro b c) :
    MonoStepStar m ro a c := by
  induction h1 with
  | refl => exact h2
  | step hs _ ih => exact .step hs (ih h2)

/-- The machine's environment holds exactly these variables. -/
def Agrees (e : MonoEnv) (l : Vars) : Prop := e.vars = look l

theorem Agrees.bind {e : MonoEnv} {l : Vars} (h : Agrees e l) (v : MonoVar) (x : MonoVal) :
    Agrees (e.bind v x) ((v, x) :: l) := by
  funext w
  show (if w = v then some x else e.vars w) = if w = v then some x else look l w
  rw [h]

theorem atom_eq {e : MonoEnv} {l : Vars} (h : Agrees e l) (a : MonoAtom) :
    evalAtom e a = atom l a := by
  cases a with
  | var v => exact congrFun h v
  | lit c => rfl
  | erased => rfl

theorem atoms_eq {e : MonoEnv} {l : Vars} (h : Agrees e l) :
    ∀ args : List MonoAtom, evalAtoms e args = atoms l args
  | [] => rfl
  | a :: as => by
    simp only [evalAtoms, atoms, atom_eq h a, atoms_eq h as]
    cases atom l a <;> cases atoms l as <;> rfl

theorem bindAll_agrees : ∀ (ps : List MonoVar) (args : List MonoVal) (e : MonoEnv) (l l' : Vars),
    Agrees e l → bindL l ps args = some l' →
    ∃ e', bindAll e ps args = some e' ∧ Agrees e' l' ∧ e'.jps = e.jps
  | [], [], e, l, l', h, hb => by cases hb; exact ⟨e, rfl, h, rfl⟩
  | [], _ :: _, _, _, _, _, hb => by cases hb
  | _ :: _, [], _, _, _, _, hb => by cases hb
  | p :: ps, x :: xs, e, l, l', h, hb =>
    bindAll_agrees ps xs (e.bind p x) ((p, x) :: l) l' (h.bind p x) hb

/-- Every join in scope is one the machine has, with the same meaning. -/
def JpOk (e : MonoEnv) (J : Jps) : Prop :=
  ∀ j f, lookupJ J j = some f → ∃ jp, e.findJp j = some jp ∧
    ∀ args mc v mc', f args mc = some (v, mc') →
      ∃ e', bindAll ⟨jp.vars, jp.jps⟩ jp.params args = some e' ∧ Reaches m ro jp.body e' mc v mc'

theorem JpOk.congr {e e' : MonoEnv} {J : Jps} (h : e'.jps = e.jps) (hJ : JpOk m ro e J) :
    JpOk m ro e' J := by
  intro j f hf
  obtain ⟨jp, hjp, hs⟩ := hJ j f hf
  refine ⟨jp, ?_, hs⟩
  unfold MonoEnv.findJp at hjp ⊢
  rw [h]
  exact hjp

theorem Reaches.step {c c' : MonoCode} {e e' : MonoEnv} {mc mc₁ mc' : MonoMach} {v : MonoVal}
    (hs : ∀ k, MonoStep m ro (.running c e k mc) (.running c' e' k mc₁))
    (h : Reaches m ro c' e' mc₁ v mc') : Reaches m ro c e mc v mc' := by
  intro k
  obtain ⟨r, e₂, hr, hv⟩ := h k
  exact ⟨r, e₂, .step (hs k) hr, hv⟩

/-- The oracle is right: what it answers for a declaration, the declaration's body reaches. -/
def CallsOk (call : Calls) : Prop :=
  ∀ n args mc v mc', call n args mc = some (v, mc') →
    ∀ d, findDecl m n = some d → ∀ e, bindAll MonoEnv.empty d.params args = some e →
      Reaches m ro d.body e mc v mc'

/-- One `letBind`: the machine gets to the body with the value the meaning gives. -/
theorem rhs_reaches (call : Calls) (hc : CallsOk m ro call) (x : MonoVar) (rhs : MonoRhs)
    (body : MonoCode) (e : MonoEnv) (l : Vars) (hA : Agrees e l) (y : MonoVal) (mc mc₁ : MonoMach)
    (v : MonoVal) (mc' : MonoMach) (h : denoteRhs m ro call l rhs mc = some (y, mc₁))
    (hrest : Reaches m ro body (e.bind x y) mc₁ v mc') :
    Reaches m ro (.letBind x rhs body) e mc v mc' := by
  have hval : evalRhs m ro e mc rhs = .val y mc₁ → Reaches m ro (.letBind x rhs body) e mc v mc' :=
    fun hr => Reaches.step m ro (fun _ => .letVal hr) hrest
  have hE : ∀ r : MonoRhs, evalRhs m ro ⟨look l, []⟩ mc r = evalRhs m ro e mc r := by
    intro r
    have h1 : Agrees ⟨look l, []⟩ l := rfl
    cases r with
    | atom a => simp only [evalRhs, atom_eq h1 a, atom_eq hA a]
    | ctor tag args => simp only [evalRhs, atoms_eq h1 args, atoms_eq hA args]
    | proj i src => simp only [evalRhs, show e.vars = look l from hA]
    | externCall sym args => simp only [evalRhs, atoms_eq h1 args, atoms_eq hA args]
    | app fn args => simp only [evalRhs, atoms_eq h1 args, atoms_eq hA args]
  have plain : (match evalRhs m ro e mc rhs with
      | .val z mc₂ => some (z, mc₂)
      | _ => none) = some (y, mc₁) → Reaches m ro (.letBind x rhs body) e mc v mc' := by
    intro h'
    split at h'
    · rename_i z mc₂ hr
      cases h'
      exact hval hr
    · cases h'
  cases rhs with
  | atom a => simp only [denoteRhs, hE] at h; exact plain h
  | ctor tag args => simp only [denoteRhs, hE] at h; exact plain h
  | proj i src => simp only [denoteRhs, hE] at h; exact plain h
  | externCall sym args =>
    cases hx : externOk sym with
    | false => simp [denoteRhs, hx] at h
    | true =>
      simp only [denoteRhs, hx, Bool.true_eq_false, ite_false, hE] at h
      exact plain h
  | app fn args =>
    simp only [denoteRhs] at h
    cases ha' : atoms l args with
    | none => simp [ha'] at h
    | some xs =>
      have ha : evalAtoms e args = some xs := (atoms_eq hA args).trans ha'
      simp only [ha', applyFn] at h
      cases hf : findDecl m fn with
      | none =>
        simp only [hf] at h
        refine hval ?_
        simp only [evalRhs, ha, hf]
        split at h
        · rename_i z mc₂ hp
          cases h
          exact hp
        · cases h
      | some d =>
        simp only [hf] at h
        cases hb : bindAll MonoEnv.empty d.params xs with
        | none => simp [hb] at h
        | some ce =>
          simp only [hb] at h
          have hr : evalRhs m ro e mc (.app fn args) = .call d.body ce := by
            simp only [evalRhs, ha, hf, hb]
          have hcallee := hc fn xs mc y mc₁ h d hf ce hb
          intro k
          obtain ⟨r, e₂, hrun, hv⟩ := hcallee (.call x body e :: k)
          obtain ⟨r', e₃, hrun', hv'⟩ := hrest k
          exact ⟨r', e₃, .step (.letCall hr)
            (stepStar_trans m ro hrun (.step (.retFrame hv) hrun')), hv'⟩

mutual
theorem denote_reaches (call : Calls) (hc : CallsOk m ro call) :
    ∀ (code : MonoCode) (e : MonoEnv) (l : Vars) (J : Jps), Agrees e l → JpOk m ro e J →
      ∀ mc v mc', denote m ro call code l J mc = some (v, mc') → Reaches m ro code e mc v mc'
  | .letBind x rhs body, e, l, J, hA, hJ, mc, v, mc', h => by
    simp only [denote, M.bind] at h
    cases hr : denoteRhs m ro call l rhs mc with
    | none => simp [hr] at h
    | some p =>
      obtain ⟨y, mc₁⟩ := p
      simp only [hr] at h
      have hrest := denote_reaches call hc body (e.bind x y) _ J (hA.bind x y)
        (JpOk.congr m ro (e := e) (by rfl) hJ) mc₁ v mc' h
      exact rhs_reaches m ro call hc x rhs body e l hA y mc mc₁ v mc' hr hrest
  | .jp j ps jb body, e, l, J, hA, hJ, mc, v, mc', h => by
    simp only [denote] at h
    refine Reaches.step m ro (fun _ => .jpDef) ?_
    refine denote_reaches call hc body (e.bindJp j ps jb) l _ hA ?_ mc v mc' h
    intro j' f hf
    simp only [lookupJ] at hf
    cases hjj : j == j' with
    | true =>
      simp only [hjj, ite_eq_left, Option.some.injEq] at hf
      refine ⟨⟨ps, jb, e.vars, e.jps⟩, by simp [MonoEnv.findJp, MonoEnv.bindJp, hjj], ?_⟩
      intro args mc₀ v₀ mc₀' hrun
      subst hf
      cases hb : bindL l ps args with
      | none => simp [hb] at hrun
      | some l' =>
        simp only [hb] at hrun
        obtain ⟨e', he', hA', hj'⟩ := bindAll_agrees ps args ⟨e.vars, e.jps⟩ l l' hA hb
        exact ⟨e', he', denote_reaches call hc jb e' l' J hA'
          (JpOk.congr m ro (e := e) hj' hJ) mc₀ v₀ mc₀' hrun⟩
    | false =>
      simp only [hjj, Bool.false_eq_true, ite_false] at hf
      obtain ⟨jp, hjp, hs⟩ := hJ j' f hf
      refine ⟨jp, ?_, hs⟩
      unfold MonoEnv.findJp at hjp ⊢
      simp only [MonoEnv.bindJp, List.find?_cons, hjj]
      exact hjp
  | .jmp j args, e, l, J, hA, hJ, mc, v, mc', h => by
    simp only [denote] at h
    cases hf : lookupJ J j with
    | none => simp [hf] at h
    | some f =>
      cases ha : atoms l args with
      | none => simp [hf, ha] at h
      | some xs =>
        simp only [hf, ha] at h
        obtain ⟨jp, hjp, hs⟩ := hJ j f hf
        obtain ⟨e', hb, hr⟩ := hs xs mc v mc' h
        refine Reaches.step m ro (fun _ => .jmp (e' := e') (b := jp.body) ?_) hr
        simp [jmpTarget, hjp, (atoms_eq hA args).trans ha, hb]
  | .cases sc alts dflt, e, l, J, hA, hJ, mc, v, mc', h => by
    simp only [denote] at h
    cases hx : look l sc with
    | none => simp [hx] at h
    | some x =>
      simp only [hx] at h
      obtain ⟨e', b, hsel, hr⟩ := denoteAlts_reaches call hc x dflt
        (denoteDflt m ro call dflt l J) alts e l J hA hJ
        (fun mc v mc' hd => denoteDflt_reaches call hc dflt e l J hA hJ mc v mc' hd) mc v mc' h
      refine Reaches.step m ro (fun _ => .casesTake (e' := e') (b := b) ?_) hr
      simp [casesTarget, show e.vars sc = some x from (congrFun hA sc).trans hx, hsel]
  | .ret x, e, l, J, hA, _, mc, v, mc', h => by
    simp only [denote] at h
    cases hx : look l x with
    | none => simp [hx] at h
    | some y =>
      simp only [hx, Option.some.injEq, Prod.mk.injEq] at h
      intro k
      exact ⟨x, e, by rw [h.2]; exact .refl _, by rw [congrFun hA x, hx, h.1]⟩
  | .unreach, _, _, _, _, _, _, _, _, h => by simp [denote] at h

theorem denoteAlts_reaches (call : Calls) (hc : CallsOk m ro call) (x : MonoVal)
    (dflt : Option MonoCode) (dfltM : M) :
    ∀ (alts : List (Nat × List MonoVar × MonoCode)) (e : MonoEnv) (l : Vars) (J : Jps),
      Agrees e l → JpOk m ro e J →
      (∀ mc v mc', dfltM mc = some (v, mc') →
        ∃ b, dflt = some b ∧ Reaches m ro b e mc v mc') →
      ∀ mc v mc', denoteAlts m ro call (scrutinee x) dfltM alts l J mc = some (v, mc') →
        ∃ e' b, selectAlt e alts dflt x = some (e', b) ∧ Reaches m ro b e' mc v mc'
  | [], e, l, J, _, _, hd, mc, v, mc', h => by
    simp only [denoteAlts] at h
    obtain ⟨b, hb, hr⟩ := hd mc v mc' h
    refine ⟨e, b, ?_, hr⟩
    cases x <;> simp [selectAlt, hb]
  | (tag, ps, body) :: rest, e, l, J, hA, hJ, hd, mc, v, mc', h => by
    have ih := denoteAlts_reaches call hc x dflt dfltM rest e l J hA hJ hd mc v mc'
    have arm : ∀ fs, (match bindL l ps fs with
        | some l' => denote m ro call body l' J mc
        | none => none) = some (v, mc') →
        ∃ e', bindAll e ps fs = some e' ∧ Reaches m ro body e' mc v mc' := by
      intro fs h'
      cases hb : bindL l ps fs with
      | none => simp [hb] at h'
      | some l' =>
        simp only [hb] at h'
        obtain ⟨e', he', hA', hj'⟩ := bindAll_agrees ps fs e l l' hA hb
        exact ⟨e', he', denote_reaches call hc body e' l' J hA'
          (JpOk.congr m ro hj' hJ) mc v mc' h'⟩
    cases x with
    | erased =>
      simp only [denoteAlts, scrutinee] at h ih
      obtain ⟨e', b, hsel, hr⟩ := ih h
      exact ⟨e', b, by simpa [selectAlt] using hsel, hr⟩
    | scalar w =>
      simp only [denoteAlts, scrutinee] at h ih
      cases ht : tag == w.toNat with
      | true =>
        rw [ht, ite_eq_left rfl] at h
        obtain ⟨e', hb, hr⟩ := arm [] h
        exact ⟨e', body, by simp [selectAlt, ht, hb], hr⟩
      | false =>
        rw [ht, ite_eq_right Bool.false_ne_true] at h
        obtain ⟨e', b, hsel, hr⟩ := ih h
        exact ⟨e', b, by simpa [selectAlt, ht] using hsel, hr⟩
    | nat w =>
      simp only [denoteAlts, scrutinee] at h ih
      cases ht : tag == w with
      | true =>
        rw [ht, ite_eq_left rfl] at h
        obtain ⟨e', hb, hr⟩ := arm [] h
        exact ⟨e', body, by simp [selectAlt, ht, hb], hr⟩
      | false =>
        rw [ht, ite_eq_right Bool.false_ne_true] at h
        obtain ⟨e', b, hsel, hr⟩ := ih h
        exact ⟨e', b, by simpa [selectAlt, ht] using hsel, hr⟩
    | ctor w fs =>
      simp only [denoteAlts, scrutinee] at h ih
      cases ht : tag == w with
      | true =>
        rw [ht, ite_eq_left rfl] at h
        obtain ⟨e', hb, hr⟩ := arm fs h
        exact ⟨e', body, by simp [selectAlt, ht, hb], hr⟩
      | false =>
        rw [ht, ite_eq_right Bool.false_ne_true] at h
        obtain ⟨e', b, hsel, hr⟩ := ih h
        exact ⟨e', b, by simpa [selectAlt, ht] using hsel, hr⟩

theorem denoteDflt_reaches (call : Calls) (hc : CallsOk m ro call) :
    ∀ (dflt : Option MonoCode) (e : MonoEnv) (l : Vars) (J : Jps), Agrees e l → JpOk m ro e J →
      ∀ mc v mc', denoteDflt m ro call dflt l J mc = some (v, mc') →
        ∃ b, dflt = some b ∧ Reaches m ro b e mc v mc'
  | none, _, _, _, _, _, _, _, _, h => by simp [denoteDflt] at h
  | some b, e, l, J, hA, hJ, mc, v, mc', h => by
    simp only [denoteDflt] at h
    exact ⟨b, rfl, denote_reaches call hc b e l J hA hJ mc v mc' h⟩
end

theorem rhs_ctor (m : MonoProgram) (ro : MonoRodata) (call : Calls) (l : Vars) (tag : Nat)
    (args : List MonoAtom) : denoteRhs m ro call l (.ctor tag args) = fun mc =>
      match atoms l args with
      | some xs => some (.ctor tag xs, mc)
      | none => none := by
  funext mc
  have h : evalAtoms ⟨look l, []⟩ args = atoms l args := atoms_eq (e := ⟨look l, []⟩) (l := l) rfl args
  simp only [denoteRhs, evalRhs, h]
  cases atoms l args <;> rfl

/-- Restrict a table to the calls that go down in the measure. -/
def below (T : Calls) (μ : Lean.Name → List MonoVal → Nat) (bound : Nat) : Calls :=
  fun n args mc => if μ n args < bound then T n args mc else none

/-- The theorem a program uses: one equation per declaration, and calls that go down. -/
theorem sound (T : Calls) (μ : Lean.Name → List MonoVal → Nat)
    (hT : ∀ n d args l mc r, findDecl m n = some d → bindL [] d.params args = some l →
      T n args mc = some r → denote m ro (below T μ (μ n args)) d.body l [] mc = some r) :
    CallsOk m ro T := by
  intro n args
  induction hμ : μ n args using Nat.strongRecOn generalizing n args with
  | ind k ih =>
    intro mc v mc' h d hd e he
    have hl : ∃ l, bindL [] d.params args = some l ∧ Agrees e l := by
      have key : ∀ (ps : List MonoVar) (xs : List MonoVal) (e₀ e₁ : MonoEnv) (l₀ : Vars),
          Agrees e₀ l₀ → bindAll e₀ ps xs = some e₁ →
          ∃ l, bindL l₀ ps xs = some l ∧ Agrees e₁ l := by
        intro ps
        induction ps with
        | nil =>
          intro xs e₀ e₁ l₀ hA hb
          cases xs with
          | nil => cases hb; exact ⟨l₀, rfl, hA⟩
          | cons => cases hb
        | cons p ps ihp =>
          intro xs e₀ e₁ l₀ hA hb
          cases xs with
          | nil => cases hb
          | cons x xs => exact ihp xs _ e₁ _ (hA.bind p x) hb
      exact key d.params args MonoEnv.empty e [] rfl he
    obtain ⟨l, hl, hA⟩ := hl
    have hbody := hT n d args l mc _ hd hl h
    refine denote_reaches m ro (below T μ (μ n args)) ?_ d.body e l [] hA ?_ mc v mc' hbody
    · intro n' args' mc₀ v₀ mc₀' h'
      unfold below at h'
      split at h'
      · rename_i hlt
        exact ih (μ n' args') (hμ ▸ hlt) n' args' rfl mc₀ v₀ mc₀' h'
      · cases h'
    · intro j f hf
      cases hf

/-- From the entry's equation to what the certificate asks of the source. -/
theorem sourceCorrespondence (m : MonoProgram) (ro : MonoRodata) (T : Calls) (hc : CallsOk m ro T)
    (f : Entrypoint) (param : MonoVar) (body : MonoCode)
    (hd : findDecl m m.entry = some ⟨m.entry, [param], body⟩)
    (P : Input → SvmState → Prop) (hPtr : ∀ x s, P x s → x.ptr = ACC_MEM_LO)
    (enc : Unit → MonoVal)
    (hT : ∀ mc, T m.entry [.scalar ACC_MEM_LO] mc = liftStep enc (f ACC_MEM_LO) mc) :
    SourceCorrespondenceOn P f m ro := by
  intro x s hIn hP code s' hRun
  have hbind : bindAll MonoEnv.empty [param] [.scalar ACC_MEM_LO]
      = some (MonoEnv.empty.bind param (.scalar ACC_MEM_LO)) := rfl
  have hx := hPtr x s hP
  have hinit : MonoState.init m x = .running body (MonoEnv.empty.bind param (.scalar ACC_MEM_LO)) []
      ⟨x.initMem, x.hostState, x.initStackSp⟩ := by
    rw [← hx]
    unfold MonoState.init
    rw [hd]
    rfl
  have hs : SvmState.ofMemMeta x.initMem x.hostState = s := by
    obtain ⟨h1, h2, h3⟩ := hIn
    rw [h1, h3]
    exact SvmState.ofMemMeta_toMeta s
  have finish : ∀ v mc' y, liftStep enc (f ACC_MEM_LO) ⟨x.initMem, x.hostState, x.initStackSp⟩
      = some (v, mc') → entryCode v = some y.retCode → y.finalMem = mc'.mem → y.finalHost = mc'.host →
      MonoHalts m ro x y := by
    intro v mc' y h hv hm hh
    obtain ⟨r, e', hrun, hr⟩ := hc m.entry [.scalar ACC_MEM_LO] _ v mc' ((hT _).trans h) _ hd _ hbind []
    unfold MonoHalts
    rw [hinit]
    refine stepStar_trans m ro hrun (.step ?_ (.refl _))
    obtain ⟨c, mem, host⟩ := y
    obtain ⟨mcm, mch, mcsp⟩ := mc'
    cases hm
    cases hh
    exact .retTop (by rw [hr]; exact hv)
  rw [hx] at hRun
  unfold SolanaM.runEntry at hRun
  cases h : f ACC_MEM_LO s with
  | ok u s₁ =>
    rw [h] at hRun
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hRun
    refine ⟨⟨0, s₁.mem, s₁.toMeta⟩, finish (.ctor 0 [enc (), .erased]) ⟨s₁.mem, s₁.toMeta, x.initStackSp⟩ _
      (by simp only [liftStep, hs, h]) rfl rfl rfl, OutputRep.of_exact rfl rfl rfl⟩
  | err c s₁ =>
    rw [h] at hRun
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hRun
    refine ⟨⟨if c == 0 then Err.customBase else c, s₁.mem, s₁.toMeta⟩,
      finish (.ctor 1 [.scalar c, .erased]) ⟨s₁.mem, s₁.toMeta, x.initStackSp⟩ _
        (by simp only [liftStep, hs, h]) rfl rfl rfl, OutputRep.of_exact rfl rfl rfl⟩

end LeanSVM.Compiler.Meaning
