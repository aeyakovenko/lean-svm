import LeanSVM.Compiler.LowerSemantics
import LeanSVM.Compiler.SyscallSemantics
import LeanSVM.Compiler.CompileProofs
import LeanSVM.Compiler.EntrypointSemantics
import LeanSVM.Compiler.ExecutionContract
import LeanSVM.Compiler.SourceRefuses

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

/-- How a run of the lowered code ends. `refused` is a syscall that answered an error: the machine
    traps there. It keeps the code and the state of that error. -/
inductive Out where
  | done (v : MonoVal) (mc : MonoMach)
  | refused (code : UInt64) (mc : MonoMach)

/-- What the source sees: a refused syscall is an error returned. -/
def Out.erase : Out → MonoVal × MonoMach
  | .done v mc => (v, mc)
  | .refused c mc => (.ctor 1 [.scalar c, .erased], mc)

abbrev R := MonoMach → Option Out

def R.out (x : R) : M := fun mc => (x mc).map Out.erase

def R.ofM (x : M) : R := fun mc => (x mc).map fun p => .done p.1 p.2

def R.bind (x : R) (f : MonoVal → R) : R := fun mc =>
  match x mc with
  | some (.done v mc') => f v mc'
  | some (.refused c mc') => some (.refused c mc')
  | none => none

/-- What a function of the source computes, by name. -/
abbrev Table := Lean.Name → List MonoVal → M

/-- What a call runs in the lowered code. -/
abbrev Calls := Lean.Name → List MonoVal → R

abbrev Jps := List (MonoVar × (List MonoVal → R))

def M.bind (x : M) (f : MonoVal → M) : M := fun mc =>
  match x mc with
  | some (v, mc') => f v mc'
  | none => none

def lookupJ : Jps → MonoVar → Option (List MonoVal → R)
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

/-- The syscalls that can be refused. -/
def refusalSyms : List String := ["sol_set_return_data", "sol_get_clock_sysvar", "sol_get_rent_sysvar",
  "sol_create_program_address", "sol_try_find_program_address", "sol_invoke_signed_c",
  "sol_sha256", "sol_memcpy_", "sol_memset_", "sol_memcmp_"]

/-- When a syscall of `refusalSyms` answers an error: exactly when the source action does. The only
    way to `Out.refused`. -/
def refusal (sym : String) (args : List MonoVal) (mc : MonoMach) : Option (UInt64 × MonoMach) :=
  if refusalSyms.contains sym = false then none else
  match sym, args with
  | "sol_set_return_data", [.scalar p, .scalar len] =>
    match sysSetReturnData p len (SvmState.ofMemMeta mc.mem mc.host) with
    | .err c s => some (c, ⟨s.mem, s.toMeta⟩)
    | .ok _ _ => none
  | "sol_get_clock_sysvar", [.scalar p] =>
    match sysGetClock p (SvmState.ofMemMeta mc.mem mc.host) with
    | .err c s => some (c, ⟨s.mem, s.toMeta⟩)
    | .ok _ _ => none
  | "sol_get_rent_sysvar", [.scalar p] =>
    match sysGetRent p (SvmState.ofMemMeta mc.mem mc.host) with
    | .err c s => some (c, ⟨s.mem, s.toMeta⟩)
    | .ok _ _ => none
  | "sol_sha256", [.scalar a, .scalar b, .scalar c] =>
    match sysSha256 a b c (SvmState.ofMemMeta mc.mem mc.host) with
    | .err c s => some (c, ⟨s.mem, s.toMeta⟩)
    | .ok _ _ => none
  | "sol_create_program_address", [.scalar a, .scalar b, .scalar c, .scalar d] =>
    match sysCreateProgramAddress a b c d (SvmState.ofMemMeta mc.mem mc.host) with
    | .err c s => some (c, ⟨s.mem, s.toMeta⟩)
    | .ok _ _ => none
  | "sol_try_find_program_address", [.scalar a, .scalar b, .scalar c, .scalar d, .scalar e] =>
    match sysTryFindProgramAddress a b c d e (SvmState.ofMemMeta mc.mem mc.host) with
    | .err c s => some (c, ⟨s.mem, s.toMeta⟩)
    | .ok _ _ => none
  | "sol_invoke_signed_c", [.scalar ix, .scalar infos, .scalar n, .scalar seeds, .scalar m] =>
    match sysInvokeSignedC ix infos n seeds m (SvmState.ofMemMeta mc.mem mc.host) with
    | .err c s => some (c, ⟨s.mem, s.toMeta⟩)
    | .ok _ _ => none
  | "sol_memcpy_", [.scalar dst, .scalar src, .scalar len] =>
    match sysMemcpy dst src len (SvmState.ofMemMeta mc.mem mc.host) with
    | .err c s => some (c, ⟨s.mem, s.toMeta⟩)
    | .ok _ _ => none
  | "sol_memset_", [.scalar dst, .scalar val, .scalar len] =>
    match sysMemset dst val len (SvmState.ofMemMeta mc.mem mc.host) with
    | .err c s => some (c, ⟨s.mem, s.toMeta⟩)
    | .ok _ _ => none
  | "sol_memcmp_", [.scalar a, .scalar b, .scalar len, .scalar res] =>
    match sysMemcmp a b len res (SvmState.ofMemMeta mc.mem mc.host) with
    | .err c s => some (c, ⟨s.mem, s.toMeta⟩)
    | .ok _ _ => none
  | _, _ => none

def applyFnR (call : Calls) (fn : Lean.Name) (xs : List MonoVal) : R := fun mc =>
  match findDecl m fn with
  | some d =>
    match bindAll MonoEnv.empty d.params xs with
    | some _ => call fn xs mc
    | none => none
  | none =>
    match evalPrim ro fn xs mc with
    | .val x mc' => some (.done x mc')
    | _ => none

def applyFn (call : Calls) (fn : Lean.Name) (xs : List MonoVal) : M := (applyFnR m ro call fn xs).out

def denoteRhsR (call : Calls) (l : Vars) : MonoRhs → R
  | .app fn args => fun mc =>
    match atoms l args with
    | some xs => applyFnR m ro call fn xs mc
    | none => none
  | .externCall sym args => fun mc =>
    match atoms l args with
    | none => none
    | some xs =>
      match refusal sym xs mc with
      | some (c, mc') => some (.refused c mc')
      | none =>
        match evalRhs m ro ⟨look l, []⟩ mc (.externCall sym args) with
        | .val x mc' => some (.done x mc')
        | _ => none
  | rhs => fun mc =>
    match evalRhs m ro ⟨look l, []⟩ mc rhs with
    | .val x mc' => some (.done x mc')
    | _ => none

def denoteRhs (call : Calls) (l : Vars) (rhs : MonoRhs) : M := (denoteRhsR m ro call l rhs).out

/-- The tag and fields a `cases` dispatches on. -/
def scrutinee : MonoVal → Option (Nat × List MonoVal)
  | .scalar v => some (v.toNat, [])
  | .nat n => some (n, [])
  | .ctor tag fs => some (tag, fs)
  | .erased => none

mutual
def denoteR (call : Calls) : MonoCode → Vars → Jps → R
  | .letBind v rhs body, l, J =>
    R.bind (denoteRhsR m ro call l rhs) (fun x => denoteR call body ((v, x) :: l) J)
  | .jp j ps jb body, l, J =>
    let f : List MonoVal → R := fun args mc =>
      match bindL l ps args with
      | some l' => denoteR call jb l' J mc
      | none => none
    denoteR call body l ((j, f) :: J)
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
    | some x => some (.done x mc)
    | none => none
  | .unreach, _, _ => fun _ => none

def denoteAlts (call : Calls) (sc : Option (Nat × List MonoVal)) (dflt : R) :
    List (Nat × List MonoVar × MonoCode) → Vars → Jps → R
  | [], _, _ => dflt
  | (tag, ps, b) :: rest, l, J => fun mc =>
    match sc with
    | some (t, fs) =>
      if tag == t then
        match bindL l ps fs with
        | some l' => denoteR call b l' J mc
        | none => none
      else denoteAlts call sc dflt rest l J mc
    | none => denoteAlts call sc dflt rest l J mc

def denoteDflt (call : Calls) : Option MonoCode → Vars → Jps → R
  | none, _, _ => fun _ => none
  | some b, l, J => denoteR call b l J
end

/-- The run with a refused syscall read as the error it answers. A program's equations are stated
    on this. -/
def denote (m : MonoProgram) (ro : MonoRodata) (call : Calls) (code : MonoCode) (l : Vars) (J : Jps) : M :=
  (denoteR m ro call code l J).out

/-! ## What a program's equations are stated with -/

/-- A source action as a meaning: the result as the machine's `SvmStep` constructor. -/
def liftStep {α : Type} (enc : α → MonoVal) (act : SolanaM α) : M := fun mc =>
  match act (SvmState.ofMemMeta mc.mem mc.host) with
  | .ok a s => some (.ctor 0 [enc a, .erased], ⟨s.mem, s.toMeta⟩)
  | .err c s => some (.ctor 1 [.scalar c, .erased], ⟨s.mem, s.toMeta⟩)

/-! ### Primitives, as source actions -/

section Prims

variable (m : MonoProgram) (ro : MonoRodata) (call : Calls) (e : Vars)

theorem applyFn_prim {fn : Lean.Name} {xs : List MonoVal} {mc : MonoMach} (hd : findDecl m fn = none) :
    applyFn m ro call fn xs mc = match evalPrim ro fn xs mc with
      | .val x mc' => some (x, mc')
      | _ => none := by
  simp only [applyFn, applyFnR, R.out, hd]
  cases evalPrim ro fn xs mc <;> rfl

theorem apply_loadU64 {a : UInt64} (hd : findDecl m ``rawLoadU64 = none) :
    applyFn m ro call ``rawLoadU64 [.scalar a, .erased] = liftStep .scalar (rawLoadU64 a) := by
  funext mc
  have h : evalPrim ro ``rawLoadU64 [.scalar a, .erased] mc =
      .val (okVal (.scalar (LeanSVM.Compiler.Proofs.loadBytes mc.mem a .b8))) mc := rfl
  have hr : (SvmState.ofMemMeta mc.mem mc.host).readU64 a =
      LeanSVM.Compiler.Proofs.loadBytes mc.mem a .b8 :=
    CompileProofs.svmState_readU64_eq_loadBytes _ _
  simp only [applyFn_prim m ro call hd, h, liftStep, rawLoadU64, hr]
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
  simp only [applyFn_prim m ro call hd, h, liftStep, rawLoadU8, hr]
  cases mc
  rfl

/-- A stack buffer: the cursor moves down, and the buffer starts where it now is. -/
theorem apply_stackAlloc {n : UInt64} (hd : findDecl m ``rawStackAlloc = none) :
    applyFn m ro call ``rawStackAlloc [.scalar n, .erased] = liftStep .scalar (rawStackAlloc n) := by
  funext mc
  have h : evalPrim ro ``rawStackAlloc [.scalar n, .erased] mc =
      .val (okVal (.scalar (mc.host.stackSp - ((n + 7) &&& 0xFFFFFFFFFFFFFFF8))))
        { mc with host := { mc.host with stackSp := mc.host.stackSp - ((n + 7) &&& 0xFFFFFFFFFFFFFFF8) } } := by
    rfl
  simp only [applyFn_prim m ro call hd, h, liftStep, rawStackAlloc]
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
    cases mc with | mk mem host => cases host; rfl
  simp only [applyFn_prim m ro call hd, h, liftStep, rawStoreU64, hw, hm]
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
  simp only [applyFn_prim m ro call hd, h, liftStep, rawLoadU16, hr]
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
  simp only [applyFn_prim m ro call hd, h, liftStep, rawLoadU32, hr]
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
    cases mc with | mk mem host => cases host; rfl
  simp only [applyFn_prim m ro call hd, h, liftStep, rawStoreU8, hw, hm]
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
    cases mc with | mk mem host => cases host; rfl
  simp only [applyFn_prim m ro call hd, h, liftStep, rawStoreU16, hw, hm]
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
    cases mc with | mk mem host => cases host; rfl
  simp only [applyFn_prim m ro call hd, h, liftStep, rawStoreU32, hw, hm]
  rfl

theorem apply_binop {fn : Lean.Name} {a b : UInt64} {f : UInt64 → UInt64 → UInt64}
    (hd : findDecl m fn = none)
    (hf : scalarBinOps.lookup fn = some f) :
    applyFn m ro call fn [.scalar a, .scalar b] = fun mc => some (.scalar (f a b), mc) := by
  funext mc
  simp only [applyFn_prim m ro call hd, evalPrim, hf]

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
    applyFn m ro call fn xs = (call fn xs).out := by
  funext mc
  simp only [applyFn, applyFnR, R.out, hd, hb]

theorem rhs_app (fn : Lean.Name) (args : List MonoAtom) :
    denoteRhs m ro call e (.app fn args) = fun mc =>
      match atoms e args with
      | some xs => applyFn m ro call fn xs mc
      | none => none := by
  funext mc
  simp only [denoteRhs, denoteRhsR, applyFn, R.out]
  cases atoms e args <;> rfl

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
  cases mc with | mk mem host =>
  show some (MonoVal.ctor 0 [enc a, .erased], (⟨_, _⟩ : MonoMach)) = _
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
    (jb : MonoCode) (l : Vars) (J : Jps) : List MonoVal → R := fun args mc =>
  match bindL l ps args with
  | some l' => denoteR m ro call jb l' J mc
  | none => none

theorem denote_jp (m : MonoProgram) (ro : MonoRodata) (call : Calls) (j : MonoVar)
    (ps : List MonoVar) (jb body : MonoCode) (l : Vars) (J : Jps) :
    denote m ro call (.jp j ps jb body) l J
      = denote m ro call body l ((j, joinFn m ro call ps jb l J) :: J) := rfl

/-- A `Bool` match in the lowered code. -/
theorem alts_bool (m : MonoProgram) (ro : MonoRodata) (call : Calls) (b : Bool) (dflt : R)
    (B0 B1 : MonoCode) (e : Vars) (J : Jps) :
    denoteAlts m ro call (some ((boolW b).toNat, [])) dflt [(0, [], B0), (1, [], B1)] e J
      = if b then denoteR m ro call B1 e J else denoteR m ro call B0 e J := by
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

/-- From `code` the machine reaches a syscall that refuses with the code `c`, under any continuation. -/
def Refuses (code : MonoCode) (e : MonoEnv) (mc : MonoMach) (c : UInt64) : Prop :=
  ∀ k, ∃ x sym args body e' k' mc',
    MonoStepStar m ro (.running code e k mc) (.running (.letBind x (.externCall sym args) body) e' k' mc') ∧
      evalRhs m ro e' mc' (.externCall sym args) = .trap ∧
      ∃ xs s, evalAtoms e' args = some xs ∧ refusal sym xs mc' = some (c, s)

/-- What the machine does where the meaning says how a run ends. -/
def Gets (code : MonoCode) (e : MonoEnv) (mc : MonoMach) : Out → Prop
  | .done v mc' => Reaches m ro code e mc v mc'
  | .refused c _ => Refuses m ro code e mc c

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
    ∀ args mc o, f args mc = some o →
      ∃ e', bindAll ⟨jp.vars, jp.jps⟩ jp.params args = some e' ∧ Gets m ro jp.body e' mc o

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

theorem Gets.step {c c' : MonoCode} {e e' : MonoEnv} {mc mc₁ : MonoMach} {o : Out}
    (hs : ∀ k, MonoStep m ro (.running c e k mc) (.running c' e' k mc₁))
    (h : Gets m ro c' e' mc₁ o) : Gets m ro c e mc o := by
  cases o with
  | done v mc' => exact Reaches.step m ro hs h
  | refused c mc' =>
    intro k
    obtain ⟨x, sym, args, body, e₂, k', mc₂, hr, ht⟩ := h k
    exact ⟨x, sym, args, body, e₂, k', mc₂, .step (hs k) hr, ht⟩

/-- The oracle is right: what it answers for a declaration is what the declaration's body does. -/
def OracleOk (call : Calls) : Prop :=
  ∀ n args mc o, call n args mc = some o →
    ∀ d, findDecl m n = some d → ∀ e, bindAll MonoEnv.empty d.params args = some e →
      Gets m ro d.body e mc o

theorem evalRhs_env {e : MonoEnv} {l : Vars} (hA : Agrees e l) (mc : MonoMach) (rhs : MonoRhs) :
    evalRhs m ro ⟨look l, []⟩ mc rhs = evalRhs m ro e mc rhs := by
  have h1 : Agrees ⟨look l, []⟩ l := rfl
  cases rhs with
  | atom a => simp only [evalRhs, atom_eq h1 a, atom_eq hA a]
  | ctor tag args => simp only [evalRhs, atoms_eq h1 args, atoms_eq hA args]
  | proj i src => simp only [evalRhs, show e.vars = look l from hA]
  | externCall sym args => simp only [evalRhs, atoms_eq h1 args, atoms_eq hA args]
  | app fn args => simp only [evalRhs, atoms_eq h1 args, atoms_eq hA args]

theorem refusal_trap {e : MonoEnv} {l : Vars} (hA : Agrees e l) {sym : String} {args : List MonoAtom}
    {xs : List MonoVal} {mc : MonoMach} {p : UInt64 × MonoMach} (ha : atoms l args = some xs)
    (hr : refusal sym xs mc = some p) : evalRhs m ro e mc (.externCall sym args) = .trap := by
  have he : evalAtoms e args = some xs := (atoms_eq hA args).trans ha
  unfold refusal at hr
  split at hr
  · cases hr
  split at hr
  · rename_i q len _
    split at hr
    · rename_i c s hs
      have hn : LeanSVM.Compiler.CompileProofs.solanaSyscallSem.call "sol_set_return_data" (q, len, 0, 0, 0)
          mc.mem mc.host = none := by
        simp only [LeanSVM.Compiler.CompileProofs.solanaSyscallSem, hs]
      simp only [evalRhs, he, sysArgs, hn]
    · cases hr
  · rename_i q _
    split at hr
    · rename_i c s hs
      have hn : LeanSVM.Compiler.CompileProofs.solanaSyscallSem.call "sol_get_clock_sysvar" (q, 0, 0, 0, 0)
          mc.mem mc.host = none := by
        simp only [LeanSVM.Compiler.CompileProofs.solanaSyscallSem, hs]
      simp only [evalRhs, he, sysArgs, hn]
    · cases hr
  · rename_i q _
    split at hr
    · rename_i c s hs
      have hn : LeanSVM.Compiler.CompileProofs.solanaSyscallSem.call "sol_get_rent_sysvar" (q, 0, 0, 0, 0)
          mc.mem mc.host = none := by
        simp only [LeanSVM.Compiler.CompileProofs.solanaSyscallSem, hs]
      simp only [evalRhs, he, sysArgs, hn]
    · cases hr
  · rename_i a b d _
    split at hr
    · rename_i c s hs
      have hn : LeanSVM.Compiler.CompileProofs.solanaSyscallSem.call "sol_sha256" (a, b, d, 0, 0)
          mc.mem mc.host = none := by
        simp only [LeanSVM.Compiler.CompileProofs.solanaSyscallSem, hs]
      simp only [evalRhs, he, sysArgs, hn]
    · cases hr
  · rename_i a b d f _
    split at hr
    · rename_i c s hs
      have hn : LeanSVM.Compiler.CompileProofs.solanaSyscallSem.call "sol_create_program_address" (a, b, d, f, 0)
          mc.mem mc.host = none := by
        simp only [LeanSVM.Compiler.CompileProofs.solanaSyscallSem, hs]
      simp only [evalRhs, he, sysArgs, hn]
    · cases hr
  · rename_i a b d f g _
    split at hr
    · rename_i c s hs
      have hn : LeanSVM.Compiler.CompileProofs.solanaSyscallSem.call "sol_try_find_program_address" (a, b, d, f, g)
          mc.mem mc.host = none := by
        simp only [LeanSVM.Compiler.CompileProofs.solanaSyscallSem, hs]
      simp only [evalRhs, he, sysArgs, hn]
    · cases hr
  · rename_i ix infos n seeds k _
    split at hr
    · rename_i c s hs
      have hn : LeanSVM.Compiler.CompileProofs.solanaSyscallSem.call "sol_invoke_signed_c" (ix, infos, n, seeds, k)
          mc.mem mc.host = none := by
        simp only [LeanSVM.Compiler.CompileProofs.solanaSyscallSem, hs]
      simp only [evalRhs, he, sysArgs, hn]
    · cases hr
  · rename_i dst src len _
    split at hr
    · rename_i c s hs
      have hn : LeanSVM.Compiler.CompileProofs.solanaSyscallSem.call "sol_memcpy_" (dst, src, len, 0, 0)
          mc.mem mc.host = none := by
        simp only [LeanSVM.Compiler.CompileProofs.solanaSyscallSem, hs]
      simp only [evalRhs, he, sysArgs, hn]
    · cases hr
  · rename_i dst val len _
    split at hr
    · rename_i c s hs
      have hn : LeanSVM.Compiler.CompileProofs.solanaSyscallSem.call "sol_memset_" (dst, val, len, 0, 0)
          mc.mem mc.host = none := by
        simp only [LeanSVM.Compiler.CompileProofs.solanaSyscallSem, hs]
      simp only [evalRhs, he, sysArgs, hn]
    · cases hr
  · rename_i a b len res _
    split at hr
    · rename_i c s hs
      have hn : LeanSVM.Compiler.CompileProofs.solanaSyscallSem.call "sol_memcmp_" (a, b, len, res, 0)
          mc.mem mc.host = none := by
        simp only [LeanSVM.Compiler.CompileProofs.solanaSyscallSem, hs]
      simp only [evalRhs, he, sysArgs, hn]
    · cases hr
  · cases hr

theorem plain_reaches {x : MonoVar} {rhs : MonoRhs} {body : MonoCode} {e : MonoEnv} {mc mc₁ : MonoMach}
    {y : MonoVal} {o : Out}
    (h : (match evalRhs m ro e mc rhs with
      | .val z mc₂ => some (Out.done z mc₂)
      | _ => none) = some (.done y mc₁))
    (hrest : Gets m ro body (e.bind x y) mc₁ o) : Gets m ro (.letBind x rhs body) e mc o := by
  split at h
  · rename_i z mc₂ hr
    cases h
    exact Gets.step m ro (fun _ => .letVal hr) hrest
  · cases h

/-- One `letBind` that goes on: the machine gets to the body with the value the meaning gives. -/
theorem rhs_done (call : Calls) (hc : OracleOk m ro call) (x : MonoVar) (rhs : MonoRhs)
    (body : MonoCode) (e : MonoEnv) (l : Vars) (hA : Agrees e l) (y : MonoVal) (mc mc₁ : MonoMach)
    (o : Out) (h : denoteRhsR m ro call l rhs mc = some (.done y mc₁))
    (hrest : Gets m ro body (e.bind x y) mc₁ o) : Gets m ro (.letBind x rhs body) e mc o := by
  cases rhs with
  | atom a => simp only [denoteRhsR, evalRhs_env m ro hA] at h; exact plain_reaches m ro h hrest
  | ctor tag args => simp only [denoteRhsR, evalRhs_env m ro hA] at h; exact plain_reaches m ro h hrest
  | proj i src => simp only [denoteRhsR, evalRhs_env m ro hA] at h; exact plain_reaches m ro h hrest
  | externCall sym args =>
    simp only [denoteRhsR, evalRhs_env m ro hA] at h
    split at h
    · cases h
    · split at h
      · cases h
      · exact plain_reaches m ro h hrest
  | app fn args =>
    simp only [denoteRhsR] at h
    cases ha' : atoms l args with
    | none => simp [ha'] at h
    | some xs =>
      have ha : evalAtoms e args = some xs := (atoms_eq hA args).trans ha'
      simp only [ha', applyFnR] at h
      cases hf : findDecl m fn with
      | none =>
        simp only [hf] at h
        split at h
        · rename_i z mc₂ hp
          cases h
          have hr : evalRhs m ro e mc (.app fn args) = .val y mc₁ := by
            simp only [evalRhs, ha, hf]
            exact hp
          exact Gets.step m ro (fun _ => .letVal hr) hrest
        · cases h
      | some d =>
        simp only [hf] at h
        cases hb : bindAll MonoEnv.empty d.params xs with
        | none => simp [hb] at h
        | some ce =>
          simp only [hb] at h
          have hr : evalRhs m ro e mc (.app fn args) = .call d.body ce := by
            simp only [evalRhs, ha, hf, hb]
          have hcallee : Reaches m ro d.body ce mc y mc₁ := hc fn xs mc _ h d hf ce hb
          have run : ∀ k, MonoStepStar m ro (.running (.letBind x (.app fn args) body) e k mc)
              (.running body (e.bind x y) k mc₁) := fun k => by
            obtain ⟨r, e₂, hrun, hv⟩ := hcallee (.call x body e :: k)
            exact .step (.letCall hr) (stepStar_trans m ro hrun (.step (.retFrame hv) (.refl _)))
          cases o with
          | done v mc' =>
            intro k
            obtain ⟨r, e₂, hrun, hv⟩ := hrest k
            exact ⟨r, e₂, stepStar_trans m ro (run k) hrun, hv⟩
          | refused c mc' =>
            intro k
            obtain ⟨x', sym, args', body', e₂, k', mc₂, hrun, ht⟩ := hrest k
            exact ⟨x', sym, args', body', e₂, k', mc₂, stepStar_trans m ro (run k) hrun, ht⟩

/-- One `letBind` that is refused. -/
theorem rhs_refused (call : Calls) (hc : OracleOk m ro call) (x : MonoVar) (rhs : MonoRhs)
    (body : MonoCode) (e : MonoEnv) (l : Vars) (hA : Agrees e l) (c : UInt64) (mc mc₁ : MonoMach)
    (h : denoteRhsR m ro call l rhs mc = some (.refused c mc₁)) : Refuses m ro (.letBind x rhs body) e mc c := by
  have plain : ∀ r : MonoRhs, (match evalRhs m ro e mc r with
      | .val z mc₂ => some (Out.done z mc₂)
      | _ => none) ≠ some (.refused c mc₁) := by
    intro r h'
    split at h' <;> cases h'
  cases rhs with
  | atom a => simp only [denoteRhsR, evalRhs_env m ro hA] at h; exact (plain _ h).elim
  | ctor tag args => simp only [denoteRhsR, evalRhs_env m ro hA] at h; exact (plain _ h).elim
  | proj i src => simp only [denoteRhsR, evalRhs_env m ro hA] at h; exact (plain _ h).elim
  | externCall sym args =>
    simp only [denoteRhsR, evalRhs_env m ro hA] at h
    split at h
    · cases h
    · rename_i xs ha
      split at h
      · rename_i c' mc' hr
        intro k
        exact ⟨x, sym, args, body, e, k, mc, .refl _, refusal_trap m ro hA ha hr, xs, _, (atoms_eq hA args).trans ha, by
          simp only [Option.some.injEq, Out.refused.injEq] at h
          exact h.1 ▸ hr⟩
      · exact (plain _ h).elim
  | app fn args =>
    simp only [denoteRhsR] at h
    cases ha' : atoms l args with
    | none => simp [ha'] at h
    | some xs =>
      have ha : evalAtoms e args = some xs := (atoms_eq hA args).trans ha'
      simp only [ha', applyFnR] at h
      cases hf : findDecl m fn with
      | none =>
        simp only [hf] at h
        split at h <;> cases h
      | some d =>
        simp only [hf] at h
        cases hb : bindAll MonoEnv.empty d.params xs with
        | none => simp [hb] at h
        | some ce =>
          simp only [hb] at h
          have hr : evalRhs m ro e mc (.app fn args) = .call d.body ce := by
            simp only [evalRhs, ha, hf, hb]
          have hcallee : Refuses m ro d.body ce mc c := hc fn xs mc _ h d hf ce hb
          intro k
          obtain ⟨x', sym, args', body', e₂, k', mc₂, hrun, ht⟩ := hcallee (.call x body e :: k)
          exact ⟨x', sym, args', body', e₂, k', mc₂, .step (.letCall hr) hrun, ht⟩

mutual
theorem denote_reaches (call : Calls) (hc : OracleOk m ro call) :
    ∀ (code : MonoCode) (e : MonoEnv) (l : Vars) (J : Jps), Agrees e l → JpOk m ro e J →
      ∀ mc o, denoteR m ro call code l J mc = some o → Gets m ro code e mc o
  | .letBind x rhs body, e, l, J, hA, hJ, mc, o, h => by
    simp only [denoteR, R.bind] at h
    cases hr : denoteRhsR m ro call l rhs mc with
    | none => simp [hr] at h
    | some p =>
      cases p with
      | done y mc₁ =>
        simp only [hr] at h
        have hrest := denote_reaches call hc body (e.bind x y) _ J (hA.bind x y)
          (JpOk.congr m ro (e := e) (by rfl) hJ) mc₁ o h
        exact rhs_done m ro call hc x rhs body e l hA y mc mc₁ o hr hrest
      | refused c mc₁ =>
        simp only [hr, Option.some.injEq] at h
        subst h
        exact rhs_refused m ro call hc x rhs body e l hA c mc mc₁ hr
  | .jp j ps jb body, e, l, J, hA, hJ, mc, o, h => by
    simp only [denoteR] at h
    refine Gets.step m ro (fun _ => .jpDef) ?_
    refine denote_reaches call hc body (e.bindJp j ps jb) l _ hA ?_ mc o h
    intro j' f hf
    simp only [lookupJ] at hf
    cases hjj : j == j' with
    | true =>
      simp only [hjj, ite_eq_left, Option.some.injEq] at hf
      refine ⟨⟨ps, jb, e.vars, e.jps⟩, by simp [MonoEnv.findJp, MonoEnv.bindJp, hjj], ?_⟩
      intro args mc₀ o₀ hrun
      subst hf
      cases hb : bindL l ps args with
      | none => simp [hb] at hrun
      | some l' =>
        simp only [hb] at hrun
        obtain ⟨e', he', hA', hj'⟩ := bindAll_agrees ps args ⟨e.vars, e.jps⟩ l l' hA hb
        exact ⟨e', he', denote_reaches call hc jb e' l' J hA' (JpOk.congr m ro (e := e) hj' hJ) mc₀ o₀ hrun⟩
    | false =>
      simp only [hjj, Bool.false_eq_true, ite_false] at hf
      obtain ⟨jp, hjp, hs⟩ := hJ j' f hf
      refine ⟨jp, ?_, hs⟩
      unfold MonoEnv.findJp at hjp ⊢
      simp only [MonoEnv.bindJp, List.find?_cons, hjj]
      exact hjp
  | .jmp j args, e, l, J, hA, hJ, mc, o, h => by
    simp only [denoteR] at h
    cases hf : lookupJ J j with
    | none => simp [hf] at h
    | some f =>
      cases ha : atoms l args with
      | none => simp [hf, ha] at h
      | some xs =>
        simp only [hf, ha] at h
        obtain ⟨jp, hjp, hs⟩ := hJ j f hf
        obtain ⟨e', hb, hr⟩ := hs xs mc o h
        refine Gets.step m ro (fun _ => .jmp (e' := e') (b := jp.body) ?_) hr
        simp [jmpTarget, hjp, (atoms_eq hA args).trans ha, hb]
  | .cases sc alts dflt, e, l, J, hA, hJ, mc, o, h => by
    simp only [denoteR] at h
    cases hx : look l sc with
    | none => simp [hx] at h
    | some x =>
      simp only [hx] at h
      obtain ⟨e', b, hsel, hr⟩ := denoteAlts_reaches call hc x dflt
        (denoteDflt m ro call dflt l J) alts e l J hA hJ
        (fun mc o hd => denoteDflt_reaches call hc dflt e l J hA hJ mc o hd) mc o h
      refine Gets.step m ro (fun _ => .casesTake (e' := e') (b := b) ?_) hr
      simp [casesTarget, show e.vars sc = some x from (congrFun hA sc).trans hx, hsel]
  | .ret x, e, l, J, hA, _, mc, o, h => by
    simp only [denoteR] at h
    cases hx : look l x with
    | none => simp [hx] at h
    | some y =>
      simp only [hx, Option.some.injEq] at h
      subst h
      intro k
      exact ⟨x, e, .refl _, (congrFun hA x).trans hx⟩
  | .unreach, _, _, _, _, _, _, _, h => by simp [denoteR] at h

theorem denoteAlts_reaches (call : Calls) (hc : OracleOk m ro call) (x : MonoVal)
    (dflt : Option MonoCode) (dfltM : R) :
    ∀ (alts : List (Nat × List MonoVar × MonoCode)) (e : MonoEnv) (l : Vars) (J : Jps),
      Agrees e l → JpOk m ro e J →
      (∀ mc o, dfltM mc = some o → ∃ b, dflt = some b ∧ Gets m ro b e mc o) →
      ∀ mc o, denoteAlts m ro call (scrutinee x) dfltM alts l J mc = some o →
        ∃ e' b, selectAlt e alts dflt x = some (e', b) ∧ Gets m ro b e' mc o
  | [], e, l, J, _, _, hd, mc, o, h => by
    simp only [denoteAlts] at h
    obtain ⟨b, hb, hr⟩ := hd mc o h
    refine ⟨e, b, ?_, hr⟩
    cases x <;> simp [selectAlt, hb]
  | (tag, ps, body) :: rest, e, l, J, hA, hJ, hd, mc, o, h => by
    have ih := denoteAlts_reaches call hc x dflt dfltM rest e l J hA hJ hd mc o
    have arm : ∀ fs, (match bindL l ps fs with
        | some l' => denoteR m ro call body l' J mc
        | none => none) = some o →
        ∃ e', bindAll e ps fs = some e' ∧ Gets m ro body e' mc o := by
      intro fs h'
      cases hb : bindL l ps fs with
      | none => simp [hb] at h'
      | some l' =>
        simp only [hb] at h'
        obtain ⟨e', he', hA', hj'⟩ := bindAll_agrees ps fs e l l' hA hb
        exact ⟨e', he', denote_reaches call hc body e' l' J hA' (JpOk.congr m ro hj' hJ) mc o h'⟩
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

theorem denoteDflt_reaches (call : Calls) (hc : OracleOk m ro call) :
    ∀ (dflt : Option MonoCode) (e : MonoEnv) (l : Vars) (J : Jps), Agrees e l → JpOk m ro e J →
      ∀ mc o, denoteDflt m ro call dflt l J mc = some o → ∃ b, dflt = some b ∧ Gets m ro b e mc o
  | none, _, _, _, _, _, _, _, h => by simp [denoteDflt] at h
  | some b, e, l, J, hA, hJ, mc, o, h => by
    simp only [denoteDflt] at h
    exact ⟨b, rfl, denote_reaches call hc b e l J hA hJ mc o h⟩
end

theorem rhs_ctor (m : MonoProgram) (ro : MonoRodata) (call : Calls) (l : Vars) (tag : Nat)
    (args : List MonoAtom) : denoteRhs m ro call l (.ctor tag args) = fun mc =>
      match atoms l args with
      | some xs => some (.ctor tag xs, mc)
      | none => none := by
  funext mc
  have h : evalAtoms ⟨look l, []⟩ args = atoms l args := atoms_eq (e := ⟨look l, []⟩) (l := l) rfl args
  simp only [denoteRhs, denoteRhsR, R.out, evalRhs, h]
  cases atoms l args <;> rfl

/-! ## A `let`, read through the erasure -/

section Let

variable {m : MonoProgram} {ro : MonoRodata} {call : Calls} {v : MonoVar} {rhs : MonoRhs}
  {body : MonoCode} {l : Vars} {J : Jps}

/-- A `let` that goes on: its right side does not refuse, or the body passes its error on. -/
theorem denote_let {x : M} (hr : denoteRhs m ro call l rhs = x)
    (herr : ∀ mc c mc', x mc = some (.ctor 1 [.scalar c, .erased], mc') →
      denote m ro call body ((v, .ctor 1 [.scalar c, .erased]) :: l) J mc'
        = some (.ctor 1 [.scalar c, .erased], mc')) :
    denote m ro call (.letBind v rhs body) l J
      = M.bind x fun y => denote m ro call body ((v, y) :: l) J := by
  funext mc
  subst hr
  unfold denote denoteRhs M.bind R.out
  simp only [denoteR, R.bind]
  cases h : denoteRhsR m ro call l rhs mc with
  | none => rfl
  | some o =>
    cases o with
    | done y mc' => rfl
    | refused c mc' =>
      refine (herr mc c mc' ?_).symm
      simp only [denoteRhs, R.out, h, Option.map_some, Out.erase]

/-- A `let` of a value that is not an error. -/
theorem denote_let_val {x : M} (hr : denoteRhs m ro call l rhs = x)
    (hv : ∀ mc c mc', x mc ≠ some (.ctor 1 [.scalar c, .erased], mc')) :
    denote m ro call (.letBind v rhs body) l J
      = M.bind x fun y => denote m ro call body ((v, y) :: l) J :=
  denote_let hr fun mc c mc' h => (hv mc c mc' h).elim

/-- A `let` of a constructor or of an atom, which is never refused. -/
theorem denote_let_done {x : M} (hr : denoteRhsR m ro call l rhs = R.ofM x) :
    denote m ro call (.letBind v rhs body) l J
      = M.bind x fun y => denote m ro call body ((v, y) :: l) J := by
  funext mc
  unfold denote M.bind R.out
  simp only [denoteR, R.bind, hr, R.ofM]
  cases x mc <;> rfl

/-- A `let` of an action that does not fail. -/
theorem denote_let_total {α : Type} {enc : α → MonoVal} {act : SolanaM α}
    (hr : denoteRhs m ro call l rhs = liftStep enc act) (ht : ∀ s, ∃ a s', act s = .ok a s') :
    denote m ro call (.letBind v rhs body) l J
      = M.bind (liftStep enc act) fun y => denote m ro call body ((v, y) :: l) J :=
  denote_let_val hr fun mc c mc' h => by
    obtain ⟨a, s, e⟩ := ht (SvmState.ofMemMeta mc.mem mc.host)
    simp only [liftStep, e] at h
    cases h

/-- `denote_let_val` at one state. -/
theorem denote_let_at {mc mc₁ : MonoMach} {y : MonoVal} (hr : denoteRhs m ro call l rhs mc = some (y, mc₁))
    (hy : ∀ c, y ≠ .ctor 1 [.scalar c, .erased]) :
    denote m ro call (.letBind v rhs body) l J mc = denote m ro call body ((v, y) :: l) J mc₁ := by
  unfold denote R.out
  unfold denoteRhs R.out at hr
  simp only [denoteR, R.bind]
  cases h : denoteRhsR m ro call l rhs mc with
  | none => simp [h] at hr
  | some o =>
    cases o with
    | done z mc' =>
      simp only [h, Option.map_some, Out.erase, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      rfl
    | refused c mc' =>
      simp only [h, Option.map_some, Out.erase, Option.some.injEq, Prod.mk.injEq] at hr
      exact absurd hr.1.symm (hy c)

theorem rhsR_ctor (tag : Nat) (args : List MonoAtom) :
    denoteRhsR m ro call l (.ctor tag args) = R.ofM fun mc =>
      match atoms l args with
      | some xs => some (.ctor tag xs, mc)
      | none => none := by
  funext mc
  have h : evalAtoms ⟨look l, []⟩ args = atoms l args := atoms_eq (e := ⟨look l, []⟩) (l := l) rfl args
  simp only [denoteRhsR, R.ofM, evalRhs, h]
  cases atoms l args <;> rfl

theorem rhsR_lit (c : MonoLit) :
    denoteRhsR m ro call l (.atom (.lit c)) = R.ofM fun mc => some (litVal c, mc) := rfl

theorem rhsR_erased : denoteRhsR m ro call l (.atom .erased) = R.ofM fun mc => some (.erased, mc) := rfl

end Let

/-! ## Programs without a refusing syscall -/

mutual
/-- No syscall of `refusalSyms`. -/
def noRefusalCode : MonoCode → Bool
  | .letBind _ rhs body =>
    (match rhs with
      | .externCall sym _ => !refusalSyms.contains sym
      | _ => true) && noRefusalCode body
  | .jp _ _ jb body => noRefusalCode jb && noRefusalCode body
  | .cases _ alts dflt => noRefusalAlts alts && noRefusalDflt dflt
  | _ => true

def noRefusalAlts : List (Nat × List MonoVar × MonoCode) → Bool
  | [] => true
  | (_, _, b) :: rest => noRefusalCode b && noRefusalAlts rest

def noRefusalDflt : Option MonoCode → Bool
  | none => true
  | some b => noRefusalCode b
end

def noRefusal (m : MonoProgram) : Bool := m.decls.all fun d => noRefusalCode d.body

def NeverRefused (x : R) : Prop := ∀ mc c mc', x mc ≠ some (.refused c mc')

theorem refusal_other {sym : String} {xs : List MonoVal} {mc : MonoMach} (h : refusalSyms.contains sym = false) :
    refusal sym xs mc = none :=
  ite_eq_left h

theorem never_rhs (m : MonoProgram) (ro : MonoRodata) (call : Calls) (hc : ∀ n args, NeverRefused (call n args))
    (l : Vars) (rhs : MonoRhs)
    (h : (match rhs with
      | .externCall sym _ => !refusalSyms.contains sym
      | _ => true) = true) : NeverRefused (denoteRhsR m ro call l rhs) := by
  have plain : ∀ (r : MonoRhs) (mc : MonoMach) (c : UInt64) (mc' : MonoMach),
      (match evalRhs m ro ⟨look l, []⟩ mc r with
        | .val z mc₂ => some (Out.done z mc₂)
        | _ => none) ≠ some (.refused c mc') := by
    intro r mc c mc' h'
    split at h' <;> cases h'
  intro mc c mc' h'
  cases rhs with
  | atom a => exact plain _ mc c mc' h'
  | ctor tag args => exact plain _ mc c mc' h'
  | proj i src => exact plain _ mc c mc' h'
  | externCall sym args =>
    have hs : refusalSyms.contains sym = false := by simpa using h
    simp only [denoteRhsR] at h'
    split at h'
    · cases h'
    · simp only [refusal_other hs] at h'
      exact plain _ mc c mc' h'
  | app fn args =>
    simp only [denoteRhsR] at h'
    split at h'
    · unfold applyFnR at h'
      split at h'
      · split at h'
        · exact hc _ _ mc c mc' h'
        · cases h'
      · split at h' <;> cases h'
    · cases h'

mutual
theorem never_code (m : MonoProgram) (ro : MonoRodata) (call : Calls) (hc : ∀ n args, NeverRefused (call n args)) :
    ∀ (code : MonoCode) (l : Vars) (J : Jps), noRefusalCode code = true →
      (∀ j f, lookupJ J j = some f → ∀ args, NeverRefused (f args)) → NeverRefused (denoteR m ro call code l J)
  | .letBind x rhs body, l, J, h, hJ => by
    simp only [noRefusalCode, Bool.and_eq_true] at h
    intro mc c mc' h'
    simp only [denoteR, R.bind] at h'
    split at h'
    · exact never_code m ro call hc body _ J h.2 hJ _ c mc' h'
    · rename_i hr
      exact never_rhs m ro call hc l rhs h.1 mc _ _ hr
    · cases h'
  | .jp j ps jb body, l, J, h, hJ => by
    simp only [noRefusalCode, Bool.and_eq_true] at h
    intro mc c mc' h'
    simp only [denoteR] at h'
    refine never_code m ro call hc body l _ h.2 (fun j' f hf args => ?_) mc c mc' h'
    simp only [lookupJ] at hf
    split at hf
    · cases hf
      intro mc₀ c₀ mc₀' h₀
      dsimp only at h₀
      split at h₀
      · exact never_code m ro call hc jb _ J h.1 hJ _ _ _ h₀
      · cases h₀
    · exact hJ j' f hf args
  | .jmp j args, l, J, _, hJ => by
    intro mc c mc' h'
    simp only [denoteR] at h'
    split at h'
    · rename_i f xs hf _
      exact hJ j f hf xs _ _ _ h'
    · cases h'
  | .cases sc alts dflt, l, J, h, hJ => by
    simp only [noRefusalCode, Bool.and_eq_true] at h
    intro mc c mc' h'
    simp only [denoteR] at h'
    split at h'
    · exact never_alts m ro call hc _ _ alts l J h.1 hJ (never_dflt m ro call hc dflt l J h.2 hJ) mc c mc' h'
    · cases h'
  | .ret x, l, J, _, _ => by
    intro mc c mc' h'
    simp only [denoteR] at h'
    split at h' <;> cases h'
  | .unreach, _, _, _, _ => by
    intro mc c mc' h'
    simp [denoteR] at h'

theorem never_alts (m : MonoProgram) (ro : MonoRodata) (call : Calls) (hc : ∀ n args, NeverRefused (call n args))
    (sc : Option (Nat × List MonoVal)) (dflt : R) :
    ∀ (alts : List (Nat × List MonoVar × MonoCode)) (l : Vars) (J : Jps), noRefusalAlts alts = true →
      (∀ j f, lookupJ J j = some f → ∀ args, NeverRefused (f args)) → NeverRefused dflt →
      NeverRefused (denoteAlts m ro call sc dflt alts l J)
  | [], l, J, _, _, hd => by simpa [denoteAlts] using hd
  | (tag, ps, b) :: rest, l, J, h, hJ, hd => by
    simp only [noRefusalAlts, Bool.and_eq_true] at h
    intro mc c mc' h'
    have ih := never_alts m ro call hc sc dflt rest l J h.2 hJ hd mc c mc'
    simp only [denoteAlts] at h'
    split at h'
    · split at h'
      · split at h'
        · exact never_code m ro call hc b _ J h.1 hJ _ _ _ h'
        · cases h'
      · exact ih h'
    · exact ih h'

theorem never_dflt (m : MonoProgram) (ro : MonoRodata) (call : Calls) (hc : ∀ n args, NeverRefused (call n args)) :
    ∀ (dflt : Option MonoCode) (l : Vars) (J : Jps), noRefusalDflt dflt = true →
      (∀ j f, lookupJ J j = some f → ∀ args, NeverRefused (f args)) → NeverRefused (denoteDflt m ro call dflt l J)
  | none, _, _, _, _ => by
    intro mc c mc' h'
    simp [denoteDflt] at h'
  | some b, l, J, h, hJ => by
    simp only [noRefusalDflt] at h
    intro mc c mc' h'
    simp only [denoteDflt] at h'
    exact never_code m ro call hc b l J h hJ mc c mc' h'
end

/-! ## Calls that go down -/

/-- Restrict a table to the calls that go down in the measure. -/
def below (T : Table) (μ : Lean.Name → List MonoVal → Nat) (bound : Nat) : Table :=
  fun n args mc => if μ n args < bound then T n args mc else none

/-- The calls of the lowered code, built from a table: a declaration's body, run with the calls
    that go down. -/
def oracle (T : Table) (μ : Lean.Name → List MonoVal → Nat) (bound : Nat) : Calls :=
  fun n args mc =>
    if _h : μ n args < bound then
      match T n args mc with
      | none => none
      | some r =>
        match findDecl m n with
        | none => some (.done r.1 r.2)
        | some d =>
          match bindL [] d.params args with
          | none => some (.done r.1 r.2)
          | some l => denoteR m ro (oracle T μ (μ n args)) d.body l [] mc
    else none
  termination_by bound
  decreasing_by exact _h

theorem bindL_of_bindAll : ∀ (ps : List MonoVar) (xs : List MonoVal) (e₀ e₁ : MonoEnv) (l₀ : Vars),
    Agrees e₀ l₀ → bindAll e₀ ps xs = some e₁ → ∃ l, bindL l₀ ps xs = some l ∧ Agrees e₁ l
  | [], [], _, _, l₀, hA, hb => by cases hb; exact ⟨l₀, rfl, hA⟩
  | [], _ :: _, _, _, _, _, hb => by cases hb
  | _ :: _, [], _, _, _, _, hb => by cases hb
  | p :: ps, x :: xs, _, e₁, _, hA, hb => bindL_of_bindAll ps xs _ e₁ _ (hA.bind p x) hb

/-- Every answer of the table is what the machine does. -/
def CallsOk (T : Table) : Prop :=
  ∀ n args mc r, T n args mc = some r →
    ∀ d, findDecl m n = some d → ∀ e, bindAll MonoEnv.empty d.params args = some e →
      ∃ o, o.erase = r ∧ Gets m ro d.body e mc o ∧ (noRefusal m = true → ∀ c mc', o ≠ .refused c mc')

/-- The theorem a program uses: one equation per declaration, and calls that go down. -/
theorem sound (T : Table) (μ : Lean.Name → List MonoVal → Nat)
    (hT : ∀ n d args l mc r (call : Calls), (∀ n' args', (call n' args').out = below T μ (μ n args) n' args') →
      findDecl m n = some d → bindL [] d.params args = some l → T n args mc = some r →
      denote m ro call d.body l [] mc = some r) :
    CallsOk m ro T := by
  have key : ∀ k, (∀ n args, (oracle m ro T μ k n args).out = below T μ k n args) ∧
      OracleOk m ro (oracle m ro T μ k) ∧
      (noRefusal m = true → ∀ n args, NeverRefused (oracle m ro T μ k n args)) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      refine ⟨?_, ?_, ?_⟩
      · intro n args
        funext mc
        unfold R.out below
        rw [oracle]
        by_cases h : μ n args < k
        · simp only [h, dite_true, ite_true]
          cases hr : T n args mc with
          | none => rfl
          | some r =>
            simp only []
            cases hd : findDecl m n with
            | none => rfl
            | some d =>
              simp only []
              cases hl : bindL [] d.params args with
              | none => rfl
              | some l => exact hT n d args l mc r _ (ih _ h).1 hd hl hr
        · simp only [h, dite_false, ite_false, Option.map_none]
      · intro n args mc o ho d hd e he
        rw [oracle] at ho
        by_cases h : μ n args < k
        · simp only [h, dite_true] at ho
          cases hr : T n args mc with
          | none => simp [hr] at ho
          | some r =>
            obtain ⟨l, hl, hA⟩ := bindL_of_bindAll d.params args MonoEnv.empty e [] rfl he
            simp only [hr, hd, hl] at ho
            exact denote_reaches m ro _ (ih _ h).2.1 d.body e l [] hA (fun j f hf => by cases hf) mc o ho
        · simp only [h, dite_false] at ho
          cases ho
      · intro hn n args mc c mc' ho
        rw [oracle] at ho
        split at ho
        · rename_i h
          split at ho
          · cases ho
          · split at ho
            · cases ho
            · rename_i d hd
              split at ho
              · cases ho
              · have hdn : noRefusalCode d.body = true :=
                  List.all_eq_true.mp hn d (List.mem_of_find?_eq_some hd)
                exact never_code m ro _ ((ih _ h).2.2 hn) d.body _ [] hdn (fun j f hf => by cases hf) mc c mc' ho
        · cases ho
  intro n args mc r hr d hd e he
  have h := key (μ n args + 1)
  have ho : (oracle m ro T μ (μ n args + 1) n args mc).map Out.erase = some r := by
    have := congrFun (h.1 n args) mc
    simpa [R.out, below, hr] using this
  obtain ⟨o, ho, hoe⟩ := Option.map_eq_some_iff.mp ho
  refine ⟨o, hoe, h.2.1 n args mc o ho d hd e he, fun hn c mc' hr => ?_⟩
  exact h.2.2 hn n args mc c mc' (by rw [ho, hr])

/-! ## The entry -/

/-- Some run of the source reaches a syscall that refuses with the code `c`. -/
def SourceRefusesWith (m : MonoProgram) (ro : MonoRodata) (x : Input) (c : UInt64) : Prop :=
  ∃ v sym args body e k mc,
    MonoStepStar m ro (MonoState.init m x) (.running (.letBind v (.externCall sym args) body) e k mc) ∧
    evalRhs m ro e mc (.externCall sym args) = .trap ∧
    ∃ xs s, evalAtoms e args = some xs ∧ refusal sym xs mc = some (c, s)

theorem SourceRefusesWith.refuses {m : MonoProgram} {ro : MonoRodata} {x : Input} {c : UInt64}
    (h : SourceRefusesWith m ro x c) : SourceRefuses m ro x :=
  let ⟨v, sym, args, body, e, k, mc, reach, trap, _⟩ := h
  ⟨v, sym, args, body, e, k, mc, reach, trap⟩

/-- A source run is a halting run of the lowered code, or that run is refused, with the code the source
answers. -/
theorem entry_runs_code (m : MonoProgram) (ro : MonoRodata) (T : Table) (hc : CallsOk m ro T)
    (f : Entrypoint) (param : MonoVar) (body : MonoCode)
    (hd : findDecl m m.entry = some ⟨m.entry, [param], body⟩)
    (P : Input → SvmState → Prop) (hPtr : ∀ x s, P x s → x.ptr = ACC_MEM_LO)
    (hT : ∀ mc, ∃ enc, T m.entry [.scalar ACC_MEM_LO] mc = liftStep enc (f ACC_MEM_LO) mc)
    (x : Input) (s : SvmState) (hIn : InputRep x s) (hP : P x s) (code : UInt64) (s' : SvmState)
    (hRun : SolanaM.runEntry (f x.ptr) s = (code, s')) :
    (∃ y, MonoHalts m ro x y ∧ OutputRep x y code s') ∨
      (code ≠ 0 ∧ (∃ c s₁, f ACC_MEM_LO s = .err c s₁ ∧ SourceRefusesWith m ro x c) ∧ noRefusal m ≠ true) := by
  have hbind : bindAll MonoEnv.empty [param] [.scalar ACC_MEM_LO]
      = some (MonoEnv.empty.bind param (.scalar ACC_MEM_LO)) := rfl
  have hx := hPtr x s hP
  have hinit : MonoState.init m x = .running body (MonoEnv.empty.bind param (.scalar ACC_MEM_LO)) []
      ⟨x.initMem, x.hostState⟩ := by
    rw [← hx]
    unfold MonoState.init
    rw [hd]
    rfl
  have hs : SvmState.ofMemMeta x.initMem x.hostState = s := by
    rw [hIn.1, hIn.2]
    exact SvmState.ofMemMeta_toMeta s
  obtain ⟨enc, hT⟩ := hT ⟨x.initMem, x.hostState⟩
  have finish : ∀ v mc' y, liftStep enc (f ACC_MEM_LO) ⟨x.initMem, x.hostState⟩
      = some (v, mc') → entryCode v = some y.retCode → y.finalMem = mc'.mem → y.finalHost = mc'.host →
      MonoHalts m ro x y ∨
        (∃ c s₁, f ACC_MEM_LO s = .err c s₁ ∧ SourceRefusesWith m ro x c ∧ noRefusal m ≠ true) := by
    intro v mc' y h hv hm hh
    obtain ⟨o, ho, hg, hn⟩ := hc m.entry [.scalar ACC_MEM_LO] _ _ (hT.trans h) _ hd _ hbind
    cases o with
    | done v₀ mc₀ =>
      cases ho
      obtain ⟨r, e', hrun, hr⟩ := hg []
      refine Or.inl ?_
      unfold MonoHalts
      rw [hinit]
      refine stepStar_trans m ro hrun (.step ?_ (.refl _))
      obtain ⟨c, mem, host⟩ := y
      obtain ⟨mcm, mch⟩ := mc'
      cases hm
      cases hh
      exact .retTop (by rw [hr]; exact hv)
    | refused c₀ mc₀ =>
      obtain ⟨y', sym, args, b, e', k', mc₂, hrun, htrap⟩ := hg []
      cases ho
      unfold liftStep at h
      rw [hs] at h
      cases hf : f ACC_MEM_LO s with
      | ok u s₁ => simp [hf] at h
      | err c s₁ =>
        have same : c₀ = c := by
          simp only [hf, Option.some.injEq, Prod.mk.injEq, MonoVal.ctor.injEq, List.cons.injEq,
            MonoVal.scalar.injEq] at h
          first
            | exact h.1.2.1.symm
            | exact h.1.2.1
            | (trace_state; done)
        refine Or.inr ⟨c, s₁, rfl, ⟨y', sym, args, b, e', k', mc₂, ?_, same ▸ htrap⟩, fun h => hn h _ _ rfl⟩
        rw [hinit]
        exact hrun
  rw [hx] at hRun
  unfold SolanaM.runEntry at hRun
  cases h : f ACC_MEM_LO s with
  | ok u s₁ =>
    rw [h] at hRun
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hRun
    rcases finish (.ctor 0 [enc (), .erased]) ⟨s₁.mem, s₁.toMeta⟩ ⟨0, s₁.mem, s₁.toMeta⟩
        (by simp only [liftStep, hs, h]) rfl rfl rfl with halts | ⟨c, s₂, hf, _⟩
    · exact Or.inl ⟨_, halts, OutputRep.of_exact rfl rfl rfl⟩
    · cases h.symm.trans hf
  | err c s₁ =>
    rw [h] at hRun
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hRun
    rcases finish (.ctor 1 [.scalar c, .erased]) ⟨s₁.mem, s₁.toMeta⟩
        ⟨if c == 0 then Err.customBase else c, s₁.mem, s₁.toMeta⟩
        (by simp only [liftStep, hs, h]) rfl rfl rfl with halts | ⟨c₁, s₂, hf, refused, answers⟩
    · exact Or.inl ⟨_, halts, OutputRep.of_exact rfl rfl rfl⟩
    · refine Or.inr ⟨?_, ⟨c₁, s₂, h.symm.trans hf, refused⟩, answers⟩
      split
      · decide
      · rename_i hc
        intro h0
        exact hc (beq_iff_eq.mpr h0)

/-- A source run is a halting run of the lowered code, or that run is refused. -/
theorem entry_runs (m : MonoProgram) (ro : MonoRodata) (T : Table) (hc : CallsOk m ro T)
    (f : Entrypoint) (param : MonoVar) (body : MonoCode)
    (hd : findDecl m m.entry = some ⟨m.entry, [param], body⟩)
    (P : Input → SvmState → Prop) (hPtr : ∀ x s, P x s → x.ptr = ACC_MEM_LO)
    (hT : ∀ mc, ∃ enc, T m.entry [.scalar ACC_MEM_LO] mc = liftStep enc (f ACC_MEM_LO) mc)
    (x : Input) (s : SvmState) (hIn : InputRep x s) (hP : P x s) (code : UInt64) (s' : SvmState)
    (hRun : SolanaM.runEntry (f x.ptr) s = (code, s')) :
    (∃ y, MonoHalts m ro x y ∧ OutputRep x y code s') ∨
      (code ≠ 0 ∧ SourceRefuses m ro x ∧ noRefusal m ≠ true) :=
  (entry_runs_code m ro T hc f param body hd P hPtr hT x s hIn hP code s' hRun).imp_right
    fun ⟨nz, ⟨_, _, _, refused⟩, answers⟩ => ⟨nz, refused.refuses, answers⟩

/-- Two actions that are the same once their results are dropped end in the same way. -/
theorem lift_dropped {α : Type} {enc : α → MonoVal} {g : SolanaM α} {f : SolanaM Unit}
    (h : (g >>= fun _ => SolanaM.pure ()) = (f >>= fun _ => SolanaM.pure ())) (mc : MonoMach) :
    ∃ enc', liftStep enc g mc = liftStep enc' f mc := by
  have hs := congrFun h (SvmState.ofMemMeta mc.mem mc.host)
  change SolanaM.bind _ _ _ = SolanaM.bind _ _ _ at hs
  simp only [SolanaM.bind] at hs
  unfold liftStep
  cases hg : g (SvmState.ofMemMeta mc.mem mc.host) <;> cases hf : f (SvmState.ofMemMeta mc.mem mc.host) <;>
    rw [hg, hf] at hs <;> cases hs
  · exact ⟨fun _ => enc _, rfl⟩
  · exact ⟨fun _ => .erased, rfl⟩

/-- From the entry's equation to what the certificate asks of the source. -/
theorem sourceCorrespondenceOrRefuses (m : MonoProgram) (ro : MonoRodata) (T : Table) (hc : CallsOk m ro T)
    (f : Entrypoint) (param : MonoVar) (body : MonoCode)
    (hd : findDecl m m.entry = some ⟨m.entry, [param], body⟩)
    (P : Input → SvmState → Prop) (hPtr : ∀ x s, P x s → x.ptr = ACC_MEM_LO)
    (hT : ∀ mc, ∃ enc, T m.entry [.scalar ACC_MEM_LO] mc = liftStep enc (f ACC_MEM_LO) mc) :
    SourceCorrespondenceOrRefusesOn P f m ro := by
  intro x s hIn hP code s' hRun
  rcases entry_runs m ro T hc f param body hd P hPtr hT x s hIn hP code s' hRun with h | ⟨h, r, _⟩
  · exact Or.inl h
  · exact Or.inr ⟨h, r⟩

/-- Every source run is a halting run of the lowered code, or ends in an error of the entry at which that run is
refused with its code. -/
def CorrespondenceWithCodeOn (P : Input → SvmState → Prop) (f : Entrypoint) (m : MonoProgram) (ro : MonoRodata) :
    Prop :=
  ∀ (x : Input) (s : SvmState), InputRep x s → P x s → ∀ (code : UInt64) (s' : SvmState),
    SolanaM.runEntry (f x.ptr) s = (code, s') →
      (∃ y, MonoHalts m ro x y ∧ OutputRep x y code s') ∨
        (code ≠ 0 ∧ ∃ c s₁, f ACC_MEM_LO s = .err c s₁ ∧ SourceRefusesWith m ro x c)

theorem sourceCorrespondenceWithCode (m : MonoProgram) (ro : MonoRodata) (T : Table) (hc : CallsOk m ro T)
    (f : Entrypoint) (param : MonoVar) (body : MonoCode)
    (hd : findDecl m m.entry = some ⟨m.entry, [param], body⟩)
    (P : Input → SvmState → Prop) (hPtr : ∀ x s, P x s → x.ptr = ACC_MEM_LO)
    (hT : ∀ mc, ∃ enc, T m.entry [.scalar ACC_MEM_LO] mc = liftStep enc (f ACC_MEM_LO) mc) :
    CorrespondenceWithCodeOn P f m ro := by
  intro x s hIn hP code s' hRun
  exact (entry_runs_code m ro T hc f param body hd P hPtr hT x s hIn hP code s' hRun).imp_right
    fun ⟨nz, refused, _⟩ => ⟨nz, refused⟩

/-- Without a refusing syscall, every source run is a halting run of the lowered code. -/
theorem sourceCorrespondence (m : MonoProgram) (ro : MonoRodata) (T : Table) (hc : CallsOk m ro T)
    (f : Entrypoint) (param : MonoVar) (body : MonoCode)
    (hd : findDecl m m.entry = some ⟨m.entry, [param], body⟩)
    (P : Input → SvmState → Prop) (hPtr : ∀ x s, P x s → x.ptr = ACC_MEM_LO)
    (hT : ∀ mc, ∃ enc, T m.entry [.scalar ACC_MEM_LO] mc = liftStep enc (f ACC_MEM_LO) mc)
    (hn : noRefusal m = true) : SourceCorrespondenceOn P f m ro := by
  intro x s hIn hP code s' hRun
  rcases entry_runs m ro T hc f param body hd P hPtr hT x s hIn hP code s' hRun with h | ⟨_, _, h⟩
  · exact h
  · exact absurd hn h

end LeanSVM.Compiler.Meaning
