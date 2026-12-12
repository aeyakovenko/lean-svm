/-
  LeanSVM.Compiler.LowerExtract
  Reify monomorphic LCNF (`monoExt`, then `baseExt`) as a checked `MonoProgram`.
-/
import Lean
import LeanSVM.Compiler.LowerSource
import LeanSVM.Verify.Hygiene
namespace LeanSVM.Compiler.LowerExtract
open Lean Lean.Compiler.LCNF LeanSVM.Compiler.LowerSource
/-- LCNF declaration for `n`, preferring `monoExt` and falling back to `baseExt`. -/
def lookupMonoDecl? (env : Environment) (n : Name) : Option (Decl .pure) :=
  match getDeclCore? env monoExt n with
  | some d => some d
  | none => getDeclCore? env baseExt n
/-- `monoExt` wins: a hit there is the lookup result for every `baseExt` outcome. -/
theorem witness_monoExt_precedence (env : Environment) (n : Name) (d1 : Decl .pure)
    (hMono : getDeclCore? env monoExt n = some d1) :
    ∀ baseResult, getDeclCore? env baseExt n = baseResult →
      lookupMonoDecl? env n = some d1 := by
  intro _baseResult _hBase
  unfold lookupMonoDecl?
  rw [hMono]
/-- Constructor tag and number of erased type parameters, resolved from the source environment. -/
abbrev CtorLookup := Name → Option (Nat × Nat)
def ctorInfoFromEnv (env : Environment) : CtorLookup := fun n =>
  match env.find? n with
  | some (.ctorInfo ci) => some (ci.cidx, ci.numParams)
  | _ => none
abbrev VMap := List (FVarId × Nat)
abbrev CSt := Nat × VMap
private def bindFv (st : CSt) (fv : FVarId) : Nat × CSt :=
  (st.1, (st.1 + 1, (fv, st.1) :: st.2))
private def bindAll (st : CSt) : List FVarId → List Nat × CSt
  | [] => ([], st)
  | fv :: fvs =>
    let (v, st') := bindFv st fv
    let (vs, st'') := bindAll st' fvs
    (v :: vs, st'')
private def varAt (m : VMap) (fv : FVarId) : Except String Nat :=
  match m.lookup fv with
  | some i => .ok i
  | none => .error "unbound variable"
private def lowerLit : LitValue → Except String MonoLit
  | .nat n => .ok (.nat n)
  | .uint8 v => .ok (.uint8 v)
  | .uint16 v => .ok (.uint16 v)
  | .uint32 v => .ok (.uint32 v)
  | .uint64 v => .ok (.uint64 v)
  | .usize _ => .error "usize literal is not a MonoLit"
  | .str _ => .error "string literal is not a MonoLit"
private def lowerAtom (m : VMap) : Arg .pure → Except String MonoAtom
  | .erased => .ok .erased
  | .type _ _ => .ok .erased
  | .fvar fv => return .var (← varAt m fv)
private def lowerRhs (ctorInfo? : CtorLookup) (m : VMap) : LetValue .pure → Except String MonoRhs
  | .lit v => return .atom (.lit (← lowerLit v))
  | .erased => .ok (.atom .erased)
  | .proj _ idx fv _ => return .proj idx (← varAt m fv)
  | .const fn _ args _ => do
    let monoArgs ← args.toList.mapM (lowerAtom m)
    match ctorInfo? fn with
    | some (cidx, numParams) => return .ctor cidx (monoArgs.drop numParams)
    | none => return .app fn monoArgs
  | .fvar fv args =>
    match args.toList with
    | [] => return .atom (.var (← varAt m fv))
    | _ => .error "dynamic free-variable application"
private def refsLet : LetValue .pure → List Name
  | .const n _ _ _ => [n]
  | .lit _ | .erased | .proj _ _ _ _ | .fvar _ _ => []
/-- Both syntax walks reject inputs deeper than this bound. -/
private def codeFuel : Nat := 4096
private def refsCode : Nat → Code .pure → Except String (List Name)
  | 0, _ => .error "reference traversal fuel exhausted"
  | fuel + 1, c =>
    match c with
    | .let decl k => return refsLet decl.value ++ (← refsCode fuel k)
    | .jp decl k | .fun decl k _ =>
      return (← refsCode fuel decl.value) ++ (← refsCode fuel k)
    | .cases cs => return (← cs.alts.toList.mapM fun a => refsCode fuel a.getCode).flatten
    | .jmp _ _ | .return _ | .unreach _ => .ok []
private def lowerAlts (ctorInfo? : CtorLookup)
    (lower : CSt → Code .pure → Except String MonoCode) (st : CSt) :
    List (Alt .pure) → Except String (List (Nat × List Nat × MonoCode) × Option MonoCode)
  | [] => .ok ([], none)
  | .default b :: rest => do
    let body ← lower st b
    let (alts, default?) ← lowerAlts ctorInfo? lower st rest
    if default?.isSome then throw "duplicate default alternative"
    else pure (alts, some body)
  | .alt ctorName params b _ :: rest => do
    let some (tag, _) := ctorInfo? ctorName
      | .error "unresolved constructor alternative"
    let (ps, stP) := bindAll st (params.toList.map (·.fvarId))
    let body ← lower stP b
    let (alts, default?) ← lowerAlts ctorInfo? lower st rest
    return ((tag, ps, body) :: alts, default?)
private def lowerCode (ctorInfo? : CtorLookup) : Nat → CSt → Code .pure → Except String MonoCode
  | 0, _, _ => .error "lowering fuel exhausted"
  | fuel + 1, st, c =>
    match c with
    | .return fv => return .ret (← varAt st.2 fv)
    | .unreach _ => .ok .unreach
    | .jmp fv args =>
      return .jmp (← varAt st.2 fv) (← args.toList.mapM (lowerAtom st.2))
    | .let decl k => do
      let (v, st') := bindFv st decl.fvarId
      return .letBind v (← lowerRhs ctorInfo? st.2 decl.value) (← lowerCode ctorInfo? fuel st' k)
    | .jp decl k => do
      let (j, stJ) := bindFv st decl.fvarId
      let pfs := decl.params.toList.map (·.fvarId)
      let (ps, stP) := bindAll (stJ.1, st.2) pfs
      return .jp j ps (← lowerCode ctorInfo? fuel stP decl.value)
        (← lowerCode ctorInfo? fuel (stP.1, stJ.2) k)
    | .fun _ _ _ => .error "local function is outside the mono source fragment"
    | .cases cs => do
      let (alts, default?) ← lowerAlts ctorInfo? (lowerCode ctorInfo? fuel) st cs.alts.toList
      return .cases (← varAt st.2 cs.discr) alts default?
private def lowerPayload (ctorInfo? : CtorLookup) (params : Array (Param .pure)) (c : Code .pure) :
    Except String (List MonoVar × MonoCode) :=
  let (ps, st) := bindAll (0, []) (params.toList.map (·.fvarId))
  match lowerCode ctorInfo? codeFuel st c with
  | .error msg => .error msg
  | .ok body => .ok (ps, body)
/-- Convert one `.code` declaration. An `.extern` body is rejected. -/
def toMonoDecl (ctorInfo? : CtorLookup) (src : Decl .pure) : Except String MonoDecl :=
  match src.value with
  | .extern _ => .error "extern body"
  | .code c =>
    match lowerPayload ctorInfo? src.params c with
    | .error msg => .error msg
    | .ok (ps, body) => .ok { name := src.name, params := ps, body := body }
private theorem toMonoDecl_name (ctorInfo? : CtorLookup) (src : Decl .pure) (d : MonoDecl)
    (h : toMonoDecl ctorInfo? src = .ok d) : d.name = src.name := by
  unfold toMonoDecl at h
  split at h
  · cases h
  · split at h
    · cases h
    · injection h with hEq
      rw [← hEq]
/-- `d` is the mono declaration produced from this LCNF declaration. -/
def declMatchesMono (env : Environment) (src : Decl .pure) (d : MonoDecl) : Prop :=
  src.name = d.name ∧ toMonoDecl (ctorInfoFromEnv env) src = .ok d
private theorem bound_of_ok (env : Environment) (n : Name) (src : Decl .pure)
    (d : MonoDecl) (hLook : lookupMonoDecl? env n = some src) (hEq : src.name = n)
    (hConv : toMonoDecl (ctorInfoFromEnv env) src = .ok d) :
    lookupMonoDecl? env d.name = some src ∧ declMatchesMono env src d := by
  have hName : d.name = src.name := toMonoDecl_name (ctorInfoFromEnv env) src d hConv
  refine ⟨?_, ⟨hName.symm, hConv⟩⟩
  rw [hName, hEq]
  exact hLook
private def closure (env : Environment) (fuel : Nat) (stack seen acc : List Name) :
    Except String (List Name) :=
  match fuel with
  | 0 => if stack.isEmpty then .ok acc.reverse else .error "fuel exhausted"
  | fuel + 1 =>
    match stack with
    | [] => .ok acc.reverse
    | n :: rest =>
      if seen.contains n then closure env fuel rest seen acc
      else
        match lookupMonoDecl? env n with
        | none => closure env fuel rest (n :: seen) acc
        | some src =>
          match src.value with
          | .extern _ => closure env fuel rest (n :: seen) acc
          | .code body => do
            let refs ← refsCode codeFuel body
            closure env fuel (refs ++ rest) (n :: seen) (n :: acc)
private def materialize (env : Environment) : List Name → Except String (List MonoDecl)
  | [] => .ok []
  | n :: ns =>
    match lookupMonoDecl? env n with
    | none => .error "missing referenced declaration"
    | some src =>
      if src.name == n then
        match toMonoDecl (ctorInfoFromEnv env) src with
        | .error msg => .error msg
        | .ok mono =>
          match materialize env ns with
          | .error msg => .error msg
          | .ok ds => .ok (mono :: ds)
      else .error "declaration name mismatch"
private theorem materialize_spec (env : Environment) :
    ∀ (names : List Name) (out : List MonoDecl),
      materialize env names = .ok out →
      ∀ d ∈ out, ∃ src, lookupMonoDecl? env d.name = some src ∧
        declMatchesMono env src d := by
  intro names
  induction names with
  | nil =>
    intro out h d hd
    unfold materialize at h
    injection h with hEq
    subst hEq
    cases hd
  | cons n ns ih =>
    intro out h d hd
    unfold materialize at h
    split at h
    · cases h
    · rename_i src hLook
      split at h
      · rename_i hEq
        simp only [beq_iff_eq] at hEq
        split at h
        · cases h
        · rename_i mono hConv
          split at h
          · cases h
          · expose_names
            injection h with hOut
            subst hOut
            cases List.mem_cons.mp hd with
            | inl hdEq =>
              subst hdEq
              rcases bound_of_ok env n src d hLook hEq hConv with ⟨hL, hM⟩
              exact ⟨src, hL, hM⟩
            | inr hmem =>
              exact ih ds heq d hmem
      · cases h
/-- Entry plus transitively referenced local `.code` declarations.
    Missing entries, `.extern` entries, and programs `checkMonoProgram` rejects
    return `.error`. `fuel` bounds the walk (default 256). -/
def extractMono (env : Environment) (entry : Name) (fuel : Nat := 256) :
    Except String MonoProgram :=
  match lookupMonoDecl? env entry with
  | none => .error "missing declaration"
  | some src =>
    if src.name == entry then
      match src.value with
      | .extern _ => .error "extern entry"
      | .code _ =>
        match closure env fuel [entry] [] [] with
        | .error msg => .error msg
        | .ok names =>
          match materialize env names with
          | .error msg => .error msg
          | .ok decls =>
            if checkMonoProgram { entry := entry, decls := decls } = true then
              .ok { entry := entry, decls := decls }
            else .error "checkMonoProgram failed"
    else .error "entry name mismatch"
/-- Extracted `m` names `entry`, passes `checkMonoProgram`, and each declaration
    is `toMonoDecl` of the LCNF decl `lookupMonoDecl?` returns for that name. -/
def SourceBound (env : Environment) (entry : Name) (m : MonoProgram) : Prop :=
  m.entry = entry ∧ checkMonoProgram m = true ∧
    ∀ d ∈ m.decls, ∃ lcnfDecl, lookupMonoDecl? env d.name = some lcnfDecl ∧
      declMatchesMono env lcnfDecl d
theorem extractMono_bound (env : Environment) (entry : Name) (fuel : Nat)
    (m : MonoProgram) (h : extractMono env entry fuel = .ok m) :
    SourceBound env entry m := by
  unfold extractMono at h
  split at h
  · cases h
  · split at h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · expose_names
            split at h
            · rename_i hCheck
              injection h with hProg
              subst hProg
              refine ⟨rfl, hCheck, ?_⟩
              intro d hd
              exact materialize_spec env names ds heq_3 d hd
            · cases h
    · cases h
private def externBodyDecl : Decl .pure :=
  { name := `externBodyDecl, levelParams := [], type := .const ``Unit [],
    params := #[], value := .extern { entries := [ExternEntry.opaque] },
    inlineAttr? := none }
/-- Rejection witness: converting an `.extern` LCNF declaration fails. -/
theorem witness_extern_body_rejected (ctorInfo? : CtorLookup) :
    ∃ msg, toMonoDecl ctorInfo? externBodyDecl = .error msg := by
  refine ⟨"extern body", ?_⟩
  unfold toMonoDecl externBodyDecl
  rfl
/-- Rejection witness: a missing LCNF entry is rejected. -/
theorem witness_missing_decl_rejected (env : Environment) (entry : Name) (fuel : Nat)
    (hMiss : lookupMonoDecl? env entry = none) :
    ∃ msg, extractMono env entry fuel = .error msg := by
  unfold extractMono
  rw [hMiss]
  exact ⟨"missing declaration", rfl⟩
private def witnessCtorInfo : CtorLookup := fun n =>
  if n == ``Option.some then some (1, 1)
  else if n == `E.third then some (2, 0)
  else none
/-- A return computes in the kernel, independently of constructor metadata. -/
theorem witness_lower_return_kernel (ctorInfo? : CtorLookup) :
    lowerCode ctorInfo? 1 (1, [(⟨`v⟩, 0)]) (.return ⟨`v⟩) = .ok (.ret 0) := rfl
private def ctorAndCasesCode : Code .pure :=
  .let {
    fvarId := ⟨`y⟩, binderName := `y, type := .const ``Nat [],
    value := .const ``Option.some [] #[.erased, .fvar ⟨`x⟩] }
    (.cases (.mk `E (.const ``Nat []) ⟨`x⟩
      #[.alt `E.third #[] (.return ⟨`y⟩), .default (.return ⟨`x⟩)]))
/-- Constructor parameters are stripped and sparse alternatives retain their constructor tags. -/
theorem witness_lower_ctor_and_cases_kernel :
    lowerCode witnessCtorInfo 3 (1, [(⟨`x⟩, 0)]) ctorAndCasesCode =
      .ok (.letBind 1 (.ctor 1 [.var 0])
        (.cases 0 [(2, [], .ret 1)] (some (.ret 0)))) := rfl
/-- Unknown alternative names fail rather than acquiring a fabricated tag. -/
theorem witness_unknown_ctor_rejected_kernel :
    lowerCode (fun _ => none) 2 (1, [(⟨`x⟩, 0)])
      (.cases (.mk `E (.const ``Nat []) ⟨`x⟩
        #[.alt `E.unknown #[] (.return ⟨`x⟩)])) =
      .error "unresolved constructor alternative" := rfl
/-- Ordinary constants retain all arguments for application and primitive handling. -/
theorem witness_non_ctor_app_kernel :
    lowerRhs witnessCtorInfo [(⟨`x⟩, 0)]
      (.const ``Nat.add [] #[.erased, .fvar ⟨`x⟩]) =
      .ok (.app ``Nat.add [.erased, .var 0]) := rfl
/-- Exhaustion is explicit for both total syntax traversals. -/
theorem witness_code_fuel_rejected_kernel :
    refsCode 0 (.return ⟨`v⟩) = .error "reference traversal fuel exhausted" ∧
      lowerCode witnessCtorInfo 0 (1, [(⟨`v⟩, 0)]) (.return ⟨`v⟩) =
        .error "lowering fuel exhausted" := ⟨rfl, rfl⟩
end LeanSVM.Compiler.LowerExtract
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerExtract."
