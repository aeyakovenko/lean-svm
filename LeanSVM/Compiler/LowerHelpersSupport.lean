import LeanSVM.Compiler.LowerLayout
import LeanSVM.Verify.Hygiene

namespace LeanSVM.Compiler.LowerHelpers.Support

open LeanSVM LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.LowerIRBridge LeanSVM.Compiler.LowerCertificate
open LeanSVM.Compiler.LowerValue LeanSVM.Compiler.LowerLayout
open LeanSVM.Compiler.ProgramRefinement

attribute [local instance] instDecidableEqVarRep instDecidableEqMonoCode

/-- Symbolic parallel bindings use the same last-binding-wins convention as both machines. -/
def bindReps : VarMap → List Nat → List VarRep → Option VarMap
  | m, [], [] => some m
  | m, p :: ps, r :: rs => bindReps ((p, r) :: m) ps rs
  | _, _, _ => none

def word (st : IRState) : VarRep → UInt64
  | .reg r => st.vregs r
  | .constScalar c => c
  | _ => 0

mutual
def value (st : IRState) : VarRep → MonoVal
  | .erased => .erased
  | .ctorTag t fs => .ctor t (valueList st fs)
  | r => .scalar (word st r)
def valueList (st : IRState) : List VarRep → List MonoVal
  | [] => []
  | r :: rs => value st r :: valueList st rs
end

def isZeroRegRep : VarRep → Bool
  | .erased | .unitAny | .ctorTag 0 [] => true
  | _ => false

mutual
/-- Consume the flattened scalar registers of a representation from the front of `regs`. -/
def consumeRegs? : VarRep → List VReg → Option (List VReg)
  | .erased, regs => some regs
  | .unitAny, regs => some regs
  | .reg r, r' :: regs => if r == r' then some regs else none
  | .boolReg r, r' :: regs => if r == r' then some regs else none
  | .joinedStep t p, t' :: p' :: regs => if t == t' && p == p' then some regs else none
  | .joinedPair t a b, t' :: a' :: b' :: regs =>
    if t == t' && a == a' && b == b' then some regs else none
  | .joinedStruct t okRep e, t' :: e' :: regs =>
    if t == t' && e == e' && (isZeroRegRep okRep || okRep == .reg e || okRep == .boolReg e) then
      some regs
    else none
  | .ctorTag _ fs, regs => consumeRegsList? fs regs
  | _, _ => none

def consumeRegsList? : List VarRep → List VReg → Option (List VReg)
  | [], regs => some regs
  | f :: fs, regs => (consumeRegs? f regs).bind (consumeRegsList? fs)
end

mutual
/-- Verify that callee representation `cr` matches caller representation `sr` under the
    callee-to-caller register map `im`. -/
def repMatchesMap (im : VarMap) : VarRep → VarRep → Bool
  | .erased, .erased => true
  | .unitAny, .unitAny => true
  | .reg r, .reg s => decide (im.lookup? r = some (.reg s))
  | .boolReg r, .boolReg s => decide (im.lookup? r = some (.reg s))
  | .joinedStep t p, .joinedStep t' p' =>
    decide (im.lookup? t = some (.reg t') ∧ im.lookup? p = some (.reg p'))
  | .joinedPair t a b, .joinedPair t' a' b' =>
    decide (im.lookup? t = some (.reg t') ∧ im.lookup? a = some (.reg a') ∧
      im.lookup? b = some (.reg b'))
  | .joinedStruct t ok e, .joinedStruct t' ok' e' =>
    decide (im.lookup? t = some (.reg t') ∧ im.lookup? e = some (.reg e')) &&
      repMatchesMap im ok ok'
  | .ctorTag t fs, .ctorTag t' gs => t == t' && repMatchesMapList im fs gs
  | _, _ => false

def repMatchesMapList (im : VarMap) : List VarRep → List VarRep → Bool
  | [], [] => true
  | f :: fs, g :: gs => repMatchesMap im f g && repMatchesMapList im fs gs
  | _, _ => false
end

theorem repMatchesMap_transport {im : VarMap} {st st' : IRState}
    (hbound : ∀ r s, im.lookup? r = some (.reg s) → st'.vregs r = st.vregs s)
    (cr : VarRep) :
    ∀ sr v, repMatchesMap im cr sr = true → sr.Matches st v → cr.Matches st' v := by
  induction cr using VarRep.rec
    (motive_2 := fun fs => ∀ gs vs, repMatchesMapList im fs gs = true →
      VarRep.MatchesList st gs vs → VarRep.MatchesList st' fs vs)
  case erased =>
    intro sr v h hm
    cases sr with
    | erased =>
      cases v
      all_goals exact hm
    | _ => simp [repMatchesMap] at h
  case unitAny =>
    intro sr v h hm
    cases sr with
    | unitAny => exact hm
    | _ => simp [repMatchesMap] at h
  case reg r =>
    intro sr v h hm
    cases sr with
    | reg s =>
      simp only [repMatchesMap, decide_eq_true_eq] at h
      cases v with
      | scalar w => exact (hbound r s h).trans hm
      | _ => simp [VarRep.Matches] at hm
    | _ => simp [repMatchesMap] at h
  case boolReg r =>
    intro sr v h hm
    cases sr with
    | boolReg s =>
      simp only [repMatchesMap, decide_eq_true_eq] at h
      have heq := hbound r s h
      cases v with
      | scalar w => exact ⟨heq.trans hm.1, hm.2⟩
      | ctor t fs => exact ⟨hm.1, hm.2.1, heq.trans hm.2.2⟩
      | _ => simp [VarRep.Matches] at hm
    | _ => simp [repMatchesMap] at h
  case joinedStep t p =>
    intro sr v h hm
    cases sr with
    | joinedStep t' p' =>
      simp only [repMatchesMap, decide_eq_true_eq] at h
      have ht := hbound t t' h.1
      have hp := hbound p p' h.2
      simpa [VarRep.Matches, ht, hp] using hm
    | _ => simp [repMatchesMap] at h
  case joinedPair t a b =>
    intro sr v h hm
    cases sr with
    | joinedPair t' a' b' =>
      simp only [repMatchesMap, decide_eq_true_eq] at h
      have ht := hbound t t' h.1
      have ha := hbound a a' h.2.1
      have hb := hbound b b' h.2.2
      simpa [VarRep.Matches, ht, ha, hb] using hm
    | _ => simp [repMatchesMap] at h
  case joinedStruct t ok e ih =>
    intro sr v h hm
    cases sr with
    | joinedStruct t' ok' e' =>
      simp only [repMatchesMap, Bool.and_eq_true, decide_eq_true_eq] at h
      have ht := hbound t t' h.1.1
      have he := hbound e e' h.1.2
      simp only [VarRep.Matches, ht, he] at hm ⊢
      split at hm
      · rename_i hz
        simp only [hz, ite_true]
        obtain ⟨payload, hv, hok⟩ := hm
        exact ⟨payload, hv, ih ok' payload h.2 hok⟩
      · rename_i hnz
        simp only [hnz, ite_false]
        exact hm
    | _ => simp [repMatchesMap] at h
  case ctorTag t fs ih =>
    intro sr v h hm
    cases sr with
    | ctorTag t' gs =>
      simp only [repMatchesMap, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, hlist⟩ := h
      cases v with
      | ctor tv vs =>
        obtain ⟨rfl, hms⟩ := hm
        exact ⟨rfl, ih gs vs hlist hms⟩
      | _ => simp [VarRep.Matches] at hm
    | _ => simp [repMatchesMap] at h
  case nil =>
    rename_i gs vs h hm
    cases gs with
    | nil =>
      cases vs
      all_goals exact hm
    | cons _ _ => simp [repMatchesMapList] at h
  case cons =>
    rename_i head tail ihf ihfs gs vs h hm
    cases gs with
    | nil => simp [repMatchesMapList] at h
    | cons g gs =>
      simp only [repMatchesMapList, Bool.and_eq_true] at h
      cases vs with
      | nil => simp [VarRep.MatchesList] at hm
      | cons v vs => exact ⟨ihf g v h.1 hm.1, ihfs gs vs h.2 hm.2⟩
  all_goals intro sr v h hm
  all_goals cases sr
  all_goals simp [repMatchesMap] at h

mutual
/-- Rebind every leaf register of a representation positionally from `regs`. -/
def rebindFlat : VarRep → List VReg → Option (VarRep × List VReg)
  | .erased, regs => some (.erased, regs)
  | .unitAny, regs => some (.unitAny, regs)
  | .reg _, r :: regs => some (.reg r, regs)
  | .boolReg _, r :: regs => some (.boolReg r, regs)
  | .joinedStep _ _, t :: p :: regs => some (.joinedStep t p, regs)
  | .joinedPair _ _ _, t :: a :: b :: regs => some (.joinedPair t a b, regs)
  | .joinedStruct _ okRep e, t :: e' :: regs =>
    if isZeroRegRep okRep then some (.joinedStruct t okRep e', regs)
    else if okRep == .reg e then some (.joinedStruct t (.reg e') e', regs)
    else if okRep == .boolReg e then some (.joinedStruct t (.boolReg e') e', regs)
    else none
  | .ctorTag t fs, regs =>
    (rebindFlatList fs regs).map fun (fs', rest) => (.ctorTag t fs', rest)
  | _, _ => none

def rebindFlatList : List VarRep → List VReg → Option (List VarRep × List VReg)
  | [], regs => some ([], regs)
  | f :: fs, regs => do
    let (f', rest1) ← rebindFlat f regs
    let (fs', rest2) ← rebindFlatList fs rest1
    some (f' :: fs', rest2)
end

/-- Rebind a whole list of argument representations consuming `regs` exactly. -/
def rebindFlatAll (rs : List VarRep) (regs : List VReg) : Option (List VarRep) :=
  match rebindFlatList rs regs with
  | some (hs, []) => some hs
  | _ => none

theorem bindReps_reg_sound {st st' : IRState} :
    ∀ {m : VarMap} {ps rs : List VReg} {im : VarMap},
      (∀ r s, m.lookup? r = some (.reg s) → st'.vregs r = st.vregs s) →
      (∀ i, i < ps.length → ∀ p r, ps[i]? = some p → rs[i]? = some r → st'.vregs p = st.vregs r) →
      bindReps m ps (rs.map VarRep.reg) = some im →
      ∀ r s, im.lookup? r = some (.reg s) → st'.vregs r = st.vregs s := by
  intro m ps
  induction ps generalizing m with
  | nil =>
    intro rs im hm _ hb
    cases rs with
    | nil =>
      cases hb
      exact hm
    | cons _ _ => simp [bindReps] at hb
  | cons p ps ih =>
    intro rs im hm hidx hb
    cases rs with
    | nil => simp [bindReps] at hb
    | cons r rs =>
      apply ih (m := (p, .reg r) :: m) (rs := rs) ?_ ?_ hb
      · intro x s hx
        by_cases he : x = p
        · subst he
          simp only [VarMap.lookup?, List.find?, beq_self_eq_true, Option.map_some,
            Option.some.injEq] at hx
          cases hx
          exact hidx 0 (Nat.zero_lt_succ _) x r rfl rfl
        · have hne : (p == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm he)
          simp only [VarMap.lookup?, List.find?, hne] at hx
          exact hm x s hx
      · intro i hi p' r' hp hr
        exact hidx (i + 1) (Nat.succ_lt_succ hi) p' r' hp hr

def symbolicEnv (st : IRState) (m : VarMap) : MonoEnv :=
  ⟨fun v => (m.lookup? v).map (value st), []⟩

theorem symbolic_bind (st : IRState) (m : VarMap) (p : Nat) (r : VarRep) :
    (symbolicEnv st m).bind p (value st r) = symbolicEnv st ((p, r) :: m) := by
  unfold symbolicEnv MonoEnv.bind
  congr 1
  funext v
  by_cases h : v = p
  · simp [VarMap.lookup?, h]
  · simp [VarMap.lookup?, h, Ne.symm h]

theorem bind_source (st : IRState) {m ps rs bs}
    (h : bindReps m ps rs = some bs) :
    bindAll (symbolicEnv st m) ps (rs.map (value st)) = some (symbolicEnv st bs) := by
  induction ps generalizing m rs with
  | nil =>
    cases rs
    · cases h
      rfl
    · contradiction
  | cons p ps ih =>
    cases rs with
    | nil => contradiction
    | cons r rs =>
      simpa only [List.map_cons, bindAll, symbolic_bind] using ih h

theorem bind_source_ex (st : IRState) {m : VarMap} {e : MonoEnv} {ps : List Nat}
    {rs : List VarRep} {vs : List MonoVal} {bs : VarMap}
    (he : ∀ x r, m.lookup? x = some r → ∃ v, e.vars x = some v ∧ r.Matches st v)
    (hvs : VarRep.MatchesList st rs vs)
    (h : bindReps m ps rs = some bs) :
    ∃ e', bindAll e ps vs = some e' ∧
      ∀ x r, bs.lookup? x = some r → ∃ v, e'.vars x = some v ∧ r.Matches st v := by
  induction ps generalizing m e rs vs with
  | nil =>
    cases rs with
    | nil =>
      cases vs with
      | nil =>
        cases h
        exact ⟨e, rfl, he⟩
      | cons _ _ => simp [VarRep.MatchesList] at hvs
    | cons _ _ => contradiction
  | cons p ps ih =>
    cases rs with
    | nil => contradiction
    | cons r rs =>
      cases vs with
      | nil => simp [VarRep.MatchesList] at hvs
      | cons v vs =>
        obtain ⟨hrv, hrest⟩ := hvs
        apply ih (m := (p, r) :: m) (e := e.bind p v) ?_ hrest h
        intro x rx hlk
        by_cases hxp : p = x
        · subst hxp
          simp only [VarMap.lookup?, List.find?, beq_self_eq_true, Option.map_some,
            Option.some.injEq] at hlk
          cases hlk
          exact ⟨v, by simp [MonoEnv.bind], hrv⟩
        · have hne : (p == x) = false := beq_eq_false_iff_ne.mpr hxp
          simp only [VarMap.lookup?, List.find?, hne] at hlk
          obtain ⟨w, hw, hmw⟩ := he x rx hlk
          exact ⟨w, by simp [MonoEnv.bind, Ne.symm hxp, hw], hmw⟩

theorem bind_regs (st base : IRState) {m ps rs bs}
    (hm : ∀ r, base.vregs r = word st ((m.lookup? r).getD (.constScalar 0)))
    (h : bindReps m ps rs = some bs) :
    ∀ r, (bindParallelVals base (ps.zip (rs.map (word st)))).vregs r =
      word st ((bs.lookup? r).getD (.constScalar 0)) := by
  induction ps generalizing m rs base with
  | nil =>
    cases rs
    · cases h
      exact hm
    · contradiction
  | cons p ps ih =>
    cases rs with
    | nil => contradiction
    | cons a rs =>
      apply ih (base := base.setVReg p (word st a)) (m := (p, a) :: m) ?_ h
      intro r
      by_cases he : r = p
      · simp [IRState.setVReg, VarMap.lookup?, he]
      · simp [IRState.setVReg, VarMap.lookup?, he, Ne.symm he, hm]

/-- Last-write-wins lookup of a materialized constant register in a call prefix. -/
def constPrefixLookup (pre : List (VReg × UInt64)) (r : VReg) : Option UInt64 :=
  (pre.reverse.find? (fun p => p.1 == r)).map (·.2)

/-- Whether `r` is materialized in `pre` to a tag word matching constructor tag `t` (0 or 1). -/
def tagConstMatches (pre : List (VReg × UInt64)) (t : Nat) (r : VReg) : Bool :=
  match constPrefixLookup pre r with
  | some tw => (t == 0 && tw == 0) || (t == 1 && tw != 0)
  | none => false

/-- Apply a prefix of `Stmt.constImm` writes to an IR state. -/
def applyConstPrefix (st : IRState) : List (VReg × UInt64) → IRState
  | [] => st
  | (r, w) :: rest => applyConstPrefix (st.setVReg r w) rest

@[simp] theorem applyConstPrefix_mem (st : IRState) (pre : List (VReg × UInt64)) :
    (applyConstPrefix st pre).mem = st.mem := by
  induction pre generalizing st with
  | nil => rfl
  | cons p rest ih => exact ih (st.setVReg p.1 p.2)

@[simp] theorem applyConstPrefix_stackPtr (st : IRState) (pre : List (VReg × UInt64)) :
    (applyConstPrefix st pre).stackPtr = st.stackPtr := by
  induction pre generalizing st with
  | nil => rfl
  | cons p rest ih => exact ih (st.setVReg p.1 p.2)

@[simp] theorem applyConstPrefix_rodataBase (st : IRState) (pre : List (VReg × UInt64)) :
    (applyConstPrefix st pre).rodataBase = st.rodataBase := by
  induction pre generalizing st with
  | nil => rfl
  | cons p rest ih => exact ih (st.setVReg p.1 p.2)

@[simp] theorem applyConstPrefix_rodataBytes (st : IRState) (pre : List (VReg × UInt64)) :
    (applyConstPrefix st pre).rodataBytes = st.rodataBytes := by
  induction pre generalizing st with
  | nil => rfl
  | cons p rest ih => exact ih (st.setVReg p.1 p.2)

theorem applyConstPrefix_lookup (st : IRState) (pre : List (VReg × UInt64)) (r : VReg) (w : UInt64)
    (h : constPrefixLookup pre r = some w) :
    (applyConstPrefix st pre).vregs r = w := by
  induction pre generalizing st with
  | nil => simp [constPrefixLookup] at h
  | cons p rest ih =>
    rcases p with ⟨pr, pw⟩
    unfold constPrefixLookup at h
    rw [List.reverse_cons, List.find?_append] at h
    cases hf : rest.reverse.find? (fun q => q.1 == r) with
    | some q =>
      rw [hf] at h
      exact ih (st.setVReg pr pw) (by simpa [constPrefixLookup, hf] using h)
    | none =>
      rw [hf] at h
      simp only [Option.none_or, List.find?_cons] at h
      by_cases heq : pr == r
      · simp only [heq, Option.map_some, Option.some.injEq] at h
        have hr : pr = r := beq_iff_eq.mp heq
        subst h hr
        have hnot : ∀ q ∈ rest, q.1 ≠ pr := by
          intro q hq he
          have hmem : q ∈ rest.reverse := List.mem_reverse.mpr hq
          have hnone := List.find?_eq_none.mp hf q hmem
          exact hnone (beq_iff_eq.mpr he)
        have hkeep : ∀ (s : IRState) (xs : List (VReg × UInt64)),
            (∀ q ∈ xs, q.1 ≠ pr) → (applyConstPrefix s xs).vregs pr = s.vregs pr := by
          intro s xs
          induction xs generalizing s with
          | nil => intro _; rfl
          | cons q qs ihq =>
            intro hq
            have hne : q.1 ≠ pr := hq q List.mem_cons_self
            rw [applyConstPrefix, ihq _ (fun z hz => hq z (List.mem_cons_of_mem _ hz))]
            simp [IRState.setVReg, Ne.symm hne]
        rw [applyConstPrefix, hkeep _ rest hnot]
        simp [IRState.setVReg]
      · simp [heq] at h

theorem applyConstPrefix_avoids {st : IRState} {pre : List (VReg × UInt64)} {rep : VarRep} {v : MonoVal}
    (hav : ∀ p ∈ pre, avoids p.1 rep = true) (hm : rep.Matches st v) :
    rep.Matches (applyConstPrefix st pre) v := by
  induction pre generalizing st with
  | nil => exact hm
  | cons p rest ih =>
    exact ih (fun q hq => hav q (List.mem_cons_of_mem _ hq))
      (matches_write p.1 p.2 st rep v (hav p List.mem_cons_self) hm)

theorem applyConstPrefix_jp {ctx : LowerCtx} {roots jps} {st : IRState} {pre : List (VReg × UInt64)}
    (hprot : ∀ p ∈ pre, jpProtected ctx p.1 roots) (hj : JpEnvRel ctx roots jps st) :
    JpEnvRel ctx roots jps (applyConstPrefix st pre) := by
  induction pre generalizing st with
  | nil => exact hj
  | cons p rest ih =>
    exact ih (fun q hq => hprot q (List.mem_cons_of_mem _ hq))
      (jp_write (hprot p List.mem_cons_self) hj p.2)

theorem applyConstPrefix_run (p : Program) (ic : IRCursor) (pre : List (VReg × UInt64))
    (rest : List Stmt)
    (hstmts : ic.stmts = pre.map (fun q => Stmt.constImm q.1 q.2) ++ rest) :
    IRSegs p ic { ic with st := applyConstPrefix ic.st pre, stmts := rest } := by
  induction pre generalizing ic with
  | nil =>
    cases ic
    simp only [List.map_nil, List.nil_append, applyConstPrefix] at hstmts ⊢
    subst hstmts
    exact .refl _
  | cons q qs ih =>
    simp only [List.map_cons, List.cons_append] at hstmts
    let ic1 : IRCursor :=
      { ic with st := ic.st.setVReg q.1 q.2, stmts := qs.map (fun z => Stmt.constImm z.1 z.2) ++ rest }
    exact .step (.plain hstmts rfl rfl) (ih ic1 rfl)

/-- Check that callee parameter representation `cr` matches caller argument representation `sr`,
    allowing a known-tag `SvmStep` constructor whose tag was materialized by `pre`. -/
def argMatchesCallee (pre : List (VReg × UInt64)) (im : VarMap) (cr sr : VarRep) : Bool :=
  repMatchesMap im cr sr ||
  match cr, sr with
  | .joinedStep t e, .ctorTag 0 [.reg p', .erased] =>
    match im.lookup? t, im.lookup? e with
    | some (.reg t'), some (.reg e') =>
      e' == p' && constPrefixLookup pre t' == some 0
    | _, _ => false
  | .joinedStep t e, .ctorTag 1 [.reg p', .erased] =>
    match im.lookup? t, im.lookup? e with
    | some (.reg t'), some (.reg e') =>
      e' == p' && match constPrefixLookup pre t' with
        | some tw => tw != 0
        | none => false
    | _, _ => false
  | .joinedStruct t _ e, .ctorTag 1 [.reg p', .erased] =>
    match im.lookup? t, im.lookup? e with
    | some (.reg t'), some (.reg e') =>
      e' == p' && match constPrefixLookup pre t' with
        | some tw => tw != 0
        | none => false
    | _, _ => false
  | .joinedStruct t okRep _, .ctorTag 0 [r0, .erased] =>
    match im.lookup? t with
    | some (.reg t') =>
      constPrefixLookup pre t' == some 0 &&
      isZeroRegRep r0 && (okRep == r0 || okRep == .unitAny)
    | _ => false
  | _, _ => false

theorem argMatchesCallee_transport {pre : List (VReg × UInt64)} {im : VarMap} {st st' : IRState}
    (hbound : ∀ r s, im.lookup? r = some (.reg s) → st'.vregs r = st.vregs s)
    (hpre : ∀ r w, constPrefixLookup pre r = some w → st.vregs r = w)
    (cr sr : VarRep) (v : MonoVal)
    (h : argMatchesCallee pre im cr sr = true) (hm : sr.Matches st v) :
    cr.Matches st' v := by
  unfold argMatchesCallee at h
  rcases Bool.or_eq_true_iff.mp h with hrep | hmat
  · exact repMatchesMap_transport hbound cr sr v hrep hm
  · cases cr with
    | joinedStep t e =>
      cases sr with
      | ctorTag tag fs =>
        cases tag with
        | zero =>
          cases fs with
          | cons f0 fs1 =>
            cases f0 with
            | reg p' =>
              cases fs1 with
              | cons f1 fs2 =>
                cases f1 with
                | erased =>
                  cases fs2 with
                  | nil =>
                    cases ht : im.lookup? t with
                    | none => simp [ht] at hmat
                    | some rt =>
                      cases rt with
                      | reg t' =>
                        cases he : im.lookup? e with
                        | none => simp [ht, he] at hmat
                        | some re =>
                          cases re with
                          | reg e' =>
                            simp only [ht, he, Bool.and_eq_true, beq_iff_eq] at hmat
                            obtain ⟨rfl, htw⟩ := hmat
                            have hvt : st'.vregs t = 0 := (hbound t t' ht).trans (hpre t' 0 htw)
                            have hve : st'.vregs e = st.vregs e' := hbound e e' he
                            cases v with
                            | ctor tv vs =>
                              cases vs with
                              | nil => simp [VarRep.Matches, VarRep.MatchesList] at hm
                              | cons v0 vs1 =>
                                cases vs1 with
                                | nil => simp [VarRep.Matches, VarRep.MatchesList] at hm
                                | cons v1 vs2 =>
                                  cases vs2 with
                                  | cons _ _ => simp [VarRep.Matches, VarRep.MatchesList] at hm
                                  | nil =>
                                    obtain ⟨rfl, hm0, hm1, _⟩ := hm
                                    cases v0 with
                                    | scalar w =>
                                      cases v1 with
                                      | erased =>
                                        simp only [VarRep.Matches] at hm0
                                        simp [VarRep.Matches, hvt, hve, hm0]
                                      | _ => simp [VarRep.Matches] at hm1
                                    | _ => simp [VarRep.Matches] at hm0
                            | _ => simp [VarRep.Matches] at hm
                          | _ => simp [ht, he] at hmat
                      | _ => simp [ht] at hmat
                  | cons _ _ => simp at hmat
                | _ => simp at hmat
              | nil => simp at hmat
            | _ => simp at hmat
          | nil => simp at hmat
        | succ tag' =>
          cases tag' with
          | zero =>
            cases fs with
            | cons f0 fs1 =>
              cases f0 with
              | reg p' =>
                cases fs1 with
                | cons f1 fs2 =>
                  cases f1 with
                  | erased =>
                    cases fs2 with
                    | nil =>
                      cases ht : im.lookup? t with
                      | none => simp [ht] at hmat
                      | some rt =>
                        cases rt with
                        | reg t' =>
                          cases he : im.lookup? e with
                          | none => simp [ht, he] at hmat
                          | some re =>
                            cases re with
                            | reg e' =>
                              simp only [ht, he, Bool.and_eq_true, beq_iff_eq] at hmat
                              obtain ⟨rfl, htw⟩ := hmat
                              cases hlk : constPrefixLookup pre t' with
                              | none => simp [hlk] at htw
                              | some tw =>
                                simp only [hlk, bne_iff_ne] at htw
                                have hvt : st'.vregs t ≠ 0 := by
                                  rw [hbound t t' ht, hpre t' tw hlk]; exact htw
                                have hve : st'.vregs e = st.vregs e' := hbound e e' he
                                cases v with
                                | ctor tv vs =>
                                  cases vs with
                                  | nil => simp [VarRep.Matches, VarRep.MatchesList] at hm
                                  | cons v0 vs1 =>
                                    cases vs1 with
                                    | nil => simp [VarRep.Matches, VarRep.MatchesList] at hm
                                    | cons v1 vs2 =>
                                      cases vs2 with
                                      | cons _ _ => simp [VarRep.Matches, VarRep.MatchesList] at hm
                                      | nil =>
                                        obtain ⟨rfl, hm0, hm1, _⟩ := hm
                                        cases v0 with
                                        | scalar w =>
                                          cases v1 with
                                          | erased =>
                                            simp only [VarRep.Matches] at hm0
                                            simp [VarRep.Matches, hvt, hve, hm0]
                                          | _ => simp [VarRep.Matches] at hm1
                                        | _ => simp [VarRep.Matches] at hm0
                                | _ => simp [VarRep.Matches] at hm
                            | _ => simp [ht, he] at hmat
                        | _ => simp [ht] at hmat
                    | cons _ _ => simp at hmat
                  | _ => simp at hmat
                | nil => simp at hmat
              | _ => simp at hmat
            | nil => simp at hmat
          | succ _ => simp at hmat
      | _ => simp at hmat
    | joinedStruct t okRep e =>
      cases sr with
      | ctorTag tag fs =>
        cases tag with
        | zero =>
          cases fs with
          | cons r0 fs1 =>
            cases fs1 with
            | cons f1 fs2 =>
              cases f1 with
              | erased =>
                cases fs2 with
                | nil =>
                  cases ht : im.lookup? t with
                  | none => simp [ht] at hmat
                  | some rt =>
                    cases rt with
                    | reg t' =>
                      simp only [ht, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hmat
                      obtain ⟨⟨htw, hzr⟩, hok⟩ := hmat
                      have hvt : st'.vregs t = 0 := (hbound t t' ht).trans (hpre t' 0 htw)
                      cases v with
                      | ctor tv vs =>
                        cases vs with
                        | nil => simp [VarRep.Matches, VarRep.MatchesList] at hm
                        | cons v0 vs1 =>
                          cases vs1 with
                          | nil => simp [VarRep.Matches, VarRep.MatchesList] at hm
                          | cons v1 vs2 =>
                            cases vs2 with
                            | cons _ _ => simp [VarRep.Matches, VarRep.MatchesList] at hm
                            | nil =>
                              obtain ⟨rfl, hm0, hm1, _⟩ := hm
                              cases v1 with
                              | erased =>
                                simp only [VarRep.Matches, hvt, ite_true]
                                refine ⟨v0, rfl, ?_⟩
                                cases r0 with
                                | erased =>
                                  cases v0 with
                                  | erased =>
                                    rcases hok with rfl | rfl
                                    · exact trivial
                                    · exact Or.inl rfl
                                  | _ => simp [VarRep.Matches] at hm0
                                | unitAny =>
                                  rcases hok with rfl | rfl <;> exact hm0
                                | ctorTag ct cfs =>
                                  cases cfs with
                                  | nil =>
                                    cases ct with
                                    | zero =>
                                      cases v0 with
                                      | ctor cv cvs =>
                                        cases cvs with
                                        | nil =>
                                          obtain ⟨rfl, _⟩ := hm0
                                          rcases hok with rfl | rfl
                                          · exact ⟨rfl, trivial⟩
                                          · exact Or.inr rfl
                                        | cons _ _ => simp [VarRep.Matches, VarRep.MatchesList] at hm0
                                      | _ => simp [VarRep.Matches] at hm0
                                    | succ _ => simp [isZeroRegRep] at hzr
                                  | cons _ _ => simp [isZeroRegRep] at hzr
                                | _ => simp [isZeroRegRep] at hzr
                              | _ => simp [VarRep.Matches] at hm1
                      | _ => simp [VarRep.Matches] at hm
                    | _ => simp [ht] at hmat
                | cons _ _ => simp at hmat
              | _ => simp at hmat
            | nil => simp at hmat
          | nil => simp at hmat
        | succ tag' =>
          cases tag' with
          | zero =>
            cases fs with
            | cons f0 fs1 =>
              cases f0 with
              | reg p' =>
                cases fs1 with
                | cons f1 fs2 =>
                  cases f1 with
                  | erased =>
                    cases fs2 with
                    | nil =>
                      cases ht : im.lookup? t with
                      | none => simp [ht] at hmat
                      | some rt =>
                        cases rt with
                        | reg t' =>
                          cases he : im.lookup? e with
                          | none => simp [ht, he] at hmat
                          | some re =>
                            cases re with
                            | reg e' =>
                              simp only [ht, he, Bool.and_eq_true, beq_iff_eq] at hmat
                              obtain ⟨rfl, htw⟩ := hmat
                              cases hlk : constPrefixLookup pre t' with
                              | none => simp [hlk] at htw
                              | some tw =>
                                simp only [hlk, bne_iff_ne] at htw
                                have hvt : st'.vregs t ≠ 0 := by
                                  rw [hbound t t' ht, hpre t' tw hlk]; exact htw
                                have hve : st'.vregs e = st.vregs e' := hbound e e' he
                                cases v with
                                | ctor tv vs =>
                                  cases vs with
                                  | nil => simp [VarRep.Matches, VarRep.MatchesList] at hm
                                  | cons v0 vs1 =>
                                    cases vs1 with
                                    | nil => simp [VarRep.Matches, VarRep.MatchesList] at hm
                                    | cons v1 vs2 =>
                                      cases vs2 with
                                      | cons _ _ => simp [VarRep.Matches, VarRep.MatchesList] at hm
                                      | nil =>
                                        obtain ⟨rfl, hm0, hm1, _⟩ := hm
                                        cases v0 with
                                        | scalar w =>
                                          cases v1 with
                                          | erased =>
                                            simp only [VarRep.Matches] at hm0
                                            simp [VarRep.Matches, hvt, hve, hm0]
                                          | _ => simp [VarRep.Matches] at hm1
                                        | _ => simp [VarRep.Matches] at hm0
                                | _ => simp [VarRep.Matches] at hm
                            | _ => simp [ht, he] at hmat
                        | _ => simp [ht] at hmat
                    | cons _ _ => simp at hmat
                  | _ => simp at hmat
                | nil => simp at hmat
              | _ => simp at hmat
            | nil => simp at hmat
          | succ _ => simp at hmat
      | _ => simp at hmat
    | _ => simp at hmat

/-- An erased argument consumes a source parameter only. Scalar arguments consume one IR parameter.
    Flattened constructor and joined-step arguments consume their leaf scalar registers in
    positional order. Known-tag `SvmStep` constructors whose tag is materialized in `pre`
    consume their tag and payload registers. -/
def argumentRepsWith (pre : List (VReg × UInt64)) (m : VarMap) :
    List MonoAtom → List VReg → Option (List VarRep)
  | [], [] => some []
  | a :: args, regs =>
    if ValueRel m a .erased then
      (argumentRepsWith pre m args regs).map (.erased :: ·)
    else match regs with
      | r :: regs' =>
        if ValueRel m a (.reg r) then
          (argumentRepsWith pre m args regs').map (.reg r :: ·)
        else if ValueRel m a (.boolReg r) then
          (argumentRepsWith pre m args regs').map (.boolReg r :: ·)
        else match a with
          | .var v =>
            match m.lookup? v with
            | some (.ctorTag t fs) =>
              match consumeRegs? (.ctorTag t fs) (r :: regs') with
              | some rest => (argumentRepsWith pre m args rest).map (.ctorTag t fs :: ·)
              | none =>
                match fs, regs' with
                | [.reg p', .erased], p :: rest =>
                  if p == p' && tagConstMatches pre t r then
                    (argumentRepsWith pre m args rest).map (.ctorTag t [.reg p', .erased] :: ·)
                  else none
                | [r0, .erased], _ :: rest =>
                  if t == 0 && isZeroRegRep r0 && constPrefixLookup pre r == some 0 then
                    (argumentRepsWith pre m args rest).map (.ctorTag 0 [r0, .erased] :: ·)
                  else none
                | _, _ => none
            | some (.joinedStep t p) =>
              match consumeRegs? (.joinedStep t p) (r :: regs') with
              | some rest => (argumentRepsWith pre m args rest).map (.joinedStep t p :: ·)
              | none => none
            | some (.joinedPair t a b) =>
              match consumeRegs? (.joinedPair t a b) (r :: regs') with
              | some rest => (argumentRepsWith pre m args rest).map (.joinedPair t a b :: ·)
              | none => none
            | some (.joinedStruct t okRep e) =>
              match consumeRegs? (.joinedStruct t okRep e) (r :: regs') with
              | some rest => (argumentRepsWith pre m args rest).map (.joinedStruct t okRep e :: ·)
              | none => none
            | _ => none
          | _ => none
      | [] =>
        match a with
        | .var v =>
          match m.lookup? v with
          | some (.ctorTag t fs) =>
            match consumeRegs? (.ctorTag t fs) [] with
            | some rest => (argumentRepsWith pre m args rest).map (.ctorTag t fs :: ·)
            | none => none
          | _ => none
        | _ => none
  | _, _ => none

def argumentReps (m : VarMap) : List MonoAtom → List VReg → Option (List VarRep) :=
  argumentRepsWith [] m

private theorem lookup_mem_pair {m : VarMap} {v : MonoVar} {rep : VarRep}
    (h : m.lookup? v = some rep) : (v, rep) ∈ m := by
  unfold VarMap.lookup? at h
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  have hmem := List.mem_of_find?_eq_some hp
  have hpred := List.find?_some hp
  have heq : p.1 = v := beq_iff_eq.mp hpred
  have hpair : p = (v, p.2) := Prod.ext heq rfl
  exact hpair ▸ hmem

theorem argumentsWith_sound_ex {pre : List (VReg × UInt64)} {m : VarMap} {env : MonoEnv} {st : IRState}
    (hm : ∀ p ∈ m, ∃ v, env.vars p.1 = some v ∧ p.2.Matches st v)
    {args regs rs} (h : argumentRepsWith pre m args regs = some rs) :
    ∃ vs, evalAtoms env args = some vs ∧ VarRep.MatchesList st rs vs := by
  induction args generalizing regs rs with
  | nil =>
    cases regs
    · cases h
      exact ⟨[], rfl, trivial⟩
    · contradiction
  | cons a args ih =>
    simp only [argumentRepsWith] at h
    split at h
    next he =>
      obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨v, hv, hv'⟩ := value_sound hm he
      obtain ⟨vs, hevs, hfor⟩ := ih ht
      exact ⟨v :: vs, by simp [evalAtoms, hv, hevs], ⟨hv', hfor⟩⟩
    next =>
      split at h
      next r regs' =>
        split at h
        next he =>
          obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨v, hv, hv'⟩ := value_sound hm he
          obtain ⟨vs, hevs, hfor⟩ := ih ht
          exact ⟨v :: vs, by simp [evalAtoms, hv, hevs], ⟨hv', hfor⟩⟩
        next =>
          split at h
          next he =>
            obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp h
            obtain ⟨v, hv, hv'⟩ := value_sound hm he
            obtain ⟨vs, hevs, hfor⟩ := ih ht
            exact ⟨v :: vs, by simp [evalAtoms, hv, hevs], ⟨hv', hfor⟩⟩
          next =>
            cases a with
            | var x =>
              cases hl : m.lookup? x with
              | none => simp [hl] at h
              | some rep =>
                cases rep with
                | ctorTag t fs =>
                  simp only [hl] at h
                  cases hc : consumeRegs? (.ctorTag t fs) (r :: regs') with
                  | some rest =>
                    simp only [hc] at h
                    obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp h
                    obtain ⟨v, hv, hmv⟩ := hm (x, .ctorTag t fs) (lookup_mem_pair hl)
                    obtain ⟨vs, hevs, hfor⟩ := ih ht
                    exact ⟨v :: vs, by simp [evalAtoms, evalAtom, hv, hevs], ⟨hmv, hfor⟩⟩
                  | none =>
                    simp only [hc] at h
                    split at h
                    · split at h
                      · obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp h
                        obtain ⟨v, hv, hmv⟩ := hm (x, .ctorTag t _) (lookup_mem_pair hl)
                        obtain ⟨vs, hevs, hfor⟩ := ih ht
                        exact ⟨v :: vs, by simp [evalAtoms, evalAtom, hv, hevs], ⟨hmv, hfor⟩⟩
                      · contradiction
                    · split at h
                      · rename_i r0 _ _ _ hcond
                        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                        obtain ⟨⟨ht0, _⟩, _⟩ := hcond
                        rw [ht0] at hl
                        obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp h
                        obtain ⟨v, hv, hmv⟩ := hm (x, .ctorTag 0 [r0, .erased]) (lookup_mem_pair hl)
                        obtain ⟨vs, hevs, hfor⟩ := ih ht
                        exact ⟨v :: vs, by simp [evalAtoms, evalAtom, hv, hevs], ⟨hmv, hfor⟩⟩
                      · contradiction
                    · contradiction
                | joinedStep t p =>
                  simp only [hl] at h
                  cases hc : consumeRegs? (.joinedStep t p) (r :: regs') with
                  | none => simp [hc] at h
                  | some rest =>
                    simp only [hc] at h
                    obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp h
                    obtain ⟨v, hv, hmv⟩ := hm (x, .joinedStep t p) (lookup_mem_pair hl)
                    obtain ⟨vs, hevs, hfor⟩ := ih ht
                    exact ⟨v :: vs, by simp [evalAtoms, evalAtom, hv, hevs], ⟨hmv, hfor⟩⟩
                | joinedPair t a b =>
                  simp only [hl] at h
                  cases hc : consumeRegs? (.joinedPair t a b) (r :: regs') with
                  | none => simp [hc] at h
                  | some rest =>
                    simp only [hc] at h
                    obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp h
                    obtain ⟨v, hv, hmv⟩ := hm (x, .joinedPair t a b) (lookup_mem_pair hl)
                    obtain ⟨vs, hevs, hfor⟩ := ih ht
                    exact ⟨v :: vs, by simp [evalAtoms, evalAtom, hv, hevs], ⟨hmv, hfor⟩⟩
                | joinedStruct t okRep e =>
                  simp only [hl] at h
                  cases hc : consumeRegs? (.joinedStruct t okRep e) (r :: regs') with
                  | none => simp [hc] at h
                  | some rest =>
                    simp only [hc] at h
                    obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp h
                    obtain ⟨v, hv, hmv⟩ := hm (x, .joinedStruct t okRep e) (lookup_mem_pair hl)
                    obtain ⟨vs, hevs, hfor⟩ := ih ht
                    exact ⟨v :: vs, by simp [evalAtoms, evalAtom, hv, hevs], ⟨hmv, hfor⟩⟩
                | _ => simp [hl] at h
            | _ => simp at h
      next =>
        cases a with
        | var x =>
          cases hl : m.lookup? x with
          | none => simp [hl] at h
          | some rep =>
            cases rep with
            | ctorTag t fs =>
              simp only [hl] at h
              cases hc : consumeRegs? (.ctorTag t fs) [] with
              | none => simp [hc] at h
              | some rest =>
                simp only [hc] at h
                obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp h
                obtain ⟨v, hv, hmv⟩ := hm (x, .ctorTag t fs) (lookup_mem_pair hl)
                obtain ⟨vs, hevs, hfor⟩ := ih ht
                exact ⟨v :: vs, by simp [evalAtoms, evalAtom, hv, hevs], ⟨hmv, hfor⟩⟩
            | _ => simp [hl] at h
        | _ => simp at h

theorem arguments_sound_ex {m : VarMap} {env : MonoEnv} {st : IRState}
    (hm : ∀ p ∈ m, ∃ v, env.vars p.1 = some v ∧ p.2.Matches st v)
    {args regs rs} (h : argumentReps m args regs = some rs) :
    ∃ vs, evalAtoms env args = some vs ∧ VarRep.MatchesList st rs vs :=
  argumentsWith_sound_ex hm h

theorem matches_mem (st : IRState) (m : UInt64 → UInt8) (rep : VarRep) :
    ∀ v, rep.Matches st v → rep.Matches (st.setMem m) v := by
  induction rep using VarRep.rec
    (motive_2 := fun rs => ∀ vs, VarRep.MatchesList st rs vs →
      VarRep.MatchesList (st.setMem m) rs vs)
  case unitAny =>
    intro v h
    exact h
  case joinedStruct t okRep e ih =>
    intro v h
    simp only [VarRep.Matches, IRState.setMem] at h ⊢
    split at h
    · rename_i hz
      simp only [hz, ite_true]
      obtain ⟨payload, hv, hok⟩ := h
      exact ⟨payload, hv, ih payload hok⟩
    · rename_i hnz
      simp only [hnz, ite_false]
      exact h
  all_goals intros
  all_goals rename_i v h
  all_goals cases v
  all_goals simp_all [VarRep.Matches, VarRep.MatchesList, IRState.setMem]
  all_goals rfl

theorem jp_mem {ctx : LowerCtx} {roots} {jps} {st : IRState}
    (h : JpEnvRel ctx roots jps st) (m : UInt64 → UInt8) : JpEnvRel ctx roots jps (st.setMem m) := by
  induction h with
  | mk hv hj ih =>
    refine .mk ?_ ih
    intro q hq
    obtain ⟨jp, n, hf, hn, hb, hp, hlive, hm⟩ := hv q hq
    refine ⟨jp, n, hf, hn, hb, hp, hlive, ?_⟩
    intro p hp he
    obtain ⟨v, hv, hr⟩ := hm p hp he
    exact ⟨v, hv, matches_mem _ m p.2 v hr⟩

end LeanSVM.Compiler.LowerHelpers.Support

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerHelpers.Support."
