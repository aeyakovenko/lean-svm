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
  cases mc with | mk mem host sp =>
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
  simp only [denote, M.bind, hr, hk, hctor, denoteAlts, beq_self_eq_true, ↓reduceIte, bindL, hx, hs]
  unfold liftStep SolanaM.bind
  simp only [hb]
  cases b
  · simp only [Bool.toNat_false, BEq.rfl, ite_true, Bool.false_eq_true, ite_false]
    exact h0 k mc
  · simp only [Bool.toNat_true, Nat.reduceBEq, Bool.false_eq_true, ite_false, BEq.rfl, ite_true]
    exact h1 k mc

/-! ## A program of one declaration and calls to the above -/

theorem sourceCorrespondence_sdk (m : MonoProgram) (ro : MonoRodata) (hp : Prims m)
    (f K : Entrypoint) (param : MonoVar) (body : MonoCode) (enc : Unit → MonoVal)
    (hd : findDecl m m.entry = some ⟨m.entry, [param], body⟩)
    (hne : m.entry ≠ ``LeanSVM.AccountView.nextCursor ∧ m.entry ≠ ``LeanSVM.Input.skipAccounts ∧
      m.entry ≠ ``LeanSVM.pubkeyEq)
    (hsn : findDecl m ``LeanSVM.Input.skipAccounts = some skipDecl →
      findDecl m ``LeanSVM.AccountView.nextCursor = some nextDecl)
    (hk : ∀ call, (findDecl m ``LeanSVM.AccountView.nextCursor = some nextDecl → NextCall m ro call) →
      (findDecl m ``LeanSVM.Input.skipAccounts = some skipDecl → SkipCall m ro call) →
      (findDecl m ``LeanSVM.pubkeyEq = some pubkeyEqDecl → EqCall m ro call) →
      ∀ p mc, denote m ro call body [(param, .scalar p)] [] mc = liftStep enc (K p) mc)
    (hsame : K ACC_MEM_LO = f ACC_MEM_LO)
    (P : Input → SvmState → Prop) (hPtr : ∀ x s, P x s → x.ptr = ACC_MEM_LO) :
    SourceCorrespondenceOn P f m ro := by
  classical
  obtain ⟨hne1, hne2, hne3⟩ := hne
  let T : Calls := fun n args mc =>
    if n = m.entry then
      match args with
      | [.scalar p] => liftStep enc (K p) mc
      | _ => none
    else if n = ``LeanSVM.AccountView.nextCursor ∧ findDecl m n = some nextDecl then
      match args with
      | [.scalar c, .erased] => liftStep .scalar (AccountView.nextCursor c) mc
      | _ => none
    else if n = ``LeanSVM.Input.skipAccounts ∧ findDecl m n = some skipDecl then
      match args with
      | [.scalar c, .scalar r, .erased] => liftStep .scalar (Input.skipAccounts c r) mc
      | _ => none
    else if n = ``LeanSVM.pubkeyEq ∧ findDecl m n = some pubkeyEqDecl then
      match args with
      | [.scalar p, .scalar q, .erased] =>
        denote m ro (fun _ _ _ => none) pubkeyEqDecl.body [(2, .erased), (1, .scalar q), (0, .scalar p)] [] mc
      | _ => none
    else none
  let μ : Lean.Name → List MonoVal → Nat := fun n args =>
    if n = m.entry then 2 ^ 65
    else if n = ``LeanSVM.Input.skipAccounts then
      match args with
      | [_, .scalar r, _] => r.toNat + 1
      | _ => 0
    else 0
  have skipMeas : ∀ c r : UInt64,
      μ ``LeanSVM.Input.skipAccounts [.scalar c, .scalar r, .erased] = r.toNat + 1 := fun c r => by
    simp only [μ, ite_eq_right (Ne.symm hne2), ite_eq_left]
  have nextT : ∀ bound, 0 < bound → findDecl m ``LeanSVM.AccountView.nextCursor = some nextDecl →
      NextCall m ro (below T μ bound) := by
    intro bound hb hf c
    rw [apply_call m ro (below T μ bound) (d := nextDecl) hf rfl]
    funext mc
    have h0 : μ ``LeanSVM.AccountView.nextCursor [.scalar c, .erased] = 0 := by
      simp only [μ, ite_eq_right (Ne.symm hne1)]
      rfl
    simp only [below, h0, ite_eq_left hb, T, ite_eq_right (Ne.symm hne1), hf, and_self, ite_true]
  have skipT : ∀ bound, findDecl m ``LeanSVM.Input.skipAccounts = some skipDecl →
      ∀ c r : UInt64, r.toNat + 1 < bound →
      applyFn m ro (below T μ bound) ``LeanSVM.Input.skipAccounts [.scalar c, .scalar r, .erased]
        = liftStep .scalar (Input.skipAccounts c r) := by
    intro bound hf c r hb
    rw [apply_call m ro (below T μ bound) (d := skipDecl) hf rfl]
    funext mc
    have h1 : ``LeanSVM.Input.skipAccounts ≠ ``LeanSVM.AccountView.nextCursor := by decide
    simp only [below, skipMeas, ite_eq_left hb, T, ite_eq_right (Ne.symm hne2), h1, false_and, ite_false, hf,
      and_self, ite_true]
  have eqT : ∀ bound, 0 < bound → findDecl m ``LeanSVM.pubkeyEq = some pubkeyEqDecl →
      EqCall m ro (below T μ bound) := by
    intro bound hb hf p q mc
    obtain ⟨v, b, h1, h2, h3⟩ := pubkeyEq_body m ro hp p q mc
    refine ⟨v, b, ?_, h2, h3⟩
    rw [apply_call m ro (below T μ bound) (d := pubkeyEqDecl) hf rfl]
    have h4 : ``LeanSVM.pubkeyEq ≠ ``LeanSVM.AccountView.nextCursor := by decide
    have h5 : ``LeanSVM.pubkeyEq ≠ ``LeanSVM.Input.skipAccounts := by decide
    have h0 : μ ``LeanSVM.pubkeyEq [.scalar p, .scalar q, .erased] = 0 := by
      simp only [μ, ite_eq_right (Ne.symm hne3), ite_eq_right h5]
    simp only [below, h0, ite_eq_left hb, T, ite_eq_right (Ne.symm hne3), h4, h5, false_and, ite_false, hf,
      and_self, ite_true, h1 (fun _ _ _ => none)]
  have hc : CallsOk m ro T := by
    refine sound m ro T μ (fun n d args l mc r hfd hl h => ?_)
    simp only [T] at h
    split at h
    · rename_i hn
      subst hn
      rw [hd] at hfd
      cases hfd
      split at h
      · rename_i p
        cases hl
        have hm : μ m.entry [.scalar p] = 2 ^ 65 := by simp only [μ, ite_eq_left]
        rw [hm]
        rw [hk (below T μ (2 ^ 65)) (nextT _ (by decide))
          (fun hf c r => skipT _ hf c r (by have := r.toNat_lt; omega)) (eqT _ (by decide))]
        exact h
      · cases h
    · split at h
      · rename_i hn
        obtain ⟨rfl, hf⟩ := hn
        rw [hf] at hfd
        cases hfd
        split at h
        · rename_i c
          cases hl
          rw [show nextDecl.body = nextDecl.body from rfl, next_eq m ro hp]
          exact h
        · cases h
      · split at h
        · rename_i hn
          obtain ⟨rfl, hf⟩ := hn
          rw [hf] at hfd
          cases hfd
          split at h
          · rename_i c rem
            cases hl
            rw [skipMeas c rem]
            have hnx : findDecl m ``LeanSVM.AccountView.nextCursor = some nextDecl →
                NextCall m ro (below T μ (rem.toNat + 1)) := nextT _ (by omega)
            have hfn := hsn hf
            have hrec : rem ≠ 0 → ∀ c' : UInt64,
                applyFn m ro (below T μ (rem.toNat + 1)) ``LeanSVM.Input.skipAccounts
                    [.scalar c', .scalar (rem - 1), .erased]
                  = liftStep .scalar (Input.skipAccounts c' (rem - 1)) := fun hr c' => by
              have : rem.toNat ≠ 0 := fun e => hr (UInt64.toNat_inj.mp e)
              have : (rem - 1).toNat = rem.toNat - 1 := UInt64.toNat_sub_of_le _ _ (by
                rw [UInt64.le_iff_toNat_le, UInt64.toNat_one]; omega)
              exact skipT _ hf c' (rem - 1) (by omega)
            exact (skip_eq m ro hp _ c rem mc (hnx hfn) hrec).trans h
          · cases h
        · split at h
          · rename_i hn
            obtain ⟨rfl, hf⟩ := hn
            rw [hf] at hfd
            cases hfd
            split at h
            · rename_i p q
              cases hl
              obtain ⟨v, b, h1, _, _⟩ := pubkeyEq_body m ro hp p q mc
              rw [h1]
              rw [h1] at h
              exact h
            · cases h
          · cases h
  refine sourceCorrespondence m ro T hc f param body hd P hPtr enc (fun mc => ?_)
  show T m.entry [.scalar ACC_MEM_LO] mc = liftStep enc (f ACC_MEM_LO) mc
  simp only [T, ite_eq_left]
  unfold liftStep
  rw [hsame]

end LeanSVM.Compiler.Meaning
