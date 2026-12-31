import LeanSVM.Compiler.LowerCertificate
import LeanSVM.Compiler.LowerRegFacts
import LeanSVM.Verify.Hygiene

namespace LeanSVM.Compiler.LowerValue

open LeanSVM LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.LowerIRBridge LeanSVM.Compiler.LowerCertificate

/- Structural equality keeps the syntax checks computable for these nested inductives. -/
mutual
private def repEq : VarRep → VarRep → Bool
  | .joinedStep a b, .joinedStep c d => a == c && b == d
  | .joinedPair a b c, .joinedPair d e f => a == d && b == e && c == f
  | .joinedStruct a b c, .joinedStruct d e f => a == d && repEq b e && c == f
  | .reg a, .reg b => a == b
  | .boolReg a, .boolReg b => a == b
  | .constScalar a, .constScalar b => a == b
  | .constNat a, .constNat b => a == b
  | .erased, .erased => true
  | .unitAny, .unitAny => true
  | .ctorTag a xs, .ctorTag b ys => a == b && repsEq xs ys
  | _, _ => false
private def repsEq : List VarRep → List VarRep → Bool
  | [], [] => true
  | x :: xs, y :: ys => repEq x y && repsEq xs ys
  | _, _ => false
end
local instance : BEq VarRep := ⟨repEq⟩
theorem rep_beq (a : VarRep) : ∀ b, repEq a b = true ↔ a = b := by
  induction a using VarRep.rec
    (motive_2 := fun xs => ∀ ys, repsEq xs ys = true ↔ xs = ys)
  all_goals intros
  all_goals rename_i b
  all_goals cases b
  all_goals simp_all [repEq, repsEq, and_assoc]

local instance : LawfulBEq VarRep where
  eq_of_beq := (rep_beq _ _).mp
  rfl := (rep_beq _ _).mpr rfl

instance : DecidableEq VarRep := fun a b => decidable_of_iff _ (rep_beq a b)

local instance : BEq MonoAtom := ⟨fun a b => decide (a = b)⟩
local instance : LawfulBEq MonoAtom where
  eq_of_beq := of_decide_eq_true
  rfl := decide_eq_true rfl

local instance : BEq MonoRhs := ⟨fun a b => decide (a = b)⟩
local instance : LawfulBEq MonoRhs where
  eq_of_beq := of_decide_eq_true
  rfl := decide_eq_true rfl

mutual
private def codeEq : MonoCode → MonoCode → Bool
  | .letBind a r c, .letBind b s d => a == b && r == s && codeEq c d
  | .jp a ps c d, .jp b qs e f => a == b && ps == qs && codeEq c e && codeEq d f
  | .jmp a xs, .jmp b ys => a == b && xs == ys
  | .cases a xs d, .cases b ys e => a == b && altsEq xs ys && defaultEq d e
  | .ret a, .ret b => a == b
  | .unreach, .unreach => true
  | _, _ => false
private def altsEq : List (Nat × List MonoVar × MonoCode) → List (Nat × List MonoVar × MonoCode) → Bool
  | [], [] => true
  | (a, ps, c) :: xs, (b, qs, d) :: ys => a == b && ps == qs && codeEq c d && altsEq xs ys
  | _, _ => false
private def defaultEq : Option MonoCode → Option MonoCode → Bool
  | none, none => true
  | some c, some d => codeEq c d
  | _, _ => false
end
local instance : BEq MonoCode := ⟨codeEq⟩

theorem code_beq (a : MonoCode) : ∀ b, codeEq a b = true ↔ a = b := by
  induction a using MonoCode.rec
    (motive_2 := fun xs => ∀ ys, altsEq xs ys = true ↔ xs = ys)
    (motive_3 := fun x => ∀ y, defaultEq x y = true ↔ x = y)
    (motive_4 := fun x => ∀ y, (x.1 == y.1 && x.2.1 == y.2.1 && codeEq x.2.2 y.2.2) = true ↔ x = y)
    (motive_5 := fun x => ∀ y, (x.1 == y.1 && codeEq x.2 y.2) = true ↔ x = y)
  all_goals intros
  all_goals rename_i b
  all_goals cases b
  all_goals simp_all [codeEq, altsEq, defaultEq, and_assoc]

local instance : LawfulBEq MonoCode where
  eq_of_beq := (code_beq _ _).mp
  rfl := (code_beq _ _).mpr rfl

instance : DecidableEq MonoCode := fun a b => decidable_of_iff _ (code_beq a b)

/-- Computable equality exported for subsequent per-rule validators. -/
def varRepDecidableEq : DecidableEq VarRep := inferInstance

def monoCodeDecidableEq : DecidableEq MonoCode := inferInstance

/-- Exact compile-time representation of a source literal. -/
def literalRep : MonoLit → VarRep
  | .nat n => .constNat n
  | .uint8 v => .constScalar v.toUInt64
  | .uint16 v => .constScalar v.toUInt64
  | .uint32 v => .constScalar v.toUInt64
  | .uint64 v => .constScalar v
  | .bool b => .constScalar (if b then 1 else 0)
  | .unit => .erased

/-- Static atom correspondence extending `VarRep.Matches` to variable references. -/
def ValueRel (m : VarMap) (a : MonoAtom) (rep : VarRep) : Prop :=
  match a with
  | .var x => (x, rep) ∈ m
  | .lit l => rep = literalRep l
  | .erased => rep = .erased

instance (m : VarMap) (a : MonoAtom) (rep : VarRep) : Decidable (ValueRel m a rep) := by
  cases a
  all_goals simp only [ValueRel]
  all_goals infer_instance

export LeanSVM.Compiler.LowerCertificate (avoids jpClosure jpProtected)

/-- A local value action. Saved caller cursors are untouched by all three actions. -/
inductive Action where
  | zero
  | imm (r : VReg) (v : UInt64)
  | mov (rd rs : VReg)

def Action.write : Action → Option VReg
  | .zero => none
  | .imm r _ | .mov r _ => some r

def Action.input : Action → VarRep
  | .zero => .erased
  | .imm _ v => .constScalar v
  | .mov _ s => .reg s

def Action.apply (a : Action) (st : IRState) : IRState :=
  match a with
  | .zero => st
  | .imm r v => st.setVReg r v
  | .mov r s => st.setVReg r (st.vregs s)

/-- Resolve exactly the next statement, or recognize a zero-instruction binding. -/
def action? (ctx : LowerCtx) (n s : LowerNode) : Option Action := do
  if s.irLoc = n.irLoc then return .zero
  if s.irLoc ≠ { n.irLoc with stmtIdx := n.irLoc.stmtIdx + 1 } then none else do
    let f ← n.irLoc.func? ctx.target
    let b ← findBlock? f.blocks.toList n.irLoc.blockId
    match b.stmts.toList.drop n.irLoc.stmtIdx with
    | .constImm r v :: _ => some (.imm r v)
    | .mov r t :: _ => some (.mov r t)
    | _ => none

/-- Validate only finite syntax and representation data, never a simulation proposition. -/
def checkValue (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .val && match n.srcCode, n.succs with
  | .letBind dst (.atom atom) body, [j] =>
    match ctx.cert.nodes[j]? with
    | none => false
    | some s =>
      match action? ctx n s with
      | none => false
      | some act =>
        decide (∃ p ∈ s.varMap, p.1 = dst) && decide (s.srcCode = body) &&
        decide (Flow n s) &&
        decide (∀ q ∈ s.jpMap, q ∈ n.jpMap) &&
        (match act.write with
        | none => true
        | some r => decide (ValueRel n.varMap atom act.input) && decide (jpProtected ctx r s.jpMap)) &&
        VarMap.allMem n.varMap s.varMap (fun p kept =>
          if p.1 = dst then
            match act.write with
            | none => decide (ValueRel n.varMap atom p.2)
            | some r => decide (p.2 = .reg r)
          else kept &&
            match act.write with
            | none => true
            | some r => avoids r p.2)
  | _, _ => false

theorem value_sound {m : VarMap} {env : MonoEnv} {st : IRState}
    (hm : ∀ p ∈ m, ∃ v, env.vars p.1 = some v ∧ p.2.Matches st v)
    {a : MonoAtom} {rep : VarRep} (h : ValueRel m a rep) :
    ∃ v, evalAtom env a = some v ∧ rep.Matches st v := by
  cases a with
  | var x => exact hm (x, rep) h
  | lit l =>
    subst rep
    refine ⟨litVal l, rfl, ?_⟩
    cases l
    all_goals simp [literalRep, litVal, VarRep.Matches]
  | erased =>
    subst rep
    exact ⟨.erased, rfl, True.intro⟩

theorem matches_write (r : VReg) (w : UInt64) (st : IRState) (rep : VarRep) :
    ∀ v, avoids r rep = true → rep.Matches st v → rep.Matches (st.setVReg r w) v := by
  induction rep using VarRep.rec
    (motive_2 := fun fs => ∀ vs, fs.all (avoids r) = true →
      VarRep.MatchesList st fs vs → VarRep.MatchesList (st.setVReg r w) fs vs)
  all_goals intros
  case joinedStep t p v ha hm =>
    have hn : r ≠ t ∧ r ≠ p := by simpa [avoids] using ha
    simpa [VarRep.Matches, IRState.setVReg, Ne.symm hn.1, Ne.symm hn.2] using hm
  case joinedPair t x y v ha hm =>
    have hn : r ≠ t ∧ r ≠ x ∧ r ≠ y := by simpa [avoids, Bool.and_eq_true, and_assoc] using ha
    simpa [VarRep.Matches, IRState.setVReg, Ne.symm hn.1, Ne.symm hn.2.1, Ne.symm hn.2.2] using hm
  case unitAny v _ hm => exact hm
  case joinedStruct t okRep e ih v ha hm =>
    have hn : r ≠ t ∧ r ≠ e ∧ avoids r okRep = true := by
      simpa [avoids, Bool.and_eq_true, and_assoc] using ha
    have hrt : (st.setVReg r w).vregs t = st.vregs t := by
      simp [IRState.setVReg, Ne.symm hn.1]
    have hre : (st.setVReg r w).vregs e = st.vregs e := by
      simp [IRState.setVReg, Ne.symm hn.2.1]
    by_cases hzero : st.vregs t = 0
    · simp only [VarRep.Matches, hrt, hzero, ite_true] at hm ⊢
      obtain ⟨payload, hv, hok⟩ := hm
      exact ⟨payload, hv, ih payload hn.2.2 hok⟩
    · simp only [VarRep.Matches, hrt, hre, hzero, ite_false] at hm ⊢
      exact hm
  case boolReg s v ha hm =>
    cases v
    all_goals simp_all [avoids, VarRep.Matches, IRState.setVReg, Ne.symm]
  case reg s v ha hm =>
    cases v
    all_goals simp_all [avoids, VarRep.Matches, IRState.setVReg, Ne.symm]
  case constScalar v x ha hm =>
    cases x
    all_goals exact hm
  case constNat v x ha hm =>
    cases x
    all_goals exact hm
  case erased x ha hm =>
    cases x
    all_goals exact hm
  case ctorTag t fs ih v ha hm =>
    cases v
    all_goals simp_all [avoids, VarRep.Matches]
  case nil vs ha hm =>
    cases vs
    all_goals simp_all [VarRep.MatchesList]
  case cons f fs ih ihs vs ha hm =>
    cases vs
    all_goals simp_all [VarRep.MatchesList, List.all_eq_true]

theorem jp_write {ctx : LowerCtx} {r : VReg} {roots : List (MonoVar × Nat)}
    (hp : jpProtected ctx r roots) {jps : List (MonoVar × MonoJp)} {st : IRState}
    (h : JpEnvRel ctx roots jps st) (w : UInt64) : JpEnvRel ctx roots jps (st.setVReg r w) := by
  obtain ⟨hr, hc⟩ := hp
  generalize he : jpClosure ctx roots = ids at hr hc
  clear he
  induction h with
  | @mk jm js st hv hj ih =>
    refine .mk ?_ ?_
    · intro q hq
      obtain ⟨jp, n, hfind, hn, hb, hparams, hlive, hvars⟩ := hv q hq
      obtain ⟨n', hn', hs, _⟩ := hc _ (hr q hq)
      have he : n' = n := Option.some.inj (hn'.symm.trans hn)
      subst n'
      refine ⟨jp, n, hfind, hn, hb, hparams, hlive, ?_⟩
      intro p hpm hnot
      obtain ⟨v, he, hm⟩ := hvars p hpm hnot
      exact ⟨v, he, matches_write r w st p.2 v (hs p hpm) hm⟩
    · intro q hq jp n hf hn
      obtain ⟨n', hn', _, hs⟩ := hc _ (hr q hq)
      have he : n' = n := Option.some.inj (hn'.symm.trans hn)
      subst n'
      exact ih q hq jp n hf hn hs

theorem action_run {ctx : LowerCtx} {n s : LowerNode} {act : Action}
    (ha : action? ctx n s = some act) (ic : IRCursor) (blk : Block)
    (hf : n.irLoc.func? ctx.target = some ic.func) (hb : ic.bid = n.irLoc.blockId)
    (hblk : findBlock? ic.func.blocks.toList ic.bid = some blk)
    (hs : ic.stmts = blk.stmts.toList.drop n.irLoc.stmtIdx) :
    s.irLoc.func? ctx.target = some ic.func ∧ ic.bid = s.irLoc.blockId ∧
    IRSegs ctx.target ic
      { ic with stmts := blk.stmts.toList.drop s.irLoc.stmtIdx, st := act.apply ic.st } := by
  unfold action? at ha
  by_cases he : s.irLoc = n.irLoc
  · simp [he] at ha
    subst act
    exact ⟨he ▸ hf, he ▸ hb, by simpa [he, Action.apply, ← hs] using IRSegs.refl ic⟩
  · have hg : s.irLoc = { n.irLoc with stmtIdx := n.irLoc.stmtIdx + 1 } := by
      by_cases hn : s.irLoc = { n.irLoc with stmtIdx := n.irLoc.stmtIdx + 1 }
      · exact hn
      · simp [he, hn] at ha
    rw [ite_eq_right he, ite_eq_right (not_not_intro hg)] at ha
    simp only [hf] at ha
    dsimp only [Bind.bind, Option.bind] at ha
    rw [← hb, hblk] at ha
    dsimp only [Bind.bind, Option.bind] at ha
    cases hd : blk.stmts.toList.drop n.irLoc.stmtIdx with
    | nil => simp [hd] at ha
    | cons stmt rest =>
      cases stmt
      all_goals simp only [hd] at ha
      all_goals try contradiction
      all_goals injection ha with heq
      all_goals subst act
      all_goals refine ⟨?_, ?_, ?_⟩
      all_goals try simpa [hg, IRLoc.func?] using hf
      all_goals try simpa [hg] using hb
      all_goals
        have hrest : blk.stmts.toList.drop s.irLoc.stmtIdx = rest := by
          simp [hg, List.drop_add_one_eq_tail_drop, hd]
        rw [hrest]
        exact IRSegs.single (IRStep.plain (hs.trans hd) rfl rfl)

theorem action_matches (act : Action) (st : IRState) (r : VReg) (v : MonoVal)
    (hr : act.write = some r) (hv : act.input.Matches st v) :
    (VarRep.reg r).Matches (act.apply st) v := by
  cases act
  all_goals cases v
  all_goals simp_all [Action.write, Action.input, Action.apply, VarRep.Matches, IRState.setVReg]

theorem action_preserves (act : Action) (st : IRState) (rep : VarRep) (v : MonoVal)
    (h : match act.write with | none => True | some r => avoids r rep = true)
    (hm : rep.Matches st v) : rep.Matches (act.apply st) v := by
  cases act with
  | zero => exact hm
  | imm r w => exact matches_write r w st rep v h hm
  | mov r s => exact matches_write r (st.vregs s) st rep v h hm

theorem jp_subset {ctx : LowerCtx} {a b : List (MonoVar × Nat)} {jps} {st}
    (h : ∀ q ∈ a, q ∈ b) (hr : JpEnvRel ctx b jps st) : JpEnvRel ctx a jps st := by
  cases hr with
  | mk hv hj => exact .mk (fun q hq => hv q (h q hq)) (fun q hq => hj q (h q hq))

/-- Every accepted value node simulates one source step with zero or one local IR step. -/
theorem checkValue_sound : RuleSound checkValue := by
  intro ctx n h
  simp only [checkValue, Bool.and_eq_true] at h
  obtain ⟨_, h⟩ := h
  split at h
  next dst atom body j hcode hsucc =>
    split at h
    next => contradiction
    next s hn =>
      split at h
      next => contradiction
      next act ha =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, VarMap.allMem_eq, List.all_eq_true] at h
        obtain ⟨⟨⟨⟨⟨_, hbody⟩, hdepth⟩, hjps⟩, hwrite⟩, hvars⟩ := h
        intro ks x ms ic cs hrel
        obtain ⟨code, env, k, mc, hms, hc, hk, hd, hf, hb, ⟨blk, hblk, hstmts⟩,
          hm, hh, hsp, hro, hv, hj⟩ := hrel
        subst ms
        rw [hc, hcode]
        refine ⟨?_, ?_⟩
        · intro y hstep
          cases hstep
        · intro code' env' k' mc' hstep
          cases hstep with
          | letVal heval =>
            rename_i val
            have hatom : evalAtom env atom = some val := by
              cases he : evalAtom env atom with
              | none => simp [evalRhs, he] at heval
              | some v =>
                simp only [evalRhs, he, RhsOut.val.injEq] at heval
                obtain ⟨rfl, rfl⟩ := heval
                rfl
            have hmc : mc' = mc := by
              simpa [evalRhs, hatom] using heval.symm
            subst mc'
            obtain ⟨hf', hb', hseg⟩ := action_run ha ic blk hf hb hblk hstmts
            refine ⟨j, by simp [LowerCtx.succsOf, hsucc], s, ks, _, cs, hn, StackSegs.of_segs hseg cs, ?_⟩
            refine ⟨body, env.bind dst val, k, mc, rfl, hbody.symm, hdepth.move hk, hdepth.depth hd, hf', hb',
              ⟨blk, hblk, rfl⟩, ?_, hh, ?_, ?_, ?_, ?_⟩
            · cases act
              all_goals exact hm
            · cases act
              all_goals exact hsp
            · cases act
              all_goals exact hro
            · intro p hp
              have hpv := hvars p hp
              by_cases he : p.1 = dst
              · simp only [he, ↓reduceIte] at hpv
                refine ⟨val, by simp [MonoEnv.bind, he], ?_⟩
                cases hw : act.write with
                | none =>
                  rw [hw] at hpv
                  obtain ⟨v, hev, hmatch⟩ := value_sound hv (of_decide_eq_true hpv)
                  have heq := Option.some.inj (hev.symm.trans hatom)
                  subst v
                  cases act
                  all_goals simp_all [Action.write, Action.apply]
                | some r =>
                  rw [hw] at hpv
                  have hpreg : p.2 = .reg r := of_decide_eq_true hpv
                  rw [hpreg]
                  rw [hw] at hwrite
                  obtain ⟨hinput, _⟩ := Bool.and_eq_true_iff.mp hwrite
                  obtain ⟨v, hev, hmatch⟩ := value_sound hv (of_decide_eq_true hinput)
                  have heq := Option.some.inj (hev.symm.trans hatom)
                  subst v
                  exact action_matches act ic.st r val hw hmatch
              · simp only [he, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hpv
                obtain ⟨v, hev, hmatch⟩ := hv p hpv.1
                refine ⟨v, by simpa [MonoEnv.bind, he] using hev, ?_⟩
                apply action_preserves act ic.st p.2 v ?_ hmatch
                cases hw : act.write
                · trivial
                · simpa [hw] using hpv.2
            · have hj' := jp_subset hjps hj
              cases act with
              | zero => exact hj'
              | imm r v =>
                simp only [Action.write, Bool.and_eq_true, decide_eq_true_eq] at hwrite
                exact jp_write hwrite.2 hj' v
              | mov r t =>
                simp only [Action.write, Bool.and_eq_true, decide_eq_true_eq] at hwrite
                exact jp_write hwrite.2 hj' (ic.st.vregs t)
          | letCall heval =>
            cases he : evalAtom env atom
            all_goals simp [evalRhs, he] at heval
  next => contradiction

/-- The shared Step 6 constant-materialization example is accepted. -/
theorem materialized_ok : checkValue witnessCtx witnessNode0 = true := by decide

theorem materialized_simulation : NodeSimulation witnessCtx witnessNode0 :=
  checkValue_sound _ _ materialized_ok

/-- Small concrete contexts for exact natural constants and register copies. -/
def valueContext (n s : LowerNode) (stmts : Array Stmt) : LowerCtx :=
  { source := { entry := `entry, decls := [{ name := `entry, params := [0], body := n.srcCode }] }
    rodata := []
    target := { entry := { name := "value", params := #[0], blocks := #[
      { id := 0, stmts := stmts, term := .ret 2 }] }, rodata := ByteArray.empty }
    cert := { nodes := .ofArray #[n, s], entry := 0, helpers := #[] } }

def natNode : LowerNode :=
  { witnessNode0 with srcCode := .letBind 1 (.atom (.lit (.nat 42))) (.ret 1) }

def natSucc : LowerNode :=
  { witnessNode1 with irLoc := ⟨none, 0, 0⟩, varMap := [(1, .constNat 42)] }

theorem nat_ok : checkValue (valueContext natNode natSucc #[]) natNode = true := by decide

theorem nat_simulation : NodeSimulation (valueContext natNode natSucc #[]) natNode :=
  checkValue_sound _ _ nat_ok

def movNode : LowerNode :=
  { witnessNode0 with srcCode := .letBind 2 (.atom (.var 1)) (.ret 2), varMap := [(1, .reg 1)] }

def movSucc : LowerNode :=
  { witnessNode1 with srcCode := .ret 2, varMap := [(2, .reg 2), (1, .reg 1)] }

theorem mov_ok :
    checkValue (valueContext movNode movSucc #[.mov 2 1]) movNode = true := by
  simp [checkValue, valueContext, movNode, movSucc, witnessNode0, witnessNode1, action?,
    IRLoc.func?, findBlock?, Action.write, Action.input, ValueRel, avoids, jpProtected, jpClosure]
  decide

theorem mov_simulation : NodeSimulation (valueContext movNode movSucc #[.mov 2 1]) movNode :=
  checkValue_sound _ _ mov_ok

theorem wrong_constant_rejected :
    checkValue (valueContext witnessNode0 witnessNode1 #[.constImm 1 41]) witnessNode0 = false := by
  decide

def clobberNode : LowerNode := { witnessNode0 with varMap := [(0, .reg 1)] }

def clobberSucc : LowerNode := { witnessNode1 with varMap := [(1, .reg 1), (0, .reg 1)] }

theorem clobber_rejected :
    checkValue (valueContext clobberNode clobberSucc #[.constImm 1 42]) clobberNode = false := by
  simp [checkValue, valueContext, clobberNode, clobberSucc, witnessNode0, witnessNode1, action?,
    IRLoc.func?, findBlock?, Action.write, Action.input, ValueRel, avoids]

open LowerRegFacts

/-- Register `r` is known to equal `1`, either directly via `.eqImm r 1` or because it is
    non-zero (`.neZero r`) and boolean-valued (`.isBit r` or tracked as `.boolReg r` in `m`). -/
def isKnownOne (facts : List RegFact) (m : VarMap) (r : VReg) : Bool :=
  decide (.eqImm r 1 ∈ facts) ||
    (decide (.neZero r ∈ facts) &&
      (decide (.isBit r ∈ facts) || m.any (fun p => p.2 == .boolReg r)))

theorem isKnownOne_sound {facts m r st} {env : MonoEnv}
    (h : isKnownOne facts m r = true) (hf : FactsHold facts st)
    (hv : ∀ p ∈ m, ∃ val, env.vars p.1 = some val ∧ p.2.Matches st val) :
    st.vregs r = 1 := by
  rcases Bool.or_eq_true_iff.mp h with heq | hnz
  · exact hf _ (of_decide_eq_true heq)
  · obtain ⟨hnz, hbit⟩ := Bool.and_eq_true_iff.mp hnz
    have hne : st.vregs r ≠ 0 := hf _ (of_decide_eq_true hnz)
    have h01 : st.vregs r = 0 ∨ st.vregs r = 1 := by
      rcases Bool.or_eq_true_iff.mp hbit with hb | hm
      · exact hf _ (of_decide_eq_true hb)
      · obtain ⟨p, hp, hbr⟩ := List.any_eq_true.mp hm
        have hbr : p.2 = .boolReg r := eq_of_beq hbr
        obtain ⟨val, _, hvm⟩ := hv p hp
        rw [hbr] at hvm
        cases val with
        | scalar v =>
          simp only [VarRep.Matches] at hvm
          simpa [hvm.1] using hvm.2
        | ctor tag fields =>
          cases fields with
          | nil =>
            simp only [VarRep.Matches] at hvm
            obtain ⟨_, hle, hval⟩ := hvm
            cases tag with
            | zero => exact Or.inl hval
            | succ t =>
              cases t with
              | zero => exact Or.inr hval
              | succ _ => omega
          | cons _ _ => simp [VarRep.Matches] at hvm
        | _ => simp [VarRep.Matches] at hvm
    rcases h01 with h0 | h1
    · exact absurd h0 hne
    · exact h1

/-- Register `r` is known to be non-zero, via `.neZero r` or `.eqImm r w` with `w ≠ 0`. -/
def isKnownNeZero (facts : List RegFact) (r : VReg) : Bool :=
  decide (.neZero r ∈ facts) ||
    facts.any fun
      | .eqImm r' w => r' == r && w != 0
      | _ => false

theorem isKnownNeZero_sound {facts r st}
    (h : isKnownNeZero facts r = true) (hf : FactsHold facts st) : st.vregs r ≠ 0 := by
  rcases Bool.or_eq_true_iff.mp h with hnz | heq
  · exact hf _ (of_decide_eq_true hnz)
  · obtain ⟨f, hfm, hfc⟩ := List.any_eq_true.mp heq
    cases f with
    | eqImm r' w =>
      obtain ⟨hr, hw⟩ := Bool.and_eq_true_iff.mp hfc
      have hr : r' = r := eq_of_beq hr
      subst hr
      have hw : w ≠ 0 := by simpa using hw
      have hst : st.vregs r' = w := hf _ hfm
      simpa [hst] using hw
    | _ => simp at hfc

/-- A zero-instruction binding or jump may read a certified constant-equivalent register. -/
def reuseAtom (facts : List RegFact) (m : VarMap) (a : MonoAtom) (rep : VarRep) : Bool :=
  match rep with
  | .reg r =>
    let sameImm (r1 : VReg) : Bool :=
      (isKnownOne facts m r1 && isKnownOne facts m r) ||
      facts.any fun
        | .eqImm r' w => r' == r1 && decide (.eqImm r w ∈ facts)
        | _ => false
    let has (rep : VarRep) := match rep with
      | .constScalar w => decide (.eqImm r w ∈ facts) || (w == 1 && isKnownOne facts m r)
      | .reg r1 => sameImm r1
      | _ => false
    match a with
    | .lit l => has (literalRep l)
    | .var x => m.any (fun p => decide (p.1 = x) && has p.2)
    | .erased => false
  | .boolReg r =>
    let sameBoolImm (r1 : VReg) : Bool :=
      (isKnownOne facts m r1 && isKnownOne facts m r) ||
      facts.any fun
        | .eqImm r' w => r' == r1 && (w == 0 || w == 1) && decide (.eqImm r w ∈ facts)
        | _ => false
    let has (rep : VarRep) := match rep with
      | .ctorTag 0 [] => decide (.eqImm r 0 ∈ facts)
      | .ctorTag 1 [] => isKnownOne facts m r
      | .boolReg r1 => sameBoolImm r1
      | .reg r1 => (r1 == r && hasMask facts r 1) || sameBoolImm r1
      | _ => false
    match a with
    | .var x => m.any (fun p => decide (p.1 = x) && has p.2)
    | _ => false
  | .joinedStep tr pr =>
    let has (rep : VarRep) := match rep with
      | .ctorTag 0 [.reg r1, .erased] => r1 == pr && decide (.eqImm tr 0 ∈ facts)
      | .ctorTag 1 [.reg r1, .erased] => r1 == pr && isKnownNeZero facts tr
      | .ctorTag 0 [.constScalar w, .erased] =>
        decide (.eqImm tr 0 ∈ facts) && decide (.eqImm pr w ∈ facts)
      | .ctorTag 1 [.constScalar w, .erased] =>
        isKnownNeZero facts tr && decide (.eqImm pr w ∈ facts)
      | _ => false
    match a with
    | .var x => m.any (fun p => decide (p.1 = x) && has p.2)
    | _ => false
  | .joinedStruct tr .unitAny pr =>
    -- A step without a value: on success the payload register holds nothing that is read.
    let has (rep : VarRep) := match rep with
      | .ctorTag 0 [u, .erased] =>
        (match u with | .erased | .unitAny | .ctorTag 0 [] => true | _ => false) &&
          decide (.eqImm tr 0 ∈ facts)
      | .ctorTag 1 [.reg r1, .erased] => r1 == pr && isKnownNeZero facts tr
      | .ctorTag 1 [.constScalar w, .erased] =>
        isKnownNeZero facts tr && decide (.eqImm pr w ∈ facts)
      | _ => false
    match a with
    | .var x => m.any (fun p => decide (p.1 = x) && has p.2)
    | _ => false
  | _ => false

private theorem bit_of_and_one {w : UInt64} (h : w &&& 1 = w) : w = 0 ∨ w = 1 := by
  have hle : w.toNat < 2 := by
    have hnat : (w &&& 1).toNat = w.toNat := congrArg UInt64.toNat h
    rw [UInt64.toNat_and] at hnat
    have h1 : (1 : UInt64).toNat = 1 := rfl
    rw [h1] at hnat
    have hle1 : w.toNat &&& 1 ≤ 1 := Nat.and_le_right
    omega
  by_cases h0 : w.toNat = 0
  · left
    apply UInt64.toNat_inj.mp
    exact h0
  · right
    apply UInt64.toNat_inj.mp
    change w.toNat = 1
    omega

private theorem joinedStep_ctor_matches {st : IRState} {tr pr : VReg} {tag : Nat} {val : MonoVal}
    {r0 : VarRep}
    (hvm : (VarRep.ctorTag tag [r0, .erased]).Matches st val)
    (htag : (tag = 0 ∧ st.vregs tr = 0) ∨ (tag = 1 ∧ st.vregs tr ≠ 0))
    (hpay : ∀ v0, r0.Matches st v0 → v0 = .scalar (st.vregs pr)) :
    (VarRep.joinedStep tr pr).Matches st val := by
  cases val with
  | ctor t' vs =>
    cases vs with
    | nil => simp [VarRep.Matches, VarRep.MatchesList] at hvm
    | cons v0 vs1 =>
      cases vs1 with
      | nil => simp [VarRep.Matches, VarRep.MatchesList] at hvm
      | cons v1 vs2 =>
        cases vs2 with
        | cons _ _ => simp [VarRep.Matches, VarRep.MatchesList] at hvm
        | nil =>
          obtain ⟨rfl, hm0, hm1, _⟩ := hvm
          cases v1 with
          | erased =>
            have hv0 := hpay v0 hm0
            subst hv0
            rcases htag with ⟨rfl, h0⟩ | ⟨rfl, hne⟩
            · simp [VarRep.Matches, h0]
            · simp [VarRep.Matches, hne]
          | _ => simp [VarRep.Matches] at hm1
  | _ => simp [VarRep.Matches] at hvm

/-- A step whose success has no value: the tag decides, and only a failure reads the payload. -/
private theorem joinedUnit_ctor_matches {st : IRState} {tr pr : VReg} {tag : Nat} {val : MonoVal}
    {r0 : VarRep}
    (hvm : (VarRep.ctorTag tag [r0, .erased]).Matches st val)
    (h : (tag = 0 ∧ st.vregs tr = 0 ∧ ∀ v0, r0.Matches st v0 → v0 = .erased ∨ v0 = .ctor 0 []) ∨
      (tag = 1 ∧ st.vregs tr ≠ 0 ∧ ∀ v0, r0.Matches st v0 → v0 = .scalar (st.vregs pr))) :
    (VarRep.joinedStruct tr .unitAny pr).Matches st val := by
  cases val with
  | ctor t' vs =>
    match vs, hvm with
    | [], hvm => simp [VarRep.Matches, VarRep.MatchesList] at hvm
    | [_], hvm => simp [VarRep.Matches, VarRep.MatchesList] at hvm
    | _ :: _ :: _ :: _, hvm => simp [VarRep.Matches, VarRep.MatchesList] at hvm
    | [v0, v1], hvm =>
      obtain ⟨rfl, hm0, hm1, _⟩ := hvm
      cases v1 with
      | erased =>
        rcases h with ⟨rfl, h0, hu⟩ | ⟨rfl, hne, hp⟩
        · simp only [VarRep.Matches, h0, ↓reduceIte]
          exact ⟨v0, rfl, hu v0 hm0⟩
        · simp only [VarRep.Matches, hne, ↓reduceIte, hp v0 hm0]
      | _ => simp [VarRep.Matches] at hm1
  | _ => simp [VarRep.Matches] at hvm

private theorem reuse_joinedUnit {facts m a tr pr st env}
    (h : reuseAtom facts m a (.joinedStruct tr .unitAny pr) = true) (hf : FactsHold facts st)
    (hv : ∀ p ∈ m, ∃ val, env.vars p.1 = some val ∧ p.2.Matches st val) :
    ∃ val, evalAtom env a = some val ∧ (VarRep.joinedStruct tr .unitAny pr).Matches st val := by
  unfold reuseAtom at h
  cases a with
  | var x =>
    dsimp only at h
    obtain ⟨p, hp, hh⟩ := List.any_eq_true.mp h
    obtain ⟨hx, hh⟩ := Bool.and_eq_true_iff.mp hh
    have hx : p.1 = x := of_decide_eq_true hx
    obtain ⟨val, hev, hvm⟩ := hv p hp
    have he : evalAtom env (.var x) = some val := by simpa [evalAtom, hx] using hev
    refine ⟨val, he, ?_⟩
    split at hh
    · rename_i u hrp
      rw [hrp] at hvm
      obtain ⟨hu, htr0⟩ := Bool.and_eq_true_iff.mp hh
      refine joinedUnit_ctor_matches hvm (Or.inl ⟨rfl, hf _ (of_decide_eq_true htr0), fun v0 hm0 => ?_⟩)
      split at hu
      · cases v0
        all_goals simp_all [VarRep.Matches]
      · simpa only [VarRep.Matches] using hm0
      · cases v0 with
        | ctor t fs => cases fs <;> simp_all [VarRep.Matches, VarRep.MatchesList]
        | _ => simp [VarRep.Matches] at hm0
      · cases hu
    · rename_i r1 hrp
      rw [hrp] at hvm
      obtain ⟨hr1, htrnz⟩ := Bool.and_eq_true_iff.mp hh
      have hr1 : r1 = pr := eq_of_beq hr1
      subst hr1
      refine joinedUnit_ctor_matches hvm (Or.inr ⟨rfl, isKnownNeZero_sound htrnz hf, fun v0 hm0 => ?_⟩)
      cases v0
      all_goals simp_all [VarRep.Matches]
    · rename_i w hrp
      rw [hrp] at hvm
      obtain ⟨htrnz, hprw⟩ := Bool.and_eq_true_iff.mp hh
      have hpr : st.vregs pr = w := hf _ (of_decide_eq_true hprw)
      refine joinedUnit_ctor_matches hvm (Or.inr ⟨rfl, isKnownNeZero_sound htrnz hf, fun v0 hm0 => ?_⟩)
      cases v0
      all_goals simp_all [VarRep.Matches]
    · cases hh
  | lit _ => contradiction
  | erased => contradiction

theorem reuse_matches {facts m a rep st env}
    (h : reuseAtom facts m a rep = true) (hf : FactsHold facts st)
    (hv : ∀ p ∈ m, ∃ val, env.vars p.1 = some val ∧ p.2.Matches st val) :
    ∃ val, evalAtom env a = some val ∧ rep.Matches st val := by
  by_cases hunit : ∃ tr pr, rep = .joinedStruct tr .unitAny pr
  · obtain ⟨tr, pr, rfl⟩ := hunit
    exact reuse_joinedUnit h hf hv
  cases rep
  all_goals try simp [reuseAtom] at h
  next r =>
    cases a with
    | lit l =>
      dsimp only at h
      have hlit : ∃ w, literalRep l = .constScalar w ∧ st.vregs r = w := by
        cases l
        all_goals simp only [literalRep] at h ⊢
        all_goals try contradiction
        all_goals
          rcases Bool.or_eq_true_iff.mp h with hmem | h1
          · exact ⟨_, rfl, hf _ (of_decide_eq_true hmem)⟩
          · obtain ⟨hw1, hk1⟩ := Bool.and_eq_true_iff.mp h1
            have hw1' := eq_of_beq hw1
            exact ⟨_, rfl, (isKnownOne_sound hk1 hf hv).trans hw1'.symm⟩
      obtain ⟨w, hl, hr⟩ := hlit
      obtain ⟨val, he, hvm⟩ := value_sound hv (show ValueRel m (.lit l) (.constScalar w) from hl.symm)
      refine ⟨val, he, ?_⟩
      cases val
      all_goals simp_all [VarRep.Matches]
    | var x =>
      dsimp only at h
      obtain ⟨p, hp, hh⟩ := List.any_eq_true.mp h
      obtain ⟨hx, hh⟩ := Bool.and_eq_true_iff.mp hh
      have hx : p.1 = x := of_decide_eq_true hx
      obtain ⟨val, hev, hvm⟩ := hv p hp
      have he : evalAtom env (.var x) = some val := by simpa [evalAtom, hx] using hev
      refine ⟨val, he, ?_⟩
      cases hrp : p.2
      all_goals simp only [hrp] at hh hvm
      all_goals try contradiction
      · rename_i r1
        rcases Bool.or_eq_true_iff.mp hh with h1 | hh
        · obtain ⟨h1a, h1b⟩ := Bool.and_eq_true_iff.mp h1
          have hw1 : st.vregs r1 = 1 := isKnownOne_sound h1a hf hv
          have hw2 : st.vregs r = 1 := isKnownOne_sound h1b hf hv
          cases val
          all_goals simp_all [VarRep.Matches]
        · obtain ⟨f, hfm, hfc⟩ := List.any_eq_true.mp hh
          cases f with
          | eqImm r' w =>
            obtain ⟨hr1, hr2⟩ := Bool.and_eq_true_iff.mp hfc
            have hr1 : r' = r1 := eq_of_beq hr1
            subst hr1
            have hw1 : st.vregs r' = w := hf _ hfm
            have hw2 : st.vregs r = w := hf _ (of_decide_eq_true hr2)
            cases val
            all_goals simp_all [VarRep.Matches]
          | _ => simp at hfc
      · rename_i w
        have hr : st.vregs r = w := by
          rcases Bool.or_eq_true_iff.mp hh with hmem | h1
          · exact hf _ (of_decide_eq_true hmem)
          · obtain ⟨hw1, hk1⟩ := Bool.and_eq_true_iff.mp h1
            exact (isKnownOne_sound hk1 hf hv).trans (eq_of_beq hw1).symm
        cases val
        all_goals simp_all [VarRep.Matches]
    | erased => contradiction
  next r =>
    cases a with
    | var x =>
      dsimp only at h
      obtain ⟨p, hp, hh⟩ := List.any_eq_true.mp h
      obtain ⟨hx, hh⟩ := Bool.and_eq_true_iff.mp hh
      have hx : p.1 = x := of_decide_eq_true hx
      obtain ⟨val, hev, hvm⟩ := hv p hp
      have he : evalAtom env (.var x) = some val := by simpa [evalAtom, hx] using hev
      refine ⟨val, he, ?_⟩
      cases hrp : p.2
      all_goals simp only [hrp] at hh hvm
      all_goals try contradiction
      · rename_i r1
        rcases Bool.or_eq_true_iff.mp hh with hsame | hsb
        · obtain ⟨hr1, hmask⟩ := Bool.and_eq_true_iff.mp hsame
          have hr1 : r1 = r := eq_of_beq hr1
          subst hr1
          have hbit : st.vregs r1 = 0 ∨ st.vregs r1 = 1 := bit_of_and_one (hasMask_sound hf hmask)
          cases val
          all_goals simp_all [VarRep.Matches]
        · rcases Bool.or_eq_true_iff.mp hsb with h1 | hh
          · obtain ⟨h1a, h1b⟩ := Bool.and_eq_true_iff.mp h1
            have hw1 : st.vregs r1 = 1 := isKnownOne_sound h1a hf hv
            have hw2 : st.vregs r = 1 := isKnownOne_sound h1b hf hv
            cases val
            all_goals simp_all [VarRep.Matches]
          · obtain ⟨f, hfm, hfc⟩ := List.any_eq_true.mp hh
            cases f with
            | eqImm r' w =>
              obtain ⟨hb, hr2⟩ := Bool.and_eq_true_iff.mp hfc
              obtain ⟨hr1, hw01⟩ := Bool.and_eq_true_iff.mp hb
              have hr1 : r' = r1 := eq_of_beq hr1
              subst hr1
              have hw1 : st.vregs r' = w := hf _ hfm
              have hw2 : st.vregs r = w := hf _ (of_decide_eq_true hr2)
              have hw01 : w = 0 ∨ w = 1 := by simpa using hw01
              cases val
              all_goals simp_all [VarRep.Matches]
            | _ => simp at hfc
      · rename_i r1
        rcases Bool.or_eq_true_iff.mp hh with h1 | hh
        · obtain ⟨h1a, h1b⟩ := Bool.and_eq_true_iff.mp h1
          have hw1 : st.vregs r1 = 1 := isKnownOne_sound h1a hf hv
          have hw2 : st.vregs r = 1 := isKnownOne_sound h1b hf hv
          cases val
          all_goals simp_all [VarRep.Matches]
        · obtain ⟨f, hfm, hfc⟩ := List.any_eq_true.mp hh
          cases f with
          | eqImm r' w =>
            obtain ⟨hb, hr2⟩ := Bool.and_eq_true_iff.mp hfc
            obtain ⟨hr1, _⟩ := Bool.and_eq_true_iff.mp hb
            have hr1 : r' = r1 := eq_of_beq hr1
            subst hr1
            have hw1 : st.vregs r' = w := hf _ hfm
            have hw2 : st.vregs r = w := hf _ (of_decide_eq_true hr2)
            cases val
            all_goals simp_all [VarRep.Matches]
          | _ => simp at hfc
      · rename_i tag fs
        cases tag with
        | zero =>
          cases fs with
          | nil =>
            have hr : st.vregs r = 0 := hf _ (of_decide_eq_true hh)
            cases val with
            | ctor tag fields =>
              cases fields with
              | nil =>
                simp only [VarRep.Matches] at hvm ⊢
                obtain ⟨rfl, _⟩ := hvm
                exact ⟨trivial, Nat.zero_le 1, hr⟩
              | cons _ _ => simp [VarRep.Matches, VarRep.MatchesList] at hvm
            | _ => simp [VarRep.Matches] at hvm
          | cons _ _ => simp at hh
        | succ t =>
          cases t with
          | zero =>
            cases fs with
            | nil =>
              have hr : st.vregs r = 1 := isKnownOne_sound hh hf hv
              cases val with
              | ctor tag fields =>
                cases fields with
                | nil =>
                  simp only [VarRep.Matches] at hvm ⊢
                  obtain ⟨rfl, _⟩ := hvm
                  exact ⟨trivial, Nat.le_refl 1, hr⟩
                | cons _ _ => simp [VarRep.Matches, VarRep.MatchesList] at hvm
              | _ => simp [VarRep.Matches] at hvm
            | cons _ _ => simp at hh
          | succ _ => simp at hh
    | lit _ => contradiction
    | erased => contradiction
  next tr pr =>
    cases a with
    | var x =>
      dsimp only at h
      obtain ⟨p, hp, hh⟩ := List.any_eq_true.mp h
      obtain ⟨hx, hh⟩ := Bool.and_eq_true_iff.mp hh
      have hx : p.1 = x := of_decide_eq_true hx
      obtain ⟨val, hev, hvm⟩ := hv p hp
      have he : evalAtom env (.var x) = some val := by simpa [evalAtom, hx] using hev
      refine ⟨val, he, ?_⟩
      split at hh
      · rename_i reg0 hrp
        rw [hrp] at hvm
        obtain ⟨hreq, htr0⟩ := Bool.and_eq_true_iff.mp hh
        have hreq : reg0 = pr := eq_of_beq hreq
        subst hreq
        refine joinedStep_ctor_matches hvm (Or.inl ⟨rfl, hf _ (of_decide_eq_true htr0)⟩) ?_
        intro v0 hm0
        cases v0
        all_goals simp_all [VarRep.Matches]
      · rename_i reg0 hrp
        rw [hrp] at hvm
        obtain ⟨hreq, htrnz⟩ := Bool.and_eq_true_iff.mp hh
        have hreq : reg0 = pr := eq_of_beq hreq
        subst hreq
        refine joinedStep_ctor_matches hvm (Or.inr ⟨rfl, isKnownNeZero_sound htrnz hf⟩) ?_
        intro v0 hm0
        cases v0
        all_goals simp_all [VarRep.Matches]
      · rename_i w0 hrp
        rw [hrp] at hvm
        obtain ⟨htr0, hprw⟩ := Bool.and_eq_true_iff.mp hh
        have hpr : st.vregs pr = w0 := hf _ (of_decide_eq_true hprw)
        refine joinedStep_ctor_matches hvm (Or.inl ⟨rfl, hf _ (of_decide_eq_true htr0)⟩) ?_
        intro v0 hm0
        cases v0
        all_goals simp_all [VarRep.Matches]
      · rename_i w0 hrp
        rw [hrp] at hvm
        obtain ⟨htrnz, hprw⟩ := Bool.and_eq_true_iff.mp hh
        have hpr : st.vregs pr = w0 := hf _ (of_decide_eq_true hprw)
        refine joinedStep_ctor_matches hvm (Or.inr ⟨rfl, isKnownNeZero_sound htrnz hf⟩) ?_
        intro v0 hm0
        cases v0
        all_goals simp_all [VarRep.Matches]
      · cases hh
    | lit _ => contradiction
    | erased => contradiction
  next tr ok pr =>
    cases ok
    all_goals first | (exact (hunit ⟨tr, pr, rfl⟩).elim) | simp at h

def checkReuseWithFacts (fs : List RegFact) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .val && match n.srcCode, n.succs with
  | .letBind dst (.atom atom) body, [j] =>
    match ctx.cert.nodes[j]? with
    | none => false
    | some s =>
      decide (∃ p ∈ s.varMap, p.1 = dst) && decide (s.srcCode = body) &&
      decide (s.irLoc = n.irLoc) && decide (Flow n s) &&
      decide (∀ q ∈ s.jpMap, q ∈ n.jpMap) &&
      VarMap.allMem n.varMap s.varMap (fun p kept => if p.1 = dst then
          reuseAtom fs n.varMap atom p.2
        else kept)
  | _, _ => false

def checkReuseCert (rf : RegFactsCert) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkReuseWithFacts (atLoc ctx.target rf n.irLoc) ctx n

def checkReuse (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkReuseCert (computeRegFacts ctx.target) ctx n

/-- Fact-list parameterized binding checker soundness. -/
theorem checkReuseWithFacts_sound {fs ctx n dst atom body j s st env val}
    (hc : checkReuseWithFacts fs ctx n = true) (hcode : n.srcCode = .letBind dst (.atom atom) body)
    (hsucc : n.succs = [j]) (hn : ctx.cert.nodes[j]? = some s)
    (hf : FactsHold fs st)
    (hv : ∀ p ∈ n.varMap, ∃ v, env.vars p.1 = some v ∧ p.2.Matches st v)
    (he : evalAtom env atom = some val) :
    ∀ p ∈ s.varMap, ∃ v, (env.bind dst val).vars p.1 = some v ∧ p.2.Matches st v := by
  simp only [checkReuseWithFacts, hcode, hsucc, hn, Bool.and_eq_true, decide_eq_true_eq,
    VarMap.allMem_eq, List.all_eq_true] at hc
  intro p hp
  have hh := hc.2.2 p hp
  by_cases hd : p.1 = dst
  · rw [ite_eq_left hd] at hh
    obtain ⟨v, hev, hm⟩ := reuse_matches hh hf hv
    have heq := Option.some.inj (hev.symm.trans he)
    subst v
    exact ⟨val, by simp [MonoEnv.bind, hd], hm⟩
  · rw [ite_eq_right hd] at hh
    obtain ⟨v, hev, hm⟩ := hv p (of_decide_eq_true hh)
    exact ⟨v, by simpa [MonoEnv.bind, hd] using hev, hm⟩

/-- The binding checker obtains its register equality from the current semantic facts. -/
theorem checkReuse_sound {ctx n dst atom body j s st env val}
    (hc : checkReuse ctx n = true) (hcode : n.srcCode = .letBind dst (.atom atom) body)
    (hsucc : n.succs = [j]) (hn : ctx.cert.nodes[j]? = some s)
    (hf : FactsHold (atLoc ctx.target (computeRegFacts ctx.target) n.irLoc) st)
    (hv : ∀ p ∈ n.varMap, ∃ v, env.vars p.1 = some v ∧ p.2.Matches st v)
    (he : evalAtom env atom = some val) :
    ∀ p ∈ s.varMap, ∃ v, (env.bind dst val).vars p.1 = some v ∧ p.2.Matches st v :=
  checkReuseWithFacts_sound hc hcode hsucc hn hf hv he

theorem reuseWithFacts_step {K : KontSpec} {fs ctx n ks x ms ic cs}
    (hmove : ∀ {s x ic k ks cs}, s.irLoc = n.irLoc → Flow n s →
      K ctx n x ic k ks cs → K ctx s x ic k ks cs)
    (h : checkReuseWithFacts fs ctx n = true)
    (hr : StateRelWith K ctx n ks x ms ic cs)
    (hhere : FactsHold fs ic.st) :
    (∀ y, MonoStep ctx.source ctx.rodata ms (.halted y) →
      ∃ ic' z, IRSegs ctx.target ic ic' ∧ ic'.Ret z.retCode z.finalMem z.finalHost ∧
        ObsEq x y z) ∧
    (∀ code' env' k' mc', MonoStep ctx.source ctx.rodata ms (.running code' env' k' mc') →
      ∃ j ∈ ctx.succsOf n, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
        StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
        StateRelWith K ctx n' ks' x (.running code' env' k' mc') ic' cs') := by
  have hc := h
  simp only [checkReuseWithFacts, Bool.and_eq_true] at h
  obtain ⟨_, h⟩ := h
  split at h
  next dst atom body j hcode hsucc =>
    split at h
    next => contradiction
    next s hn =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨_, hbody⟩, hloc⟩, hflow⟩, hjps⟩, _⟩ := h
      obtain ⟨code, env, k, mc, hms, hcode', hk, hd, hf, hb, ⟨blk, hblk, hstmts⟩,
        hm, hh, hsp, hro, hv, hj⟩ := hr
      subst ms
      rw [hcode', hcode]
      constructor
      · intro y hs
        cases hs
      · intro code' env' k' mc' hs
        cases hs with
        | letVal heval =>
          rename_i val
          have he : evalAtom env atom = some val := by
            cases ha : evalAtom env atom with
            | none => simp [evalRhs, ha] at heval
            | some v =>
              simp only [evalRhs, ha, RhsOut.val.injEq] at heval
              obtain ⟨rfl, rfl⟩ := heval
              rfl
          have heq : mc' = mc := by simpa [evalRhs, he] using heval.symm
          subst mc'
          refine ⟨j, by simp [LowerCtx.succsOf, hsucc], s, ks, ic, cs, hn, .refl _, ?_⟩
          exact ⟨body, env.bind dst val, k, mc, rfl, hbody.symm,
            hmove hloc hflow hk, hflow.depth hd,
            hloc ▸ hf, hloc ▸ hb, ⟨blk, hblk, hloc ▸ hstmts⟩, hm, hh, hsp, hro,
            checkReuseWithFacts_sound hc hcode hsucc hn hhere hv he, jp_subset hjps hj⟩
        | letCall heval =>
          cases ha : evalAtom env atom
          all_goals simp [evalRhs, ha] at heval
  next => contradiction

theorem reuse_simulation {K : KontSpec} {P ctx n}
    (hmove : ∀ {s x ic k ks cs}, s.irLoc = n.irLoc → Flow n s →
      K ctx n x ic k ks cs → K ctx s x ic k ks cs)
    (h : checkReuse ctx n = true) : NodeSimulationWith (withFacts K) P ctx n := by
  intro ks x ms ic cs hr _
  have hr0 := hr
  obtain ⟨_, _, _, _, _, _, ⟨_, hfact⟩, _, hf, hb, ⟨blk, hblk, hstmts⟩, _⟩ := hr0
  have hhere := cursor_atLoc (hfact ic List.mem_cons_self) hf hb hblk hstmts
  exact reuseWithFacts_step
    (fun hloc hflow ⟨hk, hf'⟩ => ⟨hmove hloc hflow hk, hf'⟩) h hr hhere

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerValue."

end LeanSVM.Compiler.LowerValue

#print axioms LeanSVM.Compiler.LowerValue.reuse_matches
#print axioms LeanSVM.Compiler.LowerValue.checkReuse_sound
