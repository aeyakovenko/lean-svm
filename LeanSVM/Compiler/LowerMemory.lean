import LeanSVM.Compiler.LowerValue
import LeanSVM.Verify.Hygiene

namespace LeanSVM.Compiler.LowerMemory

open LeanSVM LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.LowerIRBridge LeanSVM.Compiler.LowerCertificate
open LeanSVM.Compiler.LowerValue LeanSVM.Compiler.ProgramRefinement

local instance : DecidableEq VarRep := varRepDecidableEq
local instance : DecidableEq MonoCode := monoCodeDecidableEq

/-- A zero-offset access. For stores `reg` is the value, for loads it is the destination. -/
structure Access where
  load : Bool
  width : MemSize
  base : VReg
  reg : VReg
def Access.name (a : Access) : Lean.Name :=
  match a.load, a.width with
  | true, .b1 => `LeanSVM.rawLoadU8
  | true, .b2 => `LeanSVM.rawLoadU16
  | true, .b4 => `LeanSVM.rawLoadU32
  | true, .b8 => `LeanSVM.rawLoadU64
  | false, .b1 => `LeanSVM.rawStoreU8
  | false, .b2 => `LeanSVM.rawStoreU16
  | false, .b4 => `LeanSVM.rawStoreU32
  | false, .b8 => `LeanSVM.rawStoreU64
def Access.rep (a : Access) : VarRep :=
  .ctorTag 0 [if a.load then .reg a.reg else .erased, .erased]

/-- Erased state tokens include variables whose first recorded representation is erased. -/
def StateToken (m : VarMap) : MonoAtom → Prop
  | .erased => True
  | .var v => m.lookup? v = some .erased
  | _ => False

instance (m : VarMap) (t : MonoAtom) : Decidable (StateToken m t) := by
  cases t
  all_goals unfold StateToken
  all_goals infer_instance

/-- Operands retain source order, with an optional erased state token. -/
def Access.operands (a : Access) (m : VarMap) (args : List MonoAtom) : Prop :=
  match a.load, args with
  | true, [p] => ValueRel m p (.reg a.base)
  | true, [p, t] => ValueRel m p (.reg a.base) ∧ StateToken m t
  | false, [p, v] => ValueRel m p (.reg a.base) ∧ ValueRel m v (.reg a.reg)
  | false, [p, v, t] =>
    (ValueRel m p (.reg a.base) ∧ ValueRel m v (.reg a.reg)) ∧ StateToken m t
  | _, _ => False

instance (a : Access) (m : VarMap) (args : List MonoAtom) : Decidable (a.operands m args) := by
  unfold Access.operands
  split
  all_goals infer_instance
def access? (ctx : LowerCtx) (n : LowerNode) : Option Access := do
  let f ← n.irLoc.func? ctx.target
  let b ← findBlock? f.blocks.toList n.irLoc.blockId
  match b.stmts.toList.drop n.irLoc.stmtIdx with
  | .load w d p 0 :: _ => some ⟨true, w, p, d⟩
  | .store w p 0 v :: _ => some ⟨false, w, p, v⟩
  | _ => none

/-- Finite syntax checks only. Loads additionally need observable addresses for soundness. -/
def checkMemory (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .mem && match n.srcCode, n.succs, access? ctx n with
  | .letBind dst (.app fn args) body, [j], some a =>
    match ctx.cert.nodes[j]? with
    | none => false
    | some s => decide (fn = a.name ∧ findDecl ctx.source fn = none ∧ a.operands n.varMap args ∧
        s.srcCode = body ∧ s.irLoc = { n.irLoc with stmtIdx := n.irLoc.stmtIdx + 1 } ∧
        (Flow n s) ∧
        (dst, a.rep) ∈ s.varMap ∧ (∀ q ∈ s.jpMap, q ∈ n.jpMap) ∧
        (a.load = true → jpProtected ctx a.reg s.jpMap) ∧
        ∀ p ∈ s.varMap, if p.1 = dst then p.2 = a.rep else
          p ∈ n.varMap ∧ (a.load = true → avoids a.reg p.2 = true))
  | _, _, _ => false

/-- Stores are sound for every input, including an entirely private memory. -/
def checkMemoryStore (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkMemory ctx n && match access? ctx n with
  | some a => !a.load
  | none => false

/-- The exact footprint of the node's load must lie outside the input's private region.
    Stores impose no condition. This is an input/state hypothesis, never a Boolean proof check. -/
def ObservableLoads (ctx : LowerCtx) (n : LowerNode) (x : Input) (ic : IRCursor) : Prop :=
  ∀ a, access? ctx n = some a → a.load = true →
    ∀ k < memSizeNat a.width, ¬ x.privateRegion (ic.st.vregs a.base + UInt64.ofNat k)
def Access.apply (a : Access) (st : IRState) : IRState :=
  if a.load then st.setVReg a.reg (loadBytes st.mem (st.vregs a.base) a.width)
  else st.setMem (storeBytes st.mem (st.vregs a.base) a.width (st.vregs a.reg))
def Access.result (a : Access) (st : IRState) (mc : MonoMach) : MonoVal :=
  okVal (if a.load then .scalar (loadBytes mc.mem (st.vregs a.base) a.width) else .erased)
def Access.machine (a : Access) (st : IRState) (mc : MonoMach) : MonoMach :=
  if a.load then mc else
    { mc with mem := storeBytes mc.mem (st.vregs a.base) a.width (st.vregs a.reg) }
private theorem matches_regs {s t : IRState} (h : s.vregs = t.vregs) (r : VarRep) :
    ∀ v, r.Matches s v → r.Matches t v := by
  induction r using VarRep.rec
    (motive_2 := fun rs => ∀ vs, VarRep.MatchesList s rs vs → VarRep.MatchesList t rs vs)
  case unitAny =>
    intro v hv
    exact hv
  case joinedStruct tag okRep errReg ih =>
    intro v hv
    by_cases hz : s.vregs tag = 0
    · simp only [VarRep.Matches, ← h, hz, ite_true] at hv ⊢
      obtain ⟨payload, rfl, hok⟩ := hv
      exact ⟨payload, rfl, ih payload hok⟩
    · simp only [VarRep.Matches, ← h, hz, ite_false] at hv ⊢
      exact hv
  all_goals intros
  all_goals rename_i v hv
  all_goals cases v
  all_goals simp_all [VarRep.Matches, VarRep.MatchesList]
private theorem jp_regs {ctx : LowerCtx} {jm js} {s t : IRState} (h : s.vregs = t.vregs)
    (hj : JpEnvRel ctx jm js s) : JpEnvRel ctx jm js t := by
  induction hj with
  | mk hv _ ih =>
    refine .mk ?_ (fun q hq jp n hf hn => ih q hq jp n hf hn h)
    intro q hq
    obtain ⟨jp, n, hf, hn, hb, hp, hlive, hv⟩ := hv q hq
    refine ⟨jp, n, hf, hn, hb, hp, hlive, ?_⟩
    intro p hpm hnot
    obtain ⟨v, he, hm⟩ := hv p hpm hnot
    exact ⟨v, he, matches_regs h p.2 v hm⟩

/-- Identical stores preserve outside agreement without any address-visibility restriction. -/
theorem store_agree {P : UInt64 → Prop} {m₁ m₂ : UInt64 → UInt8}
    (h : MemAgreeOutside P m₁ m₂) (addr : UInt64) (w : MemSize) (v : UInt64) :
    MemAgreeOutside P (storeBytes m₁ addr w v) (storeBytes m₂ addr w v) := by
  intro p hp
  have hw (m n : UInt64 → UInt8) (a : UInt64) (b : UInt8) (he : m p = n p) :
      writeByte m a b p = writeByte n a b p := by
    simp only [writeByte]
    split
    · rfl
    · exact he
  cases w
  all_goals simp only [storeBytes]
  all_goals repeat first | apply hw | exact h p hp
private theorem operand_value {m : VarMap} {env : MonoEnv} {st : IRState}
    (hv : ∀ p ∈ m, ∃ v, env.vars p.1 = some v ∧ p.2.Matches st v)
    {p : MonoAtom} {r : VReg} (h : ValueRel m p (.reg r)) :
    evalAtom env p = some (.scalar (st.vregs r)) := by
  obtain ⟨v, he, hm⟩ := value_sound hv h
  cases v
  all_goals simp_all [VarRep.Matches]
private theorem token_value {m : VarMap} {env : MonoEnv} {st : IRState}
    (hv : ∀ p ∈ m, ∃ v, env.vars p.1 = some v ∧ p.2.Matches st v)
    {t : MonoAtom} (ht : StateToken m t) : evalAtom env t = some .erased := by
  cases t with
  | erased => rfl
  | lit _ => contradiction
  | var v =>
    unfold StateToken VarMap.lookup? at ht
    obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp ht
    have hm := List.mem_of_find?_eq_some hp
    have hk := List.find?_some hp
    have hk' : p.1 = v := by simpa using hk
    obtain ⟨val, hv', hr⟩ := hv p hm
    rw [he] at hr
    cases val
    all_goals try contradiction
    simpa [evalAtom, hk'] using hv'

private theorem access_eval {ctx : LowerCtx} {a : Access} {env : MonoEnv} {st : IRState}
    {m : VarMap} {args : List MonoAtom} (mc : MonoMach)
    (hv : ∀ p ∈ m, ∃ v, env.vars p.1 = some v ∧ p.2.Matches st v)
    (ha : a.operands m args) (hn : findDecl ctx.source a.name = none) :
    evalRhs ctx.source ctx.rodata env mc (.app a.name args) =
      .val (a.result st mc) (a.machine st mc) := by
  rcases a with ⟨ld, w, base, reg⟩
  cases ld
  · simp only [Access.operands] at ha
    split at ha
    all_goals try contradiction
    all_goals try (have ht' := token_value hv ha.2
                   replace ha := ha.1)
    all_goals obtain ⟨hp, hv'⟩ := ha
    all_goals have he := operand_value hv hp
    all_goals have he' := operand_value hv hv'
    all_goals simp only [evalRhs, evalAtoms, he, he', hn]
    all_goals try simp only [ht']
    all_goals change evalPrim _ _ _ _ = _
    all_goals cases w
    all_goals rfl
  · simp only [Access.operands] at ha
    split at ha
    all_goals try contradiction
    all_goals try (have ht' := token_value hv ha.2
                   replace ha := ha.1)
    all_goals have he := operand_value hv ha
    all_goals simp only [evalRhs, evalAtoms, he, hn]
    all_goals try simp only [ht']
    all_goals change evalPrim _ _ _ _ = _
    all_goals cases w
    all_goals rfl
private theorem access_run {ctx : LowerCtx} {n : LowerNode} {a : Access}
    (ha : access? ctx n = some a) (ic : IRCursor) (blk : Block)
    (hf : n.irLoc.func? ctx.target = some ic.func) (hb : ic.bid = n.irLoc.blockId)
    (hblk : findBlock? ic.func.blocks.toList ic.bid = some blk)
    (hs : ic.stmts = blk.stmts.toList.drop n.irLoc.stmtIdx) :
    ∃ rest, blk.stmts.toList.drop (n.irLoc.stmtIdx + 1) = rest ∧
      IRSegs ctx.target ic { ic with stmts := rest, st := a.apply ic.st } := by
  unfold access? at ha
  rw [hf] at ha
  dsimp only [Bind.bind, Option.bind] at ha
  rw [← hb, hblk] at ha
  dsimp only [Bind.bind, Option.bind] at ha
  cases hd : blk.stmts.toList.drop n.irLoc.stmtIdx with
  | nil => simp [hd] at ha
  | cons stmt rest =>
    simp only [hd] at ha
    split at ha
    all_goals try contradiction
    all_goals rename_i heq
    all_goals injection heq with hstmt htail
    all_goals subst stmt
    all_goals cases ha
    all_goals refine ⟨rest, ?_, IRSegs.single (.plain (hs.trans hd) rfl ?_)⟩
    all_goals try simp [List.drop_add_one_eq_tail_drop, hd]
    all_goals simp [evalIRStmt, Access.apply, show signExt16 ({ toUInt16 := OfNat.ofNat 0 } : Int16) = 0 from rfl]

/-- `NodeSimulation` with load visibility required at each related input and cursor. -/
def ObservableNodeSimulation (ctx : LowerCtx) (n : LowerNode) : Prop :=
  ∀ ks x ms ic cs, StateRel ctx n ks x ms ic cs → ObservableLoads ctx n x ic →
    (∀ y, MonoStep ctx.source ctx.rodata ms (.halted y) →
      ∃ ic' z, IRSegs ctx.target ic ic' ∧ ic'.Ret z.retCode z.finalMem z.finalHost ∧ ObsEq x y z) ∧
    (∀ code env k mc, MonoStep ctx.source ctx.rodata ms (.running code env k mc) →
      ∃ j ∈ ctx.succsOf n, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
        StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
        StateRel ctx n' ks' x (.running code env k mc) ic' cs')

/-- Accepted loads simulate when their bytes are observable. Stores need no such restriction. -/
theorem checkMemory_sound_observable (ctx : LowerCtx) (n : LowerNode)
    (h : checkMemory ctx n = true) : ObservableNodeSimulation ctx n := by
  simp only [checkMemory, Bool.and_eq_true] at h
  obtain ⟨_, h⟩ := h
  split at h
  next dst fn args body j a hcode hsucc ha =>
    split at h
    next => contradiction
    next s hn =>
      simp only [decide_eq_true_eq] at h
      obtain ⟨hfn, hdecl, hops, hbody, hloc, hdepth, _, hjps, hjwrite, hvars⟩ := h
      subst fn
      intro ks x ms ic cs hrel hobs
      obtain ⟨code, env, k, mc, hms, hc, hk, hd, hf, hb, ⟨blk, hblk, hstmts⟩,
        hm, hh, hsp, hro, hv, hj⟩ := hrel
      subst ms
      rw [hc, hcode]
      have heval := access_eval (ctx := ctx) mc hv hops hdecl
      refine ⟨?_, ?_⟩
      · intro y hs
        cases hs
      · intro code' env' k' mc' hs
        cases hs with
        | letVal he =>
          cases heval.symm.trans he
          obtain ⟨rest, hrest, hseg⟩ := access_run ha ic blk hf hb hblk hstmts
          refine ⟨j, by simp [LowerCtx.succsOf, hsucc], s, ks, _, cs, hn, StackSegs.of_segs hseg cs, ?_⟩
          refine ⟨body, env.bind dst (a.result ic.st mc), k, a.machine ic.st mc, rfl,
            hbody.symm, hdepth.move hk, hdepth.depth hd, ?_, ?_, ⟨blk, hblk, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simpa [hloc, IRLoc.func?] using hf
          · simpa [hloc] using hb
          · simpa [hloc] using hrest.symm
          · cases hl : a.load
            · simpa [Access.machine, Access.apply, hl] using
                store_agree hm (ic.st.vregs a.base) a.width (ic.st.vregs a.reg)
            · simpa [Access.machine, Access.apply, hl] using hm
          · cases hl : a.load
            all_goals simpa [Access.machine, hl] using hh
          · cases hl : a.load
            all_goals simpa [Access.apply, hl, IRState.setVReg, IRState.setMem] using hsp
          · cases hl : a.load
            all_goals simpa [Access.apply, hl, IRState.setVReg, IRState.setMem] using hro
          · intro p hp
            have hpv := hvars p hp
            by_cases he : p.1 = dst
            · simp only [he, ↓reduceIte] at hpv
              refine ⟨a.result ic.st mc, by simp [MonoEnv.bind, he], ?_⟩
              rw [hpv]
              have hload (hl : a.load = true) :
                  loadBytes mc.mem (ic.st.vregs a.base) a.width =
                    loadBytes ic.st.mem (ic.st.vregs a.base) a.width :=
                loadBytes_congr_bytes _ _ _ _ _ (fun k hk => hm _ (hobs a ha hl k hk))
              cases hl : a.load
              all_goals simp [Access.rep, Access.result, Access.apply, hl, okVal,
                VarRep.Matches, VarRep.MatchesList, hload]
            · simp only [he, ↓reduceIte] at hpv
              obtain ⟨v, hev, hmatch⟩ := hv p hpv.1
              refine ⟨v, by simpa [MonoEnv.bind, he] using hev, ?_⟩
              change p.2.Matches (a.apply ic.st) v
              cases hl : a.load
              all_goals simp only [Access.apply, hl, Bool.false_eq_true, ↓reduceIte]
              · exact matches_regs (s := ic.st)
                  (t := ic.st.setMem (storeBytes ic.st.mem (ic.st.vregs a.base) a.width (ic.st.vregs a.reg)))
                  rfl p.2 v hmatch
              · exact matches_write _ _ _ _ v (hpv.2 hl) hmatch
          · have hj' := jp_subset hjps hj
            change JpEnvRel ctx s.jpMap env.jps (a.apply ic.st)
            cases hl : a.load
            all_goals simp only [Access.apply, hl, Bool.false_eq_true, ↓reduceIte]
            · exact jp_regs (s := ic.st) rfl hj'
            · exact jp_write (hjwrite hl) hj' _
        | letCall he => cases heval.symm.trans he
  next => contradiction

/-- Unconditional store soundness uses the original universally quantified `NodeSimulation`. -/
theorem checkMemory_store_sound : RuleSound checkMemoryStore := by
  intro ctx n h
  obtain ⟨hm, hs⟩ := Bool.and_eq_true_iff.mp h
  intro ks x ms ic cs hr
  apply checkMemory_sound_observable ctx n hm ks x ms ic cs hr
  intro a ha hl
  simp [ha, hl] at hs

/-- Every raw load executed in this source state reads only observable bytes. -/
def LoadsOutsidePrivate (x : Input) (ms : MonoState) : Prop :=
  ∀ dst fn args body env k mc w addr,
    ms = .running (.letBind dst (.app fn args) body) env k mc →
    loadOps.lookup fn = some w →
    args.head?.bind (evalAtom env) = some (.scalar addr) →
    ∀ i < memSizeNat w, ¬ x.privateRegion (addr + UInt64.ofNat i)

/-- Source-side visibility is automatic when no memory is compiler-private. -/
theorem loadsOutsidePrivate_no_private (x : Input) (h : ∀ a, ¬ x.privateRegion a)
    (ms : MonoState) : LoadsOutsidePrivate x ms := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ i _
  exact h _

/-- Memory nodes expose the source-state invariant required by graph composition. -/
theorem checkMemory_sound_for (ctx : LowerCtx) (n : LowerNode)
    (h : checkMemory ctx n = true) : NodeSimulationFor LoadsOutsidePrivate ctx n := by
  intro ks x ms ic cs hr hp
  apply checkMemory_sound_observable ctx n h ks x ms ic cs hr
  intro a ha hl i hi
  obtain ⟨code, env, k, mc, hms, hc, _, _, _, _, _, _, _, _, _, hv, _⟩ := hr
  have hc' := h
  simp only [checkMemory, Bool.and_eq_true] at hc'
  obtain ⟨_, hc'⟩ := hc'
  split at hc'
  next dst fn args body j a' hcode _ ha' =>
    have he : a' = a := Option.some.inj (ha'.symm.trans ha)
    subst a'
    split at hc'
    next => contradiction
    next s _ =>
      simp only [decide_eq_true_eq] at hc'
      obtain ⟨hfn, _, hops, _⟩ := hc'
      have haddr : args.head?.bind (evalAtom env) = some (.scalar (ic.st.vregs a.base)) := by
        simp only [Access.operands, hl] at hops
        split at hops
        all_goals try contradiction
        · exact operand_value hv hops
        · exact operand_value hv hops.1
      have hw : loadOps.lookup fn = some a.width := by
        rw [hfn]
        cases a with
        | mk ld w base reg =>
          cases ld
          · contradiction
          · cases w
            all_goals rfl
      exact hp dst fn args body env k mc a.width (ic.st.vregs a.base)
        (hms.trans (by rw [hc, hcode])) hw haddr i hi
  next => contradiction

/-- Any certificate combining memory nodes and ordinary rule simulations composes without
    visibility obligations on inputs with an empty private region. -/
theorem checkMemory_composes_no_private (ctx : LowerCtx) (hLinks : checkNodeLinks ctx = true)
    (hEntry : EntryRel ctx)
    (hNodes : ∀ n ∈ ctx.cert.nodes.toList, checkMemory ctx n = true ∨ NodeSimulation ctx n)
    (x : Input) (hPrivate : ∀ a, ¬ x.privateRegion a) (y : Output)
    (hRun : MonoHalts ctx.source ctx.rodata x y) :
    ∃ z, IRHalts ctx.target x z ∧ ObsEq x y z := by
  have hSim : ∀ n ∈ ctx.cert.nodes.toList, NodeSimulationFor LoadsOutsidePrivate ctx n := by
    intro n hn
    rcases hNodes n hn with hm | hs
    · exact checkMemory_sound_for ctx n hm
    · exact hs.toFor LoadsOutsidePrivate
  exact simulation_compose_for LoadsOutsidePrivate ctx hLinks hEntry hSim x y hRun
    (fun s _ => loadsOutsidePrivate_no_private x hPrivate s)

/-- Empty private regions make every load visible, for arbitrary registers and addresses. -/
theorem observable_empty (ctx : LowerCtx) (n : LowerNode) (x : Input) (ic : IRCursor)
    (h : ∀ addr, ¬ x.privateRegion addr) : ObservableLoads ctx n x ic := by
  intro a _ _ k _
  exact h _

/-- A certified store followed by a low-byte load, using distinct pointer/value registers. -/
def storeNode : LowerNode :=
  { witnessNode0 with
    rule := .mem, varMap := [(0, .reg 0), (1, .reg 1)],
    srcCode := .letBind 2 (.app `LeanSVM.rawStoreU16 [.var 0, .var 1, .erased])
      (.letBind 3 (.app `LeanSVM.rawLoadU8 [.var 0, .erased]) (.ret 3)) }
def loadNode : LowerNode :=
  { storeNode with
    id := 1, irLoc := ⟨none, 0, 1⟩, succs := [2],
    varMap := [(0, .reg 0), (2, .ctorTag 0 [.erased, .erased])],
    srcCode := .letBind 3 (.app `LeanSVM.rawLoadU8 [.var 0, .erased]) (.ret 3) }
def doneNode : LowerNode :=
  { loadNode with
    id := 2, srcCode := .ret 3, irLoc := ⟨none, 0, 2⟩, succs := [],
    varMap := [(3, .ctorTag 0 [.reg 2, .erased])] }
def memoryContext (store : Stmt := .store .b2 0 0 1) (load : Stmt := .load .b1 2 0 0) : LowerCtx :=
  { valueContext storeNode loadNode #[store, load] with
    cert := { nodes := #[storeNode, loadNode, doneNode], entry := 0, helpers := #[] } }
theorem store_load_accepted :
    checkMemory memoryContext storeNode = true ∧ checkMemory memoryContext loadNode = true := by
  decide
theorem store_unconditionally_simulates : NodeSimulation memoryContext storeNode :=
  checkMemory_store_sound _ _ (by decide)
theorem reversed_store_rejected :
    checkMemory (memoryContext (.store .b2 1 0 0)) storeNode = false := by decide
theorem wrong_width_rejected :
    checkMemory (memoryContext (.store .b1 0 0 1)) storeNode = false ∧
      checkMemory (memoryContext (.store .b2 0 0 1) (.load .b2 2 0 0)) loadNode = false := by
  decide

/-- Symbolic execution over arbitrary initial memory, with concrete distinct operands. -/
def exampleEnv : MonoEnv := (MonoEnv.empty.bind 0 (.scalar 7)).bind 1 (.scalar 0x0102)
def exampleState (mem : UInt64 → UInt8) : IRState :=
  ⟨fun r => if r = 0 then 7 else 0x0102, mem, 0, 0, ByteArray.empty⟩

/-- The accepted store has related runtime states for every memory and every private region. -/
theorem example_related (mem : UInt64 → UInt8) (P : UInt64 → Prop) :
    StateRel memoryContext storeNode [] ⟨7, mem, 0, 0, {}, P⟩
      (.running storeNode.srcCode exampleEnv [] ⟨mem, {}⟩)
      ⟨memoryContext.target.entry, 0, [.store .b2 0 0 1, .load .b1 2 0 0], exampleState mem, {}⟩ [] := by
  refine ⟨_, _, _, _, rfl, rfl, .nil, ?_, rfl, rfl, ⟨_, rfl, rfl⟩,
    (fun _ _ => rfl), rfl, rfl, rfl, ?_, JpEnvRel.nil _ _ _⟩
  · intro d hd
    simpa [storeNode, witnessNode0] using hd
  · intro p hp
    simp only [storeNode, witnessNode0, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨.scalar 7, rfl, rfl⟩
    · exact ⟨.scalar 0x0102, rfl, rfl⟩
theorem store_load_preserves_low_byte (mem : UInt64 → UInt8) :
    let mc : MonoMach := ⟨mem, {}⟩
    let mc' : MonoMach := ⟨storeBytes mem 7 .b2 0x0102, {}⟩
    evalRhs memoryContext.source [] exampleEnv mc
      (.app `LeanSVM.rawStoreU16 [.var 0, .var 1, .erased]) = .val (okVal .erased) mc' ∧
    evalRhs memoryContext.source [] exampleEnv mc'
      (.app `LeanSVM.rawLoadU8 [.var 0, .erased]) = .val (okVal (.scalar 0x02)) mc' ∧
    evalIRStmts [.store .b2 0 0 1, .load .b1 2 0 0] (exampleState mem) =
      some (((exampleState mem).setMem mc'.mem).setVReg 2 0x02) ∧
    mc'.mem 7 = 0x02 := by
  refine ⟨rfl, rfl, ?_, rfl⟩
  simp [evalIRStmts, evalIRStmt, exampleState, IRState.setMem,
    show signExt16 (0 : Int16) = 0 from rfl]
  rfl

/-- Reachable entry: erase the state token, materialize the value, store, load, project, return. -/
def reachableRet : LowerNode :=
  { witnessNode1 with
    id := 5, srcCode := .ret 5, irLoc := ⟨none, 0, 3⟩,
    varMap := [(5, .reg 2)] }
def reachableProj : LowerNode :=
  { reachableRet with
    id := 4, rule := .layout, succs := [5],
    srcCode := .letBind 5 (.proj 0 4) reachableRet.srcCode,
    varMap := [(4, .ctorTag 0 [.reg 2, .erased])] }
def reachableLoad : LowerNode :=
  { reachableProj with
    id := 3, rule := .mem, succs := [4], irLoc := ⟨none, 0, 2⟩,
    srcCode := .letBind 4 (.app `LeanSVM.rawLoadU8 [.var 0, .var 1]) reachableProj.srcCode,
    varMap := [(0, .reg 0), (1, .erased), (3, .ctorTag 0 [.erased, .erased])] }
def reachableStore : LowerNode :=
  { reachableLoad with
    id := 2, succs := [3], irLoc := ⟨none, 0, 1⟩,
    srcCode := .letBind 3 (.app `LeanSVM.rawStoreU16 [.var 0, .var 2, .var 1]) reachableLoad.srcCode,
    varMap := [(0, .reg 0), (1, .erased), (2, .reg 1)] }
def reachableValue : LowerNode :=
  { reachableStore with
    id := 1, rule := .val, succs := [2], irLoc := ⟨none, 0, 0⟩,
    srcCode := .letBind 2 (.atom (.lit (.uint16 0x0102))) reachableStore.srcCode,
    varMap := [(0, .reg 0), (1, .erased)] }
def reachableEntry : LowerNode :=
  { reachableValue with
    id := 0, succs := [1],
    srcCode := .letBind 1 (.atom .erased) reachableValue.srcCode, varMap := [(0, .reg 0)] }
def reachableBlock : Block :=
  { id := 0, stmts := #[.constImm 1 0x0102, .store .b2 0 0 1, .load .b1 2 0 0], term := .ret 2 }
def reachableContext : LowerCtx :=
  { source := {
      entry := `entry
      decls := [{ name := `entry, params := [0], body := reachableEntry.srcCode }] }
    rodata := []
    target := {
      entry := { name := "memory", params := #[0], blocks := #[reachableBlock] }
      rodata := ByteArray.empty }
    cert := { nodes := #[reachableEntry, reachableValue, reachableStore, reachableLoad,
      reachableProj, reachableRet], entry := 0, helpers := #[] } }

theorem reachable_program_checked : checkMonoProgram reachableContext.source = true := by decide

theorem reachable_nodes_checked :
    checkNodeLinks reachableContext = true ∧
    checkValue reachableContext reachableEntry = true ∧
    checkValue reachableContext reachableValue = true ∧
    checkMemoryStore reachableContext reachableStore = true ∧
    checkMemory reachableContext reachableLoad = true := by
  refine ⟨by decide, ?_, ?_, by decide, by decide⟩
  all_goals simp [checkValue, reachableContext, reachableEntry, reachableValue, reachableStore,
    reachableLoad, reachableProj, reachableRet, witnessNode1, action?, IRLoc.func?,
    findBlock?, reachableBlock, Action.write, Action.input, ValueRel, avoids, jpProtected, jpClosure]
  all_goals decide

/-- The execution begins at `MonoState.init`, over arbitrary initial memory. -/
theorem reachable_source_halts (mem : UInt64 → UInt8) :
    MonoHalts reachableContext.source [] ⟨7, mem, 0, 0, {}, fun _ => False⟩
      ⟨0x02, storeBytes mem 7 .b2 0x0102, {}⟩ := by
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  exact .step (.retTop rfl) (.refl _)

theorem reachable_entry_rel : EntryRel reachableContext := by
  intro x code env k mc hInit
  have hI : MonoState.init reachableContext.source x =
      .running reachableEntry.srcCode (MonoEnv.empty.bind 0 (.scalar x.ptr)) []
        ⟨x.initMem, x.hostState⟩ := rfl
  rw [hI] at hInit
  cases hInit
  refine ⟨reachableBlock, rfl, reachableEntry, rfl, ?_⟩
  refine ⟨_, _, _, _, rfl, rfl, .nil, ?_, rfl, rfl, ⟨reachableBlock, rfl, rfl⟩,
    (fun _ _ => rfl), rfl, ?_, rfl, ?_, JpEnvRel.nil _ _ _⟩
  · intro d hd
    cases hd
    rfl
  · exact (by simp [initCursor, initFuncIRState])
  · intro p hp
    have he : p = (0, .reg 0) := List.mem_singleton.mp hp
    subst p
    exact ⟨.scalar x.ptr, by simp [MonoEnv.bind], by simp [VarRep.Matches, initCursor,
      initFuncIRState, reachableContext, bindParallelVals, IRState.setVReg]⟩

private theorem projection_eval (env : MonoEnv) (st : IRState) (mc : MonoMach)
    (hv : ∃ v, env.vars 4 = some v ∧
      (VarRep.ctorTag 0 [.reg 2, .erased]).Matches st v) :
    evalRhs reachableContext.source [] env mc (.proj 0 4) = .val (.scalar (st.vregs 2)) mc := by
  obtain ⟨v, he, hm⟩ := hv
  cases v with
  | ctor tag fs =>
    cases fs with
    | nil => simp [VarRep.Matches, VarRep.MatchesList] at hm
    | cons v vs =>
      cases v
      all_goals simp only [VarRep.Matches, VarRep.MatchesList] at hm
      all_goals try simp only [and_false, false_and] at hm
      obtain ⟨rfl, hreg, _⟩ := hm
      simp [evalRhs, he, hreg]
  | scalar _ => contradiction
  | nat _ => contradiction
  | erased => contradiction

theorem reachable_projection_simulates : NodeSimulation reachableContext reachableProj := by
  intro ks x ms ic cs hr
  obtain ⟨code, env, k, mc, hms, hc, hk, hd, hf, hb, hblk, hm, hh, hsp, hro, hv, hj⟩ := hr
  subst ms
  subst code
  have he := projection_eval env ic.st mc (hv (4, .ctorTag 0 [.reg 2, .erased]) (by simp [reachableProj]))
  change evalRhs reachableContext.source reachableContext.rodata env mc (.proj 0 4) = _ at he
  refine ⟨?_, ?_⟩
  · intro y hs
    cases hs
  · intro code' env' k' mc' hs
    cases hs with
    | letVal he' =>
      cases he.symm.trans he'
      refine ⟨5, by simp [LowerCtx.succsOf, reachableProj], reachableRet, ks, ic, cs, rfl, .refl _, ?_⟩
      refine ⟨_, _, _, _, rfl, rfl, hk, hd, hf, hb, hblk, hm, hh, hsp, hro, ?_, ?_⟩
      · intro p hp
        have hp' : p = (5, .reg 2) := List.mem_singleton.mp hp
        subst p
        exact ⟨.scalar (ic.st.vregs 2), by simp [MonoEnv.bind], rfl⟩
      · exact JpEnvRel.nil _ _ _
    | letCall he' => cases he.symm.trans he'

theorem reachable_return_simulates : NodeSimulation reachableContext reachableRet := by
  intro ks x ms ic cs hRel
  obtain ⟨code, env, k, mc, hms, hcode, hK, hD, hF, hB, ⟨blk, hBlk, hSt⟩, hMem, hEnv, hSp,
    hRo, hVars, hJp⟩ := hRel
  subst hms
  subst hcode
  have hf : ic.func = reachableContext.target.entry := (Option.some.inj hF).symm
  have hb : ic.bid = 0 := hB
  have hBlk' := hBlk
  rw [hf, hb] at hBlk'
  have hBlk0 : findBlock? reachableContext.target.entry.blocks.toList 0 = some reachableBlock := rfl
  rw [hBlk0] at hBlk'
  have hbk : reachableBlock = blk := Option.some.inj hBlk'
  subst hbk
  have hs : ic.stmts = [] := hSt
  refine ⟨?_, ?_⟩
  · intro y hy
    cases hy with
    | retTop hr =>
      obtain ⟨val, hv, hm⟩ := hVars (5, .reg 2) (List.mem_singleton.mpr rfl)
      rw [hv] at hr
      cases val with
      | scalar v =>
        have hv1 : ic.st.vregs 2 = v := hm
        have hvr : v = _ := Option.some.inj hr
        refine ⟨ic, ⟨_, ic.st.mem, ic.env⟩, .refl _, ⟨hs, reachableBlock, hBlk, ?_, rfl, rfl⟩,
          rfl, hEnv.symm, hMem⟩
        show IRTermResult.ret (ic.st.vregs 2) = IRTermResult.ret _
        rw [hv1, hvr]
      | nat _ => exact absurd hm (by simp [VarRep.Matches])
      | ctor _ _ => exact absurd hm (by simp [VarRep.Matches])
      | erased => exact absurd hm (by simp [VarRep.Matches])
  · intro code' env' k' mc' hStep
    cases hStep with
    | retFrame hx =>
      have hks : ks = [] := List.length_eq_zero_iff.mp (hD 0 rfl)
      subst hks
      cases hK

/-- Ordinary value/layout/return simulations and visibility-restricted memory simulations
    share the same graph-composition interface. -/
theorem reachable_simulations :
    ∀ n ∈ reachableContext.cert.nodes.toList, NodeSimulationFor LoadsOutsidePrivate reachableContext n := by
  intro n hn
  have hn' : n = reachableEntry ∨ n = reachableValue ∨ n = reachableStore ∨
      n = reachableLoad ∨ n = reachableProj ∨ n = reachableRet := by
    simpa [reachableContext] using hn
  rcases hn' with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (checkValue_sound _ _ reachable_nodes_checked.2.1).toFor LoadsOutsidePrivate
  · exact (checkValue_sound _ _ reachable_nodes_checked.2.2.1).toFor LoadsOutsidePrivate
  · exact (checkMemory_store_sound _ _ reachable_nodes_checked.2.2.2.1).toFor LoadsOutsidePrivate
  · exact checkMemory_sound_for _ _ reachable_nodes_checked.2.2.2.2
  · exact reachable_projection_simulates.toFor LoadsOutsidePrivate
  · exact reachable_return_simulates.toFor LoadsOutsidePrivate

/-- The checked reachable source and its composed target both return the stored low byte. -/
theorem reachable_target_halts (mem : UInt64 → UInt8) :
    IRHalts reachableContext.target ⟨7, mem, 0, 0, {}, fun _ => False⟩
      ⟨0x02, storeBytes mem 7 .b2 0x0102, {}⟩ := by
  obtain ⟨z, hz, ho⟩ := simulation_compose_for LoadsOutsidePrivate reachableContext
    reachable_nodes_checked.1 reachable_entry_rel reachable_simulations
    ⟨7, mem, 0, 0, {}, fun _ => False⟩ _ (reachable_source_halts mem)
    (fun s _ => loadsOutsidePrivate_no_private _ (fun _ h => h) s)
  have he : (⟨0x02, storeBytes mem 7 .b2 0x0102, {}⟩ : Output) = z := by
    cases z with
    | mk r m host =>
      obtain ⟨hr, hh, hm⟩ := ho
      dsimp at hr hh
      cases hr
      cases hh
      congr 1
      exact funext (fun a => hm a (fun h => h))
  exact he ▸ hz

/-- The composed run starts at the actual target `initCursor`. -/
theorem reachable_target_run (mem : UInt64 → UInt8) :
    IRRun reachableContext.target ⟨7, mem, 0, 0, {}, fun _ => False⟩
      ⟨0x02, storeBytes mem 7 .b2 0x0102, {}⟩ :=
  (irRun_iff_evalIRProg _ _ _).mpr (reachable_target_halts mem)

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerMemory."

end LeanSVM.Compiler.LowerMemory
