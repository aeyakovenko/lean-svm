/-
  Replay extracted source syntax against the final production IR. Certificate construction
  is downstream of lowering, including both rollback mechanisms and final zero-test folding.
-/
import LeanSVM.Compiler.Lower
import LeanSVM.Compiler.LowerExtract
import LeanSVM.Compiler.LowerStackAlloc
import LeanSVM.Compiler.LowerABIEndToEnd
import LeanSVM.Compiler.LowerHelperABI
import LeanSVM.Compiler.Driver

namespace LeanSVM.Compiler

/-- Checked evidence accompanies a program without changing production lowering decisions. -/
structure LowerEvidence where
  monoProg : LowerSource.MonoProgram
  rodata : LowerSemantics.MonoRodata
  lowerCert : LowerCertificate.LowerCert
  cursorScratch : Bool := false

namespace LowerTrace

open LeanSVM LowerSource LowerSemantics LowerCertificate LowerEndToEnd LowerValue
open LowerProofs

/-- Source variable numbers for `ReplayExplain`. -/
private def markAtoms (args : List MonoAtom) : String :=
  ",".intercalate (args.map fun | .var v => toString v | _ => "_")

private def requireSome (msg : String) : Option α → Except String α
  | some a => .ok a
  | none => .error msg

private def atomRep (vars : VarMap) : MonoAtom → Except String VarRep
  | .var v => requireSome "missing replay variable" (vars.lookup? v)
  | .lit l => .ok (literalRep l)
  | .erased => .ok .erased

private def blockAt (p : Program) (loc : IRLoc) : Except String Block := do
  let f ← requireSome "missing replay function" (loc.func? p)
  requireSome "missing replay block" (LowerEdgeFast.findBlockArr f.blocks loc.blockId)

private def advance (loc : IRLoc) (count : Nat) : IRLoc :=
  { loc with stmtIdx := loc.stmtIdx + count }

private def returnsBoolPayload (dst : MonoVar) : MonoCode → Bool
  | .letBind ok (.ctor 0 [.var v, _]) (.ret ok') => v == dst && ok == ok'
  | .ret v => v == dst
  | _ => false

/-- True when `dst` reaches a Bool/SvmStep return directly or inside a branch/let body. -/
private def returnsBoolPayloadDeep (dst : MonoVar) : Nat → MonoCode → Bool
  | 0, _ => false
  | fuel + 1, code =>
    if returnsBoolPayload dst code then true
    else match code with
      | .letBind x _ body => x != dst && returnsBoolPayloadDeep dst fuel body
      | .jp _ ps jb body =>
        (!ps.contains dst && returnsBoolPayloadDeep dst fuel jb) ||
        returnsBoolPayloadDeep dst fuel body
      | .cases _ alts dflt =>
        alts.any (fun a => !a.2.1.contains dst && returnsBoolPayloadDeep dst fuel a.2.2) ||
        dflt.any (returnsBoolPayloadDeep dst fuel)
      | _ => false

/-- Scan only bindings that leave the IR cursor unchanged. Demand comes from the
    consumer's actual operand. Shadowing and materialization stop the scan. -/
private def consumerReg? (vars : VarMap) (dst : MonoVar) (body : MonoCode) (blk : Block)
    (ss : List Stmt) : Option VReg := do
  if returnsBoolPayload dst body && ss.isEmpty then
    if let .ret r := blk.term then return r
  if let .letBind x rhs rest := body then
    if x != dst then
      let rep? := match rhs with
        | .atom (.lit l) => some (literalRep l)
        | .atom (.var v) => vars.lookup? v
        | .ctor tag args => (args.mapM (fun a => (atomRep vars a).toOption)).map (.ctorTag tag)
        | .proj idx src => do
          let .ctorTag _ fields ← vars.lookup? src | none
          fields[idx]?
        | _ => none
      if let some rep := rep? then
        let materializes := match rhs, rep, ss with
          | .atom _, .constScalar c, .constImm _ w :: _ => w == c
          | .atom _, .reg r, .mov _ s :: _ => s == r
          | .ctor tag [], _, [.constImm r w] =>
            tag ≤ 1 && returnsBoolPayload x rest && blk.term == .ret r && w == UInt64.ofNat tag
          | _, _, _ => false
        if !materializes then
          return ← consumerReg? ((x, rep) :: vars.filter (fun q => q.1 != x)) dst rest blk ss
  let args ← match body with
    | .letBind _ (.externCall sym args) _ =>
      match ss with
      | .syscall _ actual _ :: _ => if sym == actual then some args else none
      | _ => none
    | .letBind _ (.app _ args) _ => some args
    | _ => none
  let regs ← match ss with
    | .syscall _ _ regs :: _ | .call _ _ regs :: _ => some regs.toList
    | .load _ _ base 0 :: _ => some [base]
    | .store _ base 0 value :: _ => some [base, value]
    | _ => none
  let args := match ss with
    | .call _ _ _ :: _ => args.filter (fun a => match atomRep vars a with
        | .ok .erased => false
        | _ => true)
    | _ => args
  ((args.zip regs).find? (fun q => match q.1 with
    | .var v => v == dst
    | _ => false)).map (·.2)

private def passesToJoin (dst : MonoVar) : Nat → MonoCode → Bool
  | 0, _ => false
  | fuel + 1, .letBind x _ body => if x == dst then false else passesToJoin dst fuel body
  | fuel + 1, .jp _ _ jb body => passesToJoin dst fuel body || passesToJoin dst fuel jb
  | fuel + 1, .cases _ alts dflt =>
    alts.any (fun (_, ps, b) => !ps.contains dst && passesToJoin dst fuel b) ||
      dflt.any (passesToJoin dst fuel)
  | _ + 1, .jmp _ args => args.any fun
    | .var v => v == dst
    | _ => false
  | _ + 1, _ => false

private def passesToApp (dst : MonoVar) : Nat → MonoCode → Bool
  | 0, _ => false
  | fuel + 1, .letBind x rhs body =>
    let usedHere := match rhs with
      | .app _ args => args.any fun
        | .var v => v == dst
        | _ => false
      | _ => false
    usedHere || (if x == dst then false else passesToApp dst fuel body)
  | fuel + 1, .jp _ _ jb body => passesToApp dst fuel body || passesToApp dst fuel jb
  | fuel + 1, .cases _ alts dflt =>
    alts.any (fun (_, ps, b) => !ps.contains dst && passesToApp dst fuel b) ||
      dflt.any (passesToApp dst fuel)
  | _ + 1, _ => false

/-- Bindings use emitted destinations. Entry error literals stay static except at pending
    joined inline returns. Helper error payloads materialize before their output-slot stores. -/
private def binding (p : Program) (regFacts : LowerRegFacts.RegFactsCert)
    (narrowFacts : LowerNarrowMask.NarrowFactsCert)
    (narrowOuts : List LowerNarrowMask.OutSlotSummary) (vars : VarMap) (loc : IRLoc)
    (dst : MonoVar) (rhs : MonoRhs)
    (body : MonoCode) (jpMap : List (MonoVar × Nat)) (kont : KontMode) (depth : Option Nat)
    (isUnitFallible : Bool := false) (wantsBool : Bool := true) :
    Except String (LowerRule × VarRep × IRLoc) := do
  let blk ← blockAt p loc
  let ss := blk.stmts.toList.drop loc.stmtIdx
  match rhs with
  | .atom a =>
    let rep ← atomRep vars a
    let staticError := match body with
      | .letBind _ (.ctor 1 _) _ => true
      | _ => false
    match rep with
    | .constScalar c =>
      if kont.site.isSome then
        if let [.constImm rPay v, .constImm rTag 1] := ss then
          if let .jmp _ args := blk.term then
            if v == c && args == #[rTag, rPay] then
              return (.val, .reg rPay, advance loc 1)
      if !staticError || loc.helperLabel?.isSome then
        if let .constImm r v :: _ := ss then
          if v == c then return (.val, .reg r, advance loc 1)
      if !staticError || loc.helperLabel?.isSome then
        if let some r := consumerReg? vars dst body blk ss then
          let fs := LowerRegFacts.atLoc p regFacts loc ++
            LowerNarrowMask.regFactsAtLocNarrowWith narrowOuts p narrowFacts loc
          if LowerRegFacts.RegFact.eqImm r c ∈ fs then
            return (.val, .reg r, loc)
      return (.val, rep, loc)
    | .reg t =>
      if let .mov r s :: _ := ss then
        if s == t then return (.val, .reg r, advance loc 1)
      return (.val, rep, loc)
    | _ => return (.val, rep, loc)
  | .ctor tag args =>
    let rep := VarRep.ctorTag tag (← args.mapM (atomRep vars))
    if loc.helperLabel?.isSome && args.isEmpty && tag ≤ 1 && returnsBoolPayload dst body then
      if let [.constImm r w] := ss then
        if blk.term == .ret r && w == UInt64.ofNat tag then
          return (.layout, rep, advance loc 1)
    if args.isEmpty && tag ≤ 1 && (kont.site.isSome || loc.helperLabel?.isSome ||
        passesToApp dst 16 body) &&
        (returnsBoolPayloadDeep dst 16 body || passesToJoin dst 16 body ||
          passesToApp dst 16 body) then
      if let .constImm r w :: rest := ss then
        let appUseOk := returnsBoolPayloadDeep dst 16 body || passesToJoin dst 16 body ||
          rest.any fun
            | .store _ _ _ v => v == r
            | .storeStack _ _ v => v == r
            | .call _ _ rs => rs.toList.contains r
            | _ => false
        let isFallibleUnitStore := isUnitFallible && match rest, blk.term with
          | [.store .b8 _ _ src, .constImm tr 0], .ret tr' => tag == 0 && src == r && tr == tr'
          | _, _ => false
        let isFallibleUnitJoin := !wantsBool && match rest, blk.term with
          | [.constImm tr 0], .jmp _ args => tag == 0 && args == #[tr, r]
          | _, _ => false
        if w == UInt64.ofNat tag && appUseOk && !isFallibleUnitStore && !isFallibleUnitJoin &&
            !(loc.helperLabel?.isNone && rest.isEmpty && blk.term == .ret r) then
          return (.layout, .boolReg r, advance loc 1)
    return (.layout, rep, loc)
  | .proj idx src =>
    let some (.ctorTag _ fs) := vars.lookup? src | throw "nonstatic replay projection"
    let rep ← requireSome "missing replay field" fs[idx]?
    return (.layout, rep, loc)
  | .app fn args =>
    if fn == `LeanSVM.rawStackAlloc then
      let fs := LowerRegFacts.atLoc p regFacts loc
      match args, ss with
      | [sizeAtom, stateAtom], .stackAddr dst _ :: _ =>
        if LowerStackAlloc.allocErased vars stateAtom &&
            (LowerStackAlloc.allocSize? fs vars sizeAtom).isSome then
          return (.mem, .ctorTag 0 [.reg dst, .erased], advance loc 1)
        else throw "unsupported replay stack allocation"
      | _, _ => throw "unsupported replay stack allocation"
    let ctx : LowerCtx := ⟨⟨.anonymous, []⟩, [], p, ⟨#[], 0, #[]⟩⟩
    let n : LowerNode := ⟨0, .unreach, loc, vars, jpMap, depth, .mem, [], kont⟩
    if let some a := LowerMemory.access? ctx n then
      if fn == a.name then return (.mem, a.rep, advance loc 1)
    let fs := LowerRegFacts.atLoc p regFacts loc ++
      LowerNarrowMask.regFactsAtLocNarrowWith narrowOuts p narrowFacts loc
    let candidates := LowerScalar.planWithFacts true fs vars fn args ++
      LowerScalar.planWithFacts false fs vars fn args
    let fitsSlice : (LowerScalar.Shape × VReg × VReg) → Bool := fun (sh, a, b) =>
      ss.take sh.len == sh.stmts a b (LowerScalar.slot ss 0) (LowerScalar.slot ss 1)
        (LowerScalar.slot ss 2) (LowerScalar.slot ss 3) (LowerScalar.slot ss (sh.len - 1))
    let ordinary := [LowerScalar.plan true vars fn args, LowerScalar.plan false vars fn args].filterMap id
    let matched := ordinary.find? fitsSlice <|> candidates.find? fitsSlice
    if matched.isNone then
      if let some m := LowerWidenZeroStep.widenMask? fn then
        if let [x] := args then
          if let some r := (LowerScalar.regsWithFacts fs vars x).find? (LowerRegFacts.hasMask fs · m) then
            return (.scalar, .reg r, loc)
    let some (sh, _, _) := matched
      | do
        let nat := (natBinOps.lookup fn).isSome || (natUnOps.lookup fn).isSome ||
          (scalarToNatOps.lookup fn).isSome
        let why := if nat then
            s!"Nat arithmetic in compiled code is not supported; use UInt64 ({fn})"
          else s!"unsupported replay application: {fn}"
        throw s!"{why} @@app {fn} {markAtoms args}"
    let rd := LowerScalar.slot ss (sh.len - 1)
    return (.scalar, .reg rd, advance loc sh.len)
  | .externCall sym _ =>
    match ss with
    | .syscall dst actual _ :: _ =>
      if sym != actual then throw "replay syscall symbol mismatch"
      return (.syscall, dst.map VarRep.reg |>.getD .erased, advance loc 1)
    | _ => throw "missing replay syscall"

attribute [local instance] instDecidableEqVarRep instDecidableEqMonoCode

/-- All semantic replay inputs, excluding the search budget and the node's eventual rule. -/
structure ReplayKey where
  code : MonoCode
  loc : IRLoc
  vars : VarMap
  jpMap : List (MonoVar × Nat)
  kont : KontMode
  depth : Option Nat
  deriving DecidableEq

/-- Pure location buckets avoid comparing syntax at unrelated IR cursors. -/
abbrev IndexedMemo := List (IRLoc × List (ReplayKey × Nat))

private def memoBucket (memo : IndexedMemo) (loc : IRLoc) : List (ReplayKey × Nat) :=
  ((memo.find? (fun q => q.1 == loc)).map (·.2)).getD []

private def memoLookup (memo : IndexedMemo) (key : ReplayKey) : Option (ReplayKey × Nat) :=
  (memoBucket memo key.loc).find? (fun q => q.1 == key)

def memoInsert : IndexedMemo → ReplayKey → Nat → IndexedMemo
  | [], key, id => [(key.loc, [(key, id)])]
  | (loc, entries) :: rest, key, id =>
    if loc == key.loc then (loc, (key, id) :: entries) :: rest
    else (loc, entries) :: memoInsert rest key id

private theorem memoLookup_insert (memo : IndexedMemo) (added key : ReplayKey) (id : Nat) :
    memoLookup (memoInsert memo added id) key =
      if added = key then some (added, id) else memoLookup memo key := by
  induction memo with
  | nil =>
    by_cases h : added = key
    · simp [memoInsert, memoLookup, memoBucket, h]
    · by_cases hl : added.loc = key.loc
      · simp [memoInsert, memoLookup, memoBucket, h, hl]
      · simp [memoInsert, memoLookup, memoBucket, h, hl]
  | cons bucket rest ih =>
    obtain ⟨loc, entries⟩ := bucket
    by_cases h : added = key
    · subst added
      by_cases hl : loc = key.loc
      · simp [memoInsert, memoLookup, memoBucket, hl]
      · simpa [memoInsert, memoLookup, memoBucket, hl] using ih
    · by_cases hl : loc = added.loc
      · subst loc
        by_cases hk : added.loc = key.loc
        · simp [memoInsert, memoLookup, memoBucket, h, hk]
        · simp [memoInsert, memoLookup, memoBucket, h, hk]
      · simp only [memoInsert, beq_iff_eq, ite_eq_right hl]
        by_cases hk : loc = key.loc
        · simp [memoLookup, memoBucket, h, hk]
        · simpa [memoLookup, memoBucket, h, hk] using ih

private def indexMemo : List (ReplayKey × Nat) → IndexedMemo
  | [] => []
  | (key, id) :: rest => memoInsert (indexMemo rest) key id

/-- Indexing preserves exactly the former flat full-key lookup, including first-hit priority. -/
theorem indexedMemo_lookup_eq (entries : List (ReplayKey × Nat)) (key : ReplayKey) :
    memoLookup (indexMemo entries) key = entries.find? (fun q => q.1 == key) := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨added, id⟩ := entry
    by_cases h : added = key
    · simp [indexMemo, memoLookup_insert, h]
    · simp [indexMemo, memoLookup_insert, ih, h]

/-- Replay register fact table using the shared indexed worklist inference engine.
    This is only a replay hint: the existing independent fact checker remains authoritative. -/
def replayRegFacts (p : Program) (budget : Option Nat := none) : LowerRegFacts.RegFactsCert :=
  LowerRegFacts.computeRegFactsBudget p budget

/-- Pure kernel-reducible binary radix trie keyed by `Nat` with O(log K) lookup/insert
    and O(1) persistent rollback under speculative backtracking. -/
private inductive NatTrie (α : Type) where
  | leaf
  | node (val : Option α) (zero one : NatTrie α)

private def NatTrie.getAux : Nat → NatTrie α → Nat → Option α
  | _, .leaf, _ => none
  | 0, .node v _ _, _ => v
  | d + 1, .node v z o, k =>
    if k == 0 then v
    else if k % 2 == 0 then NatTrie.getAux d z (k / 2)
    else NatTrie.getAux d o (k / 2)

private def NatTrie.setAux : Nat → NatTrie α → Nat → α → NatTrie α
  | 0, .leaf, _, a => .node (some a) .leaf .leaf
  | 0, .node _ z o, _, a => .node (some a) z o
  | d + 1, .leaf, k, a =>
    if k == 0 then .node (some a) .leaf .leaf
    else if k % 2 == 0 then .node none (NatTrie.setAux d .leaf (k / 2) a) .leaf
    else .node none .leaf (NatTrie.setAux d .leaf (k / 2) a)
  | d + 1, .node v z o, k, a =>
    if k == 0 then .node (some a) z o
    else if k % 2 == 0 then .node v (NatTrie.setAux d z (k / 2) a) o
    else .node v z (NatTrie.setAux d o (k / 2) a)

private def locHashKey (loc : IRLoc) : Nat :=
  loc.blockId * 64 + loc.stmtIdx

private abbrev MemoTree := NatTrie (List (IRLoc × List (ReplayKey × Nat)))

private def memoTreeLookup (tree : MemoTree) (key : ReplayKey) : Option (ReplayKey × Nat) :=
  match NatTrie.getAux 20 tree (locHashKey key.loc) with
  | none => none
  | some bucket => memoLookup bucket key

private def memoTreeInsert (tree : MemoTree) (key : ReplayKey) (id : Nat) : MemoTree :=
  let k := locHashKey key.loc
  let bucket := (NatTrie.getAux 20 tree k).getD []
  NatTrie.setAux 20 tree k (memoInsert bucket key id)

structure ReplayState where
  nodes : Array LowerNode := #[]
  memo : IndexedMemo := []
  memoTree : MemoTree := .leaf
  helpers : Array HelperBinding := #[]
  progress : Nat := 0
  joinAttempts : Nat := 0
  pruneJoins : Bool := true
  regFacts : LowerRegFacts.RegFactsCert := []
  narrowFacts : LowerNarrowMask.NarrowFactsCert := []
  narrowOuts : List LowerNarrowMask.OutSlotSummary := []
  inlineResumes : List (Nat × IRLoc) := []
  boolResumes : List Nat := []
  noScalarJoinLocs : List IRLoc := []
  usedScalarJoinLocs : List IRLoc := []
  scalarJoinRetriesLeft : Nat := 64
  jumpValueRetriesLeft : Nat := 16
  zeroJoinRetriesLeft : Nat := 16
  nextJpScope : Nat := 0
  jpScopes : List (MonoVar × Nat) := []
  jpEntrySids : List (Nat × Nat) := []
  lookedUpJps : List Nat := []
  matchedJps : List Nat := []
  realMatchedJps : List Nat := []
  anyMatchedJps : List Nat := []
  failedBoolSlots : List (Nat × Nat) := []
  /-- Join slots (function, join point, position) that a jump showed to carry a `Bool`. They survive every
      rollback, so a wrong guess is tried once and not again under each enclosing join. -/
  boolHints : List ((Option String × MonoVar) × Nat) := []
  /-- What each function of the program returns, as far as its own code shows it. -/
  shapes : Option (Std.HashMap Lean.Name VarRep) := none
  inDeadJp : Bool := false
  deadStartSid : Option Nat := none
  failedTailCalls : List (Lean.Name × IRLoc) := []
  jpBlockHints : List ((Option String × MonoVar) × BlockId) := []
  unitFallibleLabels : List String := []
  pinnedJps : List (Nat × BlockId) := []
  blockTables : Std.HashMap (Option String) (Std.HashMap BlockId Block) := {}

private def stateMemoLookup (st : ReplayState) (key : ReplayKey) : Option (ReplayKey × Nat) :=
  match memoTreeLookup st.memoTree key with
  | some hit => some hit
  | none => if st.memo.isEmpty then none else memoLookup st.memo key

private def mergeVars (src dst : List Nat) : List Nat :=
  src.foldl (fun acc v => if v ∈ acc then acc else v :: acc) dst

private def mergeSlots (src dst : List (Nat × Nat)) : List (Nat × Nat) :=
  src.foldl (fun acc p => if p ∈ acc then acc else p :: acc) dst

private def mergeHints (src dst : List ((Option String × MonoVar) × BlockId)) :
    List ((Option String × MonoVar) × BlockId) :=
  src.foldl (fun acc p => if p ∈ acc then acc else p :: acc) dst

private def prioritizeHint (key : Option String × MonoVar)
    (hints : List ((Option String × MonoVar) × BlockId)) (bs : List Block) : List Block :=
  let hinted := hints.filterMap fun p => if p.1 == key then some p.2 else none
  if hinted.isEmpty then bs
  else bs.filter (fun b => hinted.contains b.id) ++ bs.filter (fun b => !hinted.contains b.id)

abbrev ReplayM := EStateM String ReplayState

private instance : MonadLift (Except String) ReplayM where
  monadLift action := fun st => match action with
    | .ok result => .ok result st
    | .error msg => .error msg st

/-- Isolate join-tracking state across calls that reset `jpMap := []` so inner join IDs
    cannot collide with or pollute caller join observations. -/
private def withFreshJpScope (action : ReplayM α) : ReplayM α := fun st =>
  let fresh := {
    st with
    jpScopes := []
    lookedUpJps := []
    matchedJps := []
    realMatchedJps := []
    anyMatchedJps := []
    failedBoolSlots := []
  }
  match EStateM.run action fresh with
  | .ok result next =>
    .ok result {
      next with
      jpScopes := st.jpScopes
      lookedUpJps := st.lookedUpJps
      matchedJps := st.matchedJps
      realMatchedJps := st.realMatchedJps
      anyMatchedJps := st.anyMatchedJps
      failedBoolSlots := st.failedBoolSlots
    }
  | .error msg failed =>
    .error msg {
      failed with
      jpScopes := st.jpScopes
      lookedUpJps := st.lookedUpJps
      matchedJps := st.matchedJps
      realMatchedJps := st.realMatchedJps
      anyMatchedJps := st.anyMatchedJps
      failedBoolSlots := st.failedBoolSlots
    }

/-- Public replay observations discard failed state. Speculation can inspect its progress. -/
def ReplayM.run (action : ReplayM α) (st : ReplayState) :
    Except String (α × ReplayState) :=
  match EStateM.run action st with
  | .ok result next => .ok (result, next)
  | .error msg _ => .error msg

/-- A speculative rule restores nodes, memo, helpers, and replay cursors when its
    continuation fails, while preserving global retry budget and join observations. -/
private def attemptReplay (action : ReplayM α) : ReplayM (Option α) := fun st =>
  match EStateM.run action st with
  | .ok result next => .ok (some result) next
  | .error _ failed => .ok none {
      st with
      joinAttempts := failed.joinAttempts
      scalarJoinRetriesLeft := failed.scalarJoinRetriesLeft
      jumpValueRetriesLeft := failed.jumpValueRetriesLeft
      zeroJoinRetriesLeft := failed.zeroJoinRetriesLeft
      boolHints := failed.boolHints
      lookedUpJps := mergeVars failed.lookedUpJps st.lookedUpJps
      failedBoolSlots := mergeSlots failed.failedBoolSlots st.failedBoolSlots
      jpBlockHints := mergeHints failed.jpBlockHints st.jpBlockHints
    }

/-- Failed speculation restores the entire indexed memo as well as nodes, helpers, and resumes. -/
theorem indexedMemo_rollback (action : ReplayM α) (st : ReplayState) (msg : String)
    (h : action.run st = .error msg) :
    ((attemptReplay action).run st).map (fun (r, next) =>
      (r, next.nodes, next.memo, next.helpers, next.inlineResumes)) =
      .ok (none, st.nodes, st.memo, st.helpers, st.inlineResumes) := by
  cases ha : EStateM.run action st with
  | ok result next => simp [ReplayM.run, ha] at h
  | error cause failed =>
    simp only [ReplayM.run, EStateM.run, attemptReplay, Except.map]
    change action st = .error cause failed at ha
    rw [ha]

/-- Failed candidates restore reservations, memo and helpers. Only the deepest diagnostic
    and its high-water mark survive. Ties keep the first candidate in search order.
    Search pruning for `.jp jp`:
    - If `jp` was never looked up before failure (`!(jp ∈ failed.lookedUpJps)`), the candidate
      block was never observed, so no other candidate can avoid the failure.
    - If `jp` matched a live `.jmp jp` edge that cannot also match via `checkJmpZero` at the
      same location (`jp ∈ failed.realMatchedJps`), the IR terminator uniquely pins this
      block ID, so backtracking stops immediately.
    - If `jp` matched via `checkJmpZero`, an ambiguous zero-step-eligible real jump, or inside
      a dead join (`jp ∈ failed.anyMatchedJps && !wasRealMatched`), retrying another candidate
      is bounded by `zeroJoinRetriesLeft` (restored on success so independent joins do not
      exhaust the budget, and charged only when another candidate remains). -/
private def chooseBlock (jpSid : Nat) (jpKey : Option String × MonoVar)
    (attempt : Block → ReplayM Nat) (blocks : List Block) :
    ReplayM Nat :=
  fun st =>
    let init := prioritizeHint jpKey st.jpBlockHints blocks
    go st.zeroJoinRetriesLeft init.length init st none
where
  go (initZeroRetries : Nat) :
      Nat → List Block → ReplayState → Option (String × Nat) → EStateM.Result String ReplayState Nat
    | _, [], st, best => .error (best.map (·.1) |>.getD s!"no checked replay join block @@jp {jpKey.2}")
        { st with progress := max st.progress (best.map (·.2) |>.getD 0) }
    | 0, _, st, best => .error (best.map (·.1) |>.getD s!"no checked replay join block @@jp {jpKey.2}")
        { st with progress := max st.progress (best.map (·.2) |>.getD 0) }
    | fuel + 1, b :: bs, st, best =>
      let counted := {
        st with
        joinAttempts := st.joinAttempts + 1
        lookedUpJps := st.lookedUpJps.filter (· != jpSid)
        matchedJps := st.matchedJps.filter (· != jpSid)
        realMatchedJps := st.realMatchedJps.filter (· != jpSid)
        anyMatchedJps := st.anyMatchedJps.filter (· != jpSid)
        failedBoolSlots := st.failedBoolSlots.filter (·.1 != jpSid)
        pinnedJps := st.pinnedJps.filter (·.1 != jpSid)
      }
      match EStateM.run (attempt b) counted with
      | .ok result next =>
        .ok result {
          next with
          zeroJoinRetriesLeft := initZeroRetries
          lookedUpJps := next.lookedUpJps.filter (· != jpSid)
          matchedJps := next.matchedJps.filter (· != jpSid)
          realMatchedJps := next.realMatchedJps.filter (· != jpSid)
          anyMatchedJps := next.anyMatchedJps.filter (· != jpSid)
          failedBoolSlots := next.failedBoolSlots.filter (·.1 != jpSid)
          pinnedJps := next.pinnedJps.filter (·.1 != jpSid)
        }
      | .error cause failed =>
        let candidate := (s!"replay join block {b.id}: {cause}", failed.progress)
        let best := match best with
          | none => candidate
          | some prev => if candidate.2 > prev.2 then candidate else prev
        let wasLookedUp := jpSid ∈ failed.lookedUpJps
        let wasRealMatched := jpSid ∈ failed.realMatchedJps
        let wasZeroMatched := (jpSid ∈ failed.anyMatchedJps && !wasRealMatched) || st.inDeadJp
        let outerLooked := mergeVars (failed.lookedUpJps.filter (· != jpSid)) st.lookedUpJps
        let outerSlots := mergeSlots (failed.failedBoolSlots.filter (·.1 != jpSid)) st.failedBoolSlots
        let allHints := mergeHints failed.jpBlockHints st.jpBlockHints
        let pinned? := (failed.pinnedJps.find? (fun q => q.1 == jpSid)).map (·.2)
        let outerPins := failed.pinnedJps.filter (·.1 != jpSid)
        if !wasLookedUp || wasRealMatched || bs.isEmpty ||
            (wasZeroMatched && failed.zeroJoinRetriesLeft == 0) then
          .error best.1 {
            st with
            joinAttempts := failed.joinAttempts
            progress := max st.progress best.2
            scalarJoinRetriesLeft := failed.scalarJoinRetriesLeft
            jumpValueRetriesLeft := failed.jumpValueRetriesLeft
            zeroJoinRetriesLeft := failed.zeroJoinRetriesLeft
            boolHints := failed.boolHints
            nextJpScope := max st.nextJpScope failed.nextJpScope
            lookedUpJps := outerLooked
            matchedJps := mergeVars (failed.matchedJps.filter (· != jpSid)) st.matchedJps
            realMatchedJps := mergeVars (failed.realMatchedJps.filter (· != jpSid)) st.realMatchedJps
            anyMatchedJps := mergeVars (failed.anyMatchedJps.filter (· != jpSid)) st.anyMatchedJps
            failedBoolSlots := outerSlots
            jpBlockHints := allHints
            pinnedJps := outerPins ++ st.pinnedJps
          }
        else
          let nextZeroRetries := if wasZeroMatched then failed.zeroJoinRetriesLeft - 1 else failed.zeroJoinRetriesLeft
          let nextBs :=
            if st.pruneJoins then
              match pinned? with
              | some tgt => bs.filter (·.id == tgt)
              | none => prioritizeHint jpKey allHints bs
            else bs
          go initZeroRetries fuel nextBs {
            st with
            joinAttempts := failed.joinAttempts
            scalarJoinRetriesLeft := failed.scalarJoinRetriesLeft
            jumpValueRetriesLeft := failed.jumpValueRetriesLeft
            zeroJoinRetriesLeft := nextZeroRetries
            boolHints := failed.boolHints
            nextJpScope := max st.nextJpScope failed.nextJpScope
            lookedUpJps := outerLooked
            failedBoolSlots := outerSlots
            jpBlockHints := allHints
          } (some best)

private def context (source : MonoProgram) (p : Program) : ReplayM LowerCtx := do
  return ⟨source, [], p, ⟨(← get).nodes, 0, (← get).helpers⟩⟩

def node (code : MonoCode) (loc : IRLoc) (vars : VarMap) (rule : LowerRule)
    (kont : KontMode) (jpMap : List (MonoVar × Nat)) (depth : Option Nat)
    (reuse : Option Nat := none) : ReplayM Nat := fun st =>
  let id := reuse.getD st.nodes.size
  let n : LowerNode := ⟨id, code, loc, vars, jpMap, depth, rule, [], kont⟩
  let nodes := if reuse.isSome then st.nodes.set! id n else st.nodes.push n
  .ok id { st with nodes, progress := st.progress + 1 }

def link (id : Nat) (succs : List Nat) : ReplayM Unit :=
  modify fun st => { st with nodes := st.nodes.modify id (fun n => { n with succs }) }

/-- Every return agrees on both the reserved resume cursor and its result representation.
    When an err-arm visits a structured join before any ok-arm, the ok-arm upgrades the
    placeholder `.joinedStruct tag .erased err` to the concrete structured ok payload. -/
private def inlineReturn (id dst : Nat) (loc : IRLoc) (rep : VarRep) : ReplayM Unit := do
  let mut finalRep := rep
  if let some (_, previous) := (← get).inlineResumes.find? (fun q => q.1 == id) then
    unless previous == loc do throw "replay inline returns disagree on resume location"
    let resume ← requireSome "missing replay inline resume" (← get).nodes[id]?
    match resume.varMap.lookup? dst, rep with
    | some prev, cur =>
      if prev == cur then pure ()
      else match prev, cur with
        | .joinedStruct pt .erased pe, .joinedStruct ct _ ce =>
          if pt == ct && pe == ce then finalRep := cur
          else throw "replay inline returns disagree on resume representation"
        | .joinedStruct pt _ pe, .joinedStruct ct .erased ce =>
          if pt == ct && pe == ce then finalRep := prev
          else throw "replay inline returns disagree on resume representation"
        | .joinedStep pt pe, .joinedStruct ct _ ce =>
          if pt == ct && pe == ce then finalRep := cur
          else throw "replay inline returns disagree on resume representation"
        | .joinedStruct pt _ pe, .joinedStep ct ce =>
          if pt == ct && pe == ce then finalRep := prev
          else throw "replay inline returns disagree on resume representation"
        | _, _ => throw "replay inline returns disagree on resume representation"
    | none, _ => throw "replay inline returns disagree on resume representation"
  else
    modify fun st => { st with inlineResumes := (id, loc) :: st.inlineResumes }
  modify fun st => { st with nodes := st.nodes.modify id fun n =>
    { n with irLoc := loc, varMap := (dst, finalRep) :: n.varMap.filter (fun q => q.1 != dst) } }

/-- Capture discovery uses the resume found by callee replay, before replaying the caller. -/
private def inlineCaptures (source : MonoProgram) (p : Program) (probe : LowerNode)
    (id dst : Nat) (vars : VarMap) : ReplayM LowerNode := do
  let ctx ← context source p
  let resume ← requireSome "missing replay inline resume" ctx.cert.nodes[id]?
  let cache := LowerInline.mkSavedToCache ctx probe resume
  let saved := vars.filter (fun q => q.1 != dst && cache.check ctx probe resume q.2)
  let resume := { resume with varMap := resume.varMap.filter (fun q => q.1 == dst) ++ saved }
  modify fun st => { st with nodes := st.nodes.set! id resume }
  return resume

/-- Trivial tail destinations are finite even when their dynamic call stack is unbounded. -/
private def tailSites : Nat → MonoCode → List (Lean.Name × MonoVar)
  | 0, _ => []
  | fuel + 1, .letBind dst rhs body =>
    let here := match rhs, body with
      | .app fn _, .ret v => if v == dst then [(fn, dst)] else []
      | _, _ => []
    here ++ tailSites fuel body
  | fuel + 1, .cases _ alts dflt =>
    alts.flatMap (fun a => tailSites fuel a.2.2) ++ dflt.toList.flatMap (tailSites fuel)
  | fuel + 1, .jp _ _ jb body => tailSites fuel jb ++ tailSites fuel body
  | _ + 1, _ => []

/-- Loop destinations belong to the declaration whose recursive region is entered. -/
private def recursiveDests (d : MonoDecl) : List MonoVar :=
  ((tailSites 512 d.body).filter (fun q => q.1 == d.name)).map (·.2) |>.eraseDups

/-- Expand finite loop-unwind alternatives after replay. Helper returns cover the final graph
    because the saved hardware frame selects their actual successor dynamically. -/
private def finish (st : ReplayState) : ReplayState := Id.run do
  let mut nodes := st.nodes
  for n in st.nodes do
    if let .loop _ ds := n.kont then
      if let .ret v := n.srcCode then
        if let some rep := n.varMap.lookup? v then
          let ids := (List.range ds.length).map (nodes.size + ·)
          let succs := n.kont.site.toList.map (·.1) ++ ids
          nodes := nodes.modify n.id (fun q => { q with succs })
          for d in ds do
            nodes := nodes.push
              { n with id := nodes.size, srcCode := .ret d, varMap := [(d, rep)], jpMap := [], succs := succs }
  let returnSuccs := List.range nodes.size
  return { st with nodes := nodes.map fun n =>
    let hardwareReturn := match n.rule, n.kont, n.srcCode with
      | .inline, .loop none _, .ret _ => true
      | _, _, _ => false
    if n.rule == .helperRet || n.rule == .fallibleRet || hardwareReturn then
      { n with succs := returnSuccs }
    else n }

/-- The hidden output pointer receives a payload immediately before each constant return tag. -/
private def taggedHelper (hf : Func) (ptr : VReg) (extra : Nat) : Bool :=
  hf.blocks.any (fun b => match b.term with | .ret _ => true | _ => false) &&
    hf.blocks.all (fun b => match b.term with
      | .ret r => match b.stmts.toList.reverse with
        | .constImm tag t :: .store .b8 base off _ :: _ =>
          tag == r && base == ptr && (t == 0 || t == 1) &&
            off.toInt == Int.ofNat (8 * extra) + (if t == 1 then 8 else 0)
        | _ => false
      | _ => true)

/-- Replay may propose a scalarized success only when every exposed helper return is successful.
    The independent return checker still checks each constructor against its source node. -/
private def scalarizedOkHelper (nodes : Array LowerNode) (label : String) : Option Bool :=
  let returns := nodes.toList.filter fun n =>
    n.irLoc.helperLabel? == some label && n.kont.site.isNone && match n.srcCode with
    | .ret _ => true
    | _ => false
  let payloads := returns.map fun n => match n.srcCode with
    | .ret v => n.varMap.lookup? v >>= LowerHelpers.okPayload?
    | _ => none
  let boolMode := payloads.any fun p => match p with
    | some (.ctorTag _ []) | some (.boolReg _) => true
    | _ => false
  if !returns.isEmpty && payloads.all (fun p => match p with
      | some (.reg _) => true
      | some (.constScalar w) => !boolMode || w == 0 || w == 1
      | some (.ctorTag t []) => boolMode && decide (t ≤ 1)
      | some (.boolReg _) => boolMode
      | _ => false) then some boolMode else none

/-- True when every exposed helper return is an erased-unit `Step.ok () s` constructor. -/
private def scalarizedOkErasedHelper (nodes : Array LowerNode) (label : String) : Bool :=
  let returns := nodes.toList.filter fun n =>
    n.irLoc.helperLabel? == some label && n.kont.site.isNone && match n.srcCode with
    | .ret _ => true
    | _ => false
  !returns.isEmpty && returns.all fun n => match n.srcCode with
    | .ret v => n.varMap.lookup? v >>= LowerHelpers.okPayload? == some .erased
    | _ => false

/-- True when every exposed helper return is a zero-field unit-ctor `Step.ok () s` constructor. -/
private def scalarizedOkUnitHelper (nodes : Array LowerNode) (label : String) : Bool :=
  let returns := nodes.toList.filter fun n =>
    n.irLoc.helperLabel? == some label && n.kont.site.isNone && match n.srcCode with
    | .ret _ => true
    | _ => false
  !returns.isEmpty && returns.all fun n => match n.srcCode with
    | .ret v => n.varMap.lookup? v >>= LowerHelpers.okPayload? == some (.ctorTag 0 [])
    | _ => false

/-- Select the unit-success payload representation across all ok returns of a unit fallible helper:
    `.unitAny` if mixed or already `.unitAny`, `.ctorTag 0 []` if all unit-ctor, `.erased` otherwise. -/
private def unitFallibleOkPayload (nodes : Array LowerNode) (label : String) : VarRep :=
  let pays := nodes.toList.filterMap fun n =>
    if n.irLoc.helperLabel? == some label && n.kont.site.isNone then
      match n.srcCode with
      | .ret v => n.varMap.lookup? v >>= LowerHelpers.okPayload?
      | _ => none
    else none
  let hasErased := pays.any (· == .erased)
  let hasUnitCtor := pays.any (· == .ctorTag 0 [])
  let hasUnitAny := pays.any (· == .unitAny)
  if hasUnitAny || (hasErased && hasUnitCtor) then .unitAny
  else if hasUnitCtor then .ctorTag 0 []
  else .erased

/-- True when every exposed helper return is an erased or zero-field unit `Step.ok () s`. -/
private def scalarizedOkUnitAnyHelper (nodes : Array LowerNode) (label : String) : Bool :=
  let returns := nodes.toList.filter fun n =>
    n.irLoc.helperLabel? == some label && n.kont.site.isNone && match n.srcCode with
    | .ret _ => true
    | _ => false
  !returns.isEmpty && returns.all fun n => match n.srcCode with
    | .ret v => match n.varMap.lookup? v >>= LowerHelpers.okPayload? with
      | some .erased | some (.ctorTag 0 []) | some .unitAny => true
      | _ => false
    | _ => false

/-- True when any exposed helper return is a zero-field unit-ctor `Step.ok () s` constructor. -/
private def hasAnyUnitCtorOkReturn (nodes : Array LowerNode) (label : String) : Bool :=
  nodes.toList.any fun n =>
    n.irLoc.helperLabel? == some label && n.kont.site.isNone && match n.srcCode with
    | .ret v => n.varMap.lookup? v >>= LowerHelpers.okPayload? == some (.ctorTag 0 [])
    | _ => false

/-- True when any exposed helper return is an erased-payload `Step.ok () s` constructor. -/
private def hasAnyErasedOkReturn (nodes : Array LowerNode) (label : String) : Bool :=
  nodes.toList.any fun n =>
    n.irLoc.helperLabel? == some label && n.kont.site.isNone && match n.srcCode with
    | .ret v => n.varMap.lookup? v >>= LowerHelpers.okPayload? == some .erased
    | _ => false

/-- True when any exposed helper return is a `unitAny`-payload `Step.ok () s` constructor. -/
private def hasAnyUnitAnyOkReturn (nodes : Array LowerNode) (label : String) : Bool :=
  nodes.toList.any fun n =>
    n.irLoc.helperLabel? == some label && n.kont.site.isNone && match n.srcCode with
    | .ret v => n.varMap.lookup? v >>= LowerHelpers.okPayload? == some .unitAny
    | _ => false

/-- Recognize both the callee's hidden-slot ABI and the caller's exact error-word reload. -/
private def fallibleCall (p : Program) (loc : IRLoc) (blk : Block)
    (call : LowerHelperABI.CallSyntax) (pack : LowerHelperABI.Pack) (hf : Func) (ptr : VReg) : Bool := Id.run do
  unless taggedHelper hf ptr pack.stores.length && call.args.toList.getLast? == some pack.ptr do
    return false
  let some f := loc.func? p | return false
  let some tag := call.dst | return false
  let .brCmpImm .eq actual 0 _ _ err _ := blk.term | return false
  let some eb := LowerEdgeFast.findBlockArr f.blocks err | return false
  let some (Stmt.loadStack .b8 _ off) := eb.stmts[0]? | return false
  return tag == actual && blk.stmts.size == loc.stmtIdx + pack.stores.length + 2 &&
    off.toInt == pack.base.toInt + Int.ofNat (8 * pack.stores.length) + 8

/-- True when a callee body returns a tag-0 SvmStep carrying a nullary Bool constructor (`tag ≤ 1`). -/
private def hasBoolCtorReturn (bools okVars : List MonoVar) : Nat → MonoCode → Bool
  | 0, _ => false
  | fuel + 1, .letBind dst rhs body =>
    let b' := bools.filter (· != dst)
    let o' := okVars.filter (· != dst)
    match rhs with
    | .ctor tag [] =>
      hasBoolCtorReturn (if tag ≤ 1 then dst :: b' else b') o' fuel body
    | .ctor 0 [.var v, _] =>
      hasBoolCtorReturn b' (if v ∈ bools then dst :: o' else o') fuel body
    | .atom (.var v) =>
      hasBoolCtorReturn (if v ∈ bools then dst :: b' else b')
        (if v ∈ okVars then dst :: o' else o') fuel body
    | _ => hasBoolCtorReturn b' o' fuel body
  | fuel + 1, .jp _ ps jb body =>
    hasBoolCtorReturn (bools.filter (fun v => !ps.contains v))
      (okVars.filter (fun v => !ps.contains v)) fuel jb ||
    hasBoolCtorReturn bools okVars fuel body
  | fuel + 1, .cases _ alts dflt =>
    alts.any (fun a =>
      hasBoolCtorReturn (bools.filter (fun v => !a.2.1.contains v))
        (okVars.filter (fun v => !a.2.1.contains v)) fuel a.2.2) ||
    dflt.any (hasBoolCtorReturn bools okVars fuel)
  | _ + 1, .ret v => v ∈ okVars
  | _ + 1, _ => false

private def atomUsesVar (v : MonoVar) : MonoAtom → Bool
  | .var x => x == v
  | _ => false

private def rhsUsesVar (v : MonoVar) : MonoRhs → Bool
  | .atom a => atomUsesVar v a
  | .ctor _ args | .app _ args | .externCall _ args => args.any (atomUsesVar v)
  | .proj _ src => src == v

private def usesVar (v : MonoVar) : Nat → MonoCode → Bool
  | 0, _ => true
  | fuel + 1, .letBind dst rhs body =>
    rhsUsesVar v rhs || (dst != v && usesVar v fuel body)
  | fuel + 1, .jp _ ps jb body =>
    (!ps.contains v && usesVar v fuel jb) || usesVar v fuel body
  | _, .jmp _ args => args.any (atomUsesVar v)
  | fuel + 1, .cases d alts dflt =>
    let altsUse := alts.any fun (_, ps, b) => !ps.contains v && usesVar v fuel b
    let dfltUses := match dflt with
      | none => false
      | some b => usesVar v fuel b
    d == v || altsUse || dfltUses
  | _, .ret x => x == v
  | _, .unreach => false

/-- False when the caller immediately destructures `dst` and ignores the tag-0 ok payload (e.g. `Unit`). -/
private def callerUsesOkPayload (dst : MonoVar) : MonoCode → Bool
  | .cases d alts _ =>
    if d == dst then
      match alts.find? (fun a => a.1 == 0) with
      | some (_, p0 :: _, okBody) => usesVar p0 512 okBody
      | _ => true
    else true
  | _ => true

/-- Propose the actual two-register join. The independent exit rule checks its tag and payload. -/
private def joinedResume (p : Program) (facts : LowerRegFacts.RegFactsCert)
    (loc : IRLoc) (rep : VarRep) (wantsBool : Bool) : Option (IRLoc × VarRep) := do
  if let some arm := LowerStructJoinReturn.unitJoinedArm? p loc rep then
    let f ← loc.func? p
    let tb ← LowerEdgeFast.findBlockArr f.blocks arm.tgt
    let rep' := match tb.term with
      | .brCmpImm .eq t 0 _ #[] _ #[] =>
        if t == arm.tagReg then .joinedStruct arm.tagReg .unitAny arm.payloadReg
        else .ctorTag 0 [arm.pay, .erased]
      | _ => .ctorTag 0 [arm.pay, .erased]
    return (⟨loc.helperLabel?, arm.tgt, 0⟩, rep')
  let .ctorTag k [payRep, .erased] := rep | none
  let f ← loc.func? p
  let b ← LowerEdgeFast.findBlockArr f.blocks loc.blockId
  let [.constImm _ _] := b.stmts.toList.drop loc.stmtIdx | none
  let .jmp tgt _ := b.term | none
  let tb ← LowerEdgeFast.findBlockArr f.blocks tgt
  let [tag, payload] := tb.params.toList | none
  let boolMode := match payRep with
    | .boolReg _ | .ctorTag _ [] => true
    | .reg _ => wantsBool && LowerRegFacts.RegFact.isBit payload ∈
        LowerRegFacts.atLoc p facts ⟨loc.helperLabel?, tgt, 0⟩
    | _ => false
  if tb.stmts.isEmpty then
    if let .jmp _ args := tb.term then
      if args.isEmpty then
        if let some z := (LowerFold.edgeLits f tb 0).bind LowerFold.agree? then
          if z == (k == 0) then
            return (⟨loc.helperLabel?, tgt, 0⟩,
              .ctorTag k [LowerHelpers.okResultRep boolMode payload, .erased])
  some (⟨loc.helperLabel?, tgt, 0⟩,
    if boolMode then .joinedStruct tag (.boolReg payload) payload else .joinedStep tag payload)

/-- Recognize either arm of a 3-register pair-valued inline return join. -/
private def pairJoinedResume (p : Program) (loc : IRLoc) (rep : VarRep) : Option (IRLoc × VarRep) :=
  match LowerPairJoinReturn.pairOkArm? p loc rep with
  | some arm =>
    some (⟨loc.helperLabel?, arm.hdr.joinBlk, 0⟩,
      .joinedPair arm.hdr.tagParam arm.hdr.val1Param arm.hdr.val2Param)
  | none =>
    match LowerPairJoinReturn.pairErrArm? p loc rep with
    | some arm =>
      some (⟨loc.helperLabel?, arm.hdr.joinBlk, 0⟩,
        .joinedPair arm.hdr.tagParam arm.hdr.val1Param arm.hdr.val2Param)
    | none => none

/-- Recognize either arm of a general multi-register flattened-struct inline return join. -/
private def structJoinedResume (p : Program) (loc : IRLoc) (rep : VarRep)
    (existing? : Option VarRep) : Option (IRLoc × VarRep) :=
  match LowerStructJoinReturn.structOkArm? p loc rep with
  | some arm =>
    match LowerHelpers.Support.rebindFlat arm.okRep arm.hdr.valParams with
    | some (okRep', []) =>
      some (⟨loc.helperLabel?, arm.hdr.joinBlk, 0⟩,
        .joinedStruct arm.hdr.tagParam okRep' arm.hdr.errParam)
    | _ => none
  | none =>
    match LowerStructJoinReturn.structErrArm? p loc rep with
    | some arm =>
      let okRep' := match existing? with
        | some (.joinedStruct tagP prevOk errP) =>
          if tagP == arm.hdr.tagParam && errP == arm.hdr.errParam then prevOk else .erased
        | _ => .erased
      some (⟨loc.helperLabel?, arm.hdr.joinBlk, 0⟩,
        .joinedStruct arm.hdr.tagParam okRep' arm.hdr.errParam)
    | none => none

/-- Recognize a pure-jump flattened-struct inline return join into a multi-param block. -/
private def flatJoinedResume (p : Program) (loc : IRLoc) (rep : VarRep) : Option (IRLoc × VarRep) := do
  let arm ← LowerStructJoinReturn.flatJoinArm? p loc rep
  let (rep', []) ← LowerHelpers.Support.rebindFlat arm.rep arm.params | none
  some (⟨loc.helperLabel?, arm.tgt, 0⟩, rep')

/-- A several-word success value into a join that does not test the tag. -/
private def tagFlatResume (p : Program) (loc : IRLoc) (rep : VarRep) : Option (IRLoc × VarRep) := do
  let arm ← LowerTagFlatJoin.tagFlatArm? p loc rep
  let (rep', []) ← LowerHelpers.Support.rebindFlat rep arm.params | none
  some (⟨loc.helperLabel?, arm.next, 0⟩, rep')

/-- Join blocks targeted by arithmetic zero-guard diamonds (never user `jp` targets first). -/
private def arithJoinBlocks (f : Func) : List BlockId :=
  f.blocks.toList.filterMap fun b =>
    match LowerArithmetic.zeroGuard? b.term with
    | some (_, nz, _, _) =>
      match findBlock? f.blocks.toList nz with
      | some nb => match nb.term with | .jmp tgt _ => some tgt | _ => none
      | none => none
    | none => none

/-- Prioritize join destinations with actual incoming IR edges. Preserve block order. -/
def joinCandidates (f : Func) (arity : Nat) : List Block :=
  let incoming := f.blocks.toList.flatMap (fun b => b.term.succs.toList)
  let arithJoins := arithJoinBlocks f
  let hits := f.blocks.toList.filter (fun b => b.params.size == arity && incoming.contains b.id)
  hits.filter (fun b => !arithJoins.contains b.id) ++
    hits.filter (fun b => arithJoins.contains b.id)

/-- First-occurrence `Std.HashMap` indexing a block list by `BlockId`. -/
private def blockTable (blocks : List Block) : Std.HashMap BlockId Block :=
  blocks.foldl (fun m b => if m.contains b.id then m else m.insert b.id b) {}

private theorem foldl_blockTable_get (blocks : List Block)
    (m : Std.HashMap BlockId Block) (bid : BlockId) :
    (blocks.foldl (fun m b => if m.contains b.id then m else m.insert b.id b) m)[bid]? =
      m[bid]?.or (findBlock? blocks bid) := by
  induction blocks generalizing m with
  | nil =>
    simp only [List.foldl_nil, findBlock?, List.find?_nil]
    cases m[bid]? with
    | none => rfl
    | some _ => rfl
  | cons b rest ih =>
    simp only [List.foldl_cons, findBlock?, List.find?_cons]
    rw [ih]
    by_cases hmb : m.contains b.id = true
    · simp only [hmb, ↓reduceIte]
      cases hm : m[bid]? with
      | none =>
        have hne : (b.id == bid) = false := by
          cases hbe : (b.id == bid) with
          | false => rfl
          | true =>
            have heq : b.id = bid := beq_iff_eq.mp hbe
            subst heq
            rw [Std.HashMap.contains_eq_isSome_getElem?, hm] at hmb
            contradiction
        rw [hne]
        rfl
      | some v => rfl
    · simp only [hmb, Bool.false_eq_true, ↓reduceIte]
      by_cases heq : (b.id == bid) = true
      · have hbid : b.id = bid := beq_iff_eq.mp heq
        subst hbid
        have hm : m[b.id]? = none := by
          rw [Std.HashMap.contains_eq_isSome_getElem?] at hmb
          cases hget : m[b.id]? with
          | none => rfl
          | some _ =>
            rw [hget] at hmb
            contradiction
        rw [Std.HashMap.getElem?_insert_self, hm, heq]
        rfl
      · have hne : (b.id == bid) = false := Bool.eq_false_iff.mpr heq
        rw [Std.HashMap.getElem?_insert, hne]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rfl

private theorem blockTable_get (blocks : List Block) (bid : BlockId) :
    (blockTable blocks)[bid]? = findBlock? blocks bid := by
  have h := foldl_blockTable_get blocks {} bid
  simpa [blockTable] using h

private def insertBlockIds (s : Std.HashSet BlockId) (ids : List BlockId) : Std.HashSet BlockId :=
  ids.foldl (fun s' id => s'.insert id) s

private theorem insertBlockIds_contains (s : Std.HashSet BlockId) (ids : List BlockId)
    (x : BlockId) :
    (insertBlockIds s ids).contains x = (ids.contains x || s.contains x) := by
  induction ids generalizing s with
  | nil => rfl
  | cons a rest ih =>
    have hfold : insertBlockIds s (a :: rest) = insertBlockIds (s.insert a) rest := rfl
    rw [hfold, ih, List.contains_cons, Std.HashSet.contains_insert, Bool.or_assoc]
    by_cases h : x = a
    · subst h
      simp only [beq_self_eq_true, Bool.true_or, Bool.or_true]
    · have h1 : (x == a) = false := beq_false_of_ne h
      have h2 : (a == x) = false := beq_false_of_ne (Ne.symm h)
      simp only [h1, h2, Bool.false_or]

private def incomingSetOf (f : Func) : Std.HashSet BlockId :=
  f.blocks.toList.foldl (fun s b => insertBlockIds s b.term.succs.toList) {}

private theorem incomingSetOf_foldl_contains (blocks : List Block) (s : Std.HashSet BlockId)
    (x : BlockId) :
    (blocks.foldl (fun acc b => insertBlockIds acc b.term.succs.toList) s).contains x =
      ((blocks.flatMap (fun b => b.term.succs.toList)).contains x || s.contains x) := by
  induction blocks generalizing s with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.foldl_cons, List.flatMap_cons, List.contains_append]
    rw [ih, insertBlockIds_contains]
    simp only [Bool.or_assoc, Bool.or_left_comm]

private theorem incomingSetOf_contains (f : Func) (x : BlockId) :
    (incomingSetOf f).contains x =
      (f.blocks.toList.flatMap (fun b => b.term.succs.toList)).contains x := by
  have h := incomingSetOf_foldl_contains f.blocks.toList {} x
  simpa [incomingSetOf] using h

private def arithJoinStep (blkTbl : Std.HashMap BlockId Block) (t : Term) : Option BlockId :=
  match LowerArithmetic.zeroGuard? t with
  | some (_, nz, _, _) =>
    match blkTbl[nz]? with
    | some nb => match nb.term with | .jmp tgt _ => some tgt | _ => none
    | none => none
  | none => none

private def arithJoinSetOf (blkTbl : Std.HashMap BlockId Block) (f : Func) :
    Std.HashSet BlockId :=
  f.blocks.toList.foldl (fun s b =>
    match arithJoinStep blkTbl b.term with
    | some tgt => s.insert tgt
    | none => s) {}

private theorem arithJoinStep_eq (blocks : List Block) (t : Term) :
    arithJoinStep (blockTable blocks) t =
      (match LowerArithmetic.zeroGuard? t with
      | some (_, nz, _, _) =>
        match findBlock? blocks nz with
        | some nb => match nb.term with | .jmp tgt _ => some tgt | _ => none
        | none => none
      | none => none) := by
  simp only [arithJoinStep, blockTable_get]

private theorem arithJoinSetOf_foldl_contains (blkTbl : Std.HashMap BlockId Block)
    (blocks : List Block) (s : Std.HashSet BlockId) (x : BlockId) :
    (blocks.foldl (fun acc b =>
      match arithJoinStep blkTbl b.term with
      | some tgt => acc.insert tgt
      | none => acc) s).contains x =
      ((blocks.filterMap (fun b => arithJoinStep blkTbl b.term)).contains x || s.contains x) := by
  induction blocks generalizing s with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.foldl_cons, List.filterMap_cons]
    cases hs : arithJoinStep blkTbl b.term with
    | none => exact ih s
    | some tgt =>
      simp only [List.contains_cons]
      rw [ih (s.insert tgt), Std.HashSet.contains_insert, Bool.or_assoc]
      by_cases h : x = tgt
      · subst h
        simp only [beq_self_eq_true, Bool.true_or, Bool.or_true]
      · have h1 : (x == tgt) = false := beq_false_of_ne h
        have h2 : (tgt == x) = false := beq_false_of_ne (Ne.symm h)
        simp only [h1, h2, Bool.false_or]

private theorem arithJoinSetOf_contains (f : Func) (x : BlockId) :
    (arithJoinSetOf (blockTable f.blocks.toList) f).contains x =
      (arithJoinBlocks f).contains x := by
  have h := arithJoinSetOf_foldl_contains (blockTable f.blocks.toList) f.blocks.toList {} x
  have hf : f.blocks.toList.filterMap (fun b => arithJoinStep (blockTable f.blocks.toList) b.term) =
      arithJoinBlocks f := by
    unfold arithJoinBlocks
    congr 1
    funext b
    exact arithJoinStep_eq f.blocks.toList b.term
  rw [hf] at h
  simpa [arithJoinSetOf] using h

/-- Hash-table-backed `joinCandidates` preserving exact block order. -/
def joinCandidatesFast (f : Func) (arity : Nat) : List Block :=
  let blkTbl := blockTable f.blocks.toList
  let incomingSet := incomingSetOf f
  let arithSet := arithJoinSetOf blkTbl f
  let hits := f.blocks.toList.filter (fun b => b.params.size == arity && incomingSet.contains b.id)
  hits.filter (fun b => !arithSet.contains b.id) ++
    hits.filter (fun b => arithSet.contains b.id)

theorem joinCandidatesFast_eq (f : Func) (arity : Nat) :
    joinCandidatesFast f arity = joinCandidates f arity := by
  unfold joinCandidatesFast joinCandidates
  dsimp only
  simp only [incomingSetOf_contains, arithJoinSetOf_contains]

@[csimp] theorem joinCandidates_eq_fast : joinCandidates = joinCandidatesFast := by
  funext f arity
  exact (joinCandidatesFast_eq f arity).symm

/-- Search order only; the certificate is checked independently. Lowering numbers a `.jp`'s block when it
    meets the `.jp` and reaches it by `jmp` alone, so this `.jp` normally owns the first block that is no
    branch arm and comes after its own and every join block bound so far. Guessing wrong here may show only
    deep inside the body, after which every inner guess is retried (lean-svm#214). -/
private def nextJoinsFirst (st : ReplayState) (f : Func) (loc : IRLoc) (bs : List Block) : List Block :=
  let floor := st.jpEntrySids.foldl (fun acc q => match st.nodes[q.1]? with
    | some n => if n.irLoc.helperLabel? == loc.helperLabel? then max acc n.irLoc.blockId else acc
    | none => acc) loc.blockId
  let arms := insertBlockIds {} (f.blocks.toList.flatMap fun b =>
    let succs := b.term.succs.toList
    if succs.length < 2 then [] else succs)
  let later := bs.filter fun b => floor < b.id && !arms.contains b.id
  match later.mergeSort (fun a b => a.id ≤ b.id) with
  | next :: _ => next :: bs.filter (·.id != next.id)
  | [] => bs

/-- A source join with no jumps still needs its independently checked body reservation. -/
private def usesJoin (j : MonoVar) : Nat → MonoCode → Bool
  | 0, _ => true
  | fuel + 1, .letBind _ _ body => usesJoin j fuel body
  | fuel + 1, .jp k _ jb body => usesJoin j fuel jb || (k != j && usesJoin j fuel body)
  | fuel + 1, .cases _ alts dflt => alts.any (fun a => usesJoin j fuel a.2.2) ||
      dflt.any (usesJoin j fuel)
  | _ + 1, .jmp k _ => k == j
  | _ + 1, _ => false

/-- Only erasure is inferred here. Register 0 stands for an unknown live result,
    never an actual register assignment. Incoming edges are independently checked. -/
private def primitiveJoinLayout (fn : Lean.Name) : Option VarRep :=
  if (storeOps.lookup fn).isSome then some (.ctorTag 0 [.erased, .erased])
  else if (loadOps.lookup fn).isSome || fn == `LeanSVM.rawStackAlloc ||
      fn == `LeanSVM.sysSecp256k1Recover || fn == `LeanSVM.sysCreateProgramAddress then
    some (.ctorTag 0 [.reg 0, .erased])
  else if let some (_, _, scalar) := LowerExtract.syscallModel? fn then
    some (.ctorTag 0 [if scalar then .reg 0 else .erased, .erased])
  else if fn == `LeanSVM.sysLog then some (.ctorTag 0 [.erased, .erased])
  else if fn == `Unit.unit || fn == `PUnit.unit then some .erased
  else none

private inductive JoinSlot where
  | erased
  | reg
  | boolReg
  | joinedStep
  /-- Every jump passes `()` (or a `false` that is never anything else): no register. -/
  | unit
  /-- A record: one slot for each field. -/
  | record (tag : Nat) (fields : List JoinSlot)
  deriving Inhabited, BEq

mutual
private def JoinSlot.width : JoinSlot → Nat
  | .erased | .unit => 0
  | .reg | .boolReg => 1
  | .joinedStep => 2
  | .record _ fs => JoinSlot.widths fs

private def JoinSlot.widths : List JoinSlot → Nat
  | [] => 0
  | s :: ss => s.width + JoinSlot.widths ss
end

private def joinSlotOfRep : VarRep → JoinSlot
  | .erased => .erased
  | .boolReg _ => .boolReg
  | .joinedStep _ _ => .joinedStep
  | .ctorTag 0 [] => .unit
  | .ctorTag t (f :: fs) => .record t (fieldSlot f :: fieldSlots fs)
  | _ => .reg
where
  /-- A constant field of a record has a register, unlike a `()` parameter. -/
  fieldSlot : VarRep → JoinSlot
    | .erased => .erased
    | .boolReg _ => .boolReg
    | .ctorTag t [] => if t ≤ 1 then .boolReg else .reg
    | .ctorTag t (f :: fs) => .record t (fieldSlot f :: fieldSlots fs)
    | _ => .reg
  fieldSlots : List VarRep → List JoinSlot
    | [] => []
    | f :: fs => fieldSlot f :: fieldSlots fs

private def slotRep : JoinSlot → VarRep
  | .erased => .erased
  | .boolReg => .boolReg 0
  | .reg => .reg 0
  | .joinedStep => .joinedStep 0 0
  | .unit => .ctorTag 0 []
  | .record t fs => .ctorTag t (slotReps fs)
where
  slotReps : List JoinSlot → List VarRep
    | [] => []
    | f :: fs => slotRep f :: slotReps fs

/-- `()` and `false` are the same constant: beside anything else the slot is a `Bool`. -/
private def JoinSlot.asBool : JoinSlot → JoinSlot
  | .unit => .boolReg
  | s => s

private partial def mergeSlot : JoinSlot → JoinSlot → JoinSlot
  | .record t a, .record _ b => .record t (a.zipWith mergeSlot b)
  | .record t a, _ | _, .record t a => .record t a
  | .unit, .unit => .unit
  | .unit, .reg | .unit, .erased | .unit, .boolReg | .reg, .unit | .erased, .unit | .boolReg, .unit =>
    .boolReg
  | .unit, .joinedStep => .joinedStep
  | .erased, .erased => .erased
  | .joinedStep, _ | _, .joinedStep => .joinedStep
  | .boolReg, _ | _, .boolReg => .boolReg
  | .reg, _ | _, .reg => .reg

private def varMapToHashMap (vars : VarMap) : Std.HashMap MonoVar VarRep :=
  vars.foldl (fun m p => if m.contains p.1 then m else m.insert p.1 p.2) {}

private def atomRepMap (vars : Std.HashMap MonoVar VarRep) : MonoAtom → Option VarRep
  | .var v => vars[v]?
  | .lit l => some (literalRep l)
  | .erased => some .erased

private def mergeMaskMaps (a b : Std.HashMap MonoVar (List JoinSlot)) :
    Std.HashMap MonoVar (List JoinSlot) :=
  b.fold (init := a) fun acc k slotsB =>
    match acc[k]? with
    | some slotsA =>
      if slotsA.length == slotsB.length then
        acc.insert k ((slotsA.zip slotsB).map fun p => mergeSlot p.1 p.2)
      else acc
    | none => acc.insert k slotsB

private def letRep (shapes : Std.HashMap Lean.Name VarRep) (vars : Std.HashMap MonoVar VarRep) :
    MonoRhs → Option VarRep
  | .atom a => atomRepMap vars a
  | .ctor tag [] => some (.ctorTag tag [])
  | .ctor tag args => some (.ctorTag tag (args.map fun a => (atomRepMap vars a).getD (.reg 0)))
  | .proj idx src => match vars[src]? with
    | some (.ctorTag _ fs) => fs[idx]?
    | some (.joinedStep _ _) => if idx == 1 then some .erased else none
    | some (.joinedPair _ _ _) => if idx == 1 then some .erased else none
    | some (.joinedStruct _ _ _) => if idx == 1 then some .erased else none
    | _ => none
  | .app fn _ => primitiveJoinLayout fn <|> shapes[fn]?
  | _ => none

/-- The variables one arm of a `cases` sees. -/
private def armVars (vars : Std.HashMap MonoVar VarRep) (discr : MonoVar) (isSvmStepCases : Bool)
    (ctor : Nat) (ps : List MonoVar) : Std.HashMap MonoVar VarRep :=
  let fields := match vars[discr]? with
    | some (.ctorTag _ fs) => fs
    | some (.joinedStep _ payload) => [.reg payload, .erased]
    | some (.joinedPair _ v1 v2) =>
      if ctor == 0 then [.ctorTag LowerSource.pairTag [.reg v1, .reg v2], .erased]
      else [.reg v1, .erased]
    | some (.joinedStruct _ okRep errReg) =>
      if ctor == 0 then [okRep, .erased]
      else [.reg errReg, .erased]
    | _ => if isSvmStepCases then [.reg 0, .erased] else []
  let cleared := ps.foldl (fun m v => m.erase v) vars
  (ps.zip fields).foldl (init := cleared) fun m (v, r) => m.insert v r

private def isStepCases (alts : List (Nat × List MonoVar × MonoCode)) (dflt : Option MonoCode) : Bool :=
  match alts, dflt with
  | [(0, [_, _], _), (1, [_, _], _)], none => true
  | _, _ => false

/-- The success of a `SolanaM` computation whose value is `()` or a record of two or more fields. Other results
    keep the general rules. -/
private def givesRecord : VarRep → Bool
  | .ctorTag 0 [.ctorTag 0 [], .erased] => true
  | .ctorTag 0 [.ctorTag 0 (_ :: _ :: _), .erased] => true
  | _ => false

/-- What `code` returns when it succeeds. Only the search uses it, to guess how many registers a join point
    parameter takes; every jump is still checked. -/
private def returnShape (shapes : Std.HashMap Lean.Name VarRep) :
    Nat → Std.HashMap MonoVar VarRep → MonoCode → Option VarRep
  | 0, _, _ => none
  | fuel + 1, vars, .letBind dst rhs body =>
    let vars := match letRep shapes vars rhs with
      | some r => vars.insert dst r
      | none => vars.erase dst
    returnShape shapes fuel vars body
  | fuel + 1, vars, .jp _ _ jb body => returnShape shapes fuel vars body <|> returnShape shapes fuel vars jb
  | fuel + 1, vars, .cases discr alts dflt =>
    let step := isStepCases alts dflt
    alts.findSome? (fun (ctor, ps, b) => returnShape shapes fuel (armVars vars discr step ctor ps) b) <|>
      dflt.bind (returnShape shapes fuel vars)
  | _ + 1, vars, .ret v => vars[v]?.filter givesRecord
  | _ + 1, _, _ => none

/-- Three rounds: a shape passes through at most two calls of other functions. -/
private def returnShapes (source : MonoProgram) : Std.HashMap Lean.Name VarRep :=
  let round (shapes : Std.HashMap Lean.Name VarRep) := source.decls.foldl (init := shapes) fun acc d =>
    match returnShape shapes 4096 {} d.body with
    | some r => acc.insert d.name r
    | none => acc
  round (round (round {}))

/-- Single-pass HashMap-backed parameter-layout inference for join points.
    Avoids O(|vars|) list filtering per `letBind` and O(J^2) mask list merges while preserving
    exact first-occurrence `VarMap` semantics. The checker independently verifies every edge. -/
private def inferMasks (shapes : Std.HashMap Lean.Name VarRep) (exact : Bool) :
    Nat → Std.HashMap MonoVar VarRep → MonoCode → Std.HashMap MonoVar (List JoinSlot)
  | 0, _, _ => {}
  | fuel + 1, vars, .letBind dst rhs body =>
    let rep : Option VarRep := match rhs with
      | .ctor tag [] =>
        if tag == 1 && passesToJoin dst 16 body then some (.boolReg 0) else letRep shapes vars rhs
      | _ => letRep shapes vars rhs
    let vars' := match rep with
      | some r => vars.insert dst r
      | none => vars.erase dst
    inferMasks shapes exact fuel vars' body
  | fuel + 1, vars, .jp k kps jb body =>
    let bodyMasks := inferMasks shapes exact fuel vars body
    let jbVars := match bodyMasks[k]? with
      | some bs =>
        if bs.length == kps.length then
          let cleared := kps.foldl (fun m v => m.erase v) vars
          (kps.zip bs).foldl (init := cleared) fun m (v, s) =>
            m.insert v (slotRep s)
        else vars
      | none => vars
    let jbMasks := inferMasks shapes exact fuel jbVars jb
    mergeMaskMaps jbMasks (bodyMasks.erase k)
  | fuel + 1, vars, .cases discr alts dflt =>
    let step := isStepCases alts dflt
    let armMasks := alts.foldl (init := {}) fun acc (ctor, ps, body) =>
      mergeMaskMaps acc (inferMasks shapes exact fuel (armVars vars discr step ctor ps) body)
    match dflt with
    | some b => mergeMaskMaps armMasks (inferMasks shapes exact fuel vars b)
    | none => armMasks
  | _ + 1, vars, .jmp k args =>
    let m :=
      if exact then args.mapM fun a => (atomRepMap vars a).map joinSlotOfRep
      else some (args.map fun a => ((atomRepMap vars a).map joinSlotOfRep).getD .reg)
    match m with
    | some bs => ({} : Std.HashMap MonoVar (List JoinSlot)).insert k bs
    | none => {}
  | _ + 1, _, _ => {}

private def usesAsSvmStep (v : MonoVar) : Nat → MonoCode → Bool
  | 0, _ => false
  | fuel + 1, .letBind dst _ body => dst != v && usesAsSvmStep v fuel body
  | fuel + 1, .jp _ ps jb body =>
    (!ps.contains v && usesAsSvmStep v fuel jb) || usesAsSvmStep v fuel body
  | fuel + 1, .cases discr alts dflt =>
    if discr == v then
      match alts, dflt with
      | [(0, [_, _], _), (1, [_, _], _)], none => true
      | _, _ => false
    else
      alts.any (fun (_, ps, b) => !ps.contains v && usesAsSvmStep v fuel b) ||
        dflt.any (usesAsSvmStep v fuel)
  | _ + 1, _ => false

private def incomingJoinMask (shapes : Std.HashMap Lean.Name VarRep) (j : MonoVar) (exact : Bool)
    (fuel : Nat) (vars : Std.HashMap MonoVar VarRep) (body : MonoCode) : Option (List JoinSlot) :=
  (inferMasks shapes exact fuel vars body)[j]?

/-- O(1) cached block lookup per function in `ReplayM`. -/
private def findBlockM (p : Program) (helperLabel? : Option String) (bid : BlockId) :
    ReplayM (Option Block) := do
  let st ← get
  match st.blockTables[helperLabel?]? with
  | some tbl => return tbl[bid]?
  | none =>
    match IRLoc.func? p ⟨helperLabel?, bid, 0⟩ with
    | none => return none
    | some f =>
      let tbl := blockTable f.blocks.toList
      modify fun s => { s with blockTables := s.blockTables.insert helperLabel? tbl }
      return tbl[bid]?

private def blockAtM (p : Program) (loc : IRLoc) : ReplayM Block := do
  match ← findBlockM p loc.helperLabel? loc.blockId with
  | some blk => return blk
  | none => throw "missing replay block"

/-- Toggle specific `.boolReg`/`.reg` slot indices after `checkJmp` reports a polarity mismatch. -/
private def flipBoolSlots (bs : List JoinSlot) (badIdxs : List Nat) : List JoinSlot :=
  bs.zipIdx.map fun (s, i) =>
    if i ∈ badIdxs then
      match s with
      | .boolReg => .reg
      | .reg => .boolReg
      | other => other
    else s

/-- Assign registers only to live source positions, rejecting any leftover or missing slot. -/
private def joinReps : List JoinSlot → List VReg → Option (List VarRep)
  | [], [] => some []
  | .erased :: mask, regs => (joinReps mask regs).map (.erased :: ·)
  | .unit :: mask, regs => (joinReps mask regs).map (.ctorTag 0 [] :: ·)
  | .record t fs :: mask, regs => do
    let inner ← joinReps fs (regs.take (JoinSlot.widths fs))
    (joinReps mask (regs.drop (JoinSlot.widths fs))).map (.ctorTag t inner :: ·)
  | .reg :: mask, r :: regs => (joinReps mask regs).map (.reg r :: ·)
  | .boolReg :: mask, r :: regs => (joinReps mask regs).map (.boolReg r :: ·)
  | .joinedStep :: mask, t :: p :: regs => (joinReps mask regs).map (.joinedStep t p :: ·)
  | _, _ => none

/-- Handle user-defined function application (`abiCall`, `scalarCall`, recursive loop entry,
    tail call, or inlined call with scalar-join rollback). Factored out of `replay` to keep
    `replay` small during kernel reduction. -/
private def replayUserApp (source : MonoProgram) (p : Program)
    (recur : MonoCode → IRLoc → VarMap → List (MonoVar × Nat) → KontMode → Option Nat →
      Option Nat → ReplayM Nat)
    (code : MonoCode) (dst : MonoVar) (fn : Lean.Name) (args : List MonoAtom) (body : MonoCode)
    (loc : IRLoc) (vars : VarMap) (jpMap : List (MonoVar × Nat)) (kont : KontMode)
    (depth : Option Nat) (reserved : Nat) (reuse : Option Nat) (decl : MonoDecl) : ReplayM Nat := do
  if decl.params.length != args.length then throw "replay inline arity"
  let blk ← blockAtM p loc
  let ctx ← context source p
  let probe : LowerNode := ⟨reserved, code, loc, vars, jpMap, depth, .helperCall, [], kont⟩
  let tailKont? : Option KontMode :=
    if body == .ret dst && decl.params.Nodup then
      match kont with
      | .direct i => some (.loop i [dst])
      | .loop i ds => if dst ∈ ds then some (.loop i ds) else none
    else none
  let tryTailWrapperBody : ReplayM Nat := do
    let some nextKont := tailKont? | throw "missing tail wrapper kont"
    if !(recursiveDests decl).isEmpty then
      if let .jmp tgt irArgs := blk.term then
        if loc.stmtIdx == blk.stmts.size then
          let hdr ← blockAtM p ⟨loc.helperLabel?, tgt, 0⟩
          if let some cm := LowerInline.loopParams? vars decl.params args
              hdr.params.toList irArgs.toList then
            let jumpKont := match kont with
              | .direct i => KontMode.loop i ((dst :: recursiveDests decl).eraseDups)
              | .loop _ _ => nextKont
            let id ← node code loc vars .inline kont jpMap depth reuse
            let callee ← withFreshJpScope (recur decl.body
              ⟨loc.helperLabel?, tgt, 0⟩ cm [] jumpKont depth none)
            link id [callee]
            let ctx ← context source p
            let n ← requireSome "missing tail replay node" ctx.cert.nodes[id]?
            unless LowerInline.checkTailCall ctx n ||
                LowerABIEndToEnd.InlineLift.checkTailCall ctx n do
              throw "replay tail call rejected"
            return id
    let reps ← args.mapM (fun a => (atomRep vars a : Except String VarRep))
    let id ← node code loc vars .inline kont jpMap depth reuse
    let callee ← withFreshJpScope (recur decl.body loc (decl.params.zip reps) []
      nextKont depth none)
    link id [callee]
    let ctx ← context source p
    let n ← requireSome "missing tail wrapper node" ctx.cert.nodes[id]?
    unless LowerTailWrapper.checkTailWrapper ctx n do
      throw "replay tail wrapper rejected"
    return id
  let runWithTailFallback (action : ReplayM Nat) : ReplayM Nat := do
    if tailKont?.isNone then return ← action
    if (← get).failedTailCalls.contains (fn, loc) then
      throw "replay tail call failed"
    let saved ← get
    match EStateM.run action saved with
    | .ok result next =>
      set next
      return result
    | .error msg failed =>
      let seen := (fn, loc) :: failed.failedTailCalls
      let fallbackSt := {
        saved with
        joinAttempts := failed.joinAttempts
        failedTailCalls := seen
        scalarJoinRetriesLeft := failed.scalarJoinRetriesLeft
        jumpValueRetriesLeft := failed.jumpValueRetriesLeft
        zeroJoinRetriesLeft := failed.zeroJoinRetriesLeft
        boolHints := failed.boolHints
        lookedUpJps := mergeVars failed.lookedUpJps saved.lookedUpJps
        failedBoolSlots := mergeSlots failed.failedBoolSlots saved.failedBoolSlots
        jpBlockHints := mergeHints failed.jpBlockHints saved.jpBlockHints
      }
      match EStateM.run tryTailWrapperBody fallbackSt with
      | .ok result next =>
        set next
        return result
      | .error _ next =>
        set {
          failed with
          joinAttempts := next.joinAttempts
          failedTailCalls := next.failedTailCalls
          scalarJoinRetriesLeft := next.scalarJoinRetriesLeft
          jumpValueRetriesLeft := next.jumpValueRetriesLeft
          zeroJoinRetriesLeft := next.zeroJoinRetriesLeft
          boolHints := next.boolHints
          lookedUpJps := mergeVars next.lookedUpJps failed.lookedUpJps
          failedBoolSlots := mergeSlots next.failedBoolSlots failed.failedBoolSlots
          jpBlockHints := mergeHints next.jpBlockHints failed.jpBlockHints
        }
        throw msg
  let rec nameDotString : Lean.Name → String
    | .anonymous => ""
    | .str .anonymous s => s
    | .str parent s => nameDotString parent ++ "." ++ s
    | .num .anonymous n => toString n
    | .num parent n => nameDotString parent ++ "." ++ toString n
  let fnStr := nameDotString fn
  let helperMatchesFn (lbl : String) : Bool :=
    match ProgramRefinement.findHelper? p.helpers.toList lbl with
    | none => true
    | some hf =>
      hf.name == fnStr || !source.decls.any (fun d => nameDotString d.name == hf.name)
  -- Refusal text only: no rule binds a tag and payload pair to a helper parameter (lean-svm#255).
  let stepRefusal := s!"a step (tag and payload) passed to an out-of-line helper is not \
    supported; return the value or the error code instead of a whole step, and pass that \
    ({fn}) @@app {fn} {markAtoms args}"
  let argsRefusal :=
    if args.any (fun a => match atomRep vars a with
      | .ok (.joinedStep ..) | .ok (.joinedPair ..) | .ok (.joinedStruct ..) => true
      | _ => false) then stepRefusal
    else "replay ABI arguments"
  if let some call := LowerHelperABI.callSyntax? ctx probe then
    if helperMatchesFn call.label then
      if let some pack := call.pack then
        let abiCall : ReplayM Nat := do
          let hf ← requireSome "missing replay ABI helper"
            (ProgramRefinement.findHelper? p.helpers.toList call.label)
          let cb ← blockAtM p ⟨some call.label, 0, 0⟩
          let zeros ← requireSome "invalid replay zero prefix" (zeroPrefix? hf cb.stmts.toList)
          let ptr ← requireSome "missing replay pack parameter" hf.params.toList.getLast?
          let unpacked ← requireSome "invalid replay unpack prefix"
            (LowerHelperABI.unpackPrefix? ptr pack.stores.length 0 (cb.stmts.toList.drop zeros.length))
          let packed := !pack.stores.isEmpty
          let fallible := fallibleCall p loc blk call pack hf ptr
          let payloadOff := pack.base.toInt + Int.ofNat (8 * pack.stores.length)
          let sourceRegs := if packed then
              call.args.toList.take 4 ++ pack.stores.map Prod.snd
            else call.args.toList.dropLast
          let calleeRegs := if packed then hf.params.toList.take 4 ++ unpacked
            else hf.params.toList.dropLast
          let rs ← requireSome argsRefusal
            (LowerHelpers.Support.argumentReps vars args sourceRegs)
          let hs ← requireSome "replay ABI parameter arity"
            (LowerHelpers.Support.rebindFlatAll rs calleeRegs)
          let cm ← requireSome "replay ABI parameters"
            (LowerHelpers.Support.bindReps [] decl.params hs)
          let cm := cm.reverse
          let rule := if packed then LowerRule.argPack else .helperCall
          let id ← node code loc vars rule kont jpMap depth reuse
          -- Reserve resumes before replaying the callee so its ABI mode is visible.
          let saved := vars.filter (fun q => q.1 != dst)
          let mut resumes := []
          if fallible then
            let .brCmpImm .eq _ 0 ok _ err _ := blk.term | throw "missing replay tagged branch"
            let eb ← blockAtM p ⟨loc.helperLabel?, err, 0⟩
            let some (Stmt.loadStack .b8 er _) := eb.stmts[0]? | throw "missing replay error reload"
            let ob ← blockAtM p ⟨loc.helperLabel?, ok, 0⟩
            let (value, start, isUnit) := match ob.stmts[0]? with
              | some (Stmt.loadStack .b8 r off) =>
                if off.toInt == payloadOff then
                  let rep := if hasBoolCtorReturn [] [] 512 decl.body then
                      VarRep.boolReg r else VarRep.reg r
                  (rep, 1, false)
                else (.erased, 0, true)
              | _ => (.erased, 0, true)
            if isUnit then
              modify fun st => { st with unitFallibleLabels := call.label :: st.unitFallibleLabels }
            let oi ← node body ⟨loc.helperLabel?, ok, start⟩
              ((dst, .ctorTag 0 [value, .erased]) :: saved) .control kont jpMap depth
            let ei ← node body ⟨loc.helperLabel?, err, 1⟩
              ((dst, .ctorTag 1 [.reg er, .erased]) :: saved) .control kont jpMap depth
            resumes := [oi, ei]
          else
            let rd ← requireSome "missing replay packed destination" call.dst
            let ri ← node body (advance loc (pack.stores.length + 2))
              ((dst, .reg rd) :: saved) .control kont jpMap depth
            resumes := [ri]
          let callee ← node decl.body ⟨some call.label, 0, zeros.length + pack.stores.length⟩ cm .control
            (.direct none) [] (depth.map (· + 1))
          link id (callee :: resumes)
          modify fun st => { st with helpers := st.helpers.push ⟨fn, call.label, callee⟩ }
          let _ ← withFreshJpScope (recur decl.body
            ⟨some call.label, 0, zeros.length + pack.stores.length⟩ cm []
            (.direct none) (depth.map (· + 1)) (some callee))
          if fallible then
            if let [oi, _] := resumes then
              if let some okNode := (← get).nodes[oi]? then
                if okNode.varMap.lookup? dst == some (.ctorTag 0 [.erased, .erased]) then
                  let pay := unitFallibleOkPayload (← get).nodes call.label
                  if pay != .erased then
                    let okNode' := {
                      okNode with
                      varMap := (dst, .ctorTag 0 [pay, .erased]) :: saved
                    }
                    modify fun st => { st with nodes := st.nodes.set! oi okNode' }
          for ri in resumes do
            let rn ← requireSome "missing replay ABI resume" (← get).nodes[ri]?
            let _ ← recur body rn.irLoc rn.varMap jpMap kont depth (some ri)
          return id
        return ← runWithTailFallback abiCall
  if let some (.call rd lbl regs) := blk.stmts[loc.stmtIdx]? then
    if helperMatchesFn lbl then
      let scalarCall : ReplayM Nat := do
        let hf ← requireSome "missing replay helper" (ProgramRefinement.findHelper? p.helpers.toList lbl)
        let cb ← blockAtM p ⟨some lbl, 0, 0⟩
        let zeros ← requireSome "invalid replay zero prefix" (zeroPrefix? hf cb.stmts.toList)
        let rs ← requireSome argsRefusal
          (LowerHelpers.Support.argumentReps vars args regs.toList)
        let hs ← requireSome "replay helper parameter arity"
          (LowerHelpers.Support.rebindFlatAll rs hf.params.toList)
        let cm ← requireSome "replay helper parameters"
          (LowerHelpers.Support.bindReps [] decl.params hs)
        let cm := cm.reverse
        let id ← node code loc vars .helperCall kont jpMap depth reuse
        let callee ← withFreshJpScope (recur decl.body
          ⟨some lbl, 0, zeros.length⟩ cm [] (.direct none) (depth.map (· + 1)) none)
        modify fun st => { st with helpers := st.helpers.push ⟨fn, lbl, callee⟩ }
        let result ←
          if scalarizedOkErasedHelper (← get).nodes lbl then
            pure (VarRep.ctorTag 0 [.erased, .erased])
          else if scalarizedOkUnitHelper (← get).nodes lbl then
            pure (VarRep.ctorTag 0 [.ctorTag 0 [], .erased])
          else if scalarizedOkUnitAnyHelper (← get).nodes lbl then
            pure (VarRep.ctorTag 0 [.unitAny, .erased])
          else do
            let rd ← requireSome "replay scalar helper destination" rd
            pure (match scalarizedOkHelper (← get).nodes lbl with
              | some boolMode => VarRep.ctorTag 0 [LowerHelpers.okResultRep boolMode rd, .erased]
              | none => .reg rd)
        let resume ← recur body (advance loc 1)
          ((dst, result) :: vars.filter (fun q => q.1 != dst)) jpMap kont depth none
        link id [callee, resume]
        return id
      return ← runWithTailFallback scalarCall
    else if tailKont?.isSome then
      return ← runWithTailFallback (throw "replay helper name mismatch")
  let runWithScalarJoinRetry (action : ReplayM Nat) : ReplayM Nat := do
    let saved ← get
    match EStateM.run action saved with
    | .ok id next =>
      set next
      return id
    | .error msg failed =>
      let addedCount := failed.usedScalarJoinLocs.length - saved.usedScalarJoinLocs.length
      if addedCount > 0 && failed.scalarJoinRetriesLeft > 0 then
        let newLocs := (failed.usedScalarJoinLocs.take addedCount).eraseDups
        let initQueue := (newLocs.map fun l => [l]) ++
          (if newLocs.length > 1 then [newLocs] else [])
        let budget := min failed.scalarJoinRetriesLeft (max 32 (4 * newLocs.length))
        let mut retriesLeft := failed.scalarJoinRetriesLeft
        let mut jvRetriesLeft := failed.jumpValueRetriesLeft
        let mut zjRetriesLeft := failed.zeroJoinRetriesLeft
        let mut totalAttempts := failed.joinAttempts
        let mut seenLookedUp := mergeVars failed.lookedUpJps saved.lookedUpJps
        let mut seenSlots := mergeSlots failed.failedBoolSlots saved.failedBoolSlots
        let mut seenHints := mergeHints failed.jpBlockHints saved.jpBlockHints
        let mut queue := initQueue
        let mut visited : List (List IRLoc) := []
        let mut bestMsg := msg
        let mut bestSt := failed
        for _ in List.range budget do
          if retriesLeft == 0 then break
          match queue with
          | [] => break
          | drop :: rest =>
            queue := rest
            let seen := visited.any fun v =>
              v.length == drop.length && drop.all (· ∈ v)
            if !seen then
              visited := drop :: visited
              retriesLeft := retriesLeft - 1
              let retryState := {
                saved with
                joinAttempts := totalAttempts
                noScalarJoinLocs := drop ++ saved.noScalarJoinLocs
                scalarJoinRetriesLeft := retriesLeft
                jumpValueRetriesLeft := jvRetriesLeft
                zeroJoinRetriesLeft := zjRetriesLeft
                boolHints := bestSt.boolHints
                jpBlockHints := seenHints
              }
              match EStateM.run action retryState with
              | .ok id next =>
                set {
                  next with
                  lookedUpJps := mergeVars seenLookedUp next.lookedUpJps
                  failedBoolSlots := mergeSlots seenSlots next.failedBoolSlots
                  jpBlockHints := mergeHints seenHints next.jpBlockHints
                }
                return id
              | .error msg2 failed2 =>
                retriesLeft := failed2.scalarJoinRetriesLeft
                jvRetriesLeft := failed2.jumpValueRetriesLeft
                zjRetriesLeft := failed2.zeroJoinRetriesLeft
                totalAttempts := failed2.joinAttempts
                seenLookedUp := mergeVars failed2.lookedUpJps seenLookedUp
                seenSlots := mergeSlots failed2.failedBoolSlots seenSlots
                seenHints := mergeHints failed2.jpBlockHints seenHints
                let improved := failed2.progress > bestSt.progress
                if improved then
                  bestMsg := msg2
                  bestSt := failed2
                let extraCount := failed2.usedScalarJoinLocs.length - saved.usedScalarJoinLocs.length
                if extraCount > 0 then
                  let extraLocs := (failed2.usedScalarJoinLocs.take extraCount).eraseDups
                  let more := extraLocs.filterMap fun l =>
                    if l ∈ drop then none else some (l :: drop)
                  queue := if improved then more ++ queue else queue ++ more
        set {
          bestSt with
          joinAttempts := totalAttempts
          scalarJoinRetriesLeft := retriesLeft
          jumpValueRetriesLeft := jvRetriesLeft
          zeroJoinRetriesLeft := zjRetriesLeft
          lookedUpJps := seenLookedUp
          matchedJps := saved.matchedJps
          realMatchedJps := saved.realMatchedJps
          anyMatchedJps := saved.anyMatchedJps
          failedBoolSlots := seenSlots
          jpBlockHints := seenHints
        }
        throw bestMsg
      else
        set failed
        throw msg
  if body != .ret dst && !(recursiveDests decl).isEmpty then
    if let .jmp tgt irArgs := blk.term then
      if loc.stmtIdx == blk.stmts.size then
        let hdr ← blockAtM p ⟨loc.helperLabel?, tgt, 0⟩
        if let some cm := LowerInline.loopParams? vars decl.params args
            hdr.params.toList irArgs.toList then
          let runLoopInline : ReplayM Nat := do
            -- Both reservations precede descent into the recursive region.
            let id ← node code loc vars .inline kont jpMap depth reuse
            let resumeId ← node body loc [] .control kont [] depth
            if hasBoolCtorReturn [] [] 64 decl.body && callerUsesOkPayload dst body then
              modify fun st => { st with boolResumes := resumeId :: st.boolResumes }
            let mode := KontMode.loop (some (resumeId, dst)) (recursiveDests decl)
            let callee ← withFreshJpScope (recur decl.body
              ⟨loc.helperLabel?, tgt, 0⟩ cm [] mode depth none)
            link id [callee]
            let resume ← inlineCaptures source p probe resumeId dst vars
            let wantedJps := jpMap.filter (fun q => usesJoin q.1 64 body)
            let ctx' ← context source p
            let resumeJps := if !wantedJps.isEmpty &&
                LowerABIEndToEnd.jpMapSavedTo ctx' probe resume wantedJps then wantedJps else []
            let resume := if resumeJps.isEmpty then resume else { resume with jpMap := resumeJps }
            if !resumeJps.isEmpty then
              modify fun st => { st with nodes := st.nodes.set! resumeId resume }
            let _ ← (if resumeJps.isEmpty then
                withFreshJpScope (recur body resume.irLoc resume.varMap []
                  kont depth (some resumeId))
              else
                recur body resume.irLoc resume.varMap resumeJps
                  kont depth (some resumeId))
            let ctx ← context source p
            let n ← requireSome "missing inline loop entry" ctx.cert.nodes[id]?
            unless LowerABIEndToEnd.ScopedInlineLift.checkInlineLoopEntry ctx n do
              throw "replay inline loop entry rejected"
            return id
          return ← runWithScalarJoinRetry runLoopInline
  if body == .ret dst then
    if let .loop _ _ := kont then
      if let .jmp tgt irArgs := blk.term then
        if loc.stmtIdx == blk.stmts.size then
          let hdr ← blockAtM p ⟨loc.helperLabel?, tgt, 0⟩
          if let some cm := LowerInline.loopParams? vars decl.params args
              hdr.params.toList irArgs.toList then
            let id ← node code loc vars .inline kont jpMap depth reuse
            let callee ← withFreshJpScope (recur decl.body
              ⟨loc.helperLabel?, tgt, 0⟩ cm [] kont depth none)
            link id [callee]
            let ctx ← context source p
            let n ← requireSome "missing tail replay node" ctx.cert.nodes[id]?
            unless LowerInline.checkTailCall ctx n do throw "replay tail call rejected"
            return id
  let runInline : ReplayM Nat := do
    let id ← node code loc vars .inline kont jpMap depth reuse
    let resumeId ← node body loc [] .ret kont [] depth
    if hasBoolCtorReturn [] [] 64 decl.body && callerUsesOkPayload dst body then
      modify fun st => { st with boolResumes := resumeId :: st.boolResumes }
    let reps ← args.mapM (fun a => (atomRep vars a : Except String VarRep))
    let params := decl.params.zip reps
    let callee ← withFreshJpScope (recur decl.body loc params []
      (.direct (some (resumeId, dst))) depth none)
    link id [callee]
    let resume ← inlineCaptures source p probe resumeId dst vars
    let wantedJps := jpMap.filter (fun q => usesJoin q.1 64 body)
    let ctx' ← context source p
    let resumeJps := if !wantedJps.isEmpty &&
        LowerABIEndToEnd.jpMapSavedTo ctx' probe resume wantedJps then wantedJps else []
    let resume := if resumeJps.isEmpty then resume else { resume with jpMap := resumeJps }
    if !resumeJps.isEmpty then
      modify fun st => { st with nodes := st.nodes.set! resumeId resume }
    let _ ← (if resumeJps.isEmpty then
        withFreshJpScope (recur body resume.irLoc resume.varMap []
          kont depth (some resumeId))
      else
        recur body resume.irLoc resume.varMap resumeJps
          kont depth (some resumeId))
    return id
  let saved ← get
  match EStateM.run (runWithScalarJoinRetry runInline) saved with
  | .ok id next =>
    set next
    return id
  | .error msg failed =>
    -- A statically tagged argument writes its tag before the call, so the call was not
    -- recognised above and inlining it lost the position.
    let ahead := blk.stmts.toList.drop loc.stmtIdx
    let afterTags := ahead.dropWhile (fun s => match s with | .constImm .. => true | _ => false)
    let msg :=
      if afterTags.length < ahead.length &&
          (match afterTags with
            | .stackAddr .. :: rest => (LowerHelperABI.storesCall? rest).isSome
            | .call .. :: _ => true
            | _ => false) &&
          args.any (fun a => match atomRep vars a with | .ok (.ctorTag ..) => true | _ => false)
      then stepRefusal else msg
    if tailKont?.isSome && !failed.failedTailCalls.contains (fn, loc) then
      let fallbackSt := {
        saved with
        joinAttempts := failed.joinAttempts
        failedTailCalls := (fn, loc) :: failed.failedTailCalls
        scalarJoinRetriesLeft := failed.scalarJoinRetriesLeft
        jumpValueRetriesLeft := failed.jumpValueRetriesLeft
        zeroJoinRetriesLeft := failed.zeroJoinRetriesLeft
        boolHints := failed.boolHints
        lookedUpJps := mergeVars failed.lookedUpJps saved.lookedUpJps
        failedBoolSlots := mergeSlots failed.failedBoolSlots saved.failedBoolSlots
        jpBlockHints := mergeHints failed.jpBlockHints saved.jpBlockHints
      }
      match EStateM.run tryTailWrapperBody fallbackSt with
      | .ok id next =>
        set next
        return id
      | .error tm tf =>
        let merged := {
          (if tf.progress > failed.progress then tf else failed) with
          joinAttempts := tf.joinAttempts
          failedTailCalls := tf.failedTailCalls
          scalarJoinRetriesLeft := tf.scalarJoinRetriesLeft
          jumpValueRetriesLeft := tf.jumpValueRetriesLeft
          zeroJoinRetriesLeft := tf.zeroJoinRetriesLeft
          boolHints := tf.boolHints
          lookedUpJps := mergeVars tf.lookedUpJps failed.lookedUpJps
          failedBoolSlots := mergeSlots tf.failedBoolSlots failed.failedBoolSlots
          jpBlockHints := mergeHints tf.jpBlockHints failed.jpBlockHints
        }
        set merged
        throw (if tf.progress > failed.progress then tm else msg)
    else
      set failed
      throw msg

/-- Reserve before descending and memoize the complete semantic key. A repeated key can
    close an edge even at zero fuel. Inline resume slots are filled after callee replay. -/
def replay (source : MonoProgram) (p : Program) :
    Nat → MonoCode → IRLoc → VarMap → List (MonoVar × Nat) → KontMode → Option Nat →
      Option Nat → ReplayM Nat
  | fuel, code, loc, vars, jpMap, kont, depth, reuse => do
    let key : ReplayKey := ⟨code, loc, vars, jpMap, kont, depth⟩
    if let some (_, id) := stateMemoLookup (← get) key then
      if let some slot := reuse then
        let hit ← requireSome "missing replay memo node" (← get).nodes[id]?
        modify fun st => { st with nodes := st.nodes.set! slot { hit with id := slot } }
        return slot
      return id
    let fuel + 1 := fuel | throw "replay fuel exhausted"
    let reserved ← node code loc vars .control kont jpMap depth reuse
    modify fun st => { st with memoTree := memoTreeInsert st.memoTree key reserved }
    let reuse := some reserved
    if let .direct _ := kont then
      if let some decl := source.decls.find? (fun d => d.body == code && !(recursiveDests d).isEmpty) then
        let blk ← blockAtM p loc
        if loc.stmtIdx == blk.stmts.size then
          if let .jmp tgt irArgs := blk.term then
            let hdr ← blockAtM p ⟨loc.helperLabel?, tgt, 0⟩
            let ps := decl.params
            let cm ← requireSome "replay recursive header parameters"
              (LowerInline.loopParams? vars ps (ps.map MonoAtom.var) hdr.params.toList irArgs.toList)
            let id ← node code loc vars .inline kont jpMap depth reuse
            let start ← withFreshJpScope (replay source p fuel code ⟨loc.helperLabel?, tgt, 0⟩ cm []
              (.loop kont.site (recursiveDests decl)) depth none)
            let first ← requireSome "missing replay recursive first binding" (← get).nodes[start]?
            link id first.succs
            let ctx ← context source p
            let n ← requireSome "missing replay recursive header" ctx.cert.nodes[id]?
            unless LowerInline.checkRecursiveHeader ctx n ||
                LowerCursorHeader.checkRecursiveScalarHeaderCert (← get).regFacts ctx n do
              throw "replay recursive header rejected"
            return id
    match code with
    | .letBind dst rhs body =>
      let foldedCtx ← context source p
      let foldedNode : LowerNode := ⟨0, code, loc, vars, jpMap, depth, .mem, [], kont⟩
      if LowerABIEndToEnd.Cursor.checkFoldedReturn foldedCtx foldedNode then
        return ← node code loc vars .mem kont jpMap depth reuse
      if let .atom _ := rhs then
        if (← get).jumpValueRetriesLeft > 0 then
          let blk ← blockAtM p loc
          if loc.stmtIdx == blk.stmts.size then
            if let .jmp tgt args := blk.term then
              let hdr ← blockAtM p ⟨loc.helperLabel?, tgt, 0⟩
              if args.isEmpty && hdr.params.isEmpty then
                let accepted ← attemptReplay do
                  let first ← replay source p fuel code ⟨loc.helperLabel?, tgt, 0⟩
                    vars jpMap kont depth none
                  let step ← requireSome "missing replay jump binding" (← get).nodes[first]?
                  let id ← node code loc vars .inline kont jpMap depth reuse
                  link id step.succs
                  let ctx ← context source p
                  let n ← requireSome "missing replay jump value" ctx.cert.nodes[id]?
                  unless LowerInline.checkJumpValue ctx n do throw "replay jump value rejected"
                  return id
                match accepted with
                | some result => return result
                | none =>
                  modify fun st => { st with jumpValueRetriesLeft := st.jumpValueRetriesLeft - 1 }
      if let .app fn args := rhs then
        if !LowerExtract.modeledPrimitive fn then
          if let some decl := findDecl source fn then
            return ← replayUserApp source p (replay source p fuel) code dst fn args body
              loc vars jpMap kont depth reserved reuse decl
      if let .app fn _ := rhs then
        if let some _ := LowerArithmetic.arithTable.find? (fun t => t.1 == fn) then
          let blk ← blockAtM p loc
          let some (_, nz, _, _) := LowerArithmetic.zeroGuard? blk.term
            | throw "missing replay arithmetic guard"
          let nb ← blockAtM p ⟨loc.helperLabel?, nz, 0⟩
          let .jmp join _ := nb.term | throw "missing replay arithmetic join"
          let jb ← blockAtM p ⟨loc.helperLabel?, join, 0⟩
          let some out := jb.params[0]? | throw "missing replay arithmetic result"
          let id ← node code loc vars .arithDiamond kont jpMap depth reuse
          let succ ← replay source p fuel body ⟨loc.helperLabel?, join, 0⟩
            ((dst, .reg out) :: vars.filter (fun q => q.1 != dst)) jpMap kont depth none
          link id [succ]
          let ctx ← context source p
          let n ← requireSome "missing replay arithmetic node" ctx.cert.nodes[id]?
          unless LowerArithmetic.checkArithmeticDiamond ctx n do
            let entrySids := (← get).jpEntrySids
            let badSids := (LowerCertificate.jpClosure ctx jpMap).filterMap fun ei =>
              match ctx.cert.nodes[ei]? with
              | some en =>
                if !en.varMap.all (fun q => LowerValue.avoids out q.2) then
                  (entrySids.find? (fun q => q.1 == ei)).map (·.2)
                else none
              | none => none
            if !badSids.isEmpty then
              modify fun st => { st with lookedUpJps := mergeVars badSids st.lookedUpJps }
            throw "replay arithmetic diamond rejected"
          return id
      if let .app `LeanSVM.rawStackAlloc _ := rhs then
        if let some shape := LowerCursorDisplaced.matchDisplacedClockCode code then
          let blk ← blockAtM p loc
          match blk.stmts.toList.drop loc.stmtIdx with
          | .stackAddr rPtr off :: .syscall dRc "sol_get_clock_sysvar" args ::
              .load .b8 rSlot rPtr2 0 :: _ =>
            let fs := LowerRegFacts.atLoc p (← get).regFacts loc
            if LowerStackAlloc.allocSize? fs vars shape.sizeAtom == some 40 &&
                args == #[rPtr] && rPtr2 == rPtr &&
                off.toInt + (LowerStackAlloc.align8 40 : Int) ≤ -16 then
              let optAvoids (r? : Option VReg) (rep : VarRep) : Bool :=
                match r? with
                | none => true
                | some r => LowerValue.avoids r rep
              let isTemp (v : MonoVar) : Bool :=
                v == shape.allocRes || v == shape.ptrVar || v == shape.rcVar ||
                  v == shape.loadRes || v == shape.slotVar ||
                  (match shape.rcPair? with | none => false | some p => v == p)
              let survived := vars.filter fun q =>
                !isTemp q.1 && LowerValue.avoids rPtr q.2 &&
                  LowerValue.avoids rSlot q.2 && optAvoids dRc q.2
              let postVars := (shape.slotVar, VarRep.reg rSlot) :: survived
              let id ← node code loc vars .mem kont jpMap depth reuse
              let succ ← replay source p fuel shape.body (advance loc 3) postVars
                jpMap kont depth none
              link id [succ]
              let ctx ← context source p
              let n ← requireSome "missing replay displaced clock node" ctx.cert.nodes[id]?
              unless LowerCursorDisplaced.checkDisplacedClockCert (← get).regFacts ctx n do
                throw "replay displaced clock allocation rejected"
              return id
          | _ => pure ()
        let probeNode : LowerNode :=
          { id := 0, srcCode := code, irLoc := loc, varMap := vars,
            jpMap := jpMap, callDepth? := depth, rule := .mem, succs := [], kont := kont }
        let probeCtx : LowerCtx := ⟨source, [], p, ⟨#[], 0, #[]⟩⟩
        if let some (shape, ir) := LowerCursorDisplaced.branchedClockSite? probeCtx probeNode then
          let fs := LowerRegFacts.atLoc p (← get).regFacts loc
          if LowerStackAlloc.allocSize? fs vars shape.sizeAtom == some 40 &&
              LowerCursorDisplaced.branchedClockFrame p ir then
            let combined : ReplayM Nat := do
              let postVars : VarMap := match shape.use with
                | .direct => [(shape.loadRes, .ctorTag 0 [.reg ir.rSlot, .erased])]
                | .bind slotVar s3Var ts? _ =>
                  let optAvoids (r? : Option VReg) (rep : VarRep) : Bool :=
                    match r? with
                    | none => true
                    | some r => LowerValue.avoids r rep
                  let isTemp (v : MonoVar) : Bool :=
                    v == shape.allocRes || v == shape.ptrVar || v == shape.s1Var ||
                      v == shape.rcVar || v == shape.rcPair || v == shape.rcValVar ||
                      v == shape.s2Var || v == shape.cmpVar || v == shape.loadRes ||
                      v == slotVar || v == s3Var ||
                      (match shape.zeroVar? with | none => false | some zv => v == zv)
                  let survived := vars.filter fun q =>
                    !isTemp q.1 && LowerValue.avoids ir.rPtr q.2 &&
                      LowerValue.avoids ir.rRc q.2 && optAvoids ir.rZeroImm? q.2 &&
                      LowerValue.avoids ir.rCmp q.2 && LowerValue.avoids ir.rSlot q.2 &&
                      LowerCursorClockTs.tsAvoids ir.ts? q.2
                  let tsEntries := LowerCursorClockTs.tsEntries ts? ir.ts?
                  let zeroRep := match ir.rZeroImm? with
                    | some rZ =>
                      if rZ != ir.rCmp && rZ != ir.rSlot then VarRep.reg rZ else VarRep.constScalar 0
                    | none => VarRep.constScalar 0
                  let zeroEntry := match shape.zeroVar? with
                    | some zv =>
                      if zv != slotVar && zv != s3Var then
                        [(zv, zeroRep)]
                      else []
                    | none => []
                  let cmpEntry :=
                    if shape.cmpVar != slotVar && shape.cmpVar != s3Var &&
                        shape.cmpVar != shape.loadRes &&
                        (match shape.zeroVar? with | none => true | some zv => zv != shape.cmpVar) then
                      [(shape.cmpVar, VarRep.constScalar 1)]
                    else []
                  tsEntries ++ (slotVar, VarRep.reg ir.rSlot) :: (s3Var, VarRep.erased) ::
                    (zeroEntry ++ cmpEntry ++ survived.filter fun q =>
                      (LowerCursorClockTs.tsRep? ts? ir.ts? q.1).isNone)
              let id ← node code loc vars .mem kont jpMap depth reuse
              let succ ← replay source p fuel shape.body
                ⟨loc.helperLabel?, ir.okBid, shape.use.okStmts⟩ postVars
                jpMap kont depth none
              link id [succ]
              let ctx ← context source p
              let n ← requireSome "missing replay branched clock node" ctx.cert.nodes[id]?
              unless LowerCursorDisplacedBranched.checkBranchedClockCert (← get).regFacts ctx n do
                throw "replay branched clock allocation rejected"
              return id
            -- Preserve ordinary replay if a newly recognized top-of-frame site
            -- cannot use the combined transition with this continuation.
            if ir.off == -40 then
              if let some id ← attemptReplay combined then return id
            else return ← combined
      let curSt ← get
      let isUnitFallible := match loc.helperLabel? with
        | some lbl => curSt.unitFallibleLabels.contains lbl
        | none => false
      let wantsBool := match kont.site with
        | some (rid, _) => curSt.boolResumes.contains rid
        | none => true
      let (rule, rep, next) ← binding p curSt.regFacts curSt.narrowFacts curSt.narrowOuts
        vars loc dst rhs body jpMap kont depth isUnitFallible wantsBool
      let continueBinding (rule : LowerRule) (rep : VarRep) (next : IRLoc) : ReplayM Nat := do
        let id ← node code loc vars rule kont jpMap depth reuse
        let retained := vars.filter (fun q => q.1 != dst)
        let vars := match rule, rep with
          | .syscall, .erased => retained
          | _, _ => (dst, rep) :: retained
        let succ ← replay source p fuel body next vars jpMap kont depth none
        link id [succ]
        return id
      match rhs, rule, rep with
      | .ctor tag [], .layout, .boolReg _ =>
        let snap ← get
        try
          continueBinding rule rep next
        catch _ =>
          set snap
          continueBinding .layout (.ctorTag tag []) loc
      | _, _, _ => continueBinding rule rep next
    | .cases discr alts dflt =>
      let id ← node code loc vars .control kont jpMap depth reuse
      let replayStatic tag fields : ReplayM Nat := do
        let (ps, body) ← match alts.find? (fun a => a.1 == tag) with
          | some (_, ps, body) => pure (ps, body)
          | none => do
            let body ← requireSome "missing static replay alternative" dflt
            pure ([], body)
        if ps.length != fields.length && !ps.isEmpty then throw "replay alternative arity"
        let vars := ps.zip fields ++ vars.filter (fun q => !ps.contains q.1)
        let succ ← replay source p fuel body loc vars jpMap kont depth none
        link id [succ]
        return id
      if let some (.ctorTag tag [payload, .erased]) := vars.lookup? discr then
        let blk ← blockAtM p loc
        if let .jmp tgt args := blk.term then
          if blk.params.size == 2 && blk.stmts.isEmpty && loc.stmtIdx == 0 && args.isEmpty then
            if let some (_, ps, body) := alts.find? (fun a => a.1 == tag) then
              if ps.length == 2 then
                let armVars := ps.zip [payload, .erased] ++ vars.filter (fun q => !ps.contains q.1)
                let succ ← replay source p fuel body ⟨loc.helperLabel?, tgt, 0⟩ armVars jpMap kont depth none
                link id [succ]
                let ctx ← context source p
                let n ← requireSome "missing folded joined replay node" ctx.cert.nodes[id]?
                unless LowerControl.checkFoldedJoinedStepCases ctx n ||
                    LowerControl.checkFoldedBoolJoinedStepCases ctx n ||
                    LowerControl.checkFoldedStaticJoinedStepCases ctx n do
                  throw "replay folded joined cases rejected"
                return id
      -- An inline return resumes at this location, which may hold the caller's jump.
      -- Prefer the static case before speculating that this jump belongs to a fold.
      let blk ← blockAtM p loc
      let plausibleFold := match blk.term with
        | .jmp _ args => args.isEmpty && loc.stmtIdx == blk.stmts.size
        | _ => false
      let mut staticFailure : Option (String × Nat × List MonoVar × List MonoVar × List MonoVar) := none
      if kont.site.isSome then
        if let some (.ctorTag tag fields) := vars.lookup? discr then
          if !plausibleFold then return ← replayStatic tag fields
          let saved ← get
          match EStateM.run (replayStatic tag fields) saved with
          | .ok result next =>
            set next
            return result
          | .error msg failed =>
            set {
              saved with
              joinAttempts := failed.joinAttempts
              scalarJoinRetriesLeft := failed.scalarJoinRetriesLeft
              jumpValueRetriesLeft := failed.jumpValueRetriesLeft
              zeroJoinRetriesLeft := failed.zeroJoinRetriesLeft
              boolHints := failed.boolHints
              lookedUpJps := mergeVars failed.lookedUpJps saved.lookedUpJps
              failedBoolSlots := mergeSlots failed.failedBoolSlots saved.failedBoolSlots
              jpBlockHints := mergeHints failed.jpBlockHints saved.jpBlockHints
            }
            staticFailure := some
              (msg, failed.progress, failed.matchedJps, failed.realMatchedJps, failed.anyMatchedJps)
      if let some rep := vars.lookup? discr then
        let blk ← blockAtM p loc
        if let .jmp tgt args := blk.term then
          if args.isEmpty && loc.stmtIdx == blk.stmts.size then
            let bodies : List MonoCode := match rep with
              | .reg _ => alts.filterMap (fun a => if a.2.1.isEmpty then some a.2.2 else none) ++ dflt.toList
              | _ => (LowerFold.resolveBody rep alts dflt).toList
            for body in bodies do
              let accepted ← attemptReplay do
                let _ ← node code loc vars .zeroFold kont jpMap depth reuse
                let succ ← replay source p fuel body ⟨loc.helperLabel?, tgt, 0⟩ vars jpMap kont depth none
                link id [succ]
                let ctx ← context source p
                let n ← requireSome "missing replay zero fold" ctx.cert.nodes[id]?
                unless LowerFold.checkZeroFold ctx n do throw "replay zero fold rejected"
                return id
              if let some result := accepted then return result
      if let some (msg, progress, matched, realMatched, anyMatched) := staticFailure then
        modify fun st => {
          st with
          progress := max st.progress progress
          matchedJps := mergeVars matched st.matchedJps
          realMatchedJps := mergeVars realMatched st.realMatchedJps
          anyMatchedJps := mergeVars anyMatched st.anyMatchedJps
        }
        throw msg
      match vars.lookup? discr with
      | some (.ctorTag tag fields) => replayStatic tag fields
      | some (.joinedStep tag payload) =>
        let blk ← blockAtM p loc
        let .brCmpImm .eq r imm ok ys err ns := blk.term
          | throw s!"missing joined replay branch at {loc.helperLabel?}:{loc.blockId}:{loc.stmtIdx}"
        unless r == tag && imm == 0 && ys.isEmpty && ns.isEmpty do throw "invalid joined replay branch"
        let mut succs := []
        for (ctor, tgt) in [(0, ok), (1, err)] do
          let some (_, ps, body) := alts.find? (fun a => a.1 == ctor)
            | throw "missing joined replay alternative"
          unless ps.length == 2 do throw "joined replay field arity"
          let fields := ps.zip [.reg payload, .erased]
          let baseVars := vars.filter (fun q => !ps.contains q.1)
          let armVars := if ctor == 1 && !ps.contains discr then
            fields ++ (discr, .ctorTag 1 [.reg payload, .erased]) ::
              baseVars.filter (fun q => q.1 != discr)
          else fields ++ baseVars
          let arm ← replay source p fuel body ⟨loc.helperLabel?, tgt, 0⟩ armVars jpMap kont depth none
          succs := succs ++ [arm]
        link id succs
        return id
      | some (.joinedPair tag v1 v2) =>
        let blk ← blockAtM p loc
        let .brCmpImm .eq r imm ok ys err ns := blk.term
          | throw s!"missing joined pair replay branch at {loc.helperLabel?}:{loc.blockId}:{loc.stmtIdx}"
        unless r == tag && imm == 0 && ys.isEmpty && ns.isEmpty do
          throw "invalid joined pair replay branch"
        let mut succs := []
        for (ctor, tgt, reps) in ([
            (0, ok, [VarRep.ctorTag LowerSource.pairTag [.reg v1, .reg v2], VarRep.erased]),
            (1, err, [VarRep.reg v1, VarRep.erased])] : List (Nat × BlockId × List VarRep)) do
          let some (_, ps, body) := alts.find? (fun a => a.1 == ctor)
            | throw "missing joined pair replay alternative"
          unless ps.length == 2 do throw "joined pair replay field arity"
          let fields := ps.zip reps
          let baseVars := vars.filter (fun q => !ps.contains q.1)
          let armVars := if ctor == 1 && !ps.contains discr then
            fields ++ (discr, .ctorTag 1 [.reg v1, .erased]) ::
              baseVars.filter (fun q => q.1 != discr)
          else fields ++ baseVars
          let arm ← replay source p fuel body ⟨loc.helperLabel?, tgt, 0⟩ armVars jpMap kont depth none
          succs := succs ++ [arm]
        link id succs
        return id
      | some (.joinedStruct tag okRep errReg) =>
        let blk ← blockAtM p loc
        let .brCmpImm .eq r imm ok ys err ns := blk.term
          | throw s!"missing joined struct replay branch at {loc.helperLabel?}:{loc.blockId}:{loc.stmtIdx}"
        unless r == tag && imm == 0 && ys.isEmpty && ns.isEmpty do
          throw "invalid joined struct replay branch"
        let mut succs := []
        for (ctor, tgt, reps) in ([
            (0, ok, [okRep, VarRep.erased]),
            (1, err, [VarRep.reg errReg, VarRep.erased])] : List (Nat × BlockId × List VarRep)) do
          let some (_, ps, body) := alts.find? (fun a => a.1 == ctor)
            | throw "missing joined struct replay alternative"
          unless ps.length == 2 do throw "joined struct replay field arity"
          let fields := ps.zip reps
          let baseVars := vars.filter (fun q => !ps.contains q.1)
          let armVars := if ctor == 1 && !ps.contains discr then
            fields ++ (discr, .ctorTag 1 [.reg errReg, .erased]) ::
              baseVars.filter (fun q => q.1 != discr)
          else fields ++ baseVars
          let arm ← replay source p fuel body ⟨loc.helperLabel?, tgt, 0⟩ armVars jpMap kont depth none
          succs := succs ++ [arm]
        link id succs
        return id
      | some (.reg r) | some (.boolReg r) =>
        let blk ← blockAtM p loc
        if let some (_, yes, no, t, e) := LowerControl.branchShape alts dflt blk.term then
          let yesId ← replay source p fuel yes ⟨loc.helperLabel?, t.1, 0⟩ vars jpMap kont depth none
          let noId ← replay source p fuel no ⟨loc.helperLabel?, e.1, 0⟩ vars jpMap kont depth none
          link id [yesId, noId]
          return id
        let f ← requireSome "missing replay switch function" (loc.func? p)
        let some arms := LowerControl.switchChain? f r alts dflt blk.term
          | throw (s!"unsupported replay branch at {loc.helperLabel?}:{loc.blockId}:{loc.stmtIdx}, " ++
              s!"alts={alts.length}, term={repr blk.term}")
        let mut succs := []
        for (body, tgt) in arms do
          let succ ← replay source p fuel body ⟨loc.helperLabel?, tgt, 0⟩ vars jpMap kont depth none
          succs := succs ++ [succ]
        link id succs
        return id
      | _ => throw "unsupported replay discriminant"
    | .jp j ps jb body =>
      let id := reserved
      let f ← requireSome "missing replay join function" (loc.func? p)
      let varsMap := varMapToHashMap vars
      let shapes := (← get).shapes.getD (returnShapes source)
      modify fun st => { st with shapes := some shapes }
      let rawMask := incomingJoinMask shapes j true 512 varsMap body <|>
        incomingJoinMask shapes j false 512 varsMap body
      let mask : Option (List JoinSlot) := match rawMask with
        | some bs =>
          if bs.length == ps.length then
            some ((ps.zip bs).map fun (p, s) =>
              match s with
              | .reg => if usesAsSvmStep p 64 jb then JoinSlot.joinedStep else .reg
              | other => other)
          else some bs
        | none =>
          if ps.any (fun p => usesAsSvmStep p 64 jb) then
            some (ps.map fun p => if usesAsSvmStep p 64 jb then JoinSlot.joinedStep else .reg)
          else none
      let hints := (← get).boolHints
      let mask := mask.map fun bs => bs.zipIdx.map fun (s, i) =>
        if s == .reg && hints.contains ((loc.helperLabel?, j), i) then .boolReg else s
      let liveArity := mask.map (fun bs => bs.foldl (fun acc s => acc + s.width) 0)
      let prune := (← get).pruneJoins && (rawMask.isSome || usesJoin j 512 body)
      let ordered (arity : Nat) : List Block :=
        let compatible := f.blocks.toList.filter (fun b => b.params.size == arity)
        if prune then
          let inc := joinCandidates f arity
          let incSet : NatTrie Bool :=
            inc.foldl (fun m b => NatTrie.setAux 16 m b.id true) .leaf
          inc ++ compatible.filter (fun b => (NatTrie.getAux 16 incSet b.id).isNone)
        else compatible
      let candidates := (match liveArity with
        | some arity => if arity != ps.length then ordered arity else []
        | none => []) ++ ordered ps.length
      -- a parameter that is `false` on every edge looks like `()`, but its block has a register for it
      let boolArity := mask.map (fun bs => bs.foldl (fun acc s => acc + s.asBool.width) 0)
      let candidates := candidates ++ match boolArity with
        | some arity => if some arity != liveArity && arity != ps.length then ordered arity else []
        | none => []
      let curNodes := (← get).nodes
      let usedBids := jpMap.filterMap fun q =>
        (curNodes[q.2]?).map (·.irLoc.blockId)
      let candidates := candidates.filter (fun b => !usedBids.contains b.id) ++
        candidates.filter (fun b => usedBids.contains b.id)
      let candidates := nextJoinsFirst (← get) f loc candidates
      let sid := (← get).nextJpScope
      modify fun st => { st with nextJpScope := sid + 1 }
      chooseBlock sid (loc.helperLabel?, j) (fun blk => do
        let tryReps (reps : List VarRep) : ReplayM Nat := do
          let captured := vars.filter (fun q => !ps.contains q.1)
          let entryVars := ps.zip reps ++ captured
          let entryLoc : IRLoc := ⟨loc.helperLabel?, blk.id, 0⟩
          let key : ReplayKey := ⟨jb, entryLoc, entryVars, jpMap, kont, depth⟩
          let entry ← match stateMemoLookup (← get) key with
            | some (_, entry) => pure entry
            | none => node jb entryLoc entryVars .control kont jpMap depth
          let outerScopes := (← get).jpScopes
          modify fun st => {
            st with
            jpScopes := (j, sid) :: outerScopes.filter (fun q => q.1 != j)
            jpEntrySids := (entry, sid) :: st.jpEntrySids.filter (fun q => q.1 != entry)
          }
          let succ ← replay source p fuel body loc vars ((j, entry) :: jpMap.filter (fun q => q.1 != j)) kont depth none
          let prevDead := (← get).inDeadJp
          let prevDeadStart := (← get).deadStartSid
          let isDead := !(sid ∈ (← get).matchedJps)
          let nextDeadStart := match prevDeadStart, isDead with
            | some d, _ => some d
            | none, true => some sid
            | none, false => none
          modify fun st => {
            st with
            jpScopes := outerScopes
            lookedUpJps := mergeVars [sid] st.lookedUpJps
            inDeadJp := prevDead || isDead
            deadStartSid := nextDeadStart
          }
          let _ ← replay source p fuel jb entryLoc entryVars jpMap kont depth (some entry)
          modify fun st => { st with inDeadJp := prevDead, deadStartSid := prevDeadStart }
          link id [succ]
          let ctx ← context source p
          let n ← requireSome "missing replay join node" ctx.cert.nodes[id]?
          unless LowerControl.checkJp ctx n j ps jb body do throw s!"replay join rejected @@jp {j}"
          return id
        let width (bs : List JoinSlot) := bs.foldl (fun acc s => acc + s.width) 0
        let mask := mask.map fun bs =>
          if width bs != blk.params.size && width (bs.map (·.asBool)) == blk.params.size then
            bs.map (·.asBool)
          else bs
        match mask with
        | some bs =>
          if bs.length == ps.length && bs.foldl (fun acc s => acc + s.width) 0 == blk.params.size then
            let liveCount := blk.params.size
            if liveCount == 0 then
              let reps ← requireSome "replay join erased arity" (joinReps bs blk.params.toList)
              tryReps reps
            else
              let saved ← get
              let mut curMask := bs
              let mut curSt := saved
              let mut flipped : List Nat := []
              let mut bestErr : Option (String × ReplayState) := none
              for _ in List.range (liveCount + 1) do
                let reps ← requireSome "replay join erased arity" (joinReps curMask blk.params.toList)
                let attemptSt := {
                  curSt with
                  failedBoolSlots := curSt.failedBoolSlots.filter (·.1 != sid)
                }
                match EStateM.run (tryReps reps) attemptSt with
                | .ok res next =>
                  set next
                  return res
                | .error msg failed =>
                  bestErr := match bestErr with
                    | none => some (msg, failed)
                    | some (pm, pf) =>
                      if failed.progress > pf.progress then some (msg, failed) else some (pm, pf)
                  let badIdxs := (failed.failedBoolSlots.filterMap fun q =>
                    if q.1 == sid then some q.2 else none).filter (fun i => !(i ∈ flipped))
                  curSt := {
                    saved with
                    joinAttempts := failed.joinAttempts
                    scalarJoinRetriesLeft := failed.scalarJoinRetriesLeft
                    jumpValueRetriesLeft := failed.jumpValueRetriesLeft
                    zeroJoinRetriesLeft := failed.zeroJoinRetriesLeft
                    boolHints := failed.boolHints
                    nextJpScope := max curSt.nextJpScope failed.nextJpScope
                    lookedUpJps := mergeVars failed.lookedUpJps curSt.lookedUpJps
                    failedBoolSlots := mergeSlots
                      (failed.failedBoolSlots.filter (·.1 != sid)) curSt.failedBoolSlots
                    jpBlockHints := mergeHints failed.jpBlockHints curSt.jpBlockHints
                  }
                  if badIdxs.isEmpty then break
                  let nextMask := flipBoolSlots curMask badIdxs
                  if nextMask == curMask then break
                  flipped := mergeVars badIdxs flipped
                  curMask := nextMask
              match bestErr with
              | some (msg, failed) =>
                set {
                  failed with
                  joinAttempts := curSt.joinAttempts
                  scalarJoinRetriesLeft := curSt.scalarJoinRetriesLeft
                  jumpValueRetriesLeft := curSt.jumpValueRetriesLeft
                  zeroJoinRetriesLeft := curSt.zeroJoinRetriesLeft
                  boolHints := curSt.boolHints
                  nextJpScope := max curSt.nextJpScope failed.nextJpScope
                  lookedUpJps := mergeVars curSt.lookedUpJps failed.lookedUpJps
                  failedBoolSlots := mergeSlots curSt.failedBoolSlots failed.failedBoolSlots
                  jpBlockHints := mergeHints curSt.jpBlockHints failed.jpBlockHints
                }
                throw msg
              | none => throw "replay join erased arity"
          else if blk.params.size == ps.length then
            tryReps (blk.params.toList.map VarRep.reg)
          else
            throw "replay join erased arity"
        | none =>
          if blk.params.size == ps.length then
            tryReps (blk.params.toList.map VarRep.reg)
          else
            throw "missing replay join erasure mask") candidates
    | .jmp j args =>
      let some (_, entry) := jpMap.find? (fun q => q.1 == j) | throw "missing replay join"
      let sid? := ((← get).jpScopes.find? (fun q => q.1 == j)).map (·.2)
      if let some sid := sid? then
        modify fun st => { st with lookedUpJps := mergeVars [sid] st.lookedUpJps }
      link reserved [entry]
      let ctx ← context source p
      let n ← requireSome "missing replay jump node" ctx.cert.nodes[reserved]?
      let isBasicRealJmp := LowerControl.checkJmp ctx n j args
      let isBasicZeroJmp := !isBasicRealJmp && LowerControl.checkJmpZero ctx n j args
      let narrowCert := (← get).narrowFacts
      let narrowOuts := (← get).narrowOuts
      let (isRealJmp, isAnyJmp) :=
        if isBasicRealJmp then (true, true)
        else if isBasicZeroJmp then (false, true)
        else
          let narrowFs := LowerNarrowMask.regFactsAtLocNarrowWith narrowOuts p narrowCert loc
          if LowerControl.checkJmpFacts narrowFs ctx n j args ||
              LowerControl.checkJmpConstFacts narrowFs ctx n j args then (true, true)
          else (false, LowerControl.checkJmpZeroFacts narrowFs ctx n j args)
      unless isAnyJmp do
        if let some en := ctx.cert.nodes[entry]? then
          let blk? ← findBlockM p loc.helperLabel? loc.blockId
          if let some blk := blk? then
            if let .jmp tgt _ := blk.term then
              if tgt != en.irLoc.blockId then
                if !(← get).inDeadJp then
                  modify fun st => {
                    st with
                    jpBlockHints := mergeHints [((loc.helperLabel?, j), tgt)] st.jpBlockHints
                    pinnedJps := match sid? with
                      | some sid => (sid, tgt) :: st.pinnedJps
                      | none => st.pinnedJps
                  }
              if tgt == en.irLoc.blockId then
                let stCur ← get
                let tb? ← findBlockM p loc.helperLabel? tgt
                let outerSids := match tb? with
                  | none => []
                  | some tb =>
                    let colliding := tb.params.toList.any fun pr =>
                      !(decide (LowerCertificate.jpProtected ctx pr en.jpMap))
                    if !colliding then []
                    else
                      (LowerCertificate.jpClosure ctx en.jpMap).filterMap fun oe =>
                        match ctx.cert.nodes[oe]? with
                        | some e =>
                          if e.irLoc.blockId == tgt || e.varMap.any (fun q =>
                              tb.params.toList.any (fun pr => !LowerCertificate.avoids pr q.2)) then
                            (stCur.jpEntrySids.find? (fun q => q.1 == oe)).map (·.2)
                          else none
                        | none => none
                let altZero := loc.stmtIdx == 0 && blk.id != tgt && blk.params.size <= args.length
                modify fun st => {
                  st with
                  lookedUpJps := mergeVars outerSids st.lookedUpJps
                  matchedJps := match sid?, st.inDeadJp with
                    | some sid, false => mergeVars [sid] st.matchedJps
                    | _, _ => st.matchedJps
                  realMatchedJps := match !altZero, sid?, st.inDeadJp with
                    | true, some sid, false => mergeVars [sid] st.realMatchedJps
                    | _, _, _ => st.realMatchedJps
                }
            else if loc.stmtIdx == 0 && loc.blockId != en.irLoc.blockId then
              modify fun st => {
                st with
                jpBlockHints := mergeHints [((loc.helperLabel?, j), loc.blockId)] st.jpBlockHints
              }
          if let some sid := sid? then
            let paramReps := en.varMap.take args.length
            if paramReps.length == args.length then
              let mismatched := (args.zip paramReps).zipIdx.filterMap fun ((a, (_, pRep)), idx) =>
                match pRep, (atomRep vars a).toOption with
                | .boolReg _, some (.reg _) => some (sid, idx)
                | .reg _, some (.boolReg _) => some (sid, idx)
                | _, _ => none
              if !mismatched.isEmpty then
                modify fun st => { st with failedBoolSlots := mergeSlots mismatched st.failedBoolSlots }
              let hints := (args.zip paramReps).zipIdx.filterMap fun ((a, (_, pRep)), idx) =>
                match pRep, (atomRep vars a).toOption with
                | .reg _, some (.boolReg _) => some ((loc.helperLabel?, j), idx)
                | _, _ => none
              modify fun st => { st with boolHints := hints.filter (!st.boolHints.contains ·) ++ st.boolHints }
        throw s!"replay jump rejected @@jmp {j} {markAtoms args}"
      let altZeroPossible :=
        loc.stmtIdx == 0 &&
        match (← findBlockM p loc.helperLabel? loc.blockId) with
        | some currBlk =>
          match currBlk.term with
          | .jmp tgt _ => currBlk.id != tgt && currBlk.params.size <= args.length
          | _ => true
        | none => true
      let isPinnedRealJmp := isRealJmp && !altZeroPossible
      modify fun st => {
        st with
        progress := st.progress + 1
        matchedJps := match sid?, st.inDeadJp with
          | some sid, false => mergeVars [sid] st.matchedJps
          | _, _ => st.matchedJps
        realMatchedJps := match isPinnedRealJmp, sid?, st.inDeadJp with
          | true, some sid, false => mergeVars [sid] st.realMatchedJps
          | _, _, _ => st.realMatchedJps
        anyMatchedJps := match sid? with
          | some sid =>
            if !st.inDeadJp || st.deadStartSid.all (fun d => sid >= d) then
              mergeVars [sid] st.anyMatchedJps
            else st.anyMatchedJps
          | none => st.anyMatchedJps
      }
      return reserved
    | .ret v =>
      match kont with
      | .direct (some (resumeId, dst)) =>
        let rep ← requireSome "missing replay return value" (vars.lookup? v)
        let st ← get
        let wantsBool := resumeId ∈ st.boolResumes
        let existing? := (st.nodes[resumeId]?).bind (fun n => n.varMap.lookup? dst)
        let (resumeLoc, resumeRep) ←
          if !(loc ∈ st.noScalarJoinLocs) then
            match LowerScalarJoin.scalarJoin? p loc rep <|> flatJoinedResume p loc rep with
            | some res =>
              modify fun s => { s with usedScalarJoinLocs := loc :: s.usedScalarJoinLocs }
              pure res
            | none =>
              pure ((joinedResume p st.regFacts loc rep wantsBool <|>
                pairJoinedResume p loc rep <|>
                structJoinedResume p loc rep existing? <|> tagFlatResume p loc rep).getD (loc, rep))
          else
            pure ((joinedResume p st.regFacts loc rep wantsBool <|>
              pairJoinedResume p loc rep <|>
              structJoinedResume p loc rep existing? <|> tagFlatResume p loc rep).getD (loc, rep))
        inlineReturn resumeId dst resumeLoc resumeRep
        let id ← node code loc vars .inline kont jpMap depth reuse
        link id [resumeId]
        return id
      | .loop site _ =>
        if let some (resumeId, dst) := site then
          let rep ← requireSome "missing replay loop return" (vars.lookup? v)
          let st ← get
          let wantsBool := resumeId ∈ st.boolResumes
          let existing? := (st.nodes[resumeId]?).bind (fun n => n.varMap.lookup? dst)
          let fallback? := joinedResume p st.regFacts loc rep wantsBool <|>
            pairJoinedResume p loc rep <|>
            structJoinedResume p loc rep existing?
          let (resumeLoc, resumeRep) ←
            match fallback? with
            | some res => pure res
            | none =>
              if !(loc ∈ st.noScalarJoinLocs) then
                match LowerScalarJoin.scalarJoin? p loc rep with
                | some res =>
                  modify fun s => { s with usedScalarJoinLocs := loc :: s.usedScalarJoinLocs }
                  pure res
                | none => pure (loc, rep)
              else pure (loc, rep)
          inlineReturn resumeId dst resumeLoc resumeRep
        node code loc vars .inline kont jpMap depth reuse
      | _ =>
        let rule := if loc.helperLabel?.isSome then
          match vars.lookup? v with
          | some (.ctorTag _ _) => LowerRule.fallibleRet
          | _ => .helperRet
        else .ret
        node code loc vars rule kont jpMap depth reuse
    | _ => throw "unsupported replay control flow"

private def replayFuel (p : Program) : Nat :=
  let totalBlocks := p.entry.blocks.size +
    p.helpers.toList.foldl (fun acc f => acc + f.blocks.size) 0
  if totalBlocks < 128 then 4096 else totalBlocks * 32

/-- What the first `n` statements of `code` read. A node rule may take several statements at once
    (the clock rules), so a node needs more than what its first one reads. -/
private def headVars : Nat → MonoCode → List MonoVar
  | 0, _ => []
  | n + 1, code =>
    let atoms (as : List MonoAtom) := as.filterMap fun
      | .var v => some v
      | _ => none
    match code with
    | .letBind _ r body =>
      (match r with
        | .atom a => atoms [a]
        | .ctor _ as | .app _ as | .externCall _ as => atoms as
        | .proj _ v => [v]) ++ headVars n body
    | .jp _ _ _ body => headVars n body
    | .jmp _ as => atoms as
    | .cases s _ _ => [s]
    | .ret v => [v]
    | .unreach => []

/-- What the first `n` statements of `code` bind. A node's check looks for these in its successors. -/
private def boundVars : Nat → MonoCode → List MonoVar
  | 0, _ => []
  | n + 1, code =>
    match code with
    | .letBind v _ body => v :: boundVars n body
    | .jp _ _ _ body => boundVars n body
    | _ => []

/-! Sets of variables as bit sets over a dense numbering, for `pruneVarMaps`. -/

private def bitsMem (s : ByteArray) (k : Nat) : Bool :=
  s.get! (k / 8) &&& ((1 : UInt8) <<< (k % 8).toUInt8) != 0

private def bitsSet (s : ByteArray) (k : Nat) : ByteArray :=
  s.set! (k / 8) (s.get! (k / 8) ||| ((1 : UInt8) <<< (k % 8).toUInt8))

/-- Keep in each node's variable map only what the node or a later one reads. The maps otherwise
    hold every variable ever bound, and the node checks compare them, which costs the kernel the
    square of their length per node. Untrusted: the checker judges the result like any certificate.
    The entry nodes keep their maps, and a join's entry keeps the join's parameters. -/
private def pruneVarMaps (source : MonoProgram) (root : Nat) (helpers : Array HelperBinding)
    (nodes : Array LowerNode) : Array LowerNode := Id.run do
  let params := nodes.toList.filterMap fun n =>
    match n.srcCode with
    | .jp j ps _ _ => some (j, ps)
    | _ => none
  -- Where a node goes on: its successors, and where a call that it starts comes back to.
  -- `finish` gives every node as a successor to each helper return: those nodes read one set, the
  -- union of all.
  let all := List.range nodes.size
  let returns := nodes.map fun n => n.succs.length == nodes.size && n.succs == all
  let next := nodes.map fun n => if n.succs.length == nodes.size && n.succs == all then [] else
    n.succs ++ n.succs.flatMap fun s => ((nodes[s]?.bind (·.kont.site)).map (·.1)).toList
  -- The sets are bit sets: Core has thousands of nodes with long maps, and lists are quadratic there.
  let initial := nodes.map fun n => headVars 16 n.srcCode
  let callees : Array (List MonoVar) := nodes.map fun n =>
    match n.srcCode with
    | .letBind _ (.app fn _) _ => ((findDecl source fn).map (·.params)).getD []
    | _ => []
  let number (m : Std.HashMap MonoVar Nat) (vs : List MonoVar) :=
    vs.foldl (fun m v => if m.contains v then m else m.insert v m.size) m
  let idx := params.foldl (fun m p => number m p.2) <| nodes.foldl (init := ∅) fun m n =>
    number (number (number (number m (n.varMap.map (·.1))) (headVars 16 n.srcCode))
      (boundVars 16 n.srcCode)) (callees[n.id]?.getD [])
  let width := idx.size + 1
  let empty : ByteArray := ⟨Array.replicate (idx.size / 8 + 1) 0⟩
  let keysOf := nodes.map fun n => n.varMap.foldl (fun s p => bitsSet s (idx.getD p.1 0)) empty
  -- Who reads a set. A node reads the sets of all joins in its scope, and Core has thousands in
  -- scope, so the scopes are sets of their own: one per tail of a `jpMap`, numbered after the nodes,
  -- holding what the joins of that tail need. Nodes mostly extend each other's scopes.
  let (readers, sets) := Id.run do
    let mut readers : Array (List Nat) := Array.replicate nodes.size []
    let mut scopes : Std.HashMap (Nat × Nat) Nat := ∅
    let union := readers.size
    readers := readers.push ((List.range nodes.size).filter fun i => returns[i]?.getD false)
    if !(readers[union]?.getD []).isEmpty then
      for i in [0:nodes.size] do
        readers := readers.modify i (union :: ·)
    for h : i in [0:nodes.size] do
      for s in next[i]?.getD [] do
        readers := readers.modify s fun l => if l.head? == some i then l else i :: l
      -- `0` stands for the empty scope (set 0 is a node's).
      let mut outer := 0
      for (_, t) in (nodes[i]).jpMap.reverse do
        match scopes[(t, outer)]? with
        | some w => outer := w
        | none =>
          let w := readers.size
          readers := (readers.push []).modify t (w :: ·)
          if outer != 0 then readers := readers.modify outer (w :: ·)
          scopes := scopes.insert (t, outer) w
          outer := w
      if outer != 0 then readers := readers.modify outer (i :: ·)
    return (readers, readers.size)
  -- Each variable is added to each set at most once; `todo` holds the additions, as
  -- `node * width + variable`, that are still to be passed on.
  let add (st : Array ByteArray × Array Nat) (i k : Nat) : Array ByteArray × Array Nat :=
    match st.1[i]? with
    | some s =>
      if bitsMem s k then st else (st.1.modify i (bitsSet · k), st.2.push (i * width + k))
    | none => st
  let addAll (st : Array ByteArray × Array Nat) (i : Nat) (vs : List MonoVar) :=
    vs.foldl (fun st v => add st i (idx.getD v 0)) st
  let mut st : Array ByteArray × Array Nat := (Array.replicate sets empty, #[])
  for h : i in [0:nodes.size] do
    st := addAll st i (initial[i]?.getD [])
  for n in nodes do
    for (j, t) in n.jpMap do
      st := addAll st t ((params.lookup j).getD [])
    -- An inlined call's check asks for all the callee's parameters at its first node.
    for t in next[n.id]?.getD [] do
      st := addAll (addAll st t (callees[n.id]?.getD [])) t (boundVars 16 n.srcCode)
  for _ in [0:sets * width] do
    let some item := st.2.back? | break
    st := (st.1, st.2.pop)
    let i := item / width
    let k := item % width
    for r in readers[i]?.getD [] do
      -- A scope keeps everything: its readers select.
      if (keysOf[r]?.map (bitsMem · k)).getD true then
        st := add st r k
    -- A helper call's check asks the node that it comes back to to keep the caller's entries.
    if (nodes[i]?.map (·.rule == .helperCall)).getD false &&
        (keysOf[i]?.map (bitsMem · k)).getD false then
      for t in next[i]?.getD [] do
        st := add st t k
  let need := st.1
  let entries := root :: helpers.toList.map (·.entryNode)
  return nodes.mapIdx fun i n =>
    if entries.contains i then n
    else { n with varMap := n.varMap.filter fun p => bitsMem need[i]! (idx.getD p.1 0) }

/-- Replay the extracted source against the final program using precomputed facts. -/
def emitRawWith (rf : LowerRegFacts.RegFactsCert) (nf : LowerNarrowMask.NarrowFactsCert)
    (entry : Lean.Name) (p : Program) (m : MonoProgram)
    (ro : LowerSemantics.MonoRodata) (prune : Bool := true) : Except String LowerEvidence :=
  match findDecl m entry with
  | none => .error "missing replay entry"
  | some d =>
    match d.params with
    | [arg] =>
      match (replay m p (replayFuel p) d.body ⟨none, 0, 0⟩ [(arg, .reg 0)] []
          (.direct none)
          (some 0) none).run {
            pruneJoins := prune
            regFacts := rf
            narrowFacts := nf
            narrowOuts := LowerNarrowMask.helperOutSummaries p nf
          } with
      | .error msg => .error msg
      | .ok (root, st) =>
        let cert : LowerCert := ⟨pruneVarMaps m root st.helpers (finish st).nodes, root, st.helpers⟩
        let ctx : LowerCtx := ⟨m, ro, p, cert⟩
        let allocOk := cert.nodes.all fun n =>
          match n.rule, n.srcCode with
          | .mem, .letBind _ (.app `LeanSVM.rawStackAlloc _) _ =>
            LowerStackAlloc.checkStackAllocNodeCert st.regFacts ctx n ||
              LowerCursorDisplaced.checkDisplacedClockCert st.regFacts ctx n ||
              LowerCursorDisplacedBranched.checkBranchedClockCert st.regFacts ctx n
          | _, _ => true
        if allocOk then .ok ⟨m, ro, cert, false⟩
        else .error "replay stack allocation rejected"
    | _ => .error "replay entry must be unary"

/-- Replay the extracted source against the final program before independent validation. -/
def emitRaw (entry : Lean.Name) (p : Program) (m : MonoProgram)
    (ro : LowerSemantics.MonoRodata) (prune : Bool := true) : Except String LowerEvidence :=
  match findDecl m entry with
  | none => .error "missing replay entry"
  | some d =>
    match d.params with
    | [arg] =>
      let narrow := LowerNarrowMask.computeNarrowFacts p
      match (replay m p (replayFuel p) d.body ⟨none, 0, 0⟩ [(arg, .reg 0)] []
          (.direct none)
          (some 0) none).run {
            pruneJoins := prune
            regFacts := replayRegFacts p
            narrowFacts := narrow
            narrowOuts := LowerNarrowMask.helperOutSummaries p narrow
          } with
      | .error msg => .error msg
      | .ok (root, st) =>
        let cert : LowerCert := ⟨pruneVarMaps m root st.helpers (finish st).nodes, root, st.helpers⟩
        let ctx : LowerCtx := ⟨m, ro, p, cert⟩
        let allocOk := cert.nodes.all fun n =>
          match n.rule, n.srcCode with
          | .mem, .letBind _ (.app `LeanSVM.rawStackAlloc _) _ =>
            LowerStackAlloc.checkStackAllocNodeCert st.regFacts ctx n ||
              LowerCursorDisplaced.checkDisplacedClockCert st.regFacts ctx n ||
              LowerCursorDisplacedBranched.checkBranchedClockCert st.regFacts ctx n
          | _, _ => true
        if allocOk then .ok ⟨m, ro, cert, false⟩
        else .error "replay stack allocation rejected"
    | _ => .error "replay entry must be unary"

theorem emitRaw_eq_with (entry : Lean.Name) (p : Program) (m : MonoProgram)
    (ro : LowerSemantics.MonoRodata) (prune : Bool := true) :
    emitRawWith (LowerRegFacts.computeRegFacts p) (LowerNarrowMask.computeNarrowFacts p)
      entry p m ro prune = emitRaw entry p m ro prune :=
  rfl

/-- Diagnostic count of actual block attempts, optionally using the former arity-only search.
    Failed choices retain only this counter. Transactional replay still restores the whole state. -/
def joinSearchAttempts (entry : Lean.Name) (p : Program) (m : MonoProgram)
    (prune : Bool := true) : Except String Nat := do
  let d ← requireSome "missing replay entry" (findDecl m entry)
  let [arg] := d.params | throw "replay entry must be unary"
  let facts := replayRegFacts p
  let narrow := LowerNarrowMask.computeNarrowFacts p
  let (_, st) ← (replay m p (replayFuel p) d.body ⟨none, 0, 0⟩ [(arg, .reg 0)] []
    (.direct none) (some 0) none).run {
      pruneJoins := prune
      regFacts := facts
      narrowFacts := narrow
      narrowOuts := LowerNarrowMask.helperOutSummaries p narrow
    }
  return st.joinAttempts

/-- Programs with `rawStackAlloc` nodes always require the cursor-scratch validator, so checking it
    first avoids a redundant exact-host `validateLowerProgramABI` pass. -/
def prefersCursorScratch (ev : LowerEvidence) : Bool :=
  ev.lowerCert.nodes.any fun n =>
    match n.srcCode with
    | .letBind _ (.app `LeanSVM.rawStackAlloc _) _ => true
    | _ => false

/-- Replay only the supplied final program, then run the independent whole-program checker.
    No node state exists during production lowering or any of its abandoned retries. -/
def emit (env : Lean.Environment) (entry : Lean.Name) (p : Program) : Except String LowerEvidence := do
  let (m, ro) ← LowerExtract.extractForLower env entry
  let ev ← emitRaw entry p m ro
  if prefersCursorScratch ev then
    if LowerABIEndToEnd.validateLowerProgramABICursorScratch ev.monoProg ev.rodata p ev.lowerCert then
      return { ev with cursorScratch := true }
    else if LowerABIEndToEnd.validateLowerProgramABI ev.monoProg ev.rodata p ev.lowerCert then
      return { ev with cursorScratch := false }
    else throw "replayed lowering certificate rejected"
  else
    if LowerABIEndToEnd.validateLowerProgramABI ev.monoProg ev.rodata p ev.lowerCert then
      return { ev with cursorScratch := false }
    else if LowerABIEndToEnd.validateLowerProgramABICursorScratch ev.monoProg ev.rodata p ev.lowerCert then
      return { ev with cursorScratch := true }
    else throw "replayed lowering certificate rejected"

/-- Fast `emit` computing `computeRegFacts` and `computeNarrowFacts` once and sharing them
    between `emitRawWith` and the independent ABI / cursor-scratch validator. -/
def emitFast (env : Lean.Environment) (entry : Lean.Name) (p : Program) :
    Except String LowerEvidence := do
  let (m, ro) ← LowerExtract.extractForLower env entry
  let rf := LowerRegFacts.computeRegFacts p
  let nf := LowerNarrowMask.computeNarrowFacts p
  let ev ← emitRawWith rf nf entry p m ro
  if prefersCursorScratch ev then
    if LowerABIEndToEnd.validateLowerProgramABICursorScratchWith rf nf
        ev.monoProg ev.rodata p ev.lowerCert then
      return { ev with cursorScratch := true }
    else if LowerABIEndToEnd.validateLowerProgramABIExactWith rf nf
        ev.monoProg ev.rodata p ev.lowerCert then
      return { ev with cursorScratch := false }
    else throw "replayed lowering certificate rejected"
  else
    if LowerABIEndToEnd.validateLowerProgramABIExactWith rf nf
        ev.monoProg ev.rodata p ev.lowerCert then
      return { ev with cursorScratch := false }
    else if LowerABIEndToEnd.validateLowerProgramABICursorScratchWith rf nf
        ev.monoProg ev.rodata p ev.lowerCert then
      return { ev with cursorScratch := true }
    else throw "replayed lowering certificate rejected"

@[csimp] theorem emit_eq_fast : emit = emitFast := by
  funext env entry p
  unfold emit emitFast
  dsimp only
  simp only [emitRaw_eq_with,
    LowerABIEndToEnd.validateLowerProgramABI_exact_eq,
    LowerABIEndToEnd.validateLowerProgramABICursorScratch_with_eq]
  cases LowerExtract.extractForLower env entry with
  | error _ => rfl
  | ok pair =>
    dsimp only [bind, Except.bind]
    cases emitRaw entry p pair.1 pair.2 with
    | error _ => rfl
    | ok _ => rfl

/-- Successful emission always passes the independent checker under its recorded policy. -/
theorem emit_valid (env : Lean.Environment) (entry : Lean.Name) (p : Program)
    (ev : LowerEvidence) (h : emit env entry p = .ok ev) :
    (if ev.cursorScratch then
      LowerABIEndToEnd.validateLowerProgramABICursorScratch ev.monoProg ev.rodata p ev.lowerCert
    else
      LowerABIEndToEnd.validateLowerProgramABI ev.monoProg ev.rodata p ev.lowerCert) = true := by
  unfold emit at h
  cases hx : LowerExtract.extractForLower env entry with
  | error msg => simp [hx, bind, Except.bind] at h
  | ok pair =>
    simp only [hx, bind, Except.bind] at h
    cases hr : emitRaw entry p pair.1 pair.2 with
    | error msg => simp [hr] at h
    | ok raw =>
      simp only [hr] at h
      split at h
      · split at h
        · cases h
          simpa using ‹_›
        · split at h
          · cases h
            simpa using ‹_›
          · cases h
      · split at h
        · cases h
          simpa using ‹_›
        · split at h
          · cases h
            simpa using ‹_›
          · cases h

/-- Raw replay preserves its supplied source and rodata. -/
theorem emitRaw_extracted (entry : Lean.Name) (p : Program) (m : MonoProgram)
    (ro : LowerSemantics.MonoRodata) (ev : LowerEvidence) (h : emitRaw entry p m ro = .ok ev) :
    ev.monoProg = m ∧ ev.rodata = ro := by
  unfold emitRaw at h
  split at h
  · cases h
  · split at h
    · dsimp only at h
      split at h
      · cases h
      · split at h
        · cases h
          exact ⟨rfl, rfl⟩
        · cases h
    · cases h

/-- Replay evidence is bound to this environment and entrypoint's extraction. -/
theorem emit_extracted (env : Lean.Environment) (entry : Lean.Name) (p : Program)
    (ev : LowerEvidence) (h : emit env entry p = .ok ev) :
    LowerExtract.extractForLower env entry = .ok (ev.monoProg, ev.rodata) := by
  unfold emit at h
  cases hx : LowerExtract.extractForLower env entry with
  | error msg => simp [hx, bind, Except.bind] at h
  | ok pair =>
    rcases pair with ⟨m, ro⟩
    simp only [hx, bind, Except.bind] at h
    cases hr : emitRaw entry p m ro with
    | error msg => simp [hr] at h
    | ok raw =>
      simp only [hr] at h
      split at h
      · split at h
        · cases h
          obtain ⟨hm, hro⟩ := emitRaw_extracted entry p m ro raw hr
          simp [hm, hro]
        · split at h
          · cases h
            obtain ⟨hm, hro⟩ := emitRaw_extracted entry p m ro raw hr
            simp [hm, hro]
          · cases h
      · split at h
        · cases h
          obtain ⟨hm, hro⟩ := emitRaw_extracted entry p m ro raw hr
          simp [hm, hro]
        · split at h
          · cases h
            obtain ⟨hm, hro⟩ := emitRaw_extracted entry p m ro raw hr
            simp [hm, hro]
          · cases h

end LowerTrace

/-- Preserve production success or failure independently of certificate support. -/
def lowerEntrypointWithCert (env : Lean.Environment) (entry : Lean.Name) :
    Except String (Program × Except String LowerEvidence) :=
  (lowerEntrypoint env entry).map fun p => (p, LowerTrace.emit env entry p)

/-- Unconditional projection equality, including production compilation failures. -/
theorem lowerEntrypointWithCert_program (env : Lean.Environment) (entry : Lean.Name) :
    (lowerEntrypointWithCert env entry).map Prod.fst = lowerEntrypoint env entry := by
  unfold lowerEntrypointWithCert
  cases lowerEntrypoint env entry with
  | error e => rfl
  | ok p => rfl

namespace LowerTrace

open LeanSVM LowerSource LowerSemantics LowerCertificate LowerEndToEnd LowerValue

/-- Run `replay` from an empty state and return the resulting `LowerCert` for self-tests. -/
def replayCert (source : MonoProgram) (p : Program) (fuel : Nat) (code : MonoCode)
    (loc : IRLoc) (vars : VarMap) (jpMap : List (MonoVar × Nat)) (kont : KontMode)
    (depth : Option Nat) : Except String LowerCert :=
  match (replay source p fuel code loc vars jpMap kont depth none).run {} with
  | .error msg => .error msg
  | .ok (root, st) => .ok (LowerCert.mk st.nodes root #[])

/-- A join body uses two ordered parameters and the captured entry pointer. -/
def capturedJoinBody : MonoCode :=
  .letBind 4 (.app ``UInt64.add [.var 2, .var 3])
    (.letBind 5 (.externCall "sol_set_return_data" [.var 0, .var 4])
      (.letBind 6 (.ctor 0 []) (.ret 6)))

def capturedJoinJump : MonoCode := .jmp 10 [.var 0, .var 1]

/-- Both branch edges share the same IR cursor and source continuation. -/
def capturedJoinCode : MonoCode :=
  .letBind 1 (.atom (.lit (.uint64 7)))
    (.jp 10 [2, 3] capturedJoinBody
      (.cases 0 [(0, [], capturedJoinJump), (1, [], capturedJoinJump)] none))

def capturedJoinSource : MonoProgram :=
  ⟨`capturedJoin, [⟨`capturedJoin, [0], capturedJoinCode⟩]⟩

def capturedJoinTarget : Program :=
  { entry := { name := "capturedJoin", params := #[0], isEntry := true, blocks := #[
      { id := 0, stmts := #[.constImm 1 7], term := .br 0 1 #[] 1 #[] },
      { id := 1, term := .jmp 2 #[0, 1] },
      { id := 2, params := #[2, 3], stmts := #[
          .binOp .add64 4 2 3, .syscall none "sol_set_return_data" #[0, 4], .constImm 6 0],
        term := .ret 6 }] }
    rodata := ByteArray.empty }

end LowerTrace
end LeanSVM.Compiler

#print axioms LeanSVM.Compiler.lowerEntrypointWithCert_program
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerTrace."

#print axioms LeanSVM.Compiler.LowerTrace.indexedMemo_lookup_eq
#print axioms LeanSVM.Compiler.LowerTrace.indexedMemo_rollback
