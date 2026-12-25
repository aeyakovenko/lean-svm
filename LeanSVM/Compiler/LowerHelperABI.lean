/-
  Step 19 helper ABI validation: syntax-derived modes, caller-owned scratch words,
  continuation frames, shared call parsing, exact buffer and resume checks, and tagged returns.
  Tagged scalar-payload and Unit returns have complete per-node soundness proofs.
  Argument-pack and fallible-call soundness use explicit certificate membership and private scratch.
-/
import LeanSVM.Compiler.LowerHelpers
import LeanSVM.Compiler.LowerControl
import LeanSVM.Compiler.LowerReturn
import LeanSVM.Verify.Hygiene

namespace LeanSVM.Compiler.LowerHelperABI

open LeanSVM LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.LowerIRBridge LeanSVM.Compiler.LowerCertificate
open LeanSVM.Compiler.LowerValue LeanSVM.Compiler.LowerLayout
open LeanSVM.Compiler.LowerHelpers LeanSVM.Compiler.LowerHelpers.Support
open LeanSVM.Compiler.ProgramRefinement

attribute [local instance] instDecidableEqVarRep instDecidableEqMonoCode

/-- The virtual output-pointer register and its relative pair of result words. -/
structure Sig where
  out : VReg
  extra : Nat
  unitOK : Bool
  unitCtor : Bool := false
  boolOK : Bool := false
  anyUnit : Bool := false
  deriving DecidableEq

/-- The source representation of a unit-success payload (`erased`, `Unit.unit`, or `unitAny`). -/
def Sig.unitPayload (sg : Sig) : VarRep :=
  if sg.anyUnit then .unitAny else if sg.unitCtor then .ctorTag 0 [] else .erased

/-- Source payload representations accepted by a unit/erased fallible success return. -/
def Sig.unitPayloadAccepts (sg : Sig) (r : VarRep) : Bool :=
  if sg.anyUnit then r == .erased || r == .ctorTag 0 [] || r == .unitAny
  else if sg.unitCtor then r == .ctorTag 0 []
  else r == .erased

/-- Payload representation for a non-unit fallible success arm. -/
def Sig.okPayloadRep (sg : Sig) (r : VReg) : VarRep :=
  LowerHelpers.okResultRep sg.boolOK r

/-- `none` uses the scalar return register. -/
abbrev Mode := Option Sig

/-- Count flattened runtime words, with one additional ABI position for fallible output. -/
def totalPassSlots (words : Nat) (fallible : Bool) : Nat :=
  words + if fallible then 1 else 0

def usesPack (words : Nat) (fallible : Bool) : Bool :=
  totalPassSlots words fallible > 7

/-- Integer offsets are checked before conversion to the machine's signed displacement. -/
def exactOffset (i : Int) : Bool :=
  decide ((Int16.ofInt i).toInt = i)

/-- Eight-byte slots must lie in both the allocated area and the current 4096-byte frame. -/
def slotInFrame (f : Func) (off : Int16) : Prop :=
  off.toInt % 8 = 0 ∧ -(Int.ofNat f.stackAllocBytes) ≤ off.toInt ∧
    -4096 ≤ off.toInt ∧ off.toInt + 8 ≤ 0

instance (f : Func) (off : Int16) : Decidable (slotInFrame f off) := by
  unfold slotInFrame
  infer_instance

/-- Separation is expressed on signed displacements, before modular address arithmetic. -/
def separated (a b : Int16) : Prop :=
  Int.natAbs (a.toInt - b.toInt) ≥ 8

instance (a b : Int16) : Decidable (separated a b) := by
  unfold separated
  infer_instance

/-- Every byte of a reserved word belongs to the compiler-private region. -/
def PrivateWord (x : Input) (sp : UInt64) (off : Int16) : Prop :=
  ∀ i < 8, x.privateRegion (sp + signExt16 off + UInt64.ofNat i)

/-- A private store preserves agreement with source memory outside compiler scratch. -/
theorem private_store {x : Input} {sm im : UInt64 → UInt8} {sp : UInt64} {off : Int16}
    (hm : MemAgreeOutside x.privateRegion sm im) (hp : PrivateWord x sp off) (v : UInt64) :
    MemAgreeOutside x.privateRegion sm (storeBytes im (sp + signExt16 off) .b8 v) := by
  intro a ha
  rw [storeBytes_eq_outside]
  · exact hm a ha
  · intro i hi he
    exact ha (he ▸ hp i hi)

/-- A round trip through the packed word returns the full 64-bit value. -/
theorem pack_roundtrip (mem : UInt64 → UInt8) (sp : UInt64) (off : Int16) (v : UInt64) :
    loadBytes (storeBytes mem (sp + signExt16 off) .b8 v) (sp + signExt16 off) .b8 = v :=
  loadBytes_storeBytes_b8_same mem (sp + signExt16 off) v

/-- A later store to a separated word preserves every earlier packed word. -/
theorem pack_store_preserves (mem : UInt64 → UInt8) (sp : UInt64) (a b : Int16) (v : UInt64)
    (h : separated a b) :
    loadBytes (storeBytes mem (sp + signExt16 b) .b8 v) (sp + signExt16 a) .b8 =
      loadBytes mem (sp + signExt16 a) .b8 :=
  loadBytes_storeBytes_b8_nonOverlapping_stack mem sp a b v h

/-- Relate signed displacements to the modular integer conversion used by address arithmetic. -/
theorem signExt16_ofInt (off : Int16) : signExt16 off = UInt64.ofInt off.toInt := by
  apply UInt64.toNat_inj.mp
  simp [signExt16, Int64.ofInt, UInt64.ofInt, BitVec.toNat_ofInt]
  have hlo := Int.emod_nonneg off.toInt (show (18446744073709551616 : Int) ≠ 0 by decide)
  have hhi := Int.emod_lt_of_pos off.toInt (show (0 : Int) < 18446744073709551616 by decide)
  omega

/-- Exact signed offset addition remains valid even if the absolute machine address wraps. -/
theorem offset_add (sp : UInt64) (base rel absolute : Int16)
    (h : absolute.toInt = base.toInt + rel.toInt) :
    sp + signExt16 base + signExt16 rel = sp + signExt16 absolute := by
  rw [UInt64.add_assoc, signExt16_ofInt base, signExt16_ofInt rel, signExt16_ofInt absolute,
    h, UInt64.ofInt_add]

/-- Materialized argument words, written in caller order. -/
def packMemory (mem : UInt64 → UInt8) (sp : UInt64) : List (Int16 × UInt64) → UInt64 → UInt8
  | [] => mem
  | (off, value) :: rest => packMemory (storeBytes mem (sp + signExt16 off) .b8 value) sp rest

/-- A whole pack of private stores preserves observable memory. -/
theorem packMemory_private {x : Input} {sm mem : UInt64 → UInt8} {sp : UInt64}
    (hm : MemAgreeOutside x.privateRegion sm mem) (words : List (Int16 × UInt64))
    (hp : ∀ w ∈ words, PrivateWord x sp w.1) :
    MemAgreeOutside x.privateRegion sm (packMemory mem sp words) := by
  induction words generalizing mem with
  | nil => exact hm
  | cons w words ih =>
    apply ih (private_store hm (hp w List.mem_cons_self) w.2)
    intro u hu
    exact hp u (List.mem_cons_of_mem w hu)

/-- Zeroing changes only memory and consumes exactly the parsed number of statements. -/
def zeroState (st : IRState) (offsets : List Int16) : IRState :=
  st.setMem (packMemory st.mem st.stackPtr (offsets.map (fun off => (off, 0))))

def zeroCursor (ic : IRCursor) (offsets : List Int16) : IRCursor :=
  { ic with stmts := ic.stmts.drop offsets.length, st := zeroState ic.st offsets }

/-- All registers, including ABI arguments and the hidden output pointer, survive zeroing. -/
@[simp] theorem zeroPrefix_preserves_regs (st : IRState) (offsets : List Int16) :
    (zeroState st offsets).vregs = st.vregs := rfl

@[simp] theorem zeroState_stackPtr (st : IRState) (offsets : List Int16) :
    (zeroState st offsets).stackPtr = st.stackPtr := rfl

@[simp] theorem zeroState_rodataBytes (st : IRState) (offsets : List Int16) :
    (zeroState st offsets).rodataBytes = st.rodataBytes := rfl

/-- The memory footprint is exactly private words, even for dirty, reused hardware frames. -/
theorem zeroPrefix_preserves_outside_private {x : Input} {sm : UInt64 → UInt8} {st : IRState}
    (hm : MemAgreeOutside x.privateRegion sm st.mem) (offsets : List Int16)
    (hp : ∀ off ∈ offsets, PrivateWord x st.stackPtr off) :
    MemAgreeOutside x.privateRegion sm (zeroState st offsets).mem := by
  apply packMemory_private hm
  intro w hw
  obtain ⟨off, ho, rfl⟩ := List.mem_map.mp hw
  exact hp off ho

private theorem zeroStores_run (p : Program) (ic : IRCursor) (offsets : List Int16) (rest : List Stmt)
    (h : ic.stmts = zeroPrefix offsets ++ rest) :
    IRSegs p ic { ic with stmts := rest, st := zeroState ic.st offsets } := by
  induction offsets generalizing ic with
  | nil =>
    have he : ic.stmts = rest := h
    simpa only [zeroState, List.map_nil, packMemory, IRState.setMem, ← he] using (IRSegs.refl (p := p) ic)
  | cons off offsets ih =>
    let next : IRCursor :=
      { ic with stmts := zeroPrefix offsets ++ rest
                st := ic.st.setMem (storeBytes ic.st.mem (ic.st.stackPtr + signExt16 off) .b8 0) }
    have hs : IRStep p ic next := .plain h rfl rfl
    refine .step hs ?_
    simpa only [next, zeroState, IRState.setMem, List.map_cons, packMemory] using ih next rfl

/-- A parsed helper entry executes cleanly from bb0:0 to bb0:offsets.length. -/
theorem zeroPrefix_run (p : Program) (ic : IRCursor) (offsets : List Int16)
    (hp : zeroPrefix? ic.func ic.stmts = some offsets) : IRSegs p ic (zeroCursor ic offsets) := by
  exact zeroStores_run p ic offsets _ (zeroPrefix_shape hp).1

/-- Stores to all the other pack words preserve the selected word. -/
theorem packMemory_preserves (mem : UInt64 → UInt8) (sp : UInt64) (off : Int16)
    (words : List (Int16 × UInt64)) (h : ∀ w ∈ words, separated off w.1) :
    loadBytes (packMemory mem sp words) (sp + signExt16 off) .b8 =
      loadBytes mem (sp + signExt16 off) .b8 := by
  induction words generalizing mem with
  | nil => rfl
  | cons w words ih =>
    rw [packMemory, ih]
    · exact pack_store_preserves mem sp off w.1 w.2 (h w List.mem_cons_self)
    · intro u hu
      exact h u (List.mem_cons_of_mem w hu)

/-- Reading a stored argument after all later separated stores returns that exact argument. -/
theorem packMemory_roundtrip (mem : UInt64 → UInt8) (sp : UInt64) (off : Int16) (v : UInt64)
    (later : List (Int16 × UInt64)) (h : ∀ w ∈ later, separated off w.1) :
    loadBytes (packMemory mem sp ((off, v) :: later)) (sp + signExt16 off) .b8 = v := by
  rw [packMemory, packMemory_preserves _ _ _ _ h, pack_roundtrip]

/-- Every word in a separated pack remains readable after the whole pack is stored. -/
theorem packMemory_reads (mem : UInt64 → UInt8) (sp : UInt64)
    (words : List (Int16 × UInt64))
    (hs : words.Pairwise (fun a b => separated a.1 b.1)) :
    ∀ w ∈ words, loadBytes (packMemory mem sp words) (sp + signExt16 w.1) .b8 = w.2 := by
  induction words generalizing mem with
  | nil => intro w hw
           contradiction
  | cons head words ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hs
    intro w hw
    rcases List.mem_cons.mp hw with heq | hw
    · subst w
      exact packMemory_roundtrip mem sp head.1 head.2 words hhead
    · exact ih (storeBytes mem (sp + signExt16 head.1) .b8 head.2) htail w hw

/-- Execute the actual payload store and tag materialization of a statically tagged helper return. -/
theorem tagged_return_run (p : Program) (ic : IRCursor) (blk : Block)
    (out payload tagReg : VReg) (off : Int16) (tag : UInt64)
    (hblk : findBlock? ic.func.blocks.toList ic.bid = some blk)
    (hstmts : ic.stmts = [.store .b8 out off payload, .constImm tagReg tag])
    (hterm : blk.term = .ret tagReg) :
    ∃ ce, IRSegs p ic ce ∧ ce.Ret tag
      (storeBytes ic.st.mem (ic.st.vregs out + signExt16 off) .b8 (ic.st.vregs payload)) ic.env := by
  let m := storeBytes ic.st.mem (ic.st.vregs out + signExt16 off) .b8 (ic.st.vregs payload)
  let c1 : IRCursor := { ic with stmts := [.constImm tagReg tag], st := ic.st.setMem m }
  let c2 : IRCursor := { c1 with stmts := [], st := c1.st.setVReg tagReg tag }
  refine ⟨c2, .step (.plain (c := ic) (st1 := ic.st.setMem m) hstmts rfl rfl) ?_, ?_⟩
  · exact .step (.plain (c := c1) rfl rfl rfl) (.refl _)
  · refine ⟨rfl, blk, hblk, ?_, rfl, rfl⟩
    simp [hterm, evalIRTerm, c2, IRState.setVReg]

/-- The syntactic part of a caller's argument-pack prefix. -/
structure Pack where
  ptr : VReg
  base : Int16
  stores : List (Int16 × VReg)
  deriving DecidableEq

/-- A call is parsed at its certificate location, before its materialization prefix. -/
structure CallSyntax where
  dst : Option VReg
  label : String
  args : Array VReg
  pack : Option Pack
  zeros : List Int16 := []
  deriving DecidableEq

/-- Collect only consecutive compiler stack stores followed by the actual helper call. -/
def storesCall? : List Stmt → Option (List (Int16 × VReg) × CallSyntax)
  | .call dst lbl args :: _ => some ([], ⟨dst, lbl, args, none, []⟩)
  | .storeStack .b8 off r :: rest => do
    let (stores, call) ← storesCall? rest
    pure ((off, r) :: stores, call)
  | _ => none

/-- The store parser retains the exact prefix and the actual call, with no skipped statements. -/
theorem storesCall_shape {stmts : List Stmt} {stores : List (Int16 × VReg)} {call : CallSyntax}
    (h : storesCall? stmts = some (stores, call)) :
    call.pack = none ∧ ∃ rest,
      stmts = stores.map (fun w => .storeStack .b8 w.1 w.2) ++
        .call call.dst call.label call.args :: rest := by
  induction stmts generalizing stores call with
  | nil => contradiction
  | cons stmt stmts ih =>
    cases stmt
    all_goals try contradiction
    case call dst label args =>
      cases h
      exact ⟨rfl, stmts, rfl⟩
    case storeStack size off r =>
      cases size
      all_goals try contradiction
      case b8 =>
        simp only [storesCall?, Bind.bind, Option.bind] at h
        cases hp : storesCall? stmts with
        | none => simp [hp] at h
        | some parsed =>
          obtain ⟨tail, c⟩ := parsed
          simp only [hp, Pure.pure, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hc, rest, hr⟩ := ih hp
          exact ⟨hc, rest, by simp [hr]⟩

/-- Execute a store prefix without changing any register or cursor location. -/
theorem stackStores_run (p : Program) (ic : IRCursor) (stores : List (Int16 × VReg))
    (rest : List Stmt)
    (h : ic.stmts = stores.map (fun w => .storeStack .b8 w.1 w.2) ++ rest) :
    IRSegs p ic { ic with
      stmts := rest
      st := ic.st.setMem (packMemory ic.st.mem ic.st.stackPtr
        (stores.map (fun w => (w.1, ic.st.vregs w.2)))) } := by
  induction stores generalizing ic with
  | nil =>
    simp only [List.map_nil, List.nil_append] at h
    simpa only [List.map_nil, packMemory, IRState.setMem, ← h] using
      (IRSegs.refl (p := p) ic)
  | cons w stores ih =>
    let next : IRCursor :=
      { ic with
        stmts := stores.map (fun w => .storeStack .b8 w.1 w.2) ++ rest
        st := ic.st.setMem
          (storeBytes ic.st.mem (ic.st.stackPtr + signExt16 w.1) .b8 (ic.st.vregs w.2)) }
    have hs : IRStep p ic next := .plain h rfl rfl
    have ht := ih next rfl
    refine .step hs ?_
    simpa only [next, IRState.setMem, List.map_cons, packMemory] using ht

/-- Callee private words expressed as displacements from the caller's stack pointer. -/
def zeroReservations (ctx : LowerCtx) (label : String) : List Int16 :=
  ((do
    let f ← findHelper? ctx.target.helpers.toList label
    let b ← findBlock? f.blocks.toList 0
    zeroPrefix? f b.stmts.toList).getD []).map (fun (off : Int16) => Int16.ofInt (4096 + off.toInt))

/-- Recognize direct calls and the real stack-address/store/call prefix. -/
def callSyntax? (ctx : LowerCtx) (n : LowerNode) : Option CallSyntax := do
  let f ← n.irLoc.func? ctx.target
  let b ← findBlock? f.blocks.toList n.irLoc.blockId
  match b.stmts.toList.drop n.irLoc.stmtIdx with
  | .call dst lbl args :: _ => pure ⟨dst, lbl, args, none, zeroReservations ctx lbl⟩
  | .stackAddr ptr base :: rest => do
    let (stores, call) ← storesCall? rest
    pure { call with pack := some ⟨ptr, base, stores⟩, zeros := zeroReservations ctx call.label }
  | _ => none

/-- Every parsed call reserves the zero words of its resolved callee. -/
theorem callSyntax_zeros {ctx : LowerCtx} {n : LowerNode} {call : CallSyntax}
    (h : callSyntax? ctx n = some call) : call.zeros = zeroReservations ctx call.label := by
  unfold callSyntax? at h
  cases hf : n.irLoc.func? ctx.target with
  | none => simp [hf] at h
  | some f =>
    simp only [hf, Bind.bind, Option.bind] at h
    cases hb : findBlock? f.blocks.toList n.irLoc.blockId with
    | none => simp [hb] at h
    | some b =>
      simp only [hb] at h
      split at h
      next => cases h
              rfl
      next ptr base rest hstmts =>
        cases hs : storesCall? rest with
        | none => simp [hs] at h
        | some pair =>
          obtain ⟨stores, c⟩ := pair
          simp only [hs, Pure.pure, Option.some.injEq] at h
          subst call
          rfl
      next => contradiction

/-- The source destination, both resume nodes, and the `(unitOK, unitCtor, boolOK, anyUnit)` mode. -/
def fallibleArms? (ctx : LowerCtx) (n : LowerNode) :
    Option (LowerNode × LowerNode × Bool × Bool × Bool × Bool) := do
  let .letBind dst (.app _ _) _ := n.srcCode | none
  let [_, ok, err] := n.succs | none
  let s ← ctx.cert.nodes[ok]?
  let e ← ctx.cert.nodes[err]?
  let some (.ctorTag 1 [.reg _, .erased]) := e.varMap.lookup? dst | none
  match s.varMap.lookup? dst with
  | some (.ctorTag 0 [.reg _, .erased]) => pure (s, e, false, false, false, false)
  | some (.ctorTag 0 [.boolReg _, .erased]) => pure (s, e, false, false, true, false)
  | some (.ctorTag 0 [.erased, .erased]) => pure (s, e, true, false, false, false)
  | some (.ctorTag 0 [.ctorTag 0 [], .erased]) => pure (s, e, true, true, false, false)
  | some (.ctorTag 0 [.unitAny, .erased]) => pure (s, e, true, false, false, true)
  | _ => none

/-- A packed call location starts at its address materialization and retains every store. -/
theorem callSyntax_packed_shape {ctx : LowerCtx} {n : LowerNode} {call : CallSyntax} {pack : Pack}
    {ic : IRCursor} {blk : Block}
    (h : callSyntax? ctx n = some call) (hp : call.pack = some pack)
    (hf : n.irLoc.func? ctx.target = some ic.func) (hb : ic.bid = n.irLoc.blockId)
    (hblk : findBlock? ic.func.blocks.toList ic.bid = some blk)
    (ht : ic.stmts = blk.stmts.toList.drop n.irLoc.stmtIdx) :
    ∃ rest, ic.stmts = .stackAddr pack.ptr pack.base ::
      (pack.stores.map (fun w => .storeStack .b8 w.1 w.2) ++
        .call call.dst call.label call.args :: rest) := by
  simp only [callSyntax?, hf, Bind.bind, Option.bind, ← hb, hblk, ← ht] at h
  split at h
  next dst lbl args rest hstmts =>
    cases h
    contradiction
  next ptr base rest hstmts =>
    cases hs : storesCall? rest with
    | none => simp [hs] at h
    | some parsed =>
      obtain ⟨stores, c⟩ := parsed
      simp only [hs, Pure.pure, Option.some.injEq] at h
      subst call
      have heq : pack = ⟨ptr, base, stores⟩ := (Option.some.inj hp).symm
      subst pack
      obtain ⟨_, tail, hr⟩ := storesCall_shape hs
      exact ⟨tail, by simpa only [hr] using hstmts⟩
  next => contradiction

/-- Materializing the pack pointer cannot change any source word in the store list. -/
theorem pack_values_stable (st : IRState) (ptr : VReg) (v : UInt64)
    (stores : List (Int16 × VReg)) (h : ∀ w ∈ stores, w.2 ≠ ptr) :
    stores.map (fun w => (w.1, (st.setVReg ptr v).vregs w.2)) =
      stores.map (fun w => (w.1, st.vregs w.2)) := by
  apply List.map_congr_left
  intro w hw
  simp [IRState.setVReg, h w hw]

/-- Execute address materialization and all stores before the actual helper call. -/
theorem packPrefix_run (p : Program) (ic : IRCursor) (pack : Pack) (call : CallSyntax)
    (rest : List Stmt)
    (ht : ic.stmts = .stackAddr pack.ptr pack.base ::
      (pack.stores.map (fun w => .storeStack .b8 w.1 w.2) ++
        .call call.dst call.label call.args :: rest))
    (hn : ∀ w ∈ pack.stores, w.2 ≠ pack.ptr) :
    IRSegs p ic { ic with
      stmts := .call call.dst call.label call.args :: rest
      st := (ic.st.setVReg pack.ptr (ic.st.stackPtr + signExt16 pack.base)).setMem
        (packMemory ic.st.mem ic.st.stackPtr (pack.stores.map (fun w => (w.1, ic.st.vregs w.2)))) } := by
  let ci : IRCursor := { ic with
    stmts := pack.stores.map (fun w => .storeStack .b8 w.1 w.2) ++
      .call call.dst call.label call.args :: rest
    st := ic.st.setVReg pack.ptr (ic.st.stackPtr + signExt16 pack.base) }
  refine .step (.plain ht rfl rfl) ?_
  have hs := stackStores_run p ci pack.stores (.call call.dst call.label call.args :: rest) rfl
  simpa only [ci, IRState.setVReg_mem, IRState.setVReg_stackPtr,
    pack_values_stable _ _ _ _ hn] using hs

/-- Classification of an individual call site. Failure is distinct from scalar mode. -/
def siteMode? (ctx : LowerCtx) (n : LowerNode) : Option Mode := do
  let call ← callSyntax? ctx n
  match n.rule, n.succs with
  | .helperCall, [_, _] | .argPack, [_, _] => pure none
  | .helperCall, [_, _, _] | .argPack, [_, _, _] => do
    let (_, _, unitOK, unitCtor, boolOK, anyUnit) ← fallibleArms? ctx n
    let f ← findHelper? ctx.target.helpers.toList call.label
    let out ← f.params.toList.getLast?
    let extra := match call.pack with
      | none => 0
      | some p => p.stores.length
    pure (some ⟨out, extra, unitOK, unitCtor, boolOK, anyUnit⟩)
  | _, _ => none

/-- Only call-rule nodes select the convention, even when other nodes share their IR location. -/
def classification? (ctx : LowerCtx) (label : String) : Option Mode := do
  let sites := ctx.cert.nodes.toList.filter (fun n =>
    (n.rule == .helperCall || n.rule == .argPack) &&
      match callSyntax? ctx n with
      | some c => c.label == label
      | none => false)
  let first :: rest := sites | pure none
  let m ← siteMode? ctx first
  if rest.all (fun n => siteMode? ctx n == some m) then pure m else none

/-- Entry functions have scalar mode. Inconsistent helper classifications are rejected separately. -/
def modeOf (ctx : LowerCtx) (label : Option String) : Mode :=
  label.bind (fun l => (classification? ctx l).getD none)

/-- Precomputed per-helper calling-convention classification table (kernel-reducible). -/
abbrev ModeTable := List (String × Option Mode)

private def updateModeEntry (label : String) (sm : Option Mode) : ModeTable → ModeTable
  | [] => [(label, sm)]
  | (k, cur) :: rest =>
    if k == label then
      let next := match cur with
        | some m => if sm == some m then some m else none
        | none => none
      (k, next) :: rest
    else (k, cur) :: updateModeEntry label sm rest

/-- Single-node update for building `ModeTable` in one linear pass over certificate nodes. -/
def modeTableStep (ctx : LowerCtx) (acc : ModeTable) (n : LowerNode) : ModeTable :=
  if n.rule == .helperCall || n.rule == .argPack then
    match callSyntax? ctx n with
    | some c => updateModeEntry c.label (siteMode? ctx n) acc
    | none => acc
  else acc

/-- Build the per-helper mode classification table in one linear pass. -/
def buildModeTable (ctx : LowerCtx) : ModeTable :=
  ctx.cert.nodes.toList.foldl (modeTableStep ctx) []

/-- Look up a helper's calling-convention classification in a precomputed `ModeTable`. -/
def classificationWith (mt : ModeTable) (label : String) : Option Mode :=
  (mt.lookup label).getD (some none)

/-- Look up an optional helper label's calling-convention mode in a precomputed `ModeTable`. -/
def modeOfWith (mt : ModeTable) (label : Option String) : Mode :=
  label.bind (fun l => (classificationWith mt l).getD none)

private def siteMatch (ctx : LowerCtx) (label : String) (n : LowerNode) : Bool :=
  (n.rule == .helperCall || n.rule == .argPack) &&
    match callSyntax? ctx n with
    | some c => c.label == label
    | none => false

private def classifySites (ctx : LowerCtx) : List LowerNode → Option (Option Mode)
  | [] => none
  | first :: rest =>
    some (do
      let m ← siteMode? ctx first
      if rest.all (fun n => siteMode? ctx n == some m) then pure m else none)

private def combineSite (cur : Option (Option Mode)) (sm : Option Mode) : Option (Option Mode) :=
  match cur with
  | none => some sm
  | some (some m) => if sm == some m then some (some m) else some none
  | some none => some none

private theorem classifySites_append_singleton (ctx : LowerCtx)
    (sites : List LowerNode) (n : LowerNode) :
    classifySites ctx (sites ++ [n]) =
      combineSite (classifySites ctx sites) (siteMode? ctx n) := by
  cases sites with
  | nil =>
    cases hsm : siteMode? ctx n with
    | none => simp [classifySites, combineSite, hsm]
    | some m => simp [classifySites, combineSite, hsm]
  | cons first rest =>
    simp only [List.cons_append, classifySites, Bind.bind, Option.bind]
    cases hf : siteMode? ctx first with
    | none => simp [combineSite]
    | some m =>
      cases hall : rest.all (fun x => siteMode? ctx x == some m) with
      | false =>
        simp [combineSite, List.all_append, hall]
      | true =>
        cases hsm : (siteMode? ctx n == some m) with
        | true => simp [combineSite, List.all_append, hall, hsm]
        | false => simp [combineSite, List.all_append, hall, hsm]

private theorem updateModeEntry_lookup_self (label : String) (sm : Option Mode) (acc : ModeTable) :
    (updateModeEntry label sm acc).lookup label = combineSite (acc.lookup label) sm := by
  induction acc with
  | nil =>
    simp [updateModeEntry, List.lookup, combineSite]
  | cons hd rest ih =>
    rcases hd with ⟨k, cur⟩
    unfold updateModeEntry
    by_cases hkl : k = label
    · subst hkl
      simp only [beq_self_eq_true, ↓reduceIte, List.lookup]
      cases cur with
      | none => simp [combineSite]
      | some m =>
        cases hsm : (sm == some m) with
        | true => simp [combineSite, hsm]
        | false => simp [combineSite, hsm]
    · have hkl' : (k == label) = false := beq_false_of_ne hkl
      have hlk' : (label == k) = false := beq_false_of_ne (Ne.symm hkl)
      simp only [hkl', Bool.false_eq_true, ↓reduceIte, List.lookup, hlk']
      exact ih

private theorem updateModeEntry_lookup_ne (l label : String) (sm : Option Mode)
    (h : l ≠ label) (acc : ModeTable) :
    (updateModeEntry l sm acc).lookup label = acc.lookup label := by
  induction acc with
  | nil =>
    have hne : (label == l) = false := beq_false_of_ne (Ne.symm h)
    simp [updateModeEntry, List.lookup, hne]
  | cons hd rest ih =>
    rcases hd with ⟨k, cur⟩
    unfold updateModeEntry
    by_cases hkl : k = l
    · subst hkl
      have hne : (label == k) = false := beq_false_of_ne (Ne.symm h)
      simp [List.lookup, hne]
    · have hkl' : (k == l) = false := beq_false_of_ne hkl
      simp only [hkl', Bool.false_eq_true, ↓reduceIte, List.lookup]
      by_cases hlb : label = k
      · subst hlb
        simp
      · have hlb' : (label == k) = false := beq_false_of_ne hlb
        simp only [hlb']
        exact ih

private theorem modeTableStep_lookup (ctx : LowerCtx) (acc : ModeTable)
    (n : LowerNode) (label : String) :
    (modeTableStep ctx acc n).lookup label =
      if siteMatch ctx label n then combineSite (acc.lookup label) (siteMode? ctx n)
      else acc.lookup label := by
  unfold modeTableStep siteMatch
  cases hrule : (n.rule == .helperCall || n.rule == .argPack) with
  | false => simp
  | true =>
    simp only [↓reduceIte, Bool.true_and]
    cases hcall : callSyntax? ctx n with
    | none => simp
    | some c =>
      simp only []
      by_cases hl : c.label = label
      · subst hl
        simp [updateModeEntry_lookup_self]
      · have heq : (c.label == label) = false := beq_false_of_ne hl
        simp [heq, updateModeEntry_lookup_ne c.label label _ hl]

private theorem foldl_modeTableStep_lookup (ctx : LowerCtx) (label : String)
    (ns : List LowerNode) :
    ∀ (acc : ModeTable) (prev : List LowerNode),
      acc.lookup label = classifySites ctx (prev.filter (siteMatch ctx label)) →
      (ns.foldl (modeTableStep ctx) acc).lookup label =
        classifySites ctx ((prev ++ ns).filter (siteMatch ctx label)) := by
  induction ns with
  | nil =>
    intro acc prev hacc
    simpa using hacc
  | cons n rest ih =>
    intro acc prev hacc
    simp only [List.foldl_cons]
    have hstep : (modeTableStep ctx acc n).lookup label =
        classifySites ctx ((prev ++ [n]).filter (siteMatch ctx label)) := by
      rw [modeTableStep_lookup, hacc, List.filter_append]
      cases hm : siteMatch ctx label n with
      | false =>
        simp [hm]
      | true =>
        simp [hm, classifySites_append_singleton]
    have hres := ih (modeTableStep ctx acc n) (prev ++ [n]) hstep
    simpa [List.append_assoc] using hres

theorem classificationWith_buildModeTable (ctx : LowerCtx) (label : String) :
    classificationWith (buildModeTable ctx) label = classification? ctx label := by
  unfold classificationWith buildModeTable classification?
  have hfold := foldl_modeTableStep_lookup ctx label ctx.cert.nodes.toList [] [] (by
    simp [classifySites])
  rw [hfold, List.nil_append]
  change (classifySites ctx (ctx.cert.nodes.toList.filter (siteMatch ctx label))).getD (some none) = _
  cases hf : ctx.cert.nodes.toList.filter (siteMatch ctx label) with
  | nil =>
    have hf' : ctx.cert.nodes.toList.filter (fun n =>
        (n.rule == .helperCall || n.rule == .argPack) &&
          match callSyntax? ctx n with
          | some c => c.label == label
          | none => false) = [] := hf
    simp [classifySites, hf']
  | cons first rest =>
    have hf' : ctx.cert.nodes.toList.filter (fun n =>
        (n.rule == .helperCall || n.rule == .argPack) &&
          match callSyntax? ctx n with
          | some c => c.label == label
          | none => false) = first :: rest := hf
    simp [classifySites, hf']

theorem modeOfWith_buildModeTable (ctx : LowerCtx) (label : Option String) :
    modeOfWith (buildModeTable ctx) label = modeOf ctx label := by
  unfold modeOfWith modeOf
  cases label with
  | none => rfl
  | some l => simp [classificationWith_buildModeTable]

/-- Relative output-word displacement, with no implicit signed conversion. -/
def resultOffset (sg : Sig) (error : Bool) : Int :=
  Int.ofNat (8 * sg.extra) + if error then 8 else 0

/-- An ordinary rule must retain the current helper's hidden output-pointer register. -/
def stable (m : Mode) (a b : IRState) : Prop :=
  ∀ sg, m = some sg → a.vregs sg.out = b.vregs sg.out

theorem stable_refl (m : Mode) (st : IRState) : stable m st st :=
  fun _ _ => rfl

theorem stable_trans {m : Mode} {a b c : IRState}
    (hab : stable m a b) (hbc : stable m b c) : stable m a c :=
  fun sg h => (hab sg h).trans (hbc sg h)

/-- The nonrecursive premises of the legacy scalar waiting-frame relation. -/
def ScalarWait (ctx : LowerCtx) (x : Input) (dst : MonoVar) (body : MonoCode) (e : MonoEnv)
    (fr : CallFrameRel) (c : IRCursor) (depth : Nat) : Prop :=
  ∃ lbl args rest s,
    c.stmts = .call fr.dst? lbl args :: rest ∧ ctx.cert.nodes[fr.retNode]? = some s ∧
    s.srcCode = body ∧ s.irLoc.func? ctx.target = some c.func ∧ s.irLoc.blockId = c.bid ∧
    (∃ blk, findBlock? c.func.blocks.toList c.bid = some blk ∧
      rest = blk.stmts.toList.drop s.irLoc.stmtIdx) ∧
    c.st.stackPtr = x.initStackSp + UInt64.ofNat (4096 * depth) ∧
    c.st.rodataBytes = ctx.target.rodata ∧
    (∀ p ∈ s.varMap, p.1 ≠ dst → ∃ v, e.vars p.1 = some v ∧ p.2.Matches c.st v) ∧
    JpEnvRel ctx s.jpMap e.jps c.st ∧
    (∀ d, s.callDepth? = some d → depth = d) ∧
    (∀ p ∈ s.varMap, p.1 = dst → ∃ r, fr.dst? = some r ∧ p.2 = .reg r) ∧
    (∀ r, fr.dst? = some r →
      (∀ p ∈ s.varMap, p.1 ≠ dst → avoids r p.2 = true) ∧ jpProtected ctx r s.jpMap)

/-- Saved source facts and protection against the return tag and selected reload destination. -/
def ResumeWait (ctx : LowerCtx) (dst : MonoVar) (body : MonoCode) (e : MonoEnv)
    (caller : IRCursor) (depth : Nat) (parent : Option String)
    (tag : VReg) (payload : Option VReg) (rep : VarRep) (s : LowerNode) : Prop :=
  s.srcCode = body ∧ s.irLoc.helperLabel? = parent ∧
    s.irLoc.func? ctx.target = some caller.func ∧
    (∀ d, s.callDepth? = some d → depth = d) ∧
    (dst, rep) ∈ s.varMap ∧
    (∀ p ∈ s.varMap, p.1 = dst → p.2 = rep) ∧
    (∀ p ∈ s.varMap, p.1 ≠ dst → ∃ v, e.vars p.1 = some v ∧ p.2.Matches caller.st v) ∧
    JpEnvRel ctx s.jpMap e.jps caller.st ∧
    (∀ r ∈ tag :: payload.toList,
      (∀ p ∈ s.varMap, p.1 ≠ dst → avoids r p.2 = true) ∧ jpProtected ctx r s.jpMap) ∧
    (∀ sg, modeOf ctx parent = some sg → sg.out ∉ tag :: payload.toList)

/-- Runtime and finite syntax evidence for the caller-owned return pair, exposing its nodes.
    This relation contains no execution or simulation conclusion. -/
def FallibleWaitFor (ctx : LowerCtx) (x : Input) (dst : MonoVar) (body : MonoCode) (e : MonoEnv)
    (fr : CallFrameRel) (c : IRCursor) (depth : Nat) (parent : Option String) (sg : Sig)
    (errNode : Nat) (ok err : LowerNode) : Prop :=
  ∃ (lbl : String) (args : Array VReg) (rest : List Stmt) (tag ptr : VReg)
      (base okOff errOff : Int16)
      (blk okBlk errBlk : Block) (okPayload : Option VReg) (errPayload : VReg),
    c.stmts = .call (some tag) lbl args :: rest ∧ fr.dst? = some tag ∧
    args.toList.getLast? = some ptr ∧ c.st.vregs ptr = c.st.stackPtr + signExt16 base ∧
    classification? ctx lbl = some (some sg) ∧
    c.st.stackPtr = x.initStackSp + UInt64.ofNat (4096 * depth) ∧
    c.st.rodataBytes = ctx.target.rodata ∧
    (IRLoc.mk parent c.bid 0).func? ctx.target = some c.func ∧
    ctx.cert.nodes[fr.retNode]? = some ok ∧ ctx.cert.nodes[errNode]? = some err ∧
    findBlock? c.func.blocks.toList c.bid = some blk ∧ rest = [] ∧
    blk.term = .brCmpImm .eq tag 0 ok.irLoc.blockId #[] err.irLoc.blockId #[] ∧
    findBlock? c.func.blocks.toList ok.irLoc.blockId = some okBlk ∧
    findBlock? c.func.blocks.toList err.irLoc.blockId = some errBlk ∧
    okBlk.params = #[] ∧ errBlk.params = #[] ∧
    okOff.toInt = base.toInt + resultOffset sg false ∧
    errOff.toInt = base.toInt + resultOffset sg true ∧
    exactOffset (resultOffset sg false) = true ∧ exactOffset (resultOffset sg true) = true ∧
    slotInFrame c.func okOff ∧ slotInFrame c.func errOff ∧ separated okOff errOff ∧
    PrivateWord x c.st.stackPtr okOff ∧ PrivateWord x c.st.stackPtr errOff ∧
    (if sg.unitOK then
      okPayload = none ∧ ok.irLoc.stmtIdx = 0 ∧
      ResumeWait ctx dst body e c depth parent tag none (.ctorTag 0 [sg.unitPayload, .erased]) ok
    else ∃ r, okPayload = some r ∧ okBlk.stmts.toList.head? = some (.loadStack .b8 r okOff) ∧
      ok.irLoc.stmtIdx = 1 ∧
      ResumeWait ctx dst body e c depth parent tag (some r)
        (.ctorTag 0 [sg.okPayloadRep r, .erased]) ok) ∧
    errBlk.stmts.toList.head? = some (.loadStack .b8 errPayload errOff) ∧ err.irLoc.stmtIdx = 1 ∧
    ResumeWait ctx dst body e c depth parent tag (some errPayload)
      (.ctorTag 1 [.reg errPayload, .erased]) err

/-- Existential form of `FallibleWaitFor` for legacy hardware frames. -/
def FallibleWait (ctx : LowerCtx) (x : Input) (dst : MonoVar) (body : MonoCode) (e : MonoEnv)
    (fr : CallFrameRel) (c : IRCursor) (depth : Nat) (parent : Option String) (sg : Sig) : Prop :=
  ∃ errNode ok err, FallibleWaitFor ctx x dst body e fr c depth parent sg errNode ok err

/-- Additional return protocol indexed by the existing structural call-frame record. -/
def Wait (ctx : LowerCtx) (x : Input) (srcFrame : MonoFrame) (fr : CallFrameRel)
    (caller : IRCursor) (depth : Nat) (parent : Option String) (mode : Mode) : Prop :=
  match srcFrame, mode with
  | .call dst body e, none =>
    ScalarWait ctx x dst body e fr caller depth ∧
      (IRLoc.mk parent caller.bid 0).func? ctx.target = some caller.func ∧
      (∀ sg r, modeOf ctx parent = some sg → fr.dst? = some r → sg.out ≠ r)
  | .call dst body e, some sg => FallibleWait ctx x dst body e fr caller depth parent sg

/-- ABI-aware source frames, sharing the legacy structural stack index. -/
inductive Frames (ctx : LowerCtx) (x : Input) :
    Mode → IRState → MonoKont → List CallFrameRel → List IRCursor → Prop
  | nil {st} : Frames ctx x none st [] [] []
  | cons {m st dst body e k fr ks c cs parent} :
      Wait ctx x (.call dst body e) fr c ks.length parent m →
      (∀ sg, m = some sg → ∃ ptr,
        c.stmts.head?.bind (fun s => match s with
          | .call _ _ args => args.toList.getLast?
          | _ => none) = some ptr ∧
        st.vregs sg.out = c.st.vregs ptr) →
      Frames ctx x (modeOf ctx parent) c.st k ks cs →
      Frames ctx x m st (.call dst body e :: k) (fr :: ks) (c :: cs)

/-- The ABI protocol keeps source continuation depth equal to the structural frame depth. -/
theorem Frames.length {ctx x m st k ks cs} (h : Frames ctx x m st k ks cs) :
    k.length = ks.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => exact congrArg Nat.succ ih

/-- ABI continuation protocol exported through the generalized certificate interface. -/
def abiK : KontSpec :=
  fun ctx n x ic => Frames ctx x (modeOf ctx n.irLoc.helperLabel?) ic.st

/-- ABI frames supply their own continuation protocol, independently of `n.kont`.
    Scalar rules continue to use `PlainK`, which preserves the node's `KontMode`. -/
abbrev ABIK : KontSpec := abiK

theorem abi_empty : EmptyOK abiK := by
  intro ctx n x ic ks cs hk
  unfold abiK at hk
  generalize modeOf ctx n.irLoc.helperLabel? = m at hk
  cases hk
  exact ⟨rfl, rfl⟩

/-- A local rule can transport the protocol by preserving its hidden output register. -/
theorem Frames.transport {ctx x m st st' k ks cs}
    (h : Frames ctx x m st k ks cs) (hs : stable m st st') :
    Frames ctx x m st' k ks cs := by
  cases h with
  | nil => exact .nil
  | cons hw hp hk =>
    apply Frames.cons hw ?_ hk
    intro sg hm
    obtain ⟨ptr, hptr, hv⟩ := hp sg hm
    exact ⟨ptr, hptr, (hs sg hm).symm.trans hv⟩

/-- Bytes reserved by a call-site prefix and its optional output pair. -/
def bufferOffsets (call : CallSyntax) (mode : Mode) : List Int16 :=
  match call.pack with
  | none => []
  | some p => p.stores.map Prod.fst ++ match mode with
    | none => []
    | some sg => [Int16.ofInt (p.base.toInt + resultOffset sg false),
        Int16.ofInt (p.base.toInt + resultOffset sg true)]

/-- Caller buffers and callee initialization words are both explicit scratch reservations. -/
def reservedOffsets (call : CallSyntax) (mode : Mode) : List Int16 :=
  bufferOffsets call mode ++ call.zeros

/-- Finite buffer checks precede using signed machine displacements in the invariant. -/
def bufferSafe (ctx : LowerCtx) (n : LowerNode) (call : CallSyntax) (mode : Mode) : Bool :=
  match n.irLoc.func? ctx.target, call.pack with
  | some f, some p =>
    decide (p.base.toInt % 8 = 0) &&
    (p.stores.zipIdx).all (fun (slot, i) =>
      decide (slot.1.toInt = p.base.toInt + Int.ofNat (8 * i))) &&
    (bufferOffsets call mode).all (fun off => decide (slotInFrame f off)) &&
    (match mode with
    | none => true
    | some sg => exactOffset (p.base.toInt + resultOffset sg false) &&
        exactOffset (p.base.toInt + resultOffset sg true))
  | some _, none => true
  | _, _ => false

/-- Only compiler-reserved buffers at the current source code and hardware continuation depth are private. -/
def ABIScratch (ctx : LowerCtx) (x : Input) (ms : MonoState) : Prop :=
  ∀ code env k mc, ms = .running code env k mc →
    ∀ n ∈ ctx.cert.nodes.toList, n.srcCode = code →
      ∀ depth, (∀ d, n.callDepth? = some d → depth = d) → depth ≤ k.length →
        ∀ call m, callSyntax? ctx n = some call → siteMode? ctx n = some m →
          bufferSafe ctx n call m = true → ∀ off ∈ reservedOffsets call m,
            PrivateWord x (x.initStackSp + UInt64.ofNat (4096 * depth)) off

/-- A listed call node can use exactly the private words covered by the source invariant. -/
theorem scratch_at_node {ctx : LowerCtx} {x : Input} {n : LowerNode}
    {env : MonoEnv} {k : MonoKont} {mc : MonoMach} {ks : List CallFrameRel} {sp : UInt64}
    {call : CallSyntax} {m : Mode}
    (hs : ABIScratch ctx x (.running n.srcCode env k mc)) (hn : n ∈ ctx.cert.nodes.toList)
    (hd : ∀ d, n.callDepth? = some d → ks.length = d) (hk : ks.length ≤ k.length)
    (hsp : sp = x.initStackSp + UInt64.ofNat (4096 * ks.length))
    (hc : callSyntax? ctx n = some call) (hm : siteMode? ctx n = some m)
    (hb : bufferSafe ctx n call m = true) :
    ∀ off ∈ reservedOffsets call m, PrivateWord x sp off := by
  rw [hsp]
  exact hs n.srcCode env k mc rfl n hn rfl ks.length hd hk call m hc hm hb

abbrev ABISim (ctx : LowerCtx) (n : LowerNode) :=
  NodeSimulationWith ABIK (ABIScratch ctx) ctx n

/-- Definitional compatibility of the legacy invariant-aware interface. -/
theorem plain_simulation (ctx : LowerCtx) (n : LowerNode) (P : Input → MonoState → Prop) :
    NodeSimulationWith PlainK P ctx n = NodeSimulationFor P ctx n := rfl

theorem plain_entry (ctx : LowerCtx) : EntryRelWith PlainK ctx = EntryRel ctx := rfl

/-- Validate the exact consecutive load prologue emitted for an argument pack. -/
def unpackPrefix? (ptr : VReg) : Nat → Nat → List Stmt → Option (List VReg)
  | 0, _, _ => some []
  | count + 1, offset, .load .b8 dst base off :: rest => do
    if base ≠ ptr ∨ dst = ptr ∨ off.toInt ≠ Int.ofNat (8 * offset) then none else do
      let regs ← unpackPrefix? ptr count (offset + 1) rest
      pure (dst :: regs)
  | _, _, _ => none

/-- The unpack parser consumes exactly one load per destination. -/
theorem unpackPrefix_length {ptr : VReg} {count offset : Nat} {stmts : List Stmt} {regs : List VReg}
    (h : unpackPrefix? ptr count offset stmts = some regs) : regs.length = count := by
  induction count generalizing offset stmts regs with
  | zero =>
    cases h
    rfl
  | succ count ih =>
    cases stmts with
    | nil => contradiction
    | cons stmt stmts =>
      cases stmt
      all_goals try contradiction
      case load size dst base off =>
        cases size
        all_goals try contradiction
        case b8 =>
          simp only [unpackPrefix?] at h
          split at h
          next => contradiction
          next =>
            cases hp : unpackPrefix? ptr count (offset + 1) stmts with
            | none => simp [hp] at h
            | some tail =>
              simp only [hp, Bind.bind, Option.bind, Pure.pure, Option.some.injEq] at h
              subst regs
              simp only [List.length_cons, ih hp]

/-- Execute a validated load prologue from independent full-width memory reads. -/
theorem unpackPrefix_run (p : Program) (ic : IRCursor) (ptr : VReg) (count offset : Nat)
    (regs : List VReg) (values : List UInt64)
    (hp : unpackPrefix? ptr count offset ic.stmts = some regs)
    (hlen : values.length = count)
    (hr : ∀ i (hi : i < values.length), ∀ off : Int16,
      off.toInt = Int.ofNat (8 * (offset + i)) →
      loadBytes ic.st.mem (ic.st.vregs ptr + signExt16 off) .b8 = values[i]'hi) :
    IRSegs p ic { ic with
      stmts := ic.stmts.drop count
      st := bindParallelVals ic.st (regs.zip values) } := by
  induction count generalizing ic offset regs values with
  | zero =>
    have hv : values = [] := List.eq_nil_of_length_eq_zero hlen
    subst values
    cases hp
    exact .refl _
  | succ count ih =>
    cases hstmts : ic.stmts with
    | nil => simp [hstmts, unpackPrefix?] at hp
    | cons stmt rest =>
      cases stmt
      all_goals try
        solve
        | simp [hstmts, unpackPrefix?] at hp
      case load size dst base off =>
        cases size
        all_goals try
          solve
          | simp [hstmts, unpackPrefix?] at hp
        case b8 =>
          simp only [hstmts, unpackPrefix?] at hp
          split at hp
          next => contradiction
          next hc =>
            have hc' : base = ptr ∧ dst ≠ ptr ∧ off.toInt = Int.ofNat (8 * offset) := by
              simpa only [not_or, ne_eq, Decidable.not_not] using hc
            obtain ⟨hbase, hdst, hoff⟩ := hc'
            subst base
            cases values with
            | nil => simp at hlen
            | cons v values =>
              have hread : loadBytes ic.st.mem (ic.st.vregs ptr + signExt16 off) .b8 = v := by
                exact hr 0 (by simp) off (by simpa using hoff)
              cases ht : unpackPrefix? ptr count (offset + 1) rest with
              | none => simp [ht] at hp
              | some tail =>
                simp only [ht, Bind.bind, Option.bind, Pure.pure, Option.some.injEq] at hp
                subst regs
                let ci : IRCursor := { ic with stmts := rest, st := ic.st.setVReg dst v }
                have hs : IRStep p ic ci := by
                  apply IRStep.plain hstmts rfl
                  simp only [evalIRStmt, hread]
                have hvlen : values.length = count := Nat.succ.inj hlen
                have htail : ∀ i (hi : i < values.length), ∀ rel : Int16,
                    rel.toInt = Int.ofNat (8 * (offset + 1 + i)) →
                    loadBytes ci.st.mem (ci.st.vregs ptr + signExt16 rel) .b8 = values[i]'hi := by
                  intro i hi rel heq
                  have heq' : rel.toInt = Int.ofNat (8 * (offset + (i + 1))) := by
                    simpa only [Nat.add_assoc, Nat.add_comm 1 i] using heq
                  have hval := hr (i + 1) (by simpa using hi) rel heq'
                  simpa [ci, IRState.setVReg, Ne.symm hdst] using hval
                have hs' := ih ci (offset + 1) tail values ht hvlen htail
                refine .step hs ?_
                simpa only [ci, List.zip_cons_cons, bindParallelVals, hstmts,
                  List.drop_succ_cons] using hs'

/-- Run the callee loads against all the separated words materialized by its caller. -/
theorem unpackLoads_run (p : Program) (ic : IRCursor) (ptr : VReg) (base : Int16)
    (mem : UInt64 → UInt8) (sp : UInt64) (words : List (Int16 × UInt64)) (regs : List VReg)
    (hp : unpackPrefix? ptr words.length 0 ic.stmts = some regs)
    (hm : ic.st.mem = packMemory mem sp words)
    (hv : ic.st.vregs ptr = sp + signExt16 base)
    (hs : words.Pairwise (fun a b => separated a.1 b.1))
    (ho : ∀ i (hi : i < words.length),
      (words[i]'hi).1.toInt = base.toInt + Int.ofNat (8 * i)) :
    IRSegs p ic { ic with
      stmts := ic.stmts.drop words.length
      st := bindParallelVals ic.st (regs.zip (words.map Prod.snd)) } := by
  apply unpackPrefix_run p ic ptr words.length 0 regs (words.map Prod.snd) hp (by simp)
  intro i hi off hoff
  have hi' : i < words.length := by simpa using hi
  have hadd : (words[i]'hi').1.toInt = base.toInt + off.toInt := by
    simpa only [Nat.zero_add, hoff] using ho i hi'
  rw [hm, hv, offset_add sp base off (words[i]'hi').1 hadd]
  simpa only [List.getElem_map] using
    packMemory_reads mem sp words hs (words[i]'hi') (List.getElem_mem hi')

private theorem bindParallelVals_append (st : IRState) (a b : List (VReg × UInt64)) :
    bindParallelVals st (a ++ b) = bindParallelVals (bindParallelVals st a) b := by
  induction a generalizing st with
  | nil => rfl
  | cons w a ih => exact ih (st.setVReg w.1 w.2)

/-- Shift a callee-frame displacement into the caller's frame without signed overflow. -/
theorem zeroShift_exact {f : Func} {off : Int16} (h : zeroSlot f off) :
    (Int16.ofInt (4096 + off.toInt)).toInt = 4096 + off.toInt := by
  have hb : 0 ≤ 4096 + off.toInt ∧ 4096 + off.toInt < 32768 := by
    obtain ⟨_, _, _, _⟩ := h
    omega
  rw [Int16.toInt_ofInt]
  change (4096 + off.toInt).bmod 65536 = _
  rw [Int.bmod_eq_emod, Int.emod_eq_of_lt hb.1 (by omega)]
  simp [show ¬ ((32768 : Int) ≤ 4096 + off.toInt) by omega]

/-- The frame shift agrees with modular machine addresses. -/
theorem zeroShift_addr (sp : UInt64) {f : Func} {off : Int16} (h : zeroSlot f off) :
    sp + signExt16 (Int16.ofInt (4096 + off.toInt)) = sp + 4096 + signExt16 off := by
  rw [signExt16_ofInt, zeroShift_exact h, UInt64.ofInt_add, signExt16_ofInt]
  exact (UInt64.add_assoc _ _ _).symm

/-- Zeroing a callee frame leaves every word in the caller frame intact. -/
theorem zeroState_preserves_caller (st : IRState) (f : Func) (offsets : List Int16) (sp : UInt64)
    (hsp : st.stackPtr = sp + 4096) (hp : ∀ off ∈ offsets, zeroSlot f off)
    (off : Int16) (ho : off.toInt + 8 ≤ 0) :
    loadBytes (zeroState st offsets).mem (sp + signExt16 off) .b8 =
      loadBytes st.mem (sp + signExt16 off) .b8 := by
  unfold zeroState
  change loadBytes (packMemory st.mem st.stackPtr (offsets.map (fun a => (a, 0)))) _ _ = _
  induction offsets generalizing st with
  | nil => rfl
  | cons a offsets ih =>
    rw [List.map_cons, packMemory]
    have ha := hp a List.mem_cons_self
    let shifted := Int16.ofInt (4096 + a.toInt)
    have he : sp + signExt16 shifted = st.stackPtr + signExt16 a := by
      rw [hsp]
      exact zeroShift_addr sp ha
    have hs : separated off shifted := by
      unfold separated shifted
      rw [zeroShift_exact ha]
      have hnonneg : 0 ≤ 4096 + a.toInt := by
        have hlo := ha.2.2.1
        omega
      omega
    have ht := ih (st.setMem (storeBytes st.mem (st.stackPtr + signExt16 a) .b8 0)) hsp
      (fun a ha => hp a (List.mem_cons_of_mem _ ha))
    simp only [IRState.setMem] at ht
    rw [ht, ← he]
    exact pack_store_preserves _ sp off shifted 0 hs

/-- Reachable scratch ownership includes every byte initialized in the new hardware frame. -/
theorem scratch_zero_words {ctx : LowerCtx} {call : CallSyntax} {f : Func} {blk : Block}
    {zeros : List Int16} {x : Input} {sp : UInt64} {m : Mode}
    (hf : findHelper? ctx.target.helpers.toList call.label = some f)
    (hb : findBlock? f.blocks.toList 0 = some blk)
    (hz : zeroPrefix? f blk.stmts.toList = some zeros)
    (hc : call.zeros = zeroReservations ctx call.label)
    (hp : ∀ off ∈ reservedOffsets call m, PrivateWord x sp off) :
    ∀ off ∈ zeros, PrivateWord x (sp + 4096) off := by
  intro off ho i hi
  have hs := (zeroPrefix_shape hz).2 off ho
  have hm : Int16.ofInt (4096 + off.toInt) ∈ call.zeros := by
    rw [hc]
    simp only [zeroReservations, hf, hb, hz, Bind.bind, Option.bind, Option.getD_some]
    exact List.mem_map.mpr ⟨off, ho, rfl⟩
  have hw := hp _ (List.mem_append_right _ hm) i hi
  rw [zeroShift_addr sp hs] at hw
  exact hw

/-- A checked prologue preserves the outside-memory relation and runs both prefixes in order. -/
theorem checkHelperPrefix_sound (p : Program) (ic : IRCursor) (zeros : List Int16)
    (ptr : VReg) (count : Nat) (regs : List VReg) (values : List UInt64) (x : Input)
    (sm : UInt64 → UInt8) (hz : zeroPrefix? ic.func ic.stmts = some zeros)
    (hu : unpackPrefix? ptr count 0 (ic.stmts.drop zeros.length) = some regs)
    (hlen : values.length = count)
    (hm : MemAgreeOutside x.privateRegion sm ic.st.mem)
    (hp : ∀ off ∈ zeros, PrivateWord x ic.st.stackPtr off)
    (hr : ∀ i (hi : i < values.length), ∀ off : Int16, off.toInt = Int.ofNat (8 * i) →
      loadBytes (zeroState ic.st zeros).mem (ic.st.vregs ptr + signExt16 off) .b8 = values[i]'hi) :
    IRSegs p ic { ic with
      stmts := ic.stmts.drop (zeros.length + count)
      st := bindParallelVals (zeroState ic.st zeros) (regs.zip values) } ∧
    MemAgreeOutside x.privateRegion sm
      (bindParallelVals (zeroState ic.st zeros) (regs.zip values)).mem := by
  constructor
  · have hzero := zeroPrefix_run p ic zeros hz
    have hload := unpackPrefix_run p (zeroCursor ic zeros) ptr count 0 regs values hu hlen
      (by simpa only [Nat.zero_add, zeroCursor, zeroPrefix_preserves_regs] using hr)
    exact hzero.trans (by simpa [zeroCursor, List.drop_drop] using hload)
  · simpa only [bindParallelVals_mem] using zeroPrefix_preserves_outside_private hm zeros hp

/-- The last ABI parameter receives the caller's last argument, including the hidden pointer. -/
theorem calleeInit_last (caller : IRCursor) (f : Func) (blk : Block) (args : Array VReg)
    (ptr arg : VReg) (hp : f.params.toList.getLast? = some ptr)
    (ha : args.toList.getLast? = some arg) (hlen : args.size = f.params.size) :
    (calleeInit caller f blk args).st.vregs ptr = caller.st.vregs arg := by
  obtain ⟨ps, hps⟩ := List.getLast?_eq_some_iff.mp hp
  obtain ⟨rs, hrs⟩ := List.getLast?_eq_some_iff.mp ha
  have heq : ps.length = rs.length := by
    have hpl := congrArg List.length hps
    have hrl := congrArg List.length hrs
    simp only [Array.length_toList, List.length_append, List.length_singleton] at hpl hrl
    omega
  simp only [calleeInit, initFuncIRState, hps, hrs, List.map_append, List.map_cons, List.map_nil]
  rw [List.zip_append (show ps.length = (rs.map caller.st.vregs).length by simpa using heq)]
  simp only [bindParallelVals_append, List.zip_cons_cons, List.zip_nil_left, bindParallelVals,
    IRState.setVReg_same]

/-- Execute the entire caller prefix, push the helper, and run its checked load prologue. -/
theorem packedCall_run (ctx : LowerCtx) (ic : IRCursor) (call : CallSyntax) (pack : Pack)
    (rest : List Stmt) (f : Func) (blk : Block) (zeros : List Int16)
    (ptr : VReg) (regs : List VReg) (cs : List IRCursor)
    (hz : zeroPrefix? f blk.stmts.toList = some zeros)
    (hslots : ∀ w ∈ pack.stores, w.1.toInt + 8 ≤ 0)
    (ht : ic.stmts = .stackAddr pack.ptr pack.base ::
      (pack.stores.map (fun w => .storeStack .b8 w.1 w.2) ++
        .call call.dst call.label call.args :: rest))
    (hn : ∀ w ∈ pack.stores, w.2 ≠ pack.ptr)
    (hf : findHelper? ctx.target.helpers.toList call.label = some f)
    (hb : findBlock? f.blocks.toList 0 = some blk)
    (hp : f.params.toList.getLast? = some ptr)
    (ha : call.args.toList.getLast? = some pack.ptr)
    (hlen : call.args.size = f.params.size)
    (hu : unpackPrefix? ptr pack.stores.length 0 (blk.stmts.toList.drop zeros.length) = some regs)
    (hs : pack.stores.Pairwise (fun a b => separated a.1 b.1))
    (ho : ∀ i (hi : i < pack.stores.length),
      (pack.stores[i]'hi).1.toInt = pack.base.toInt + Int.ofNat (8 * i)) :
    let caller : IRCursor := { ic with
      stmts := .call call.dst call.label call.args :: rest
      st := (ic.st.setVReg pack.ptr (ic.st.stackPtr + signExt16 pack.base)).setMem
        (packMemory ic.st.mem ic.st.stackPtr (pack.stores.map (fun w => (w.1, ic.st.vregs w.2)))) }
    let ci := calleeInit caller f blk call.args
    let ce : IRCursor := { ci with
      stmts := blk.stmts.toList.drop (zeros.length + pack.stores.length)
      st := bindParallelVals (zeroState ci.st zeros) (regs.zip (pack.stores.map (fun w => ic.st.vregs w.2))) }
    StackSegs ctx.target (ic :: cs) (ce :: caller :: cs) := by
  dsimp only
  let caller : IRCursor := { ic with
    stmts := .call call.dst call.label call.args :: rest
    st := (ic.st.setVReg pack.ptr (ic.st.stackPtr + signExt16 pack.base)).setMem
      (packMemory ic.st.mem ic.st.stackPtr (pack.stores.map (fun w => (w.1, ic.st.vregs w.2)))) }
  let ci := calleeInit caller f blk call.args
  have hv : ci.st.vregs ptr = ic.st.stackPtr + signExt16 pack.base := by
    rw [show ci = calleeInit caller f blk call.args from rfl,
      calleeInit_last caller f blk call.args ptr pack.ptr hp ha hlen]
    simp [caller, IRState.setVReg, IRState.setMem]
  have hzrun := zeroPrefix_run ctx.target ci zeros (by simpa [ci, calleeInit] using hz)
  have hl := unpackPrefix_run ctx.target (zeroCursor ci zeros) ptr pack.stores.length 0 regs
    (pack.stores.map (fun w => ic.st.vregs w.2)) hu (by simp) (by
      intro i hi off hoff
      have hi' : i < pack.stores.length := by simpa using hi
      have hslot := hslots (pack.stores[i]'hi') (List.getElem_mem hi')
      have he : (pack.stores[i]'hi').1.toInt = pack.base.toInt + off.toInt := by
        simpa only [Nat.zero_add, hoff] using ho i hi'
      rw [show (zeroCursor ci zeros).st.vregs ptr = ic.st.stackPtr + signExt16 pack.base from hv,
        offset_add _ _ _ _ he]
      change loadBytes (zeroState ci.st zeros).mem _ .b8 = _
      rw [zeroState_preserves_caller ci.st f zeros ic.st.stackPtr
        (by simp [ci, caller, calleeInit, initFuncIRState, IRState.setMem, IRState.setVReg])
        (zeroPrefix_shape hz).2 _ hslot]
      simpa only [ci, caller, calleeInit, initFuncIRState, IRState.setVReg_mem, IRState.setMem_mem,
        bindParallelVals_mem,
        List.getElem_map] using
        packMemory_reads ic.st.mem ic.st.stackPtr (pack.stores.map (fun w => (w.1, ic.st.vregs w.2)))
          (by simpa only [List.pairwise_map] using hs)
          _ (List.mem_map.mpr ⟨pack.stores[i]'hi', List.getElem_mem hi', rfl⟩))
  have hpre := packPrefix_run ctx.target ic pack call rest ht hn
  have hpush : StackSegs ctx.target (caller :: cs) (ci :: caller :: cs) :=
    .step (.push rfl hf (by simpa using hlen) hb) (.refl _)
  exact (StackSegs.of_segs hpre cs).trans (hpush.trans (by
    simpa only [List.length_map, List.map_map, Function.comp_def, zeroCursor, List.drop_drop, ci, calleeInit] using
      StackSegs.of_segs (hzrun.trans hl) (caller :: cs)))

/-- Check zero initialization before the optional argument-unpack prefix. -/
def checkPackedHelper (ctx : LowerCtx) (hb : HelperBinding) : Bool := Id.run do
  let some decl := findDecl ctx.source hb.declName | return false
  let some f := findHelper? ctx.target.helpers.toList hb.helperLabel | return false
  let some blk := findBlock? f.blocks.toList 0 | return false
  let some n := ctx.cert.nodes[hb.entryNode]? | return false
  let some zeros := zeroPrefix? f blk.stmts.toList | return false
  let extra := n.irLoc.stmtIdx - zeros.length
  let regs? := if extra = 0 then some [] else do
    let ptr ← f.params.toList.getLast?
    unpackPrefix? ptr extra 0 (blk.stmts.toList.drop zeros.length)
  let some regs := regs? | return false
  return decide (f.isEntry = false ∧ (extra = 0 ∨ f.params.size = 5) ∧
    n.irLoc = ⟨some hb.helperLabel, 0, zeros.length + extra⟩ ∧ n.srcCode = decl.body ∧
    (f.params.toList ++ regs).Nodup)

/-- Independent helper bindings certify both prefixes and the exact source-body cursor. -/
def PackedHelperValid (ctx : LowerCtx) (hb : HelperBinding) : Prop :=
  ∃ decl f blk n zeros regs,
    findDecl ctx.source hb.declName = some decl ∧
    findHelper? ctx.target.helpers.toList hb.helperLabel = some f ∧
    findBlock? f.blocks.toList 0 = some blk ∧ ctx.cert.nodes[hb.entryNode]? = some n ∧
    zeroPrefix? f blk.stmts.toList = some zeros ∧
    (if n.irLoc.stmtIdx - zeros.length = 0 then some [] else do
      let ptr ← f.params.toList.getLast?
      unpackPrefix? ptr (n.irLoc.stmtIdx - zeros.length) 0 (blk.stmts.toList.drop zeros.length)) = some regs ∧
    f.isEntry = false ∧ (n.irLoc.stmtIdx - zeros.length = 0 ∨ f.params.size = 5) ∧
    n.irLoc = ⟨some hb.helperLabel, 0, zeros.length + (n.irLoc.stmtIdx - zeros.length)⟩ ∧
    n.srcCode = decl.body ∧ (f.params.toList ++ regs).Nodup

theorem checkPackedHelper_sound (ctx : LowerCtx) (hb : HelperBinding)
    (h : checkPackedHelper ctx hb = true) : PackedHelperValid ctx hb := by
  unfold checkPackedHelper at h
  dsimp only [Id.run, Bind.bind, Pure.pure] at h
  split at h
  all_goals try contradiction
  rename_i decl hdecl
  split at h
  all_goals try contradiction
  rename_i f hf
  split at h
  all_goals try contradiction
  rename_i blk hblk
  split at h
  all_goals try contradiction
  rename_i n hn
  split at h
  all_goals try contradiction
  rename_i zeros hz
  split at h
  all_goals try contradiction
  rename_i regs hregs
  exact ⟨decl, f, blk, n, zeros, regs, hdecl, hf, hblk, hn, hz, hregs, of_decide_eq_true h⟩

/-- A syntactically reconstructed argument list and the callee's unpack destinations. -/
structure PackedArgs where
  call : CallSyntax
  mode : Mode
  sourceRegs : List VReg
  calleeRegs : List VReg

/-- Parse a packed call using exact source binding, signed offsets, and positional registers.
    This is finite syntax validation, without a per-node execution conclusion. -/
def packedArgs? (ctx : LowerCtx) (n : LowerNode) : Option PackedArgs := do
  let .letBind _ (.app fn args) _ := n.srcCode | none
  let call ← callSyntax? ctx n
  let some pack := call.pack | none
  let m ← siteMode? ctx n
  let jc :: _ := n.succs | none
  let decl ← findDecl ctx.source fn
  let hf ← findHelper? ctx.target.helpers.toList call.label
  let cb ← findBlock? hf.blocks.toList 0
  let c ← ctx.cert.nodes[jc]?
  let ptr ← hf.params.toList.getLast?
  let zeros ← zeroPrefix? hf cb.stmts.toList
  let regs ← unpackPrefix? ptr pack.stores.length 0 (cb.stmts.toList.drop zeros.length)
  let full := call.args.toList.take 4 ++ pack.stores.map Prod.snd
  let _reps ← argumentReps n.varMap args full
  let slots := totalPassSlots full.length m.isSome
  if n.rule ≠ .argPack ∨ slots ≤ 7 ∨ call.args.size ≠ 5 ∨
      call.args.toList.getLast? ≠ some pack.ptr ∨ hf.params.size ≠ 5 ∨
      hf.isEntry ≠ false ∨ decl.params.length ≠ args.length ∨
      c.srcCode ≠ decl.body ∨ c.irLoc ≠ ⟨some call.label, 0, zeros.length + pack.stores.length⟩ ∨
      ¬ (hf.params.toList ++ regs).Nodup then none else do
    if !(ctx.cert.helpers.toList.any (fun hb =>
        decide (hb.declName = fn ∧ hb.helperLabel = call.label ∧ hb.entryNode = jc))) ∨
        !(bufferSafe ctx n call m) then none else
      pure ⟨call, m, full, hf.params.toList.take 4 ++ regs⟩

/-- Generalized helper links preserve all the original non-helper graph checks. -/
def checkNodeLinksABI (ctx : LowerCtx) : Bool :=
  checkNodeLinks { ctx with cert := { ctx.cert with helpers := #[] } } &&
    ctx.cert.helpers.toList.all (checkPackedHelper ctx)

/-- ABI link checking retains ordinary entry, successor, join, location, and rodata checks. -/
theorem checkNodeLinksABI_graph (ctx : LowerCtx) (h : checkNodeLinksABI ctx = true) :
    NodeLinksValid { ctx with cert := { ctx.cert with helpers := #[] } } := by
  exact checkNodeLinks_sound _ (Bool.and_eq_true_iff.mp h).1

/-- Each original helper binding is checked independently of the non-helper graph checks. -/
theorem checkNodeLinksABI_helpers (ctx : LowerCtx) (h : checkNodeLinksABI ctx = true)
    (b : HelperBinding) (hb : b ∈ ctx.cert.helpers.toList) :
    checkHelper ctx b = true ∨ PackedHelperValid ctx b := by
  have hh := (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2) b hb
  exact Or.inr (checkPackedHelper_sound ctx b hh)

/-- Composition keeps the structural checker premise at the ABI-facing boundary. -/
theorem simulation_compose_abi (ctx : LowerCtx) (hLinks : checkNodeLinksABI ctx = true)
    (hEntry : EntryRelWith abiK ctx) (hSim : ∀ n ∈ ctx.cert.nodes.toList, ABISim ctx n) :
    ∀ x y, MonoHalts ctx.source ctx.rodata x y →
      (∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s → ABIScratch ctx x s) →
      ∃ z, IRHalts ctx.target x z ∧ ObsEq x y z := by
  have _hValid := checkNodeLinksABI_graph ctx hLinks
  exact simulation_compose_with abi_empty (ABIScratch ctx) ctx hEntry hSim

private theorem ctor_fields_sound {m : VarMap} {env : MonoEnv} {st : IRState}
    (hm : ∀ p ∈ m, ∃ v, env.vars p.1 = some v ∧ p.2.Matches st v)
    {args fs} (h : checkFields m args fs = true) :
    ∃ vs, evalAtoms env args = some vs ∧ VarRep.MatchesList st fs vs := by
  induction args generalizing fs with
  | nil =>
    cases fs
    · exact ⟨[], rfl, True.intro⟩
    · simp [checkFields] at h
  | cons a args ih =>
    cases fs with
    | nil => simp [checkFields] at h
    | cons r fs =>
      obtain ⟨ha, hs⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨v, hv, hr⟩ := value_sound hm (of_decide_eq_true ha)
      obtain ⟨vs, hvs, hrs⟩ := ih hs
      exact ⟨v :: vs, by simp [evalAtoms, hv, hvs], hr, hrs⟩

/-- The constructor case of layout lowering emits no instructions and preserves hidden output. -/
def checkLayoutABI (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .layout && match n.srcCode, n.succs with
  | .letBind dst (.ctor tag args) body, [j] =>
    match ctx.cert.nodes[j]? with
    | none => false
    | some s =>
      decide (s.srcCode = body ∧ s.irLoc = n.irLoc ∧
        (s.callDepth? = none ∨ s.callDepth? = n.callDepth?) ∧
        (∀ q ∈ s.jpMap, q ∈ n.jpMap) ∧ ∃ p ∈ s.varMap, p.1 = dst) &&
      VarMap.allMem n.varMap s.varMap (fun p kept =>
        if p.1 = dst then match p.2 with
          | .ctorTag t fs => tag == t && checkFields n.varMap args fs
          | _ => false
        else kept)
  | _, _ => false

/-- This direct lift uses unchanged IR state, rather than assuming arbitrary rules preserve ABI state. -/
theorem checkLayoutABI_sound (ctx : LowerCtx) (n : LowerNode)
    (h : checkLayoutABI ctx n = true) : ABISim ctx n := by
  simp only [checkLayoutABI, Bool.and_eq_true] at h
  obtain ⟨_, h⟩ := h
  split at h
  next dst tag args body j hcode hsucc =>
    split at h
    next => contradiction
    next s hn =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, VarMap.allMem_eq, List.all_eq_true] at h
      obtain ⟨⟨hbody, hloc, hdepth, hjps, _⟩, hvars⟩ := h
      intro ks x ms ic cs hrel _
      obtain ⟨code, env, k, mc, hms, hc, hk, hd, hf, hb, hblk,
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
          cases he : evalAtoms env args with
          | none => simp [evalRhs, he] at heval
          | some vs =>
            simp only [evalRhs, he, RhsOut.val.injEq] at heval
            obtain ⟨rfl, rfl⟩ := heval
            refine ⟨j, by simp [hsucc], s, ks, ic, cs, hn, .refl _, ?_⟩
            refine ⟨body, env.bind dst (.ctor tag vs), k, mc, rfl, hbody.symm,
              ?_, ?_, ?_, ?_, ?_, hm, hh, hsp, hro, ?_, ?_⟩
            · simpa only [abiK, hloc] using hk
            · intro d hs
              rcases hdepth with hz | hz
              · simp [hz] at hs
              · exact hd d (hz ▸ hs)
            · simpa only [hloc] using hf
            · simpa only [hloc] using hb
            · simpa only [hloc] using hblk
            · intro p hp
              have hpv := hvars p hp
              by_cases heq : p.1 = dst
              · simp only [heq, ↓reduceIte] at hpv
                refine ⟨.ctor tag vs, by simp [MonoEnv.bind, heq], ?_⟩
                cases hr : p.2 with
                | ctorTag t fs =>
                  simp only [hr, Bool.and_eq_true, beq_iff_eq] at hpv
                  obtain ⟨ht, hfs⟩ := hpv
                  obtain ⟨vs', hev, hmatch⟩ := ctor_fields_sound hv hfs
                  have hvseq := Option.some.inj (he.symm.trans hev)
                  subst vs'
                  exact ⟨ht.symm, hmatch⟩
                | reg | boolReg | constScalar | constNat | erased | unitAny | joinedStep | joinedPair |
                  joinedStruct => simp [hr] at hpv
              · simp only [heq, ↓reduceIte, decide_eq_true_eq] at hpv
                obtain ⟨v, hev, hmatch⟩ := hv p hpv
                exact ⟨v, by simpa [MonoEnv.bind, heq] using hev, hmatch⟩
            · exact jp_subset hjps hj
        | letCall heval =>
          simp only [evalRhs] at heval
          split at heval
          all_goals contradiction
  next => contradiction

/-- Finite caller facts retained by both tagged resume arms. -/
def resumeArmSafe (ctx : LowerCtx) (n s : LowerNode) (dst : MonoVar) (body : MonoCode)
    (tag : VReg) (payload : Option VReg) (rep : VarRep) : Prop :=
  s.srcCode = body ∧ s.irLoc.helperLabel? = n.irLoc.helperLabel? ∧
  (s.callDepth? = none ∨ s.callDepth? = n.callDepth?) ∧
  (dst, rep) ∈ s.varMap ∧
  (∀ p ∈ s.varMap, if p.1 = dst then p.2 = rep else p ∈ n.varMap) ∧
  s.jpMap = n.jpMap ∧
  (∀ r ∈ tag :: payload.toList,
    (∀ p ∈ s.varMap, p.1 ≠ dst → avoids r p.2 = true) ∧ jpProtected ctx r s.jpMap) ∧
  (∀ sg, modeOf ctx n.irLoc.helperLabel? = some sg → sg.out ∉ tag :: payload.toList)

instance (ctx : LowerCtx) (n s : LowerNode) (dst : MonoVar) (body : MonoCode)
    (tag : VReg) (payload : Option VReg) (rep : VarRep) :
    Decidable (resumeArmSafe ctx n s dst body tag payload rep) := by
  unfold resumeArmSafe
  infer_instance

/-- Validate the actual branch and both reloads, including all saved-value protections. -/
def checkFallibleResumes (ctx : LowerCtx) (n : LowerNode) (call : CallSyntax)
    (sg : Sig) : Bool := Id.run do
  let .letBind dst (.app _ _) body := n.srcCode | return false
  let [_, ji, je] := n.succs | return false
  let some ok := ctx.cert.nodes[ji]? | return false
  let some err := ctx.cert.nodes[je]? | return false
  let some f := n.irLoc.func? ctx.target | return false
  let some blk := findBlock? f.blocks.toList n.irLoc.blockId | return false
  let some okBlk := findBlock? f.blocks.toList ok.irLoc.blockId | return false
  let some errBlk := findBlock? f.blocks.toList err.irLoc.blockId | return false
  let some pack := call.pack | return false
  let some tag := call.dst | return false
  let some (.ctorTag 1 [.reg errReg, .erased]) := err.varMap.lookup? dst | return false
  let okOff := Int16.ofInt (pack.base.toInt + resultOffset sg false)
  let errOff := Int16.ofInt (pack.base.toInt + resultOffset sg true)
  let common := decide (blk.term = .brCmpImm .eq tag 0 ok.irLoc.blockId #[] err.irLoc.blockId #[] ∧
    blk.stmts.size = n.irLoc.stmtIdx + pack.stores.length + 2 ∧
    okBlk.params = #[] ∧ errBlk.params = #[] ∧
    errBlk.stmts.toList.head? = some (.loadStack .b8 errReg errOff) ∧
    err.irLoc.stmtIdx = 1 ∧
    resumeArmSafe ctx n err dst body tag (some errReg) (.ctorTag 1 [.reg errReg, .erased]))
  if sg.unitOK then
    return common && decide (ok.irLoc.stmtIdx = 0 ∧
      resumeArmSafe ctx n ok dst body tag none (.ctorTag 0 [sg.unitPayload, .erased]))
  else
    let okReg? : Option VReg := match ok.varMap.lookup? dst with
      | some (.ctorTag 0 [.reg r, .erased]) => if !sg.boolOK then some r else none
      | some (.ctorTag 0 [.boolReg r, .erased]) => if sg.boolOK then some r else none
      | _ => none
    let some okReg := okReg? | return false
    return common && decide (okBlk.stmts.toList.head? = some (.loadStack .b8 okReg okOff) ∧
      ok.irLoc.stmtIdx = 1 ∧
      resumeArmSafe ctx n ok dst body tag (some okReg)
        (.ctorTag 0 [sg.okPayloadRep okReg, .erased]))

/-- Reconstruct the positional call operands for the packed and standalone forms. -/
def callArgs? (ctx : LowerCtx) (n : LowerNode) (call : CallSyntax) (pack : Pack)
    (mode : Mode) (f : Func) : Option PackedArgs :=
  match n.rule, mode with
    | .argPack, _ => packedArgs? ctx n
    | .helperCall, some sg =>
      if pack.stores = [] ∧ call.args.toList.getLast? = some pack.ptr ∧
          f.params.toList.getLast? = some sg.out ∧ sg.extra = 0 ∧
          call.args.size = f.params.size ∧ call.args.size ≤ 7 then
        some ⟨call, mode, call.args.toList.dropLast, f.params.toList.dropLast⟩
      else none
    | _, _ => none

/-- Validate the continuation selected by the syntax-derived calling convention. -/
def callResumes (ctx : LowerCtx) (n s : LowerNode) (dst : MonoVar) (call : CallSyntax)
    (pack : Pack) (mode : Mode) (f : Func) : Bool :=
  match mode with
    | none => decide (resumeSafe ctx
        { n with irLoc := { n.irLoc with stmtIdx := n.irLoc.stmtIdx + pack.stores.length + 1 } }
        s dst call.dst) &&
        (match modeOf ctx n.irLoc.helperLabel?, call.dst with
          | some sg, some r => decide (sg.out ≠ r)
          | _, _ => true)
    | some sg => checkFallibleResumes ctx n call sg &&
      decide (sg.extra = pack.stores.length ∧ f.params.toList.getLast? = some sg.out) &&
      exactOffset (resultOffset sg false) && exactOffset (resultOffset sg true)

/-- One parser for packed scalar, packed tagged, and standalone tagged helper calls. -/
def checkedCall? (ctx : LowerCtx) (n : LowerNode) : Option PackedArgs := do
  let .letBind dst (.app fn args) _ := n.srcCode | none
  let call ← callSyntax? ctx n
  let some pack := call.pack | none
  let mode ← siteMode? ctx n
  let jc :: jr :: _ := n.succs | none
  let decl ← findDecl ctx.source fn
  let f ← findHelper? ctx.target.helpers.toList call.label
  let cb ← findBlock? f.blocks.toList 0
  let zeros ← zeroPrefix? f cb.stmts.toList
  let c ← ctx.cert.nodes[jc]?
  let s ← ctx.cert.nodes[jr]?
  let parsed ← callArgs? ctx n call pack mode f
  let rs ← argumentReps n.varMap args parsed.sourceRegs
  let sm ← bindReps [] decl.params rs
  let im ← bindReps [] parsed.calleeRegs (parsed.sourceRegs.map VarRep.reg)
  if parsed.call ≠ call ∨ parsed.mode ≠ mode ∨
      classification? ctx call.label ≠ some mode ∨ modeOf ctx c.irLoc.helperLabel? ≠ mode ∨
      f.isEntry ≠ false ∨ decl.params.length ≠ args.length ∨ call.args.size ≠ f.params.size ∨
      c.srcCode ≠ decl.body ∨ c.irLoc ≠ ⟨some call.label, 0, zeros.length + pack.stores.length⟩ ∨
      ¬ (c.callDepth? = none ∨ c.callDepth? = n.callDepth?.map (· + 1)) ∨ c.jpMap ≠ [] ∨
      ¬ f.params.toList.Nodup ∨ ¬ parsed.calleeRegs.Nodup ∨
      pack.ptr ∈ parsed.sourceRegs ∨
      ¬ (∀ p ∈ n.varMap, avoids pack.ptr p.2 = true) ∨ ¬ jpProtected ctx pack.ptr n.jpMap ∨
      ¬ (∀ sg, modeOf ctx n.irLoc.helperLabel? = some sg → sg.out ≠ pack.ptr) ∨
      ¬ (∀ p ∈ decl.params, ∃ e ∈ c.varMap, e.1 = p) ∨
      !(ctx.cert.helpers.toList.any (fun hb =>
        decide (hb.declName = fn ∧ hb.helperLabel = call.label ∧ hb.entryNode = jc))) ∨
      !(bufferSafe ctx n call mode) ∨
      ¬ (bufferOffsets call mode).Pairwise separated then none else do
    if !(c.varMap.all (fun p => match sm.lookup? p.1 with
      | some sr => repMatchesMap im p.2 sr
      | none => false)) then none else do
      let resumes := callResumes ctx n s dst call pack mode f
      if resumes then pure parsed else none

/-- Validate packed scalar or packed fallible calls without changing the legacy call checker. -/
def checkArgPack (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .argPack && (checkedCall? ctx n).isSome

/-- Validate a standalone output-slot call through the same parser as argument packs. -/
def checkFallibleCall (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .helperCall && (checkedCall? ctx n).isSome

/-- Resume-arm safety predicate parameterized by a precomputed `ModeTable`. -/
def resumeArmSafeWith (mt : ModeTable) (ctx : LowerCtx) (n s : LowerNode) (dst : MonoVar)
    (body : MonoCode) (tag : VReg) (payload : Option VReg) (rep : VarRep) : Prop :=
  s.srcCode = body ∧ s.irLoc.helperLabel? = n.irLoc.helperLabel? ∧
  (s.callDepth? = none ∨ s.callDepth? = n.callDepth?) ∧
  (dst, rep) ∈ s.varMap ∧
  (∀ p ∈ s.varMap, if p.1 = dst then p.2 = rep else p ∈ n.varMap) ∧
  s.jpMap = n.jpMap ∧
  (∀ r ∈ tag :: payload.toList,
    (∀ p ∈ s.varMap, p.1 ≠ dst → avoids r p.2 = true) ∧ jpProtected ctx r s.jpMap) ∧
  (∀ sg, modeOfWith mt n.irLoc.helperLabel? = some sg → sg.out ∉ tag :: payload.toList)

instance (mt : ModeTable) (ctx : LowerCtx) (n s : LowerNode) (dst : MonoVar) (body : MonoCode)
    (tag : VReg) (payload : Option VReg) (rep : VarRep) :
    Decidable (resumeArmSafeWith mt ctx n s dst body tag payload rep) := by
  unfold resumeArmSafeWith
  infer_instance

theorem resumeArmSafeWith_buildModeTable (ctx : LowerCtx) (n s : LowerNode) (dst : MonoVar)
    (body : MonoCode) (tag : VReg) (payload : Option VReg) (rep : VarRep) :
    resumeArmSafeWith (buildModeTable ctx) ctx n s dst body tag payload rep ↔
      resumeArmSafe ctx n s dst body tag payload rep := by
  simp only [resumeArmSafeWith, resumeArmSafe, modeOfWith_buildModeTable]

/-- Validate fallible resumes using a precomputed `ModeTable`. -/
def checkFallibleResumesWith (mt : ModeTable) (ctx : LowerCtx) (n : LowerNode) (call : CallSyntax)
    (sg : Sig) : Bool := Id.run do
  let .letBind dst (.app _ _) body := n.srcCode | return false
  let [_, ji, je] := n.succs | return false
  let some ok := ctx.cert.nodes[ji]? | return false
  let some err := ctx.cert.nodes[je]? | return false
  let some f := n.irLoc.func? ctx.target | return false
  let some blk := findBlock? f.blocks.toList n.irLoc.blockId | return false
  let some okBlk := findBlock? f.blocks.toList ok.irLoc.blockId | return false
  let some errBlk := findBlock? f.blocks.toList err.irLoc.blockId | return false
  let some pack := call.pack | return false
  let some tag := call.dst | return false
  let some (.ctorTag 1 [.reg errReg, .erased]) := err.varMap.lookup? dst | return false
  let okOff := Int16.ofInt (pack.base.toInt + resultOffset sg false)
  let errOff := Int16.ofInt (pack.base.toInt + resultOffset sg true)
  let common := decide (blk.term = .brCmpImm .eq tag 0 ok.irLoc.blockId #[] err.irLoc.blockId #[] ∧
    blk.stmts.size = n.irLoc.stmtIdx + pack.stores.length + 2 ∧
    okBlk.params = #[] ∧ errBlk.params = #[] ∧
    errBlk.stmts.toList.head? = some (.loadStack .b8 errReg errOff) ∧
    err.irLoc.stmtIdx = 1 ∧
    resumeArmSafeWith mt ctx n err dst body tag (some errReg) (.ctorTag 1 [.reg errReg, .erased]))
  if sg.unitOK then
    return common && decide (ok.irLoc.stmtIdx = 0 ∧
      resumeArmSafeWith mt ctx n ok dst body tag none (.ctorTag 0 [sg.unitPayload, .erased]))
  else
    let okReg? : Option VReg := match ok.varMap.lookup? dst with
      | some (.ctorTag 0 [.reg r, .erased]) => if !sg.boolOK then some r else none
      | some (.ctorTag 0 [.boolReg r, .erased]) => if sg.boolOK then some r else none
      | _ => none
    let some okReg := okReg? | return false
    return common && decide (okBlk.stmts.toList.head? = some (.loadStack .b8 okReg okOff) ∧
      ok.irLoc.stmtIdx = 1 ∧
      resumeArmSafeWith mt ctx n ok dst body tag (some okReg)
        (.ctorTag 0 [sg.okPayloadRep okReg, .erased]))

theorem checkFallibleResumesWith_buildModeTable (ctx : LowerCtx) (n : LowerNode) (call : CallSyntax)
    (sg : Sig) :
    checkFallibleResumesWith (buildModeTable ctx) ctx n call sg =
      checkFallibleResumes ctx n call sg := by
  unfold checkFallibleResumesWith checkFallibleResumes
  simp only [resumeArmSafeWith_buildModeTable]

/-- Validate call resumes using a precomputed `ModeTable`. -/
def callResumesWith (mt : ModeTable) (ctx : LowerCtx) (n s : LowerNode) (dst : MonoVar)
    (call : CallSyntax) (pack : Pack) (mode : Mode) (f : Func) : Bool :=
  match mode with
  | none => decide (resumeSafe ctx
      { n with irLoc := { n.irLoc with stmtIdx := n.irLoc.stmtIdx + pack.stores.length + 1 } }
      s dst call.dst) &&
      (match modeOfWith mt n.irLoc.helperLabel?, call.dst with
        | some sg, some r => decide (sg.out ≠ r)
        | _, _ => true)
  | some sg => checkFallibleResumesWith mt ctx n call sg &&
    decide (sg.extra = pack.stores.length ∧ f.params.toList.getLast? = some sg.out) &&
    exactOffset (resultOffset sg false) && exactOffset (resultOffset sg true)

theorem callResumesWith_buildModeTable (ctx : LowerCtx) (n s : LowerNode) (dst : MonoVar)
    (call : CallSyntax) (pack : Pack) (mode : Mode) (f : Func) :
    callResumesWith (buildModeTable ctx) ctx n s dst call pack mode f =
      callResumes ctx n s dst call pack mode f := by
  unfold callResumesWith callResumes
  simp only [modeOfWith_buildModeTable, checkFallibleResumesWith_buildModeTable]

/-- Checked call parser using a precomputed `ModeTable`. -/
def checkedCallWith? (mt : ModeTable) (ctx : LowerCtx) (n : LowerNode) : Option PackedArgs := do
  let .letBind dst (.app fn args) _ := n.srcCode | none
  let call ← callSyntax? ctx n
  let some pack := call.pack | none
  let mode ← siteMode? ctx n
  let jc :: jr :: _ := n.succs | none
  let decl ← findDecl ctx.source fn
  let f ← findHelper? ctx.target.helpers.toList call.label
  let cb ← findBlock? f.blocks.toList 0
  let zeros ← zeroPrefix? f cb.stmts.toList
  let c ← ctx.cert.nodes[jc]?
  let s ← ctx.cert.nodes[jr]?
  let parsed ← callArgs? ctx n call pack mode f
  let rs ← argumentReps n.varMap args parsed.sourceRegs
  let sm ← bindReps [] decl.params rs
  let im ← bindReps [] parsed.calleeRegs (parsed.sourceRegs.map VarRep.reg)
  if parsed.call ≠ call ∨ parsed.mode ≠ mode ∨
      classificationWith mt call.label ≠ some mode ∨
      modeOfWith mt c.irLoc.helperLabel? ≠ mode ∨
      f.isEntry ≠ false ∨ decl.params.length ≠ args.length ∨ call.args.size ≠ f.params.size ∨
      c.srcCode ≠ decl.body ∨ c.irLoc ≠ ⟨some call.label, 0, zeros.length + pack.stores.length⟩ ∨
      ¬ (c.callDepth? = none ∨ c.callDepth? = n.callDepth?.map (· + 1)) ∨ c.jpMap ≠ [] ∨
      ¬ f.params.toList.Nodup ∨ ¬ parsed.calleeRegs.Nodup ∨
      pack.ptr ∈ parsed.sourceRegs ∨
      ¬ (∀ p ∈ n.varMap, avoids pack.ptr p.2 = true) ∨ ¬ jpProtected ctx pack.ptr n.jpMap ∨
      ¬ (∀ sg, modeOfWith mt n.irLoc.helperLabel? = some sg → sg.out ≠ pack.ptr) ∨
      ¬ (∀ p ∈ decl.params, ∃ e ∈ c.varMap, e.1 = p) ∨
      !(ctx.cert.helpers.toList.any (fun hb =>
        decide (hb.declName = fn ∧ hb.helperLabel = call.label ∧ hb.entryNode = jc))) ∨
      !(bufferSafe ctx n call mode) ∨
      ¬ (bufferOffsets call mode).Pairwise separated then none else do
    if !(c.varMap.all (fun p => match sm.lookup? p.1 with
      | some sr => repMatchesMap im p.2 sr
      | none => false)) then none else do
      let resumes := callResumesWith mt ctx n s dst call pack mode f
      if resumes then pure parsed else none

theorem checkedCallWith?_buildModeTable (ctx : LowerCtx) (n : LowerNode) :
    checkedCallWith? (buildModeTable ctx) ctx n = checkedCall? ctx n := by
  unfold checkedCallWith? checkedCall?
  simp only [classificationWith_buildModeTable, modeOfWith_buildModeTable,
    callResumesWith_buildModeTable]

/-- Validate packed calls using a precomputed `ModeTable`. -/
def checkArgPackWith (mt : ModeTable) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .argPack && (checkedCallWith? mt ctx n).isSome

theorem checkArgPackWith_buildModeTable (ctx : LowerCtx) (n : LowerNode) :
    checkArgPackWith (buildModeTable ctx) ctx n = checkArgPack ctx n := by
  simp only [checkArgPackWith, checkArgPack, checkedCallWith?_buildModeTable]

/-- Validate standalone fallible calls using a precomputed `ModeTable`. -/
def checkFallibleCallWith (mt : ModeTable) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .helperCall && (checkedCallWith? mt ctx n).isSome

theorem checkFallibleCallWith_buildModeTable (ctx : LowerCtx) (n : LowerNode) :
    checkFallibleCallWith (buildModeTable ctx) ctx n = checkFallibleCall ctx n := by
  simp only [checkFallibleCallWith, checkFallibleCall, checkedCallWith?_buildModeTable]

private theorem bindReps_length {m ps rs bs} (h : bindReps m ps rs = some bs) :
    ps.length = rs.length := by
  induction ps generalizing m rs with
  | nil =>
    cases rs
    · rfl
    · contradiction
  | cons p ps ih =>
    cases rs with
    | nil => contradiction
    | cons r rs => exact congrArg Nat.succ (ih h)

private theorem bindReps_lookup {m ps rs bs} (h : bindReps m ps rs = some bs)
    (r : Nat) (q : VarRep) (hq : bs.lookup? r = some q) :
    m.lookup? r = some q ∨ q ∈ rs := by
  induction ps generalizing m rs with
  | nil =>
    cases rs
    · cases h
      exact Or.inl hq
    · contradiction
  | cons p ps ih =>
    cases rs with
    | nil => contradiction
    | cons a rs =>
      rcases ih h with hm | hr
      · by_cases he : p = r
        · simp [VarMap.lookup?, he] at hm
          exact Or.inr (by simp [hm])
        · exact Or.inl (by simpa [VarMap.lookup?, he] using hm)
      · exact Or.inr (List.mem_cons_of_mem a hr)

private theorem bindParallelVals_agree (a b : IRState) (ps : List VReg) (vs : List UInt64)
    (r : VReg) (hr : r ∈ ps) (hlen : ps.length = vs.length) :
    (bindParallelVals a (ps.zip vs)).vregs r = (bindParallelVals b (ps.zip vs)).vregs r := by
  induction ps generalizing a b vs with
  | nil => contradiction
  | cons p ps ih =>
    cases vs with
    | nil => simp at hlen
    | cons v vs =>
      simp only [List.zip_cons_cons, bindParallelVals]
      by_cases ht : r ∈ ps
      · exact ih _ _ vs ht (Nat.succ.inj hlen)
      · have he : r = p := (List.mem_cons.mp hr).resolve_right ht
        have hn : ∀ p u, (p, u) ∈ ps.zip vs → p ≠ r := by
          intro p u hp heq
          exact ht (heq ▸ (List.of_mem_zip hp).1)
        rw [bindParallelVals_vregs_not_mem _ _ _ hn, bindParallelVals_vregs_not_mem _ _ _ hn]
        simp [he]

private theorem bindReps_key {m ps rs bs} (h : bindReps m ps rs = some bs)
    (r : Nat) (hq : bs.lookup? r ≠ none) : m.lookup? r ≠ none ∨ r ∈ ps := by
  induction ps generalizing m rs with
  | nil =>
    cases rs
    · cases h
      exact Or.inl hq
    · contradiction
  | cons p ps ih =>
    cases rs with
    | nil => contradiction
    | cons a rs =>
      rcases ih h with hm | hr
      · by_cases he : r = p
        · exact Or.inr (by simp [he])
        · exact Or.inl (by simpa [VarMap.lookup?, he, Ne.symm he] using hm)
      · exact Or.inr (List.mem_cons_of_mem p hr)

private theorem bind_regs_of_values (st base ce : IRState) {ps rs : List VReg} {im : VarMap}
    (h : bindReps [] ps (rs.map VarRep.reg) = some im)
    (hv : ∀ r ∈ ps,
      ce.vregs r = (bindParallelVals base (ps.zip (rs.map st.vregs))).vregs r) :
    ∀ r, im.lookup? r ≠ none → ce.vregs r = word st ((im.lookup? r).getD (.constScalar 0)) := by
  intro r hr
  have hm : r ∈ ps := (bindReps_key h r hr).resolve_left (by simp [VarMap.lookup?])
  rw [hv r hm]
  let zero : IRState := { base with vregs := fun _ => 0 }
  rw [bindParallelVals_agree base zero ps (rs.map st.vregs) r hm (by
    simpa using bindReps_length h)]
  simpa only [List.map_map, Function.comp_def, word] using
    bind_regs st zero (by
      intro r
      rfl) h r

private theorem packedArgs_shape {ctx : LowerCtx} {n : LowerNode} {parsed : PackedArgs}
    {call : CallSyntax} {pack : Pack} {f : Func} {cb : Block} {zeros : List Int16}
    (hz : zeroPrefix? f cb.stmts.toList = some zeros)
    (h : packedArgs? ctx n = some parsed) (hc : callSyntax? ctx n = some call)
    (hp : call.pack = some pack)
    (hf : findHelper? ctx.target.helpers.toList call.label = some f)
    (hb : findBlock? f.blocks.toList 0 = some cb) :
    ∃ ptr regs, f.params.toList.getLast? = some ptr ∧
      call.args.toList.getLast? = some pack.ptr ∧
      unpackPrefix? ptr pack.stores.length 0 (cb.stmts.toList.drop zeros.length) = some regs ∧
      (f.params.toList ++ regs).Nodup ∧
      parsed.sourceRegs = call.args.toList.dropLast ++ pack.stores.map Prod.snd ∧
      parsed.calleeRegs = f.params.toList.dropLast ++ regs := by
  unfold packedArgs? at h
  try dsimp only [Bind.bind, Option.bind] at h
  split at h
  all_goals try contradiction
  simp only [hc, hp, hf, hb] at h
  cases hm : siteMode? ctx n with
  | none => simp [hm] at h
  | some m =>
    simp only [hm] at h
    try dsimp only [Bind.bind, Option.bind] at h
    split at h
    all_goals try contradiction
    try dsimp only [Bind.bind, Option.bind] at h
    split at h
    all_goals try contradiction
    try dsimp only [Bind.bind, Option.bind] at h
    split at h
    all_goals try contradiction
    try dsimp only [Bind.bind, Option.bind] at h
    split at h
    all_goals try contradiction
    rename_i ptr hptr
    simp only [hz] at h
    split at h
    all_goals try contradiction
    rename_i regs hregs
    try dsimp only [Bind.bind, Option.bind] at h
    split at h
    all_goals try contradiction
    try dsimp only [Bind.bind, Option.bind] at h
    split at h
    next hbad => contradiction
    next hgood =>
      simp only [not_or, ne_eq, Decidable.not_not] at hgood
      obtain ⟨_, _, hsize, hlast, hfsize, _, _, _, _, hnodup⟩ := hgood
      try dsimp only [Bind.bind, Option.bind] at h
      split at h
      next => contradiction
      next =>
        cases h
        refine ⟨ptr, regs, hptr, hlast, hregs, hnodup, ?_, ?_⟩
        · congr 1
          rw [List.dropLast_eq_take]
          congr 1
          simp [hsize]
        · congr 1
          rw [List.dropLast_eq_take]
          congr 1
          simp [hfsize]

private theorem callArgs_shape {ctx : LowerCtx} {n : LowerNode} {parsed : PackedArgs}
    {call : CallSyntax} {pack : Pack} {mode : Mode} {f : Func} {cb : Block} {zeros : List Int16}
    (hz : zeroPrefix? f cb.stmts.toList = some zeros)
    (h : callArgs? ctx n call pack mode f = some parsed)
    (hc : callSyntax? ctx n = some call) (hp : call.pack = some pack)
    (hf : findHelper? ctx.target.helpers.toList call.label = some f)
    (hb : findBlock? f.blocks.toList 0 = some cb) (hn : f.params.toList.Nodup) :
    ∃ ptr regs, f.params.toList.getLast? = some ptr ∧
      call.args.toList.getLast? = some pack.ptr ∧
      unpackPrefix? ptr pack.stores.length 0 (cb.stmts.toList.drop zeros.length) = some regs ∧
      (f.params.toList ++ regs).Nodup ∧
      parsed.sourceRegs = call.args.toList.dropLast ++ pack.stores.map Prod.snd ∧
      parsed.calleeRegs = f.params.toList.dropLast ++ regs := by
  unfold callArgs? at h
  split at h
  · exact packedArgs_shape hz h hc hp hf hb
  · split at h
    next hgood =>
      cases h
      obtain ⟨hempty, hlast, hptr, _⟩ := hgood
      exact ⟨_, [], hptr, hlast, by simp [hempty, unpackPrefix?],
        by simpa using hn, by simp [hempty], by simp⟩
    next => contradiction
  · contradiction

private theorem bindParallelVals_congr_at (a b : IRState) (bs : List (VReg × UInt64))
    (r : VReg) (h : a.vregs r = b.vregs r) :
    (bindParallelVals a bs).vregs r = (bindParallelVals b bs).vregs r := by
  induction bs generalizing a b with
  | nil => exact h
  | cons w bs ih =>
    apply ih
    simp only [IRState.setVReg]
    split
    · rfl
    · exact h

private theorem callee_values (st : IRState) (caller : IRCursor) (f : Func) (cb : Block)
    (call : CallSyntax) (pack : Pack) (ptr : VReg) (regs : List VReg)
    (hp : f.params.toList.getLast? = some ptr)
    (ha : call.args.toList.getLast? = some pack.ptr)
    (hlen : call.args.size = f.params.size)
    (hn : (f.params.toList ++ regs).Nodup)
    (hv : ∀ r ∈ call.args.toList.dropLast, caller.st.vregs r = st.vregs r) :
    let ci := calleeInit caller f cb call.args
    let ce := bindParallelVals ci.st (regs.zip (pack.stores.map (fun w => st.vregs w.2)))
    ∀ r ∈ f.params.toList.dropLast ++ regs,
      ce.vregs r = (bindParallelVals
        { vregs := fun _ => 0, mem := caller.st.mem, stackPtr := caller.st.stackPtr + 4096,
          rodataBase := caller.st.rodataBase, rodataBytes := caller.st.rodataBytes }
        ((f.params.toList.dropLast ++ regs).zip
          ((call.args.toList.dropLast ++ pack.stores.map Prod.snd).map st.vregs))).vregs r := by
  obtain ⟨ps, hps⟩ := List.getLast?_eq_some_iff.mp hp
  obtain ⟨rs, hrs⟩ := List.getLast?_eq_some_iff.mp ha
  have heq : ps.length = rs.length := by
    have h1 := congrArg List.length hps
    have h2 := congrArg List.length hrs
    simp only [Array.length_toList, List.length_append, List.length_singleton] at h1 h2
    omega
  have hvals : rs.map caller.st.vregs = rs.map st.vregs := by
    apply List.map_congr_left
    intro r hr
    exact hv r (by simpa [hrs] using hr)
  have hnot : ∀ r ∈ ps ++ regs, r ≠ ptr := by
    rw [hps] at hn
    obtain ⟨hpre, hreg, hdis⟩ := List.nodup_append.mp hn
    obtain ⟨_, _, hptr⟩ := List.nodup_append.mp hpre
    intro r hr he
    subst r
    rcases List.mem_append.mp hr with hr | hr
    · exact hptr ptr hr ptr (by simp) rfl
    · exact hdis ptr (by simp) ptr hr rfl
  dsimp only
  simp only [hps, hrs, List.dropLast_concat, List.map_append,
    List.map_cons, List.map_nil, calleeInit, initFuncIRState]
  rw [List.zip_append (by simpa using heq), bindParallelVals_append]
  simp only [List.zip_cons_cons, List.zip_nil_left, bindParallelVals]
  rw [hvals, List.zip_append (by simpa using heq), bindParallelVals_append]
  intro r hr
  simp only [List.map_map, Function.comp_def]
  apply bindParallelVals_congr_at
  simp [IRState.setVReg, hnot r hr]

private theorem unpackPrefix_avoids {ptr : VReg} {count offset : Nat} {stmts : List Stmt}
    {regs : List VReg} (h : unpackPrefix? ptr count offset stmts = some regs) : ptr ∉ regs := by
  induction count generalizing offset stmts regs with
  | zero =>
    cases h
    simp
  | succ count ih =>
    cases stmts with
    | nil => contradiction
    | cons stmt stmts =>
      cases stmt
      all_goals try contradiction
      case load size dst base off =>
        cases size
        all_goals try contradiction
        case b8 =>
          simp only [unpackPrefix?] at h
          split at h
          next => contradiction
          next hc =>
            cases ht : unpackPrefix? ptr count (offset + 1) stmts with
            | none => simp [ht] at h
            | some tail =>
              simp only [ht, Bind.bind, Option.bind, Pure.pure, Option.some.injEq] at h
              subst regs
              simp only [List.mem_cons, not_or]
              exact ⟨fun he => hc (Or.inr (Or.inl he.symm)), ih ht⟩

private theorem resumeArmSafe_wait {ctx : LowerCtx} {n s : LowerNode}
    {dst : MonoVar} {body : MonoCode} {tag : VReg} {payload : Option VReg} {rep : VarRep}
    {caller : IRCursor} {env : MonoEnv} {depth : Nat}
    (h : resumeArmSafe ctx n s dst body tag payload rep)
    (hf : n.irLoc.func? ctx.target = some caller.func)
    (hd : ∀ d, n.callDepth? = some d → depth = d)
    (hv : ∀ p ∈ n.varMap, ∃ v, env.vars p.1 = some v ∧ p.2.Matches caller.st v)
    (hj : JpEnvRel ctx n.jpMap env.jps caller.st) :
    ResumeWait ctx dst body env caller depth n.irLoc.helperLabel? tag payload rep s := by
  obtain ⟨hbody, hparent, hdepth, hmem, hvars, hjps, hprotect, hout⟩ := h
  refine ⟨hbody, hparent, ?_, ?_, hmem, ?_, ?_, ?_, hprotect, hout⟩
  · simpa only [IRLoc.func?, hparent] using hf
  · intro d heq
    rcases hdepth with hz | hz
    · simp [hz] at heq
    · exact hd d (hz ▸ heq)
  · intro p hp heq
    simpa only [heq, ↓reduceIte] using hvars p hp
  · intro p hp heq
    have hmem' : p ∈ n.varMap := by simpa only [heq, ↓reduceIte] using hvars p hp
    exact hv p hmem'
  · simpa only [hjps] using hj

private theorem bufferSafe_sound {ctx : LowerCtx} {n : LowerNode} {call : CallSyntax}
    {pack : Pack} {m : Mode} {f : Func}
    (h : bufferSafe ctx n call m = true) (hp : call.pack = some pack)
    (hf : n.irLoc.func? ctx.target = some f) :
    pack.base.toInt % 8 = 0 ∧
    (∀ i (hi : i < pack.stores.length),
      (pack.stores[i]'hi).1.toInt = pack.base.toInt + Int.ofNat (8 * i)) ∧
    (∀ off ∈ bufferOffsets call m, slotInFrame f off) ∧
    (∀ sg, m = some sg →
      exactOffset (pack.base.toInt + resultOffset sg false) = true ∧
      exactOffset (pack.base.toInt + resultOffset sg true) = true) := by
  simp only [bufferSafe, hf, hp, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨halign, hslots⟩, hframe⟩, hexact⟩ := h
  refine ⟨halign, ?_, ?_, ?_⟩
  · intro i hi
    have hm : (pack.stores[i], i) ∈ pack.stores.zipIdx := by
      exact List.mem_iff_getElem.mpr ⟨i, by simpa using hi, by simp⟩
    exact of_decide_eq_true ((List.all_eq_true.mp hslots) _ hm)
  · intro off ho
    exact of_decide_eq_true ((List.all_eq_true.mp hframe) off ho)
  · intro sg heq
    subst m
    exact Bool.and_eq_true_iff.mp hexact

private theorem checkFallibleResumes_wait {ctx : LowerCtx} {n s : LowerNode}
    {dst : MonoVar} {fn : Lean.Name} {args : List MonoAtom} {body : MonoCode}
    {jc jr : Nat} {tail : List Nat} {call : CallSyntax} {pack : Pack} {sg : Sig}
    {x : Input} {caller : IRCursor} {blk : Block} {rest : List Stmt}
    {env : MonoEnv} {depth : Nat}
    (h : checkFallibleResumes ctx n call sg = true)
    (hcode : n.srcCode = .letBind dst (.app fn args) body)
    (hsucc : n.succs = jc :: jr :: tail) (hs : ctx.cert.nodes[jr]? = some s)
    (hpack : call.pack = some pack)
    (hfunc : n.irLoc.func? ctx.target = some caller.func) (hbid : caller.bid = n.irLoc.blockId)
    (hblock : findBlock? caller.func.blocks.toList caller.bid = some blk)
    (hlen : (blk.stmts.toList.drop n.irLoc.stmtIdx).length = pack.stores.length + 2 + rest.length)
    (hstmts : caller.stmts = .call call.dst call.label call.args :: rest)
    (hptr : caller.st.vregs pack.ptr = caller.st.stackPtr + signExt16 pack.base)
    (hlast : call.args.toList.getLast? = some pack.ptr)
    (hclass : classification? ctx call.label = some (some sg))
    (hsp : caller.st.stackPtr = x.initStackSp + UInt64.ofNat (4096 * depth))
    (hro : caller.st.rodataBytes = ctx.target.rodata)
    (hd : ∀ d, n.callDepth? = some d → depth = d)
    (hv : ∀ p ∈ n.varMap, ∃ v, env.vars p.1 = some v ∧ p.2.Matches caller.st v)
    (hj : JpEnvRel ctx n.jpMap env.jps caller.st)
    (hbuffer : bufferSafe ctx n call (some sg) = true)
    (hsep : (bufferOffsets call (some sg)).Pairwise separated)
    (hprivate : ∀ off ∈ reservedOffsets call (some sg), PrivateWord x caller.st.stackPtr off)
    (hok : exactOffset (resultOffset sg false) = true)
    (herr : exactOffset (resultOffset sg true) = true) :
    ∃ je err, tail = [je] ∧ ctx.cert.nodes[je]? = some err ∧
      FallibleWaitFor ctx x dst body env ⟨jr, call.dst⟩ caller depth n.irLoc.helperLabel? sg je s err := by
  cases tail with
  | nil => simp [checkFallibleResumes, hcode, hsucc] at h
  | cons je more =>
    cases more with
    | cons j more => simp [checkFallibleResumes, hcode, hsucc] at h
    | nil =>
        simp only [checkFallibleResumes, hcode, hsucc, Id.run, Pure.pure, hs] at h
        split at h
        all_goals try contradiction
        rename_i err he
        simp only [hfunc, ← hbid, hblock] at h
        split at h
        all_goals try contradiction
        rename_i okBlk hokblk
        split at h
        all_goals try contradiction
        rename_i errBlk herrblk
        simp only [hpack] at h
        split at h
        all_goals try contradiction
        rename_i tag htag
        split at h
        all_goals try contradiction
        rename_i errReg herrreg
        let okOff := Int16.ofInt (pack.base.toInt + resultOffset sg false)
        let errOff := Int16.ofInt (pack.base.toInt + resultOffset sg true)
        have hbuf := bufferSafe_sound hbuffer hpack hfunc
        have hokeq : okOff.toInt = pack.base.toInt + resultOffset sg false :=
          of_decide_eq_true (hbuf.2.2.2 sg rfl).1
        have herreq : errOff.toInt = pack.base.toInt + resultOffset sg true :=
          of_decide_eq_true (hbuf.2.2.2 sg rfl).2
        have hokmem : okOff ∈ bufferOffsets call (some sg) := by simp [bufferOffsets, hpack, okOff]
        have herrmem : errOff ∈ bufferOffsets call (some sg) := by simp [bufferOffsets, hpack, errOff]
        have hsepair : separated okOff errOff := by
          have hh := (List.pairwise_append.mp (by
            simpa only [bufferOffsets, hpack] using hsep)).2.1
          exact (List.pairwise_cons.mp hh).1 errOff List.mem_cons_self
        have hparent : (IRLoc.mk n.irLoc.helperLabel? caller.bid 0).func? ctx.target = some caller.func := by
          simpa only [IRLoc.func?] using hfunc
        have finish (payload : Option VReg)
            (hcommon : blk.term = .brCmpImm .eq tag 0 s.irLoc.blockId #[] err.irLoc.blockId #[] ∧
              blk.stmts.size = n.irLoc.stmtIdx + pack.stores.length + 2 ∧
              okBlk.params = #[] ∧ errBlk.params = #[] ∧
              errBlk.stmts.toList.head? = some (.loadStack .b8 errReg errOff) ∧
              err.irLoc.stmtIdx = 1 ∧
              resumeArmSafe ctx n err dst body tag (some errReg) (.ctorTag 1 [.reg errReg, .erased]))
            (hgood : if sg.unitOK then
              payload = none ∧ s.irLoc.stmtIdx = 0 ∧
                ResumeWait ctx dst body env caller depth n.irLoc.helperLabel? tag none
                  (.ctorTag 0 [sg.unitPayload, .erased]) s
              else ∃ r, payload = some r ∧ okBlk.stmts.toList.head? = some (.loadStack .b8 r okOff) ∧
                s.irLoc.stmtIdx = 1 ∧
                ResumeWait ctx dst body env caller depth n.irLoc.helperLabel? tag (some r)
                  (.ctorTag 0 [sg.okPayloadRep r, .erased]) s) :
            ∃ je' err, [je] = [je'] ∧ ctx.cert.nodes[je']? = some err ∧
              FallibleWaitFor ctx x dst body env ⟨jr, call.dst⟩ caller depth n.irLoc.helperLabel? sg je' s err := by
          obtain ⟨hbranch, hsize, hokparams, herrparams, herrload, herridx, herrsafe⟩ := hcommon
          have hrest : rest = [] := by
            have hl := hlen
            simp only [List.length_drop, Array.length_toList, hsize] at hl
            have hz : rest.length = 0 := by omega
            exact List.eq_nil_of_length_eq_zero hz
          exact ⟨je, err, rfl, he, call.label, call.args, rest, tag, pack.ptr, pack.base, okOff, errOff,
            blk, okBlk, errBlk, payload, errReg,
            by simpa only [htag] using hstmts, htag, hlast, hptr, hclass, hsp, hro,
            hparent, hs, he, hblock, hrest, hbranch, hokblk, herrblk, hokparams, herrparams,
            hokeq, herreq, hok, herr, hbuf.2.2.1 _ hokmem, hbuf.2.2.1 _ herrmem, hsepair,
            hprivate _ (List.mem_append_left _ hokmem), hprivate _ (List.mem_append_left _ herrmem),
            hgood, herrload, herridx,
            resumeArmSafe_wait herrsafe hfunc hd hv hj⟩
        split at h
        next hunit =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨hcommon, hidx, hsafe⟩ := h
          apply finish none hcommon
          simp only [hunit, ↓reduceIte]
          exact ⟨True.intro, hidx, resumeArmSafe_wait hsafe hfunc hd hv hj⟩
        next hunit =>
          split at h
          all_goals try contradiction
          rename_i okReg hokreg
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨hcommon, hload, hidx, hsafe⟩ := h
          apply finish (some okReg) hcommon
          simp only [hunit]
          exact ⟨okReg, rfl, hload, hidx, resumeArmSafe_wait hsafe hfunc hd hv hj⟩

theorem checkedCall_sound_with {K : KontSpec} (ctx : LowerCtx) (n : LowerNode)
    (hn : n ∈ ctx.cert.nodes.toList) (parsed : PackedArgs)
    (h : checkedCall? ctx n = some parsed)
    (hlen : ∀ {x ic k ks cs}, K ctx n x ic k ks cs → ks.length ≤ k.length)
    (hpush : ∀ {x dst body env k ks cs ic caller ce jc jr tail c s call pack mode blk rest},
      callSyntax? ctx n = some call → call.pack = some pack → siteMode? ctx n = some mode →
      n.succs = jc :: jr :: tail → ctx.cert.nodes[jc]? = some c → ctx.cert.nodes[jr]? = some s →
      modeOf ctx c.irLoc.helperLabel? = mode →
      n.irLoc.func? ctx.target = some ic.func → ic.bid = n.irLoc.blockId →
      findBlock? ic.func.blocks.toList ic.bid = some blk →
      ic.stmts = blk.stmts.toList.drop n.irLoc.stmtIdx →
      ic.stmts = .stackAddr pack.ptr pack.base ::
        pack.stores.map (fun w => .storeStack .b8 w.1 w.2) ++
        .call call.dst call.label call.args :: rest →
      (∀ w ∈ pack.stores, w.2 ≠ pack.ptr) →
      caller = { ic with
        stmts := .call call.dst call.label call.args :: rest
        st := (ic.st.setVReg pack.ptr (ic.st.stackPtr + signExt16 pack.base)).setMem
          (packMemory ic.st.mem ic.st.stackPtr
            (pack.stores.map (fun w => (w.1, ic.st.vregs w.2)))) } →
      stable (modeOf ctx n.irLoc.helperLabel?) ic.st caller.st →
      (match mode with
        | none => Wait ctx x (.call dst body env) ⟨jr, call.dst⟩ caller ks.length
            n.irLoc.helperLabel? none
        | some sg => ∃ je err, tail = [je] ∧ ctx.cert.nodes[je]? = some err ∧
            FallibleWaitFor ctx x dst body env ⟨jr, call.dst⟩ caller ks.length
              n.irLoc.helperLabel? sg je s err) →
      (∀ sg, mode = some sg → ∃ ptr,
        caller.stmts.head?.bind (fun st => match st with
          | .call _ _ args => args.toList.getLast?
          | _ => none) = some ptr ∧
        ce.st.vregs sg.out = caller.st.vregs ptr) →
      K ctx n x ic k ks cs →
      K ctx c x ce (.call dst body env :: k) (⟨jr, call.dst⟩ :: ks) (caller :: cs)) :
    NodeSimulationWith K (ABIScratch ctx) ctx n := by
  unfold checkedCall? at h
  try dsimp only [Bind.bind, Option.bind] at h
  split at h
  all_goals try contradiction
  rename_i dst fn args body hcode
  split at h
  all_goals try contradiction
  rename_i call hcall
  try dsimp only [Bind.bind, Option.bind] at h
  split at h
  all_goals try contradiction
  rename_i pack hpack
  try dsimp only [Bind.bind, Option.bind] at h
  split at h
  all_goals try contradiction
  rename_i mode hmode
  try dsimp only [Bind.bind, Option.bind] at h
  split at h
  all_goals try contradiction
  rename_i jc jr tail hsucc
  try dsimp only [Bind.bind, Option.bind] at h
  split at h
  all_goals try contradiction
  rename_i decl hdecl
  try dsimp only [Bind.bind, Option.bind] at h
  split at h
  all_goals try contradiction
  rename_i f hf
  try dsimp only [Bind.bind, Option.bind] at h
  split at h
  all_goals try contradiction
  rename_i cb hcb
  try dsimp only [Bind.bind, Option.bind] at h
  split at h
  all_goals try contradiction
  rename_i zeros hzeros
  try dsimp only [Bind.bind, Option.bind] at h
  split at h
  all_goals try contradiction
  rename_i c hc
  try dsimp only [Bind.bind, Option.bind] at h
  split at h
  all_goals try contradiction
  rename_i s hs
  try dsimp only [Bind.bind, Option.bind] at h
  split at h
  all_goals try contradiction
  rename_i plan hplan
  try dsimp only [Bind.bind, Option.bind] at h
  split at h
  all_goals try contradiction
  rename_i rs hrs
  try dsimp only [Bind.bind, Option.bind] at h
  split at h
  all_goals try contradiction
  rename_i sm hsm
  try dsimp only [Bind.bind, Option.bind] at h
  split at h
  all_goals try contradiction
  rename_i im him
  try dsimp only [Bind.bind, Option.bind] at h
  split at h
  next => contradiction
  next hgood =>
    simp only [not_or, ne_eq, Decidable.not_not, Bool.not_eq_true, Bool.not_eq_false'] at hgood
    obtain ⟨hpcall, hpmode, hclass, hcmode, hentry, harity, hsize, hbody, hloc,
      hdepthNeg, hjnil, hparams, hregs, hptr, hvarsafe, hjpsafe, houtsafe, hcoverage,
      hbinding, hbuffer, hsep⟩ := hgood
    have hdepth := Decidable.or_iff_not_not_and_not.mpr hdepthNeg
    try dsimp only [Bind.bind, Option.bind] at h
    split at h
    next => contradiction
    next hvars =>
      try dsimp only [Bind.bind, Option.bind] at h
      split at h
      next hresume =>
        cases h
        obtain ⟨ptr, regs, hlast, halast, hunpack, hnodup, hsource, hcallee⟩ :=
          callArgs_shape hzeros hplan hcall hpack hf hcb hparams
        intro ks x ms ic cs hrel hscratch
        obtain ⟨code, env, k, mc, hms, he, hk, hd, hfunc, hb,
          ⟨blk, hblock, hstmts⟩, hm, hh, hsp, hro, hvarsrel, hjps⟩ := hrel
        have hcode' : code = .letBind dst (.app fn args) body := he.trans hcode
        subst code
        subst ms
        have hklen : ks.length ≤ k.length := hlen hk
        obtain ⟨rest, hprefix⟩ := callSyntax_packed_shape hcall hpack hfunc hb hblock hstmts
        have hprivate := scratch_at_node (n := n) (by simpa only [hcode] using hscratch)
          hn hd hklen hsp hcall hmode hbuffer
        have hbuf := bufferSafe_sound hbuffer hpack hfunc
        have hstorepriv : ∀ w ∈ pack.stores, PrivateWord x ic.st.stackPtr w.1 := by
          intro w hw
          apply hprivate
          apply List.mem_append_left
          simp only [bufferOffsets, hpack]
          apply List.mem_append_left
          exact List.mem_map.mpr ⟨w, hw, rfl⟩
        have hstoresep : pack.stores.Pairwise (fun a b => separated a.1 b.1) := by
          have hh : (pack.stores.map Prod.fst).Pairwise separated :=
            (List.pairwise_append.mp (by simpa only [bufferOffsets, hpack] using hsep)).1
          simpa only [List.pairwise_map] using hh
        have hstoreptr : ∀ w ∈ pack.stores, w.2 ≠ pack.ptr := by
          intro w hw heq
          apply hptr
          rw [hsource]
          exact List.mem_append_right _ (List.mem_map.mpr ⟨w, hw, heq⟩)
        let caller : IRCursor := { ic with
          stmts := .call call.dst call.label call.args :: rest
          st := (ic.st.setVReg pack.ptr (ic.st.stackPtr + signExt16 pack.base)).setMem
            (packMemory ic.st.mem ic.st.stackPtr
              (pack.stores.map (fun w => (w.1, ic.st.vregs w.2)))) }
        let ci := calleeInit caller f cb call.args
        let ce : IRCursor := { ci with
          stmts := cb.stmts.toList.drop (zeros.length + pack.stores.length)
          st := bindParallelVals (zeroState ci.st zeros) (regs.zip (pack.stores.map (fun w => ic.st.vregs w.2))) }
        have hrun : StackSegs ctx.target (ic :: cs) (ce :: caller :: cs) :=
          packedCall_run ctx ic call pack rest f cb zeros ptr regs cs hzeros
            (fun w hw => (hbuf.2.2.1 w.1 (by
              simp only [bufferOffsets, hpack]
              exact List.mem_append_left _ (List.mem_map.mpr ⟨w, hw, rfl⟩))).2.2.2) hprefix hstoreptr hf hcb
            hlast halast hsize hunpack hstoresep hbuf.2.1
        have hmem : MemAgreeOutside x.privateRegion mc.mem caller.st.mem := by
          exact packMemory_private hm _ (by
            intro w hw
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
            exact hstorepriv u hu)
        have hcallerVars : ∀ p ∈ n.varMap, ∃ v,
            env.vars p.1 = some v ∧ p.2.Matches caller.st v := by
          intro p hp
          obtain ⟨v, hv, hmatch⟩ := hvarsrel p hp
          exact ⟨v, hv, matches_mem _ _ p.2 v
            (matches_write pack.ptr _ _ p.2 v (hvarsafe p hp) hmatch)⟩
        have hcallerJps : JpEnvRel ctx n.jpMap env.jps caller.st :=
          jp_mem (jp_write hjpsafe hjps _) _
        have hstable : stable (modeOf ctx n.irLoc.helperLabel?) ic.st caller.st := by
          intro sg hsg
          simp [caller, IRState.setVReg, IRState.setMem, houtsafe sg hsg]
        have hvalues := callee_values ic.st caller f cb call pack ptr regs
          hlast halast hsize hnodup (by
            intro r hr
            have hr' : r ≠ pack.ptr := by
              intro heq
              apply hptr
              rw [hsource]
              exact List.mem_append_left _ (heq ▸ hr)
            simp [caller, IRState.setVReg, IRState.setMem, hr'])
        have hbound := bind_regs_of_values ic.st
          { vregs := fun _ => 0, mem := caller.st.mem, stackPtr := caller.st.stackPtr + 4096,
            rodataBase := caller.st.rodataBase, rodataBytes := caller.st.rodataBytes }
          ce.st him (by
            rw [hcallee, hsource]
            intro r hr
            exact (bindParallelVals_congr_at (zeroState ci.st zeros) ci.st _ r rfl).trans (hvalues r hr))
        obtain ⟨vs, hev, hvs⟩ := arguments_sound_ex hvarsrel hrs
        obtain ⟨e', hbind, he'⟩ := bind_source_ex ic.st (e := MonoEnv.empty)
          (fun _ _ hnil => by simp [VarMap.lookup?] at hnil) hvs hsm
        have happ : evalRhs ctx.source ctx.rodata env mc (.app fn args) =
            .call decl.body e' := by
          simp only [evalRhs, hev, hdecl, hbind]
        have hcallerFunc : n.irLoc.func? ctx.target = some caller.func := hfunc
        have hcallerSp : caller.st.stackPtr =
            x.initStackSp + UInt64.ofNat (4096 * ks.length) := hsp
        have hcallerRo : caller.st.rodataBytes = ctx.target.rodata := hro
        have hwait : match mode with
            | none => Wait ctx x (.call dst body env) ⟨jr, call.dst⟩ caller ks.length
                n.irLoc.helperLabel? none
            | some sg => ∃ je err, tail = [je] ∧ ctx.cert.nodes[je]? = some err ∧
                FallibleWaitFor ctx x dst body env ⟨jr, call.dst⟩ caller ks.length
                  n.irLoc.helperLabel? sg je s err := by
          cases mode with
          | none =>
            simp only [callResumes, Bool.and_eq_true, decide_eq_true_eq] at hresume
            obtain ⟨hresume, hout⟩ := hresume
            obtain ⟨hrbody, hrloc, hrdepth, hrjps, _, hrvars, hrprotect⟩ := hresume
            refine ⟨?_, ?_, ?_⟩
            · refine ⟨call.label, call.args, rest, s, rfl, hs, ?_, ?_, ?_,
                ⟨blk, hblock, ?_⟩, hcallerSp, hcallerRo, ?_, ?_, ?_, ?_, ?_⟩
              · simpa only [hcode] using hrbody
              · simpa only [hrloc, IRLoc.func?] using hcallerFunc
              · simpa only [hrloc] using hb.symm
              · have ht : ic.stmts.drop (pack.stores.length + 2) = rest := by
                  rw [hprefix]
                  simp [List.drop_append, List.drop_eq_nil_of_le]
                rw [hrloc]
                change rest = blk.stmts.toList.drop
                  (n.irLoc.stmtIdx + pack.stores.length + 1 + 1)
                rw [show n.irLoc.stmtIdx + pack.stores.length + 1 + 1 =
                  n.irLoc.stmtIdx + (pack.stores.length + 2) by omega, ← List.drop_drop, ← hstmts]
                exact ht.symm
              · intro p hp heq
                have hm' : p ∈ n.varMap := by
                  simpa only [heq, ↓reduceIte] using hrvars p hp
                exact hcallerVars p hm'
              · exact jp_subset hrjps hcallerJps
              · intro d heq
                rcases hrdepth with hz | hz
                · simp [hz] at heq
                · exact hd d (hz ▸ heq)
              · intro p hp heq
                simpa only [heq, ↓reduceIte] using hrvars p hp
              · intro r hr
                change call.dst = some r at hr
                exact hrprotect r (by simp [hr])
            · simpa only [IRLoc.func?] using hcallerFunc
            · intro sg r hsg hr
              change call.dst = some r at hr
              simp only [hsg, hr, decide_eq_true_eq] at hout
              exact hout
          | some sg =>
            simp only [callResumes, Bool.and_eq_true, decide_eq_true_eq] at hresume
            obtain ⟨⟨⟨hres, _, _⟩, hok⟩, herr⟩ := hresume
            apply checkFallibleResumes_wait hres hcode hsucc hs hpack hcallerFunc hb hblock
              ?_ rfl ?_ halast hclass hcallerSp hcallerRo hd hcallerVars hcallerJps hbuffer hsep
              (by simpa only [caller, IRState.setMem_stackPtr, IRState.setVReg_stackPtr] using hprivate)
              hok herr
            · rw [← hstmts, hprefix]
              simp only [List.length_cons, List.length_append, List.length_map]
              omega
            · simp [caller, IRState.setVReg, IRState.setMem]
        have houtPtr : ∀ sg, mode = some sg → ∃ ptr,
            caller.stmts.head?.bind (fun st => match st with
              | .call _ _ args => args.toList.getLast?
              | _ => none) = some ptr ∧
            ce.st.vregs sg.out = caller.st.vregs ptr := by
          intro sg hsg
          have hresume' := hresume
          rw [hsg] at hresume'
          simp only [callResumes, Bool.and_eq_true, decide_eq_true_eq] at hresume'
          obtain ⟨⟨⟨_, _, hout⟩, _⟩, _⟩ := hresume'
          have hptrEq : sg.out = ptr := Option.some.inj (hout.symm.trans hlast)
          subst ptr
          refine ⟨pack.ptr, ?_, ?_⟩
          · simpa only [caller, List.head?_cons, Option.bind] using halast
          · have hnreg := unpackPrefix_avoids hunpack
            have hkeep : ∀ p u, (p, u) ∈ regs.zip (pack.stores.map (fun w => ic.st.vregs w.2)) →
                p ≠ sg.out := by
              intro p u hp heq
              exact hnreg (heq ▸ (List.of_mem_zip hp).1)
            change (bindParallelVals (zeroState ci.st zeros) _).vregs sg.out = _
            rw [bindParallelVals_vregs_not_mem _ _ _ hkeep]
            exact calleeInit_last caller f cb call.args sg.out pack.ptr hlast halast hsize
        have hnewK : K ctx c x ce (.call dst body env :: k)
            (⟨jr, call.dst⟩ :: ks) (caller :: cs) := by
          apply hpush hcall hpack hmode hsucc hc hs hcmode hfunc hb hblock hstmts hprefix hstoreptr rfl
            hstable _ houtPtr hk
          cases mode with
          | none => exact hwait
          | some sg => exact hwait
        rw [hcode]
        constructor
        · intro y hstep
          cases hstep
        · intro code' env' k' mc' hstep
          cases hstep with
          | letVal heq => cases happ.symm.trans heq
          | letCall heq =>
            cases happ.symm.trans heq
            refine ⟨jc, by simp [hsucc], c, ⟨jr, call.dst⟩ :: ks, ce, caller :: cs, hc, hrun, ?_⟩
            refine ⟨_, _, _, _, rfl, hbody.symm, hnewK, ?_, ?_, ?_, ⟨cb, hcb, ?_⟩,
              ?_, hh, ?_, ?_, ?_, ?_⟩
            · intro d heq
              rcases hdepth with hz | hz
              · simp [hz] at heq
              · cases hn : n.callDepth? with
                | none => simp [hz, hn] at heq
                | some depth =>
                  simp only [hn, Option.map_some] at hz
                  have hdd := Option.some.inj (hz.symm.trans heq)
                  simp [List.length_cons, hd depth hn, hdd]
            · simpa [hloc, IRLoc.func?, ce, ci, calleeInit] using hf
            · simp [hloc, ce, ci, calleeInit]
            · simp [hloc, ce]
            · have hzpriv := scratch_zero_words hf hcb hzeros (callSyntax_zeros hcall) hprivate
              have hciMem : MemAgreeOutside x.privateRegion mc.mem ci.st.mem := by
                simpa [ci, calleeInit, initFuncIRState] using hmem
              have hzmem := zeroPrefix_preserves_outside_private hciMem zeros (by
                simpa [ci, calleeInit, initFuncIRState, caller, IRState.setVReg, IRState.setMem] using hzpriv)
              simpa [ce] using hzmem
            · simpa [ce, zeroState, ci, List.length_cons] using
                calleeInit_depth caller f cb call.args x ks.length hcallerSp
            · simpa [ce, zeroState, ci, calleeInit, initFuncIRState] using hcallerRo
            · simp only [Bool.not_eq_true, Bool.not_eq_false'] at hvars
              intro p hp
              have hvp := List.all_eq_true.mp hvars p hp
              cases hsm' : sm.lookup? p.1 with
              | none => simp [hsm'] at hvp
              | some sr =>
                simp only [hsm'] at hvp
                obtain ⟨v, hvv, hmv⟩ := he' p.1 sr hsm'
                refine ⟨v, hvv, ?_⟩
                apply repMatchesMap_transport (im := im) ?_ p.2 sr v hvp hmv
                intro r s hrs'
                simpa [hrs', word] using hbound r (by simp [hrs'])
            · rw [hjnil]
              exact JpEnvRel.nil _ _ _
      next => contradiction

private theorem checkedCall_sound (ctx : LowerCtx) (n : LowerNode)
    (hn : n ∈ ctx.cert.nodes.toList) (parsed : PackedArgs)
    (h : checkedCall? ctx n = some parsed) : ABISim ctx n := by
  apply checkedCall_sound_with (K := abiK) ctx n hn parsed h
    (fun hk => Nat.le_of_eq (Frames.length hk).symm)
  intro x dst body env k ks cs ic caller ce jc jr tail c s call pack mode blk rest
    _ _ _ _ _ _ hcmode _ _ _ _ _ _ _ hstable hwait houtPtr hk
  have hwait' : Wait ctx x (.call dst body env) ⟨jr, call.dst⟩ caller ks.length
      n.irLoc.helperLabel? mode := by
    cases mode with
    | none => exact hwait
    | some sg =>
      obtain ⟨je, err, _, _, hwf⟩ := hwait
      exact ⟨je, s, err, hwf⟩
  simpa only [abiK, hcmode] using Frames.cons hwait' houtPtr (Frames.transport hk hstable)

/-- An accepted listed argument-pack node simulates the source call with private ABI scratch. -/
theorem checkArgPack_sound (ctx : LowerCtx) (n : LowerNode)
    (hn : n ∈ ctx.cert.nodes.toList) (h : checkArgPack ctx n = true) : ABISim ctx n := by
  have hp := (Bool.and_eq_true_iff.mp h).2
  cases hc : checkedCall? ctx n with
  | none => simp [hc] at hp
  | some parsed => exact checkedCall_sound ctx n hn parsed hc

/-- An accepted listed fallible call establishes its callee and both tagged resume arms. -/
theorem checkFallibleCall_sound (ctx : LowerCtx) (n : LowerNode)
    (hn : n ∈ ctx.cert.nodes.toList) (h : checkFallibleCall ctx n = true) : ABISim ctx n := by
  have hp := (Bool.and_eq_true_iff.mp h).2
  cases hc : checkedCall? ctx n with
  | none => simp [hc] at hp
  | some parsed => exact checkedCall_sound ctx n hn parsed hc

/-- Reloading a selected private result word restores the caller's source constructor. -/
private theorem resume_payload_with {K : KontSpec} {ctx : LowerCtx} {x : Input} {dst : MonoVar}
    {body : MonoCode} {e : MonoEnv} {caller : IRCursor} {depth : Nat}
    {parent : Option String} {tag payload : VReg} {t : Nat} {boolPayload : Bool} {s : LowerNode}
    {off : Int16} {blk : Block} {mem : UInt64 → UInt8} {host : CompileProofs.SvmMeta}
    {mc : MonoMach} {k : MonoKont} {ks : List CallFrameRel} {cs : List IRCursor}
    (hw : ResumeWait ctx dst body e caller depth parent tag (some payload)
      (.ctorTag t [LowerHelpers.okResultRep boolPayload payload, .erased]) s)
    (hb : findBlock? caller.func.blocks.toList s.irLoc.blockId = some blk)
    (hl : blk.stmts.toList.head? = some (.loadStack .b8 payload off))
    (hi : s.irLoc.stmtIdx = 1)
    (hm : MemAgreeOutside x.privateRegion mc.mem mem)
    (hh : host = mc.host)
    (hsp : caller.st.stackPtr = x.initStackSp + UInt64.ofNat (4096 * ks.length))
    (hro : caller.st.rodataBytes = ctx.target.rodata)
    (hd : depth = ks.length)
    (v : UInt64) (payVal : MonoVal)
    (hv : loadBytes mem (caller.st.stackPtr + signExt16 off) .b8 = v)
    (hpay : ∀ st' : IRState, st'.vregs payload = v →
      (LowerHelpers.okResultRep boolPayload payload).Matches st' payVal)
    (hk : stable (modeOf ctx parent) caller.st
        (((caller.st.setMem mem).setVReg tag (UInt64.ofNat t)).setVReg payload v) →
      K ctx s x
        { caller with bid := s.irLoc.blockId, stmts := blk.stmts.toList.tail
                      st := ((caller.st.setMem mem).setVReg tag (UInt64.ofNat t)).setVReg payload v
                      env := host } k ks cs) :
    let cr : IRCursor :=
      { caller with bid := s.irLoc.blockId, stmts := blk.stmts.toList
                    st := (caller.st.setMem mem).setVReg tag (UInt64.ofNat t), env := host }
    ∃ ce, IRSegs ctx.target cr ce ∧
      StateRelWith K ctx s ks x
        (.running body (e.bind dst (.ctor t [payVal, .erased])) k mc) ce cs := by
  dsimp only
  let st := ((caller.st.setMem mem).setVReg tag (UInt64.ofNat t)).setVReg payload v
  let ce : IRCursor :=
    { caller with bid := s.irLoc.blockId, stmts := blk.stmts.toList.tail
                  st := st, env := host }
  have hhead : blk.stmts.toList = .loadStack .b8 payload off :: blk.stmts.toList.tail := by
    obtain ⟨rest, hr⟩ := List.head?_eq_some_iff.mp hl
    simp [hr]
  refine ⟨ce, IRSegs.single (.plain hhead rfl ?_), ?_⟩
  · simp [evalIRStmt, IRState.setVReg, IRState.setMem, hv, st]
  obtain ⟨hbody, hparent, hf, hdepth, hmem, hdst, hvars, hjps, hprotect, hout⟩ := hw
  have hs : stable (modeOf ctx parent) caller.st st := by
    intro sg hm
    have hn := hout sg hm
    have ht : sg.out ≠ tag := by simpa using fun h => hn (by simp [h])
    have hp' : sg.out ≠ payload := by simpa using fun h => hn (by simp [h])
    simp [st, IRState.setVReg, IRState.setMem, ht, hp']
  refine ⟨body, _, k, mc, rfl, hbody.symm, hk hs, ?_, hf, rfl, ?_, hm, hh, hsp, hro, ?_, ?_⟩
  · intro d h
    exact hd ▸ hdepth d h
  · exact ⟨blk, hb, by simp [ce, hi, List.drop_one]⟩
  · intro p hpm
    by_cases heq : p.1 = dst
    · refine ⟨.ctor t [payVal, .erased], by simp [MonoEnv.bind, heq], ?_⟩
      rw [hdst p hpm heq]
      exact ⟨rfl, hpay st (by simp [st, IRState.setVReg]), True.intro, True.intro⟩
    · obtain ⟨w, he, hw⟩ := hvars p hpm heq
      refine ⟨w, by simpa [MonoEnv.bind, heq] using he, ?_⟩
      exact matches_write payload v _ p.2 w ((hprotect payload (by simp)).1 p hpm heq)
        (matches_write tag (UInt64.ofNat t) _ p.2 w ((hprotect tag (by simp)).1 p hpm heq)
          (matches_mem caller.st mem p.2 w hw))
  · exact jp_write (hprotect payload (by simp)).2
      (jp_write (hprotect tag (by simp)).2 (jp_mem hjps mem) (UInt64.ofNat t)) v

/-- Pop the helper, take its tag branch, and execute the selected payload reload. -/
private theorem return_payload_step_with {K : KontSpec} {ctx : LowerCtx} {x : Input} {dst : MonoVar}
    {body : MonoCode} {e : MonoEnv} {caller ic ce : IRCursor}
    {parent : Option String} {tag payload : VReg} {t : Nat} {boolPayload : Bool} {s : LowerNode}
    {off : Int16} {blk resume : Block} {mem : UInt64 → UInt8}
    {mc : MonoMach} {k : MonoKont} {ks : List CallFrameRel} {cs : List IRCursor}
    {lbl : String} {args : Array VReg}
    (hw : ResumeWait ctx dst body e caller ks.length parent tag (some payload)
      (.ctorTag t [LowerHelpers.okResultRep boolPayload payload, .erased]) s)
    (hc : caller.stmts = .call (some tag) lbl args :: [])
    (hb : findBlock? caller.func.blocks.toList caller.bid = some blk)
    (hbranch : evalIRTerm blk.term ((caller.st.setMem mem).setVReg tag (UInt64.ofNat t)) =
      .jump s.irLoc.blockId #[])
    (hr : findBlock? caller.func.blocks.toList s.irLoc.blockId = some resume)
    (hp : resume.params = #[])
    (hl : resume.stmts.toList.head? = some (.loadStack .b8 payload off))
    (hi : s.irLoc.stmtIdx = 1)
    (hm : MemAgreeOutside x.privateRegion mc.mem mem)
    (hh : ic.env = mc.host)
    (hsp : caller.st.stackPtr = x.initStackSp + UInt64.ofNat (4096 * ks.length))
    (hro : caller.st.rodataBytes = ctx.target.rodata)
    (v : UInt64) (payVal : MonoVal)
    (hv : loadBytes mem (caller.st.stackPtr + signExt16 off) .b8 = v)
    (hpay : ∀ st' : IRState, st'.vregs payload = v →
      (LowerHelpers.okResultRep boolPayload payload).Matches st' payVal)
    (hseg : IRSegs ctx.target ic ce)
    (hret : ce.Ret (UInt64.ofNat t) mem ic.env)
    (hk : stable (modeOf ctx parent) caller.st
        (((caller.st.setMem mem).setVReg tag (UInt64.ofNat t)).setVReg payload v) →
      K ctx s x
        { caller with bid := s.irLoc.blockId, stmts := resume.stmts.toList.tail
                      st := ((caller.st.setMem mem).setVReg tag (UInt64.ofNat t)).setVReg payload v
                      env := ic.env } k ks cs) :
    ∃ cf, StackSegs ctx.target (ic :: caller :: cs) (cf :: cs) ∧
      StateRelWith K ctx s ks x
        (.running body (e.bind dst (.ctor t [payVal, .erased])) k mc) cf cs := by
  obtain ⟨cf, hload, hrel⟩ := resume_payload_with hw hr hl hi hm hh hsp hro rfl v payVal hv hpay hk
  refine ⟨cf, (StackSegs.of_segs hseg _).trans
    (.step (.pop hc hret) (StackSegs.of_segs ?_ _)), hrel⟩
  refine .step (.jump rfl hb hbranch hr (by simp [hp])) ?_
  simpa [callRet, hostResult, LowerProofs.bindBlockParams, hp, bindParallelVals] using hload

/-- The statically tagged scalar-payload return protocol recognized from actual IR syntax. -/
structure TaggedReturn where
  sourceVar : MonoVar
  signature : Sig
  tag : Nat
  payload : VReg
  tagReg : VReg
  relative : Int16

/-- Payload compatibility check for a tagged fallible return. -/
def checkTaggedPayload (facts : List LowerRegFacts.RegFact) (t : Nat) (sg : Sig)
    (payRep : VarRep) (source : VReg) : Bool :=
  if t == 0 && sg.boolOK then
    LowerHelpers.checkPayloadReturn true facts payRep source &&
      LowerHelpers.payloadModeCompatible true payRep
  else payRep == .reg source

/-- Resolve the return slice directly, or across one empty parameterless `jmp` forwarding block. -/
def resolveReturnSlice (f : Func) (b : Block) (idx : Nat) : Option (List Stmt × Term) :=
  match b.stmts.toList.drop idx, b.term with
  | [], .jmp tgt args =>
    if args == #[] then
      match findBlock? f.blocks.toList tgt with
      | some tb => if tb.params == #[] then some (tb.stmts.toList, tb.term) else none
      | none => none
    else none
  | ss, term => some (ss, term)

private theorem tagged_return_run_resolved (p : Program) (ic : IRCursor) (blk : Block)
    (idx : Nat) (out source tagReg : VReg) (off : Int16) (tag : UInt64)
    (hb : findBlock? ic.func.blocks.toList ic.bid = some blk)
    (htail : ic.stmts = blk.stmts.toList.drop idx)
    (hres : resolveReturnSlice ic.func blk idx =
      some ([.store .b8 out off source, .constImm tagReg tag], .ret tagReg)) :
    ∃ ce, IRSegs p ic ce ∧
      ce.Ret tag (storeBytes ic.st.mem (ic.st.vregs out + signExt16 off) .b8 (ic.st.vregs source))
        ic.env := by
  unfold resolveReturnSlice at hres
  cases hdrop : blk.stmts.toList.drop idx with
  | nil =>
    simp only [hdrop] at hres
    cases hterm : blk.term with
    | jmp tgt args =>
      simp only [hterm] at hres
      split at hres
      next ha =>
        have ha' : args = #[] := eq_of_beq ha
        subst ha'
        cases htb : findBlock? ic.func.blocks.toList tgt with
        | none => simp [htb] at hres
        | some tb =>
          simp only [htb] at hres
          split at hres
          next hp =>
            have hp' : tb.params = #[] := eq_of_beq hp
            injection hres with hpair
            have hstmts : tb.stmts.toList = [.store .b8 out off source, .constImm tagReg tag] :=
              congrArg Prod.fst hpair
            have hterm' : tb.term = .ret tagReg := congrArg Prod.snd hpair
            have hst : LowerProofs.bindBlockParams tb.params #[] ic.st = ic.st := by
              simp [hp', LowerProofs.bindBlockParams, bindParallelVals]
            let ic1 : IRCursor :=
              { ic with
                bid := tgt
                stmts := tb.stmts.toList
                st := LowerProofs.bindBlockParams tb.params #[] ic.st }
            have hj : IRStep p ic ic1 :=
              .jump (htail.trans hdrop) hb (by simp [hterm, evalIRTerm]) htb (by simp [hp'])
            obtain ⟨ce, hseg, hret⟩ := tagged_return_run p ic1 tb out source tagReg off tag
              htb hstmts hterm'
            simpa only [ic1, hst] using (⟨ce, .step hj hseg, hret⟩ :
              ∃ ce, IRSegs p ic ce ∧
                ce.Ret tag (storeBytes ic1.st.mem (ic1.st.vregs out + signExt16 off) .b8
                  (ic1.st.vregs source)) ic1.env)
          next => simp at hres
      next => simp at hres
    | br _ _ _ _ _ | brCmp _ _ _ _ _ _ _ | brCmpImm _ _ _ _ _ _ _ | ret _ | retTagWord _ _ | unreach =>
      simp [hterm] at hres
  | cons s rest =>
    simp only [hdrop, Option.some.injEq, Prod.mk.injEq] at hres
    obtain ⟨hstmts, hterm⟩ := hres
    exact tagged_return_run p ic blk out source tagReg off tag hb
      (htail.trans (hdrop.trans hstmts)) hterm

/-- Unsupported representations, including unproved dynamic tags, are rejected. -/
def taggedReturnWithFacts? (facts : List LowerRegFacts.RegFact) (ctx : LowerCtx)
    (n : LowerNode) : Option TaggedReturn := do
  let .ret v := n.srcCode | none
  let some sg := modeOf ctx n.irLoc.helperLabel? | none
  let some (.ctorTag t [payRep, .erased]) := n.varMap.lookup? v | none
  let f ← n.irLoc.func? ctx.target
  let b ← findBlock? f.blocks.toList n.irLoc.blockId
  let ([.store .b8 out off source, .constImm tagReg tag], .ret tagReg') ←
    resolveReturnSlice f b n.irLoc.stmtIdx | none
  if out = sg.out ∧ checkTaggedPayload facts t sg payRep source = true ∧
      tag = UInt64.ofNat t ∧ tagReg' = tagReg ∧
      (t = 0 ∨ t = 1) ∧ (t = 0 → sg.unitOK = false) ∧
      off.toInt = resultOffset sg (t = 1) then
    pure ⟨v, sg, t, source, tagReg, off⟩
  else none

def taggedReturn? (ctx : LowerCtx) (n : LowerNode) : Option TaggedReturn :=
  taggedReturnWithFacts? [] ctx n

/-- Tagged returns require a pinned positive helper depth and complete dynamic edge coverage. -/
def checkPayloadReturnWithFacts (facts : List LowerRegFacts.RegFact) (ctx : LowerCtx)
    (n : LowerNode) : Bool :=
  n.rule == .fallibleRet && n.irLoc.helperLabel?.isSome &&
  (match n.irLoc.func? ctx.target with | some f => f.isEntry == false | none => false) &&
  (match n.callDepth? with | some (_ + 1) => true | _ => false) &&
  canonicalReturnCoverage ctx.cert.nodes.size n.succs &&
  (taggedReturnWithFacts? facts ctx n).isSome

def checkPayloadReturn (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkPayloadReturnWithFacts [] ctx n

private theorem okResultRep_transfer {boolPayload : Bool} {src dst : VReg}
    {st st' : IRState} {v : MonoVal}
    (h : (LowerHelpers.okResultRep boolPayload src).Matches st v)
    (heq : st'.vregs dst = st.vregs src) :
    (LowerHelpers.okResultRep boolPayload dst).Matches st' v := by
  cases boolPayload with
  | false =>
    cases v
    all_goals simp_all [LowerHelpers.okResultRep, VarRep.Matches]
  | true =>
    cases v
    all_goals simp_all [LowerHelpers.okResultRep, VarRep.Matches]

private theorem ctor_pair_matches {st : IRState} {t : Nat} {rep : VarRep} {val : MonoVal}
    (h : VarRep.Matches st (.ctorTag t [rep, .erased]) val) :
    ∃ a, val = .ctor t [a, .erased] ∧ rep.Matches st a := by
  cases val with
  | scalar => contradiction
  | nat => contradiction
  | erased => contradiction
  | ctor tag vs =>
    obtain ⟨rfl, h⟩ := h
    cases vs with
    | nil => contradiction
    | cons a vs =>
      cases vs with
      | nil => simp [VarRep.MatchesList] at h
      | cons b vs =>
        cases vs with
        | cons => simp [VarRep.MatchesList] at h
        | nil =>
          obtain ⟨ha, hb, _⟩ := h
          have hb' : b = .erased := by
            cases b
            all_goals simp [VarRep.Matches] at hb
            rfl
          exact ⟨a, by rw [hb'], ha⟩

theorem scalar_ctor_matches {st : IRState} {t : Nat} {r : VReg} {val : MonoVal}
    (h : VarRep.Matches st (.ctorTag t [.reg r, .erased]) val) :
    ∃ v, val = .ctor t [.scalar v, .erased] ∧ st.vregs r = v := by
  obtain ⟨a, rfl, ha⟩ := ctor_pair_matches h
  cases a
  all_goals simp_all [VarRep.Matches]

/-- A checked tagged helper return stores the exact payload (with optional register facts) and
    resumes its selected caller arm. -/
theorem checkPayloadReturnWithFacts_step {K : KontSpec}
    (facts : List LowerRegFacts.RegFact) (ctx : LowerCtx) (n : LowerNode)
    (h : checkPayloadReturnWithFacts facts ctx n = true)
    (hempty : ∀ {x ic ks cs sg}, modeOf ctx n.irLoc.helperLabel? = some sg →
      K ctx n x ic [] ks cs → False)
    (hpop : ∀ {x ic dst body e k ks cs sg}, modeOf ctx n.irLoc.helperLabel? = some sg →
      K ctx n x ic (.call dst body e :: k) ks cs →
      ∃ fr ks' caller cs' parent errNode ok err,
        ks = fr :: ks' ∧ cs = caller :: cs' ∧
        FallibleWaitFor ctx x dst body e fr caller ks'.length parent sg errNode ok err ∧
        (∃ ptr,
          caller.stmts.head?.bind (fun st => match st with
            | .call _ _ args => args.toList.getLast?
            | _ => none) = some ptr ∧
          ic.st.vregs sg.out = caller.st.vregs ptr) ∧
        (∀ (s : LowerNode) (j : Nat) (resume blk : Block) (tag reload : VReg) (t : Nat) (off : Int16)
            (mem : UInt64 → UInt8) (host : CompileProofs.SvmMeta) (lbl : String) (args : Array VReg) (v : UInt64),
          (s = ok ∨ s = err) → ctx.cert.nodes[j]? = some s →
          s.irLoc.helperLabel? = parent → s.srcCode = body →
          caller.stmts = .call (some tag) lbl args :: [] →
          findBlock? caller.func.blocks.toList caller.bid = some blk →
          evalIRTerm blk.term ((caller.st.setMem mem).setVReg tag (UInt64.ofNat t)) =
            .jump s.irLoc.blockId #[] →
          findBlock? caller.func.blocks.toList s.irLoc.blockId = some resume →
          resume.params = #[] →
          resume.stmts.toList.head? = some (.loadStack .b8 reload off) →
          loadBytes mem (caller.st.stackPtr + signExt16 off) .b8 = v →
          stable (modeOf ctx parent) caller.st
            (((caller.st.setMem mem).setVReg tag (UInt64.ofNat t)).setVReg reload v) →
          K ctx s x
            { caller with bid := s.irLoc.blockId, stmts := resume.stmts.toList.tail
                          st := ((caller.st.setMem mem).setVReg tag (UInt64.ofNat t)).setVReg reload v
                          env := host } k ks' cs')) :
    ∀ ks x ms ic cs, StateRelWith K ctx n ks x ms ic cs → ABIScratch ctx x ms →
      LowerRegFacts.FactsHold facts ic.st →
      (∀ y, MonoStep ctx.source ctx.rodata ms (.halted y) →
        ∃ ic' z, IRSegs ctx.target ic ic' ∧ ic'.Ret z.retCode z.finalMem z.finalHost ∧ ObsEq x y z) ∧
      (∀ code env k mc, MonoStep ctx.source ctx.rodata ms (.running code env k mc) →
        ∃ j ∈ n.succs, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
          StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
          StateRelWith K ctx n' ks' x (.running code env k mc) ic' cs') := by
  simp only [checkPayloadReturnWithFacts, LowerHelpers.canonicalReturnCoverage_iff,
    Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hedges⟩, h⟩ := h
  obtain ⟨site, hsite⟩ := Option.isSome_iff_exists.mp h
  unfold taggedReturnWithFacts? at hsite
  dsimp only [Bind.bind, Option.bind, Pure.pure] at hsite
  split at hsite
  all_goals try contradiction
  rename_i v hcode
  split at hsite
  all_goals try contradiction
  rename_i sg hmode
  split at hsite
  all_goals try contradiction
  rename_i t payRep hlookup
  split at hsite
  all_goals try contradiction
  rename_i f hf
  try dsimp only at hsite
  split at hsite
  all_goals try contradiction
  rename_i blk hblk
  try dsimp only at hsite
  split at hsite
  all_goals try contradiction
  rename_i _ hres
  dsimp only at hsite
  split at hsite
  all_goals try contradiction
  rename_i out off source tagReg tag tagReg'
  split at hsite
  all_goals try contradiction
  rename_i hchecks
  obtain ⟨hout, hpayOK, htag, hterm, htags, hunit, hoff⟩ := hchecks
  subst out tag tagReg'
  have hres' : resolveReturnSlice f blk n.irLoc.stmtIdx =
      some ([.store .b8 sg.out off source, .constImm tagReg (UInt64.ofNat t)], .ret tagReg) :=
    hres
  intro ks x ms ic cs hrel _ hhere
  obtain ⟨code, env, k, mc, hms, hc, hk, hd, hfunc, hb,
    ⟨b, hblock, htail⟩, hm, hh, hsp, hro, hv, hj⟩ := hrel
  have hff : f = ic.func := Option.some.inj (hf.symm.trans hfunc)
  subst f
  rw [← hb, hblock] at hblk
  cases Option.some.inj hblk
  obtain ⟨val, heval, hmatch⟩ := hv _ (LowerControl.lookup_mem hlookup)
  obtain ⟨payVal, rfl, hpayMatch⟩ := ctor_pair_matches hmatch
  have hboolMatch : (LowerHelpers.okResultRep (t == 0 && sg.boolOK) source).Matches ic.st payVal := by
    unfold checkTaggedPayload at hpayOK
    by_cases htb : (t == 0 && sg.boolOK) = true
    · simp only [htb, ↓reduceIte, Bool.and_eq_true] at hpayOK ⊢
      exact LowerHelpers.payloadReturn_sound hpayOK.1 hpayOK.2 hhere hpayMatch
    · have htbf : (t == 0 && sg.boolOK) = false := Bool.eq_false_iff.mpr htb
      simp only [htbf, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hpayOK ⊢
      subst payRep
      exact hpayMatch
  let value : UInt64 := ic.st.vregs source
  obtain ⟨ce, hseg, hret⟩ := tagged_return_run_resolved ctx.target ic blk n.irLoc.stmtIdx
    sg.out source tagReg off (UInt64.ofNat t) hblock htail hres'
  subst ms
  rw [hc, hcode]
  refine ⟨?_, ?_⟩
  · intro y hstep
    cases hstep with
    | retTop he =>
      exact False.elim (hempty hmode hk)
  · intro code' env' k' mc' hstep
    cases hstep with
    | @retFrame _ _ dst _ saved _ _ _ he =>
      rw [heval] at he
      cases he
      obtain ⟨fr, ks, caller, cs, parent, errNode, ok, err, rfl, rfl, hw, hp, hrestore⟩ :=
        hpop hmode hk
      obtain ⟨lbl, args, rest, tag, ptr, base, okOff, errOff,
        blk, okBlk, errBlk, okPayload, errPayload, hcall, hdst, hlast, hptr,
        hclass, hstack, hro', hparent, hok, herr, hb', hrest, hbranch,
        hokBlk, herrBlk, hokParams, herrParams, hokOff, herrOff, hokExact,
        herrExact, hokSlot, herrSlot, hsep, hokPrivate, herrPrivate,
        hokWait, herrLoad, herrIdx, herrWait⟩ := hw
      obtain ⟨ptr', hptr', houtput⟩ := hp
      have hptrEq : ptr' = ptr := by
        rw [hcall] at hptr'
        simp only [List.head?_cons, Option.bind_some] at hptr'
        exact Option.some.inj (hptr'.symm.trans hlast)
      subst ptr'
      subst rest
      have finish (boolPayload : Bool) (s : LowerNode) (j : Nat) (resume : Block) (reload : VReg)
          (slot : Int16) (hchoice : s = ok ∨ s = err)
          (hbm : (LowerHelpers.okResultRep boolPayload source).Matches ic.st payVal)
          (hs : ctx.cert.nodes[j]? = some s)
          (hsBlk : findBlock? caller.func.blocks.toList s.irLoc.blockId = some resume)
          (hsParams : resume.params = #[])
          (hsLoad : resume.stmts.toList.head? = some (.loadStack .b8 reload slot))
          (hsIdx : s.irLoc.stmtIdx = 1)
          (hsWait : ResumeWait ctx dst code' saved caller ks.length parent tag (some reload)
            (.ctorTag t [LowerHelpers.okResultRep boolPayload reload, .erased]) s)
          (hsOffset : slot.toInt = base.toInt + off.toInt)
          (hsPrivate : PrivateWord x caller.st.stackPtr slot)
          (hsBranch : evalIRTerm blk.term
            ((caller.st.setMem (storeBytes ic.st.mem
              (ic.st.vregs sg.out + signExt16 off) .b8 value)).setVReg tag
                (UInt64.ofNat t)) = .jump s.irLoc.blockId #[]) :
          ∃ j ∈ n.succs, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
            StackSegs ctx.target (ic :: caller :: cs) (ic' :: cs') ∧
            StateRelWith K ctx n' ks' x
              (.running code' (saved.bind dst (.ctor t [payVal, .erased])) k' mc) ic' cs' := by
        have haddr : ic.st.vregs sg.out + signExt16 off =
            caller.st.stackPtr + signExt16 slot := by
          rw [houtput, hptr]
          exact offset_add _ _ _ _ hsOffset
        have hm' := private_store hm hsPrivate value
        rw [← haddr] at hm'
        have hv' : loadBytes
            (storeBytes ic.st.mem (ic.st.vregs sg.out + signExt16 off) .b8 value)
            (caller.st.stackPtr + signExt16 slot) .b8 = value := by
          rw [haddr]
          exact pack_roundtrip _ _ _ _
        obtain ⟨cf, hsteps, hrel⟩ := return_payload_step_with hsWait hcall hb' hsBranch hsBlk
          hsParams hsLoad hsIdx hm' hh hstack hro' value payVal hv'
          (fun st' hreg => okResultRep_transfer hbm hreg) hseg hret
          (fun hst => hrestore s j resume blk tag reload t slot _ ic.env lbl args value
            hchoice hs hsWait.2.1 hsWait.1 hcall hb' hsBranch hsBlk hsParams hsLoad hv' hst)
        have hj : j ∈ n.succs := by
          have hlt := Array.getElem?_eq_some_iff.mp hs
          exact List.contains_iff_mem.mp (hedges j (List.mem_range.mpr hlt.1))
        exact ⟨j, hj, s, ks, cf, cs, hs, hsteps, hrel⟩
      rcases htags with ht | ht
      · subst t
        have hu := hunit rfl
        simp only [hu, Bool.false_eq_true, ↓reduceIte] at hokWait
        obtain ⟨r, hr, hload, hidx, hwait⟩ := hokWait
        apply finish sg.boolOK ok fr.retNode okBlk r okOff (Or.inl rfl)
          (by simpa using hboolMatch) hok hokBlk hokParams hload hidx
          (by simpa [Sig.okPayloadRep] using hwait)
        · simpa [hoff] using hokOff
        · exact hokPrivate
        · simp [hbranch, evalIRTerm, IRState.setVReg, CmpOp.evalU64,
            show signExt32 (0 : Int32) = 0 from rfl]
      · subst t
        apply finish false err errNode errBlk errPayload errOff (Or.inr rfl)
          (by simpa using hboolMatch) herr herrBlk herrParams
          herrLoad herrIdx (by simpa [LowerHelpers.okResultRep] using herrWait)
        · simpa [hoff] using herrOff
        · exact herrPrivate
        · simp [hbranch, evalIRTerm, IRState.setVReg, CmpOp.evalU64,
            show signExt32 (0 : Int32) = 0 from rfl]

/-- A checked tagged helper return stores the exact payload and resumes its selected caller arm. -/
theorem checkPayloadReturn_sound_with {K : KontSpec} (ctx : LowerCtx) (n : LowerNode)
    (h : checkPayloadReturn ctx n = true)
    (hempty : ∀ {x ic ks cs sg}, modeOf ctx n.irLoc.helperLabel? = some sg →
      K ctx n x ic [] ks cs → False)
    (hpop : ∀ {x ic dst body e k ks cs sg}, modeOf ctx n.irLoc.helperLabel? = some sg →
      K ctx n x ic (.call dst body e :: k) ks cs →
      ∃ fr ks' caller cs' parent errNode ok err,
        ks = fr :: ks' ∧ cs = caller :: cs' ∧
        FallibleWaitFor ctx x dst body e fr caller ks'.length parent sg errNode ok err ∧
        (∃ ptr,
          caller.stmts.head?.bind (fun st => match st with
            | .call _ _ args => args.toList.getLast?
            | _ => none) = some ptr ∧
          ic.st.vregs sg.out = caller.st.vregs ptr) ∧
        (∀ (s : LowerNode) (j : Nat) (resume blk : Block) (tag reload : VReg) (t : Nat) (off : Int16)
            (mem : UInt64 → UInt8) (host : CompileProofs.SvmMeta) (lbl : String) (args : Array VReg) (v : UInt64),
          (s = ok ∨ s = err) → ctx.cert.nodes[j]? = some s →
          s.irLoc.helperLabel? = parent → s.srcCode = body →
          caller.stmts = .call (some tag) lbl args :: [] →
          findBlock? caller.func.blocks.toList caller.bid = some blk →
          evalIRTerm blk.term ((caller.st.setMem mem).setVReg tag (UInt64.ofNat t)) =
            .jump s.irLoc.blockId #[] →
          findBlock? caller.func.blocks.toList s.irLoc.blockId = some resume →
          resume.params = #[] →
          resume.stmts.toList.head? = some (.loadStack .b8 reload off) →
          loadBytes mem (caller.st.stackPtr + signExt16 off) .b8 = v →
          stable (modeOf ctx parent) caller.st
            (((caller.st.setMem mem).setVReg tag (UInt64.ofNat t)).setVReg reload v) →
          K ctx s x
            { caller with bid := s.irLoc.blockId, stmts := resume.stmts.toList.tail
                          st := ((caller.st.setMem mem).setVReg tag (UInt64.ofNat t)).setVReg reload v
                          env := host } k ks' cs')) :
    NodeSimulationWith K (ABIScratch ctx) ctx n :=
  fun ks x ms ic cs hrel hinv =>
    checkPayloadReturnWithFacts_step [] ctx n h hempty hpop ks x ms ic cs hrel hinv
      (fun _ hf => nomatch hf)

theorem checkPayloadReturn_sound (ctx : LowerCtx) (n : LowerNode)
    (h : checkPayloadReturn ctx n = true) : ABISim ctx n := by
  apply checkPayloadReturn_sound_with (K := abiK) ctx n h
  · intro x ic ks cs sg hmode hk
    change Frames ctx x (modeOf ctx n.irLoc.helperLabel?) ic.st [] ks cs at hk
    rw [hmode] at hk
    cases hk
  · intro x ic dst body e k ks cs sg hmode hk
    change Frames ctx x (modeOf ctx n.irLoc.helperLabel?) ic.st _ ks cs at hk
    rw [hmode] at hk
    cases hk with
    | @cons _ _ _ _ _ _ fr ks' caller cs' parent hw hp hrest =>
      obtain ⟨errNode, ok, err, hwf⟩ := hw
      refine ⟨fr, ks', caller, cs', parent, errNode, ok, err, rfl, rfl, hwf, hp sg rfl, ?_⟩
      intro s j resume blk tag reload t off mem host lbl args v _ _ hpar _ _ _ _ _ _ _ _ hst
      simpa only [abiK, hpar] using Frames.transport hrest hst

/-- Unit success materializes and stores zero before returning the zero tag. -/
def unitReturn? (ctx : LowerCtx) (n : LowerNode) : Option (Sig × VReg × VReg × Int16) := do
  let .ret v := n.srcCode | none
  let some sg := modeOf ctx n.irLoc.helperLabel? | none
  let some (.ctorTag 0 [payRep, .erased]) := n.varMap.lookup? v | none
  if sg.unitOK = false ∨ sg.unitPayloadAccepts payRep = false then none else do
    let f ← n.irLoc.func? ctx.target
    let b ← findBlock? f.blocks.toList n.irLoc.blockId
    let [.constImm payload 0, .store .b8 out off source, .constImm tagReg 0] :=
      b.stmts.toList.drop n.irLoc.stmtIdx | none
    if out = sg.out ∧ source = payload ∧ payload ≠ out ∧ b.term = .ret tagReg ∧
        off.toInt = resultOffset sg false then pure (sg, payload, tagReg, off) else none

/-- Unit returns share the same structural depth and edge-coverage requirements. -/
def checkUnitReturn (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .fallibleRet && n.irLoc.helperLabel?.isSome &&
  (match n.irLoc.func? ctx.target with | some f => f.isEntry == false | none => false) &&
  (match n.callDepth? with | some (_ + 1) => true | _ => false) &&
  canonicalReturnCoverage ctx.cert.nodes.size n.succs && (unitReturn? ctx n).isSome

private theorem unit_return_run (p : Program) (ic : IRCursor) (blk : Block)
    (out payload tagReg : VReg) (off : Int16)
    (hblk : findBlock? ic.func.blocks.toList ic.bid = some blk)
    (hstmts : ic.stmts = [.constImm payload 0, .store .b8 out off payload, .constImm tagReg 0])
    (hterm : blk.term = .ret tagReg) (hne : payload ≠ out) :
    ∃ ce, IRSegs p ic ce ∧ ce.Ret 0
      (storeBytes ic.st.mem (ic.st.vregs out + signExt16 off) .b8 0) ic.env := by
  let c1 : IRCursor :=
    { ic with stmts := [.store .b8 out off payload, .constImm tagReg 0]
              st := ic.st.setVReg payload 0 }
  obtain ⟨ce, hs, hr⟩ := tagged_return_run p c1 blk out payload tagReg off 0 hblk rfl hterm
  refine ⟨ce, .step (.plain hstmts rfl rfl) hs, ?_⟩
  simpa [c1, IRState.setVReg, Ne.symm hne] using hr

private theorem unitPayload_of_accepts (sg : Sig) (r : VarRep) (st st' : IRState) (a : MonoVal)
    (ha : sg.unitPayloadAccepts r = true) (hm : r.Matches st a) :
    sg.unitPayload.Matches st' a := by
  cases hany : sg.anyUnit with
  | true =>
    simp only [Sig.unitPayloadAccepts, Sig.unitPayload, hany, ↓reduceIte,
      Bool.or_eq_true, beq_iff_eq] at ha ⊢
    rcases ha with (rfl | rfl) | rfl
    · cases a
      all_goals simp_all [VarRep.Matches]
    · cases a with
      | ctor t fs =>
        obtain ⟨rfl, hfs⟩ := hm
        cases fs
        · exact Or.inr rfl
        · simp [VarRep.MatchesList] at hfs
      | _ => simp [VarRep.Matches] at hm
    · exact hm
  | false =>
    cases huc : sg.unitCtor with
    | true =>
      simp only [Sig.unitPayloadAccepts, Sig.unitPayload, hany, huc, Bool.false_eq_true,
        ↓reduceIte, beq_iff_eq] at ha ⊢
      subst r
      cases a with
      | ctor t fs =>
        obtain ⟨rfl, hfs⟩ := hm
        cases fs
        · exact ⟨rfl, True.intro⟩
        · simp [VarRep.MatchesList] at hfs
      | _ => simp [VarRep.Matches] at hm
    | false =>
      simp only [Sig.unitPayloadAccepts, Sig.unitPayload, hany, huc, Bool.false_eq_true,
        ↓reduceIte, beq_iff_eq] at ha ⊢
      subst r
      cases a
      all_goals simp_all [VarRep.Matches]

private theorem resume_unit_with {K : KontSpec} {ctx : LowerCtx} {x : Input} {dst : MonoVar} {sg : Sig}
    {body : MonoCode} {e : MonoEnv} {caller : IRCursor} {parent : Option String}
    {tag : VReg} {s : LowerNode} {blk : Block} {mem : UInt64 → UInt8} {host : CompileProofs.SvmMeta}
    {mc : MonoMach} {k : MonoKont} {ks : List CallFrameRel} {cs : List IRCursor}
    (pay : MonoVal) (hpay : sg.unitPayload.Matches ((caller.st.setMem mem).setVReg tag 0) pay)
    (hw : ResumeWait ctx dst body e caller ks.length parent tag none
      (.ctorTag 0 [sg.unitPayload, .erased]) s)
    (hb : findBlock? caller.func.blocks.toList s.irLoc.blockId = some blk)
    (hi : s.irLoc.stmtIdx = 0)
    (hm : MemAgreeOutside x.privateRegion mc.mem mem)
    (hh : host = mc.host)
    (hsp : caller.st.stackPtr = x.initStackSp + UInt64.ofNat (4096 * ks.length))
    (hro : caller.st.rodataBytes = ctx.target.rodata)
    (hk : stable (modeOf ctx parent) caller.st ((caller.st.setMem mem).setVReg tag 0) →
      K ctx s x
        { caller with bid := s.irLoc.blockId, stmts := blk.stmts.toList
                      st := (caller.st.setMem mem).setVReg tag 0, env := host } k ks cs) :
    StateRelWith K ctx s ks x
      (.running body (e.bind dst (.ctor 0 [pay, .erased])) k mc)
      { caller with bid := s.irLoc.blockId, stmts := blk.stmts.toList
                    st := (caller.st.setMem mem).setVReg tag 0, env := host } cs := by
  obtain ⟨hbody, hparent, hf, hdepth, hmem, hdst, hvars, hjps, hprotect, hout⟩ := hw
  have hs : stable (modeOf ctx parent) caller.st ((caller.st.setMem mem).setVReg tag 0) := by
    intro sg' hm
    have hn := hout sg' hm
    have ht : sg'.out ≠ tag := by simpa using fun h => hn (by simp [h])
    simp [IRState.setVReg, IRState.setMem, ht]
  refine ⟨body, _, k, mc, rfl, hbody.symm, hk hs, hdepth, hf, rfl,
    ⟨blk, hb, by simp [hi]⟩, hm, hh, hsp, hro, ?_, ?_⟩
  · intro p hp
    by_cases heq : p.1 = dst
    · refine ⟨.ctor 0 [pay, .erased], by simp [MonoEnv.bind, heq], ?_⟩
      rw [hdst p hp heq]
      exact ⟨rfl, hpay, True.intro, True.intro⟩
    · obtain ⟨v, he, hw⟩ := hvars p hp heq
      exact ⟨v, by simpa [MonoEnv.bind, heq] using he,
        matches_write tag 0 _ p.2 v ((hprotect tag (by simp)).1 p hp heq)
          (matches_mem caller.st mem p.2 v hw)⟩
  · exact jp_write (hprotect tag (by simp)).2 (jp_mem hjps mem) 0

/-- A checked erased or unit-ctor success executes its zero store and resumes without a payload reload. -/
theorem checkUnitReturn_sound_with {K : KontSpec} (ctx : LowerCtx) (n : LowerNode)
    (h : checkUnitReturn ctx n = true)
    (hempty : ∀ {x ic ks cs sg}, modeOf ctx n.irLoc.helperLabel? = some sg →
      K ctx n x ic [] ks cs → False)
    (hpop : ∀ {x ic dst body e k ks cs sg}, modeOf ctx n.irLoc.helperLabel? = some sg →
      K ctx n x ic (.call dst body e :: k) ks cs →
      ∃ fr ks' caller cs' parent errNode ok err,
        ks = fr :: ks' ∧ cs = caller :: cs' ∧
        FallibleWaitFor ctx x dst body e fr caller ks'.length parent sg errNode ok err ∧
        (∃ ptr,
          caller.stmts.head?.bind (fun st => match st with
            | .call _ _ args => args.toList.getLast?
            | _ => none) = some ptr ∧
          ic.st.vregs sg.out = caller.st.vregs ptr) ∧
        (∀ (blk okBlk : Block) (tag : VReg) (mem : UInt64 → UInt8) (host : CompileProofs.SvmMeta)
            (lbl : String) (args : Array VReg),
          ctx.cert.nodes[fr.retNode]? = some ok →
          ok.irLoc.helperLabel? = parent → ok.srcCode = body →
          caller.stmts = .call (some tag) lbl args :: [] →
          findBlock? caller.func.blocks.toList caller.bid = some blk →
          evalIRTerm blk.term ((caller.st.setMem mem).setVReg tag 0) =
            .jump ok.irLoc.blockId #[] →
          findBlock? caller.func.blocks.toList ok.irLoc.blockId = some okBlk →
          okBlk.params = #[] →
          stable (modeOf ctx parent) caller.st ((caller.st.setMem mem).setVReg tag 0) →
          K ctx ok x
            { caller with bid := ok.irLoc.blockId, stmts := okBlk.stmts.toList
                          st := (caller.st.setMem mem).setVReg tag 0, env := host } k ks' cs')) :
    NodeSimulationWith K (ABIScratch ctx) ctx n := by
  simp only [checkUnitReturn, LowerHelpers.canonicalReturnCoverage_iff, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hedges⟩, h⟩ := h
  obtain ⟨site, hsite⟩ := Option.isSome_iff_exists.mp h
  unfold unitReturn? at hsite
  dsimp only [Bind.bind, Option.bind, Pure.pure] at hsite
  split at hsite
  all_goals try contradiction
  rename_i v hcode
  split at hsite
  all_goals try contradiction
  rename_i sg hmode
  split at hsite
  all_goals try contradiction
  rename_i payRep hlookup
  split at hsite
  all_goals try contradiction
  rename_i hchecks
  have hunit : sg.unitOK = true := by
    cases hu : sg.unitOK
    · exact False.elim (hchecks (Or.inl hu))
    · rfl
  have hacc : sg.unitPayloadAccepts payRep = true := by
    cases ha : sg.unitPayloadAccepts payRep
    · exact False.elim (hchecks (Or.inr ha))
    · rfl
  try dsimp only at hsite
  split at hsite
  all_goals try contradiction
  rename_i f hf
  try dsimp only at hsite
  split at hsite
  all_goals try contradiction
  rename_i blk hblk
  try dsimp only at hsite
  split at hsite
  all_goals try contradiction
  rename_i payload out off source tagReg hstmts
  split at hsite
  all_goals try contradiction
  rename_i hchecks'
  obtain ⟨hout, hsource, hne, hterm, hoff⟩ := hchecks'
  subst out source
  intro ks x ms ic cs hrel _
  obtain ⟨code, env, k, mc, hms, hc, hk, hd, hfunc, hb,
    ⟨b, hblock, htail⟩, hm, hh, hsp, hro, hv, hj⟩ := hrel
  have hff : f = ic.func := Option.some.inj (hf.symm.trans hfunc)
  subst f
  rw [← hb, hblock] at hblk
  cases Option.some.inj hblk
  obtain ⟨val, heval, hmatch⟩ := hv _ (LowerControl.lookup_mem hlookup)
  obtain ⟨pay, rfl, hpayMatch⟩ := ctor_pair_matches hmatch
  obtain ⟨ce, hseg, hret⟩ := unit_return_run ctx.target ic blk sg.out payload tagReg off
    hblock (htail.trans hstmts) hterm hne
  subst ms
  rw [hc, hcode]
  refine ⟨?_, ?_⟩
  · intro y hstep
    cases hstep with
    | retTop he =>
      exact False.elim (hempty hmode hk)
  · intro code' env' k' mc' hstep
    cases hstep with
    | @retFrame _ _ dst _ saved _ _ _ he =>
      rw [heval] at he
      cases he
      obtain ⟨fr, ks, caller, cs, parent, errNode, ok, err, rfl, rfl, hw, hp, hrestore⟩ :=
        hpop hmode hk
      obtain ⟨lbl, args, rest, tag, ptr, base, okOff, errOff,
        blk, okBlk, errBlk, okPayload, errPayload, hcall, hdst, hlast, hptr,
        hclass, hstack, hro', hparent, hok, herr, hb', hrest, hbranch,
        hokBlk, herrBlk, hokParams, herrParams, hokOff, herrOff, hokExact,
        herrExact, hokSlot, herrSlot, hsep, hokPrivate, herrPrivate,
        hokWait, herrLoad, herrIdx, herrWait⟩ := hw
      simp only [hunit, ↓reduceIte] at hokWait
      obtain ⟨_, hidx, hwait⟩ := hokWait
      obtain ⟨ptr', hptr', houtput⟩ := hp
      have hptrEq : ptr' = ptr := by
        rw [hcall] at hptr'
        simp only [List.head?_cons, Option.bind_some] at hptr'
        exact Option.some.inj (hptr'.symm.trans hlast)
      subst ptr'
      subst rest
      have haddr : ic.st.vregs sg.out + signExt16 off = caller.st.stackPtr + signExt16 okOff := by
        rw [houtput, hptr]
        exact offset_add _ _ _ _ (by simpa [hoff] using hokOff)
      let mem := storeBytes ic.st.mem (ic.st.vregs sg.out + signExt16 off) .b8 0
      have hm' : MemAgreeOutside x.privateRegion mc.mem mem := by
        dsimp only [mem]
        rw [haddr]
        exact private_store hm hokPrivate 0
      let cr := callRet caller (some tag) [] 0 mem ic.env
      let cf : IRCursor := { cr with bid := ok.irLoc.blockId, stmts := okBlk.stmts.toList }
      have hbr : evalIRTerm blk.term cr.st = .jump ok.irLoc.blockId #[] := by
        simp [cr, callRet, hostResult, hbranch, evalIRTerm, IRState.setVReg, CmpOp.evalU64,
          show signExt32 (0 : Int32) = 0 from rfl]
      have hload : IRSegs ctx.target cr cf := by
        simpa [cf, LowerProofs.bindBlockParams, hokParams, bindParallelVals] using
          (IRSegs.single (IRStep.jump (p := ctx.target) (c := cr) rfl hb' hbr hokBlk
            (by simp [hokParams])))
      have hrel := resume_unit_with pay
        (unitPayload_of_accepts sg payRep ic.st _ pay hacc hpayMatch)
        hwait hokBlk hidx hm' hh hstack hro'
        (fun hst => hrestore blk okBlk tag mem ic.env lbl args hok hwait.2.1 hwait.1
          hcall hb' hbr hokBlk hokParams hst)
      have hj : fr.retNode ∈ n.succs := by
        have hlt := Array.getElem?_eq_some_iff.mp hok
        exact List.contains_iff_mem.mp (hedges _ (List.mem_range.mpr hlt.1))
      refine ⟨fr.retNode, hj, ok, ks, cf, cs, hok,
        (StackSegs.of_segs hseg _).trans
          (.step (.pop hcall hret) (StackSegs.of_segs hload _)), ?_⟩
      simpa [cf, cr, callRet, hostResult] using hrel

theorem checkUnitReturn_sound (ctx : LowerCtx) (n : LowerNode)
    (h : checkUnitReturn ctx n = true) : ABISim ctx n := by
  apply checkUnitReturn_sound_with (K := abiK) ctx n h
  · intro x ic ks cs sg hmode hk
    change Frames ctx x (modeOf ctx n.irLoc.helperLabel?) ic.st [] ks cs at hk
    rw [hmode] at hk
    cases hk
  · intro x ic dst body e k ks cs sg hmode hk
    change Frames ctx x (modeOf ctx n.irLoc.helperLabel?) ic.st _ ks cs at hk
    rw [hmode] at hk
    cases hk with
    | @cons _ _ _ _ _ _ fr ks' caller cs' parent hw hp hrest =>
      obtain ⟨errNode, ok, err, hwf⟩ := hw
      refine ⟨fr, ks', caller, cs', parent, errNode, ok, err, rfl, rfl, hwf, hp sg rfl, ?_⟩
      intro blk okBlk tag mem host lbl args _ hpar _ _ _ _ _ _ hst
      simpa only [abiK, hpar] using Frames.transport hrest hst

/-- Public tagged-return validator with register facts, including Bool and Unit conventions. -/
def checkFallibleReturnWithFacts (facts : List LowerRegFacts.RegFact) (ctx : LowerCtx)
    (n : LowerNode) : Bool :=
  checkPayloadReturnWithFacts facts ctx n || checkUnitReturn ctx n

/-- Public tagged-return validator, including the erased Unit-success convention. -/
def checkFallibleReturn (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkFallibleReturnWithFacts [] ctx n

/-- Every accepted tagged return follows the saved caller protocol. -/
theorem checkFallibleReturn_sound (ctx : LowerCtx) (n : LowerNode)
    (h : checkFallibleReturn ctx n = true) : ABISim ctx n := by
  rcases Bool.or_eq_true_iff.mp h with hp | hu
  · exact checkPayloadReturn_sound ctx n hp
  · exact checkUnitReturn_sound ctx n hu

/-- Tagged return parser using a precomputed `ModeTable`. -/
def taggedReturnWithFactsMode? (mt : ModeTable) (facts : List LowerRegFacts.RegFact)
    (ctx : LowerCtx) (n : LowerNode) : Option TaggedReturn := do
  let .ret v := n.srcCode | none
  let some sg := modeOfWith mt n.irLoc.helperLabel? | none
  let some (.ctorTag t [payRep, .erased]) := n.varMap.lookup? v | none
  let f ← n.irLoc.func? ctx.target
  let b ← findBlock? f.blocks.toList n.irLoc.blockId
  let ([.store .b8 out off source, .constImm tagReg tag], .ret tagReg') ←
    resolveReturnSlice f b n.irLoc.stmtIdx | none
  if out = sg.out ∧ checkTaggedPayload facts t sg payRep source = true ∧
      tag = UInt64.ofNat t ∧ tagReg' = tagReg ∧
      (t = 0 ∨ t = 1) ∧ (t = 0 → sg.unitOK = false) ∧
      off.toInt = resultOffset sg (t = 1) then
    pure ⟨v, sg, t, source, tagReg, off⟩
  else none

theorem taggedReturnWithFactsMode?_buildModeTable (facts : List LowerRegFacts.RegFact)
    (ctx : LowerCtx) (n : LowerNode) :
    taggedReturnWithFactsMode? (buildModeTable ctx) facts ctx n =
      taggedReturnWithFacts? facts ctx n := by
  unfold taggedReturnWithFactsMode? taggedReturnWithFacts?
  simp only [modeOfWith_buildModeTable]

/-- Payload return validator using a precomputed `ModeTable`. -/
def checkPayloadReturnWithFactsMode (mt : ModeTable) (facts : List LowerRegFacts.RegFact)
    (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .fallibleRet && n.irLoc.helperLabel?.isSome &&
  (match n.irLoc.func? ctx.target with | some f => f.isEntry == false | none => false) &&
  (match n.callDepth? with | some (_ + 1) => true | _ => false) &&
  canonicalReturnCoverage ctx.cert.nodes.size n.succs &&
  (taggedReturnWithFactsMode? mt facts ctx n).isSome

theorem checkPayloadReturnWithFactsMode_buildModeTable (facts : List LowerRegFacts.RegFact)
    (ctx : LowerCtx) (n : LowerNode) :
    checkPayloadReturnWithFactsMode (buildModeTable ctx) facts ctx n =
      checkPayloadReturnWithFacts facts ctx n := by
  simp only [checkPayloadReturnWithFactsMode, checkPayloadReturnWithFacts,
    taggedReturnWithFactsMode?_buildModeTable]

/-- Unit return parser using a precomputed `ModeTable`. -/
def unitReturnWith? (mt : ModeTable) (ctx : LowerCtx) (n : LowerNode) :
    Option (Sig × VReg × VReg × Int16) := do
  let .ret v := n.srcCode | none
  let some sg := modeOfWith mt n.irLoc.helperLabel? | none
  let some (.ctorTag 0 [payRep, .erased]) := n.varMap.lookup? v | none
  if sg.unitOK = false ∨ sg.unitPayloadAccepts payRep = false then none else do
    let f ← n.irLoc.func? ctx.target
    let b ← findBlock? f.blocks.toList n.irLoc.blockId
    let [.constImm payload 0, .store .b8 out off source, .constImm tagReg 0] :=
      b.stmts.toList.drop n.irLoc.stmtIdx | none
    if out = sg.out ∧ source = payload ∧ payload ≠ out ∧ b.term = .ret tagReg ∧
        off.toInt = resultOffset sg false then pure (sg, payload, tagReg, off) else none

theorem unitReturnWith?_buildModeTable (ctx : LowerCtx) (n : LowerNode) :
    unitReturnWith? (buildModeTable ctx) ctx n = unitReturn? ctx n := by
  unfold unitReturnWith? unitReturn?
  simp only [modeOfWith_buildModeTable]

/-- Unit return validator using a precomputed `ModeTable`. -/
def checkUnitReturnWith (mt : ModeTable) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .fallibleRet && n.irLoc.helperLabel?.isSome &&
  (match n.irLoc.func? ctx.target with | some f => f.isEntry == false | none => false) &&
  (match n.callDepth? with | some (_ + 1) => true | _ => false) &&
  canonicalReturnCoverage ctx.cert.nodes.size n.succs && (unitReturnWith? mt ctx n).isSome

theorem checkUnitReturnWith_buildModeTable (ctx : LowerCtx) (n : LowerNode) :
    checkUnitReturnWith (buildModeTable ctx) ctx n = checkUnitReturn ctx n := by
  simp only [checkUnitReturnWith, checkUnitReturn, unitReturnWith?_buildModeTable]

/-- Fallible return validator with register facts using a precomputed `ModeTable`. -/
def checkFallibleReturnWithFactsMode (mt : ModeTable) (facts : List LowerRegFacts.RegFact)
    (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkPayloadReturnWithFactsMode mt facts ctx n || checkUnitReturnWith mt ctx n

theorem checkFallibleReturnWithFactsMode_buildModeTable (facts : List LowerRegFacts.RegFact)
    (ctx : LowerCtx) (n : LowerNode) :
    checkFallibleReturnWithFactsMode (buildModeTable ctx) facts ctx n =
      checkFallibleReturnWithFacts facts ctx n := by
  simp only [checkFallibleReturnWithFactsMode, checkFallibleReturnWithFacts,
    checkPayloadReturnWithFactsMode_buildModeTable, checkUnitReturnWith_buildModeTable]

/-- Fallible return validator using a precomputed `ModeTable`. -/
def checkFallibleReturnWith (mt : ModeTable) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkFallibleReturnWithFactsMode mt [] ctx n

theorem checkFallibleReturnWith_buildModeTable (ctx : LowerCtx) (n : LowerNode) :
    checkFallibleReturnWith (buildModeTable ctx) ctx n = checkFallibleReturn ctx n := by
  simp only [checkFallibleReturnWith, checkFallibleReturn,
    checkFallibleReturnWithFactsMode_buildModeTable]

/-! Concrete regressions for the foundational parsers and the generalized interface. -/

namespace Examples

def eightTail : MonoCode := .letBind 8 (.app `eight
  [.var 0, .var 1, .var 2, .var 3, .var 4, .var 5, .var 6, .var 7]) (.ret 8)

def eightBody : MonoCode :=
  .letBind 1 (.atom (.lit (.uint64 1)))
      (.letBind 2 (.atom (.lit (.uint64 2)))
      (.letBind 3 (.atom (.lit (.uint64 3)))
      (.letBind 4 (.atom (.lit (.uint64 4)))
      (.letBind 5 (.atom (.lit (.uint64 5)))
      (.letBind 6 (.atom (.lit (.uint64 6)))
      (.letBind 7 (.atom (.lit (.uint64 42)))
      (eightTail)))))))

def eightSrc : MonoProgram :=
  ⟨`entry, [⟨`entry, [0], eightBody⟩, ⟨`eight, [10, 11, 12, 13, 14, 15, 16, 17], .ret 17⟩]⟩

def eightHelper : Func :=
  { name := "eight", labelPrefix := "eight", isEntry := false, params := #[0, 1, 2, 3, 4]
    blocks := #[⟨0, #[], #[.load .b8 5 4 0, .load .b8 6 4 8, .load .b8 7 4 16, .load .b8 8 4 24],
      .ret 8⟩] }

def eightIR (second : Int16) : Program :=
  { entry :=
      { name := "entry", params := #[0], stackAllocBytes := 32
        blocks := #[⟨0, #[], #[.constImm 1 1, .constImm 2 2, .constImm 3 3,
        .constImm 4 4, .constImm 5 5, .constImm 6 6, .constImm 7 42, .stackAddr 8 (-32),
        .storeStack .b8 (-32) 4, .storeStack .b8 second 5, .storeStack .b8 (-16) 6,
        .storeStack .b8 (-8) 7, .call (some 9) "eight" #[0, 1, 2, 3, 8]], .ret 9⟩] }
    helpers := #[eightHelper], rodata := ByteArray.empty }

def eightCall : LowerNode :=
  ⟨7, eightTail, ⟨none, 0, 7⟩,
    [(0, .reg 0), (1, .reg 1), (2, .reg 2), (3, .reg 3), (4, .reg 4), (5, .reg 5), (6, .reg 6), (7, .reg 7)],
    [], some 0, .argPack, [8, 9], .direct none⟩

def eightCallee : LowerNode :=
  ⟨8, .ret 17, ⟨some "eight", 0, 4⟩,
    [(10, .reg 0), (11, .reg 1), (12, .reg 2), (13, .reg 3), (14, .reg 5), (15, .reg 6),
      (16, .reg 7), (17, .reg 8)],
    [], some 1, .helperRet, List.range 10, .direct none⟩

def eightResume : LowerNode :=
  ⟨9, .ret 8, ⟨none, 0, 13⟩, [(8, .reg 9)], [], some 0, .ret, [], .direct none⟩

def eightValues : List LowerNode :=
  [⟨0, eightBody,
      ⟨none, 0, 0⟩, [(0, .reg 0)], [], some 0, .val, [1], .direct none⟩,
   ⟨1, .letBind 2 (.atom (.lit (.uint64 2)))
      (.letBind 3 (.atom (.lit (.uint64 3)))
      (.letBind 4 (.atom (.lit (.uint64 4)))
      (.letBind 5 (.atom (.lit (.uint64 5)))
      (.letBind 6 (.atom (.lit (.uint64 6)))
      (.letBind 7 (.atom (.lit (.uint64 42)))
      (eightTail)))))),
      ⟨none, 0, 1⟩, [(0, .reg 0), (1, .reg 1)], [], some 0, .val, [2], .direct none⟩,
   ⟨2, .letBind 3 (.atom (.lit (.uint64 3)))
      (.letBind 4 (.atom (.lit (.uint64 4)))
      (.letBind 5 (.atom (.lit (.uint64 5)))
      (.letBind 6 (.atom (.lit (.uint64 6)))
      (.letBind 7 (.atom (.lit (.uint64 42)))
      (eightTail))))),
      ⟨none, 0, 2⟩, [(0, .reg 0), (1, .reg 1), (2, .reg 2)], [], some 0, .val, [3], .direct none⟩,
   ⟨3, .letBind 4 (.atom (.lit (.uint64 4)))
      (.letBind 5 (.atom (.lit (.uint64 5)))
      (.letBind 6 (.atom (.lit (.uint64 6)))
      (.letBind 7 (.atom (.lit (.uint64 42)))
      (eightTail)))),
      ⟨none, 0, 3⟩, [(0, .reg 0), (1, .reg 1), (2, .reg 2), (3, .reg 3)], [], some 0, .val, [4], .direct none⟩,
   ⟨4, .letBind 5 (.atom (.lit (.uint64 5)))
      (.letBind 6 (.atom (.lit (.uint64 6)))
      (.letBind 7 (.atom (.lit (.uint64 42)))
      (eightTail))),
      ⟨none, 0, 4⟩, [(0, .reg 0), (1, .reg 1), (2, .reg 2), (3, .reg 3), (4, .reg 4)], [], some 0, .val, [5], .direct none⟩,
   ⟨5, .letBind 6 (.atom (.lit (.uint64 6)))
      (.letBind 7 (.atom (.lit (.uint64 42)))
      (eightTail)),
      ⟨none, 0, 5⟩, [(0, .reg 0), (1, .reg 1), (2, .reg 2), (3, .reg 3), (4, .reg 4), (5, .reg 5)], [], some 0, .val, [6], .direct none⟩,
   ⟨6, .letBind 7 (.atom (.lit (.uint64 42)))
      (eightTail),
      ⟨none, 0, 6⟩, [(0, .reg 0), (1, .reg 1), (2, .reg 2), (3, .reg 3), (4, .reg 4), (5, .reg 5), (6, .reg 6)], [], some 0, .val, [7], .direct none⟩]

def eightCtx (second : Int16) : LowerCtx :=
  ⟨eightSrc, [], eightIR second,
    ⟨(eightValues ++ [eightCall, eightCallee, eightResume]).toArray, 0, #[⟨`eight, "eight", 8⟩]⟩⟩

theorem eight_values_checked :
    eightValues.all (LowerValue.checkValue (eightCtx (-24))) = true := by decide

theorem eight_existing_returns_checked :
    checkHelperReturn (eightCtx (-24)) eightCallee = true ∧
      LowerReturn.checkReturn (eightCtx (-24)) eightResume = true := by decide

theorem eight_prefix_checked : (packedArgs? (eightCtx (-24)) eightCall).isSome = true := by decide

theorem eight_links_checked :
    checkNodeLinksABI (eightCtx (-24)) = true ∧ checkNodeLinks (eightCtx (-24)) = false := by decide

theorem eight_cfg_checked : checkProgramCFG (eightIR (-24)) = true := by decide

theorem eight_source_checked : checkMonoProgram eightSrc = true := by decide

theorem overlapping_pack_prefix_rejected :
    checkProgramCFG (eightIR (-28)) = true ∧ (packedArgs? (eightCtx (-28)) eightCall).isNone = true := by
  decide

theorem eight_source_halts (x : Input) : MonoHalts eightSrc [] x ⟨42, x.initMem, x.hostState⟩ := by
  iterate 7 refine .step (.letVal rfl) ?_
  refine .step (.letCall rfl) ?_
  refine .step (.retFrame rfl) ?_
  exact .step (.retTop rfl) (.refl _)

def fallBody (tag : Nat) : MonoCode :=
  .letBind 11 (.ctor tag [.var 10, .erased]) (.ret 11)

def fallEntry : MonoCode := .letBind 1 (.app `fall [.var 0]) (.ret 1)

def fallSrc (tag : Nat) : MonoProgram :=
  ⟨`entry, [⟨`entry, [0], fallEntry⟩, ⟨`fall, [10], fallBody tag⟩]⟩

def fallHelper (tag : Nat) : Func :=
  { name := "fall", labelPrefix := "fall", isEntry := false, params := #[0, 1]
    blocks := #[⟨0, #[], #[.store .b8 1 (if tag = 0 then 0 else 8) 0,
      .constImm 2 (UInt64.ofNat tag)], .ret 2⟩] }

def fallIR (tag : Nat) (errOff : Int16) : Program :=
  { entry :=
      { name := "entry", params := #[0], stackAllocBytes := 16
        blocks := #[
          ⟨0, #[], #[.stackAddr 1 (-16), .call (some 2) "fall" #[0, 1]],
.brCmpImm .eq 2 0 1 #[] 2 #[]⟩,
          ⟨1, #[], #[.loadStack .b8 4 (-16), .constImm 5 0], .ret 5⟩,
          ⟨2, #[], #[.loadStack .b8 3 errOff], .brCmpImm .eq 3 0 3 #[] 4 #[]⟩,
          ⟨3, #[], #[.constImm 6 Err.customBase], .ret 6⟩,
          ⟨4, #[], #[], .ret 3⟩] }
    helpers := #[fallHelper tag], rodata := ByteArray.empty }

def callN : LowerNode :=
  ⟨0, fallEntry, ⟨none, 0, 0⟩, [(0, .reg 0)], [], some 0, .helperCall, [1, 3, 4], .direct none⟩

def layoutN (tag : Nat) : LowerNode :=
  ⟨1, fallBody tag, ⟨some "fall", 0, 0⟩, [(10, .reg 0)], [], some 1, .layout, [2], .direct none⟩

def retN (tag : Nat) : LowerNode :=
  ⟨2, .ret 11, ⟨some "fall", 0, 0⟩,
    [(11, .ctorTag tag [.reg 0, .erased])], [], some 1, .fallibleRet, List.range 5, .direct none⟩

def okN : LowerNode :=
  ⟨3, .ret 1, ⟨none, 1, 1⟩, [(1, .ctorTag 0 [.reg 4, .erased])], [], some 0, .ret, [], .direct none⟩

def errN : LowerNode :=
  ⟨4, .ret 1, ⟨none, 2, 1⟩, [(1, .ctorTag 1 [.reg 3, .erased])], [], some 0, .ret, [], .direct none⟩

def fallCtx (tag : Nat) (errOff : Int16) : LowerCtx :=
  ⟨fallSrc tag, [], fallIR tag errOff,
    ⟨#[callN, layoutN tag, retN tag, okN, errN], 0, #[⟨`fall, "fall", 1⟩]⟩⟩

theorem fallible_mode_checked :
    classification? (fallCtx 1 (-8)) "fall" = some (some ⟨1, 0, false, false, false, false⟩) := by
  decide

theorem fallible_layout_checked :
    checkLayoutABI (fallCtx 1 (-8)) (layoutN 1) = true ∧
      checkLayoutABI (fallCtx 0 (-8)) (layoutN 0) = true := by decide

theorem fallible_layout_simulates (tag : Nat) (off : Int16) : ABISim (fallCtx tag off) (layoutN tag) := by
  apply checkLayoutABI_sound
  simp [checkLayoutABI, fallCtx, layoutN, retN, fallBody, checkFields, ValueRel]

theorem fallible_existing_checks :
    checkMonoProgram (fallSrc 1) = true ∧ checkProgramCFG (fallIR 1 (-8)) = true ∧
    checkNodeLinksABI (fallCtx 1 (-8)) = true ∧
    LowerReturn.checkReturn (fallCtx 1 (-8)) okN = true ∧
    LowerReturn.checkReturn (fallCtx 1 (-8)) errN = true := by decide

theorem fallible_success_halts (x : Input) :
    MonoHalts (fallSrc 0) [] x ⟨0, x.initMem, x.hostState⟩ := by
  refine .step (.letCall rfl) ?_
  refine .step (.letVal rfl) ?_
  refine .step (.retFrame rfl) ?_
  exact .step (.retTop rfl) (.refl _)

theorem fallible_error_halts (x : Input) :
    MonoHalts (fallSrc 1) [] x
      ⟨if x.ptr == 0 then Err.customBase else x.ptr, x.initMem, x.hostState⟩ := by
  refine .step (.letCall rfl) ?_
  refine .step (.letVal rfl) ?_
  refine .step (.retFrame rfl) ?_
  exact .step (.retTop rfl) (.refl _)

theorem eight_checked : checkArgPack (eightCtx (-24)) eightCall = true := by decide

/-- The concrete caller after materializing its four packed argument words. -/
def eightPackedCaller (ic : IRCursor) : IRCursor :=
  { ic with
    stmts := [.call (some 9) "eight" #[0, 1, 2, 3, 8]]
    st := (ic.st.setVReg 8 (ic.st.stackPtr + signExt16 (-32))).setMem
      (packMemory ic.st.mem ic.st.stackPtr
        [(-32, ic.st.vregs 4), (-24, ic.st.vregs 5), (-16, ic.st.vregs 6), (-8, ic.st.vregs 7)]) }

/-- The concrete callee after its four loads, at the certified source-body location. -/
def eightPackedEntry (ic : IRCursor) : IRCursor :=
  { calleeInit (eightPackedCaller ic) eightHelper eightHelper.blocks[0] #[0, 1, 2, 3, 8] with
    stmts := []
    st := ((((calleeInit (eightPackedCaller ic) eightHelper eightHelper.blocks[0]
      #[0, 1, 2, 3, 8]).st.setVReg 5 (ic.st.vregs 4)).setVReg 6 (ic.st.vregs 5)).setVReg 7
        (ic.st.vregs 6)).setVReg 8 (ic.st.vregs 7) }

/-- The real packed prefix pushes the helper and loads the four full-width argument words. -/
theorem eight_pack_runs (ic : IRCursor)
    (hstart : ic.stmts = [.stackAddr 8 (-32), .storeStack .b8 (-32) 4, .storeStack .b8 (-24) 5, .storeStack .b8 (-16) 6, .storeStack .b8 (-8) 7, .call (some 9) "eight" #[0, 1, 2, 3, 8]]) :
    ∃ caller ce, IRSegs (eightIR (-24)) ic caller ∧
      StackSegs (eightIR (-24)) [caller] [ce, caller] ∧
      ce.st.vregs 8 = ic.st.vregs 7 ∧
      ce.st.mem = packMemory ic.st.mem ic.st.stackPtr
        [(-32, ic.st.vregs 4), (-24, ic.st.vregs 5), (-16, ic.st.vregs 6), (-8, ic.st.vregs 7)] ∧
      caller = eightPackedCaller ic ∧ ce = eightPackedEntry ic := by
  let mem1 := storeBytes ic.st.mem (ic.st.stackPtr + signExt16 (-32)) .b8 (ic.st.vregs 4)
  let mem2 := storeBytes mem1 (ic.st.stackPtr + signExt16 (-24)) .b8 (ic.st.vregs 5)
  let mem3 := storeBytes mem2 (ic.st.stackPtr + signExt16 (-16)) .b8 (ic.st.vregs 6)
  let mem4 := storeBytes mem3 (ic.st.stackPtr + signExt16 (-8)) .b8 (ic.st.vregs 7)
  let c1 : IRCursor :=
    { ic with stmts := [.storeStack .b8 (-32) 4, .storeStack .b8 (-24) 5, .storeStack .b8 (-16) 6, .storeStack .b8 (-8) 7, .call (some 9) "eight" #[0, 1, 2, 3, 8]]
              st := ic.st.setVReg 8 (ic.st.stackPtr + signExt16 (-32)) }
  let c2 : IRCursor :=
    { c1 with stmts := [.storeStack .b8 (-24) 5, .storeStack .b8 (-16) 6, .storeStack .b8 (-8) 7, .call (some 9) "eight" #[0, 1, 2, 3, 8]]
              st := c1.st.setMem mem1 }
  let c3 : IRCursor := { c2 with stmts := [.storeStack .b8 (-16) 6, .storeStack .b8 (-8) 7, .call (some 9) "eight" #[0, 1, 2, 3, 8]], st := c2.st.setMem mem2 }
  let c4 : IRCursor := { c3 with stmts := [.storeStack .b8 (-8) 7, .call (some 9) "eight" #[0, 1, 2, 3, 8]], st := c3.st.setMem mem3 }
  let caller : IRCursor := { c4 with stmts := [.call (some 9) "eight" #[0, 1, 2, 3, 8]], st := c4.st.setMem mem4 }
  let cb : Block := eightHelper.blocks[0]
  let ci := calleeInit caller eightHelper cb #[0, 1, 2, 3, 8]
  let l1 : IRCursor :=
    { ci with stmts := [.load .b8 6 4 8, .load .b8 7 4 16, .load .b8 8 4 24]
              st := ci.st.setVReg 5 (ic.st.vregs 4) }
  let l2 : IRCursor :=
    { l1 with stmts := [.load .b8 7 4 16, .load .b8 8 4 24], st := l1.st.setVReg 6 (ic.st.vregs 5) }
  let l3 : IRCursor := { l2 with stmts := [.load .b8 8 4 24], st := l2.st.setVReg 7 (ic.st.vregs 6) }
  let ce : IRCursor := { l3 with stmts := [], st := l3.st.setVReg 8 (ic.st.vregs 7) }
  have hprefix : IRSegs (eightIR (-24)) ic caller := by
    refine .step (.plain hstart rfl rfl) ?_
    refine .step (.plain (c := c1) (st1 := c2.st) rfl rfl ?_) ?_
    · simp [evalIRStmt, c2, c1, mem1, IRState.setVReg, IRState.setMem]
    refine .step (.plain (c := c2) (st1 := c3.st) rfl rfl ?_) ?_
    · simp [evalIRStmt, c3, c1, c2, mem2, IRState.setVReg, IRState.setMem]
    refine .step (.plain (c := c3) (st1 := c4.st) rfl rfl ?_) ?_
    · simp [evalIRStmt, c4, c3, c1, c2, mem3, IRState.setVReg, IRState.setMem]
    refine .step (.plain (c := c4) (st1 := caller.st) rfl rfl ?_) (.refl _)
    simp [evalIRStmt, caller, c4, c3, c1, c2, mem4, IRState.setVReg, IRState.setMem]
  have hload1 : loadBytes mem4 (ic.st.stackPtr + signExt16 (-32)) .b8 = ic.st.vregs 4 := by
    rw [pack_store_preserves _ _ (-32) (-8) _ (by decide),
      pack_store_preserves _ _ (-32) (-16) _ (by decide),
      pack_store_preserves _ _ (-32) (-24) _ (by decide)]
    exact pack_roundtrip _ _ _ _
  have hload2 : loadBytes mem4 (ic.st.stackPtr + signExt16 (-24)) .b8 = ic.st.vregs 5 := by
    rw [pack_store_preserves _ _ (-24) (-8) _ (by decide),
      pack_store_preserves _ _ (-24) (-16) _ (by decide)]
    exact pack_roundtrip _ _ _ _
  have hload3 : loadBytes mem4 (ic.st.stackPtr + signExt16 (-16)) .b8 = ic.st.vregs 6 := by
    rw [pack_store_preserves _ _ (-16) (-8) _ (by decide)]
    exact pack_roundtrip _ _ _ _
  have hload4 : loadBytes mem4 (ic.st.stackPtr + signExt16 (-8)) .b8 = ic.st.vregs 7 :=
    pack_roundtrip _ _ _ _
  have hadd2 : ic.st.stackPtr + signExt16 (-32) + signExt16 (8 : Int16) =
      ic.st.stackPtr + signExt16 (-24) := offset_add _ _ _ _ (by decide)
  have hadd3 : ic.st.stackPtr + signExt16 (-32) + signExt16 (16 : Int16) =
      ic.st.stackPtr + signExt16 (-16) := offset_add _ _ _ _ (by decide)
  have hadd4 : ic.st.stackPtr + signExt16 (-32) + signExt16 (24 : Int16) =
      ic.st.stackPtr + signExt16 (-8) := offset_add _ _ _ _ (by decide)
  have hloads : IRSegs (eightIR (-24)) ci ce := by
    refine .step (.plain (c := ci) (st1 := l1.st) rfl rfl ?_) ?_
    · simp [l1, ci, caller, c4, c3, c2, c1, cb, eightHelper, calleeInit, initFuncIRState,
        bindParallelVals, evalIRStmt, IRState.setVReg, IRState.setMem,
        show signExt16 (0 : Int16) = 0 from rfl, hload1]
    refine .step (.plain (c := l1) (st1 := l2.st) rfl rfl ?_) ?_
    · simp [l2, l1, ci, caller, c4, c3, c2, c1, cb, eightHelper, calleeInit, initFuncIRState,
        bindParallelVals, evalIRStmt, IRState.setVReg, IRState.setMem, hadd2, hload2]
    refine .step (.plain (c := l2) (st1 := l3.st) rfl rfl ?_) ?_
    · simp [l3, l2, l1, ci, caller, c4, c3, c2, c1, cb, eightHelper, calleeInit, initFuncIRState,
        bindParallelVals, evalIRStmt, IRState.setVReg, IRState.setMem, hadd3, hload3]
    refine .step (.plain (c := l3) (st1 := ce.st) rfl rfl ?_) (.refl _)
    simp [ce, l3, l2, l1, ci, caller, c4, c3, c2, c1, cb, eightHelper, calleeInit,
      initFuncIRState, bindParallelVals, evalIRStmt, IRState.setVReg, IRState.setMem, hadd4, hload4]
  exact ⟨caller, ce, hprefix,
    .step (.push (c := caller) rfl rfl rfl rfl) (StackSegs.of_segs hloads _), rfl, rfl, rfl, rfl⟩

private def eightSourceEnv (st : IRState) : MonoEnv :=
  let e0 := MonoEnv.empty.bind 10 (.scalar (st.vregs 0))
  let e1 := e0.bind 11 (.scalar (st.vregs 1))
  let e2 := e1.bind 12 (.scalar (st.vregs 2))
  let e3 := e2.bind 13 (.scalar (st.vregs 3))
  let e4 := e3.bind 14 (.scalar (st.vregs 4))
  let e5 := e4.bind 15 (.scalar (st.vregs 5))
  let e6 := e5.bind 16 (.scalar (st.vregs 6))
  e6.bind 17 (.scalar (st.vregs 7))

private theorem eight_scratch (x : Input) (env : MonoEnv) (k : MonoKont) (mc : MonoMach)
    (h : ABIScratch (eightCtx (-24)) x (.running eightTail env k mc))
    (hk : k.length = 0) :
    PrivateWord x x.initStackSp (-32) ∧ PrivateWord x x.initStackSp (-24) ∧
      PrivateWord x x.initStackSp (-16) ∧ PrivateWord x x.initStackSp (-8) := by
  have hp := h eightTail env k mc rfl eightCall (by simp [eightCtx, eightValues]) rfl
    0 (by intro d hd
          exact Option.some.inj hd)
    (by omega)
    ⟨some 9, "eight", #[0, 1, 2, 3, 8], some ⟨8, -32, [(-32, 4), (-24, 5), (-16, 6), (-8, 7)]⟩, []⟩
    none (by rfl) (by rfl) (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using hp (-32) (by decide)
  · simpa using hp (-24) (by decide)
  · simpa using hp (-16) (by decide)
  · simpa using hp (-8) (by decide)

/-- The accepted eight-word call establishes the ABI-aware callee and waiting scalar frame. -/
theorem eight_simulates : ABISim (eightCtx (-24)) eightCall := by
  intro ks x ms ic cs hrel hs
  obtain ⟨code, env, k, mc, hms, hc, hk, hd, hf, hb,
    ⟨blk, hblk, htail⟩, hm, hh, hsp, hro, hv, hj⟩ := hrel
  have hks : ks = [] := List.eq_nil_of_length_eq_zero (hd 0 rfl)
  subst ks
  have hk0 : k = [] := by
    change Frames _ _ none _ k [] cs at hk
    cases hk
    rfl
  subst k
  have hcs : cs = [] := by
    change Frames _ _ none _ [] [] cs at hk
    cases hk
    rfl
  subst cs
  have hfunc : ic.func = (eightIR (-24)).entry := (Option.some.inj hf).symm
  have hbid : ic.bid = 0 := hb
  have hb0 : blk = (eightIR (-24)).entry.blocks[0] := by
    simpa [hfunc, hbid, eightIR, findBlock?] using hblk.symm
  have hstart : ic.stmts = [.stackAddr 8 (-32), .storeStack .b8 (-32) 4, .storeStack .b8 (-24) 5, .storeStack .b8 (-16) 6, .storeStack .b8 (-8) 7, .call (some 9) "eight" #[0, 1, 2, 3, 8]] := by
    simpa [hb0, eightIR, eightCall] using htail
  obtain ⟨caller, ce, hprefix, hpush, _, hmem, hcaller, hce⟩ := eight_pack_runs ic hstart
  subst caller ce
  obtain ⟨vs, hev, hvs⟩ := arguments_sound_ex hv
    (show argumentReps eightCall.varMap
      [.var 0, .var 1, .var 2, .var 3, .var 4, .var 5, .var 6, .var 7] [0, 1, 2, 3, 4, 5, 6, 7] =
      some [.reg 0, .reg 1, .reg 2, .reg 3, .reg 4, .reg 5, .reg 6, .reg 7] by decide)
  rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨v6, _ | ⟨v7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try simp [VarRep.MatchesList] at hvs
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hvs
  cases v0 with | scalar w0 => _ | _ => simp [VarRep.Matches] at h0
  cases v1 with | scalar w1 => _ | _ => simp [VarRep.Matches] at h1
  cases v2 with | scalar w2 => _ | _ => simp [VarRep.Matches] at h2
  cases v3 with | scalar w3 => _ | _ => simp [VarRep.Matches] at h3
  cases v4 with | scalar w4 => _ | _ => simp [VarRep.Matches] at h4
  cases v5 with | scalar w5 => _ | _ => simp [VarRep.Matches] at h5
  cases v6 with | scalar w6 => _ | _ => simp [VarRep.Matches] at h6
  cases v7 with | scalar w7 => _ | _ => simp [VarRep.Matches] at h7
  simp only [VarRep.Matches] at h0 h1 h2 h3 h4 h5 h6 h7
  subst h0 h1 h2 h3 h4 h5 h6 h7
  have happ : evalRhs eightSrc [] env mc (.app `eight
      [.var 0, .var 1, .var 2, .var 3, .var 4, .var 5, .var 6, .var 7]) =
      .call (.ret 17) (eightSourceEnv ic.st) := by
    simp [evalRhs, hev, eightSrc, findDecl, bindAll, eightSourceEnv]
  have hstack : ic.st.stackPtr = x.initStackSp := by simpa using hsp
  subst ms
  rw [hc]
  constructor
  · intro y hstep
    cases hstep
  · intro code' env' k' mc' hstep
    change MonoStep eightSrc [] (.running eightTail env [] mc) _ at hstep
    cases hstep with
    | letVal he => cases happ.symm.trans he
    | letCall he =>
      cases happ.symm.trans he
      refine ⟨8, by decide, eightCallee, [⟨9, some 9⟩], eightPackedEntry ic,
        [eightPackedCaller ic], rfl,
        (StackSegs.of_segs hprefix []).trans hpush, ?_⟩
      refine ⟨_, _, _, _, rfl, rfl, ?_, ?_, ?_, rfl, ?_, ?_, hh, ?_, ?_, ?_, ?_⟩
      · apply Frames.cons (parent := none)
        · refine ⟨?_, ?_, ?_⟩
          · refine ⟨"eight", #[0, 1, 2, 3, 8], [], eightResume, rfl, rfl,
              rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · simp [eightResume, eightPackedCaller, hfunc, IRLoc.func?, eightCtx, eightIR]
            · exact hbid.symm
            · exact ⟨(eightIR (-24)).entry.blocks[0], by
                simp [eightPackedCaller, hfunc, hbid, eightIR, findBlock?], rfl⟩
            · simpa [eightPackedCaller] using hstack
            · simpa [eightPackedCaller] using hro
            · intro p hp heq
              simp only [eightResume, List.mem_cons, List.not_mem_nil, or_false] at hp
              subst p
              exact False.elim (heq rfl)
            · exact JpEnvRel.nil _ _ _
            · intro d hd'
              simpa [eightResume] using Option.some.inj hd'
            · intro p hp _
              simp only [eightResume, List.mem_cons, List.not_mem_nil, or_false] at hp
              subst p
              exact ⟨9, rfl, rfl⟩
            · intro r hr
              cases Option.some.inj hr
              constructor
              · intro p hp heq
                simp only [eightResume, List.mem_cons, List.not_mem_nil, or_false] at hp
                subst p
                exact False.elim (heq rfl)
              · decide
          · simpa [eightPackedCaller, IRLoc.func?, eightCtx, eightIR] using hfunc.symm
          · intro sg r hmode
            contradiction
        · intro sg hmode
          contradiction
        · exact .nil
      · intro d hd'
        exact Option.some.inj hd'
      · rfl
      · exact ⟨eightHelper.blocks[0], rfl, rfl⟩
      · obtain ⟨hp, hq, hr, ht⟩ := eight_scratch x env [] mc (by simpa only [hc, eightCall] using hs) rfl
        have hm' := packMemory_private (x := x) (sm := mc.mem) hm
          [(-32, ic.st.vregs 4), (-24, ic.st.vregs 5), (-16, ic.st.vregs 6), (-8, ic.st.vregs 7)] (by
          intro w hw
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl | rfl
          · simpa [hstack] using hp
          · simpa [hstack] using hq
          · simpa [hstack] using hr
          · simpa [hstack] using ht)
        rw [hmem, hstack]
        exact hm'
      · simp [eightPackedEntry, eightPackedCaller, calleeInit, initFuncIRState,
          eightHelper, bindParallelVals, IRState.setVReg, IRState.setMem, hstack]
      · simpa [eightPackedEntry, eightPackedCaller, calleeInit, initFuncIRState,
          eightHelper, bindParallelVals, IRState.setVReg, IRState.setMem] using hro
      · intro p hp
        simp only [eightCallee, List.mem_cons, List.not_mem_nil, or_false] at hp
        refine ⟨.scalar (ic.st.vregs (p.1 - 10)), ?_, ?_⟩
        all_goals rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals simp [eightSourceEnv, MonoEnv.bind, MonoEnv.empty, VarRep.Matches,
          eightPackedEntry, eightPackedCaller, calleeInit, initFuncIRState,
          eightHelper, bindParallelVals, IRState.setVReg, IRState.setMem]
      · exact JpEnvRel.nil _ _ _

theorem fallible_checked :
    checkFallibleCall (fallCtx 1 (-8)) callN = true ∧
      checkFallibleReturn (fallCtx 1 (-8)) (retN 1) = true := by decide

theorem fallible_simulates : ABISim (fallCtx 1 (-8)) (retN 1) :=
  checkFallibleReturn_sound _ _ fallible_checked.2

theorem fallible_success_checked :
    checkFallibleCall (fallCtx 0 (-8)) callN = true ∧
      checkFallibleReturn (fallCtx 0 (-8)) (retN 0) = true := by decide

theorem fallible_success_simulates : ABISim (fallCtx 0 (-8)) (retN 0) :=
  checkFallibleReturn_sound _ _ fallible_success_checked.2

theorem overlapping_pack_rejected :
    checkProgramCFG (eightIR (-28)) = true ∧
      checkArgPack (eightCtx (-28)) eightCall = false := by decide

theorem overlapping_return_rejected :
    checkProgramCFG (fallIR 1 (-16)) = true ∧
      checkFallibleCall (fallCtx 1 (-16)) callN = false := by decide

def unitBody : MonoCode := .letBind 11 (.ctor 0 [.erased, .erased]) (.ret 11)

def unitSrc : MonoProgram :=
  ⟨`entry, [⟨`entry, [0], fallEntry⟩, ⟨`fall, [10], unitBody⟩]⟩

def unitRet : LowerNode := { retN 0 with varMap := [(11, .ctorTag 0 [.erased, .erased])] }

def unitCtx : LowerCtx :=
  { fallCtx 0 (-8) with
    source := unitSrc
    target :=
      { fallIR 0 (-8) with
        entry := { (fallIR 0 (-8)).entry with
          blocks := (fallIR 0 (-8)).entry.blocks.set! 1
            ⟨1, #[], #[.constImm 5 0], .ret 5⟩ }
        helpers := #[{ fallHelper 0 with blocks := #[⟨0, #[],
          #[.constImm 3 0, .store .b8 1 0 3, .constImm 2 0], .ret 2⟩] }] }
    cert := { (fallCtx 0 (-8)).cert with nodes := #[callN,
      { layoutN 0 with srcCode := unitBody },
      unitRet,
      { okN with irLoc := ⟨none, 1, 0⟩, varMap := [(1, .ctorTag 0 [.erased, .erased])] }, errN] } }

theorem unit_checked :
    checkFallibleCall unitCtx callN = true ∧
      checkFallibleReturn unitCtx unitRet = true := by decide

theorem unit_simulates : ABISim unitCtx unitRet :=
  checkFallibleReturn_sound _ _ unit_checked.2

theorem unit_source_halts (x : Input) : MonoHalts unitSrc [] x ⟨0, x.initMem, x.hostState⟩ := by
  refine .step (.letCall rfl) ?_
  refine .step (.letVal rfl) ?_
  refine .step (.retFrame rfl) ?_
  exact .step (.retTop rfl) (.refl _)

theorem unpinned_fallible_return_rejected :
    checkFallibleReturn (fallCtx 1 (-8)) { retN 1 with callDepth? := none } = false := by decide

theorem entry_fallible_return_rejected :
    checkFallibleReturn (fallCtx 1 (-8)) { retN 1 with irLoc := ⟨none, 0, 0⟩ } = false := by decide

/-- The output pointer consumes the eighth ABI position even with only seven source words. -/
theorem seven_fallible_requires_pack : usesPack 7 true = true ∧ usesPack 7 false = false := by decide

/-- Conflicting scalar and fallible call classifications for a label are rejected. -/
def inconsistentCtx : LowerCtx :=
  { fallCtx 1 (-8) with cert :=
      { (fallCtx 1 (-8)).cert with
        nodes := (fallCtx 1 (-8)).cert.nodes.push { callN with succs := [1, 3] } } }

theorem inconsistent_mode_rejected : classification? inconsistentCtx "fall" = none := by decide

end Examples

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerHelperABI."

end LeanSVM.Compiler.LowerHelperABI
