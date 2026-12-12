/-
  LeanSVM.Compiler.LowerRodata
  Step 13 of the compiler-verification chain (`aeyakovenko/lean-svm#69`): the `rodata`
  lowering rule. `checkRodataGet` validates one certificate node whose source code is a
  `rodataGetU8|16|32|64` application against the emitted IR diamond: a `.uge` bounds guard,
  a `.rodataLoad` on the in-bounds edge, a constant zero on the out-of-bounds edge, and a
  join block binding the destination to the join parameter. Soundness is unconditional in
  the input because `.rodataLoad` reads only the immutable image `ic.st.rodataBytes`.
-/
import LeanSVM.Compiler.LowerValue
import LeanSVM.Verify.Hygiene

namespace LeanSVM.Compiler.LowerRodata

open LeanSVM LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.LowerIRBridge LeanSVM.Compiler.LowerCertificate
open LeanSVM.Compiler.LowerValue

/-- Element size of a source rodata primitive. -/
def rodataSizeOf : Lean.Name → Option MemSize
  | `LeanSVM.rodataGetU8 => some .b1
  | `LeanSVM.rodataGetU16 => some .b2
  | `LeanSVM.rodataGetU32 => some .b4
  | `LeanSVM.rodataGetU64 => some .b8
  | _ => none

/-- Statically known table identifier of a source atom. -/
def tblIdOf (m : VarMap) : MonoAtom → Option UInt64
  | .var x => match m.lookup? x with
    | some (.constScalar t) => some t
    | _ => none
  | .lit l => match literalRep l with
    | .constScalar t => some t
    | _ => none
  | .erased => none

/-- Register holding a source index variable. -/
def regIdOf (m : VarMap) (x : MonoVar) : Option VReg :=
  match m.lookup? x with
  | some (.reg r) => some r
  | _ => none

/-- Membership of the entry found by `VarMap.lookup?`. -/
theorem mem_of_lookup? {m : VarMap} {x : MonoVar} {rep : VarRep}
    (h : m.lookup? x = some rep) : (x, rep) ∈ m := by
  unfold VarMap.lookup? at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨p, hpfind, hpsnd⟩ := h
  have hpmem : p ∈ m := List.mem_of_find?_eq_some hpfind
  have hpred : (p.1 == x) = true := by simpa using List.find?_some hpfind
  have hp1 : p.1 = x := eq_of_beq hpred
  cases p with
  | mk a b =>
    simp only [] at hp1 hpsnd
    subst hp1
    subst hpsnd
    exact hpmem

/-- A statically known table identifier is a `constScalar` representation. -/
theorem tblIdOf_valueRel {m : VarMap} {a : MonoAtom} {t : UInt64}
    (h : tblIdOf m a = some t) : ValueRel m a (.constScalar t) := by
  cases a with
  | var x =>
    have hl : m.lookup? x = some (.constScalar t) := by
      cases hlk : m.lookup? x with
      | none => simp [tblIdOf, hlk] at h
      | some rep =>
        cases rep with
        | constScalar u =>
          simp [tblIdOf, hlk] at h
          subst h
          rfl
        | _ => simp [tblIdOf, hlk] at h
    exact mem_of_lookup? hl
  | lit l =>
    cases l
    all_goals simp [tblIdOf, literalRep, ValueRel] at h ⊢
    all_goals exact h.symm
  | erased => simp [tblIdOf] at h

/-- A statically known index register is a `reg` representation. -/
theorem regIdOf_valueRel {m : VarMap} {x : MonoVar} {r : VReg}
    (h : regIdOf m x = some r) : ValueRel m (.var x) (.reg r) := by
  have hl : m.lookup? x = some (.reg r) := by
    cases hlk : m.lookup? x with
    | none => simp [regIdOf, hlk] at h
    | some rep =>
      cases rep with
      | reg u =>
        simp [regIdOf, hlk] at h
        subst h
        rfl
      | _ => simp [regIdOf, hlk] at h
  exact mem_of_lookup? hl

/-- Bounds-check branch target identifiers of a block. -/
def guardIdsOf (b : Block) : Option (VReg × Int32 × BlockId × BlockId) :=
  match b.term with
  | .brCmpImm _ r imm t _ e _ => some (r, imm, t, e)
  | _ => none

/-- The unique statement of a block when it is a single `.rodataLoad`. -/
def loadOf (b : Block) : Option (MemSize × VReg × VReg × UInt32 × Nat) :=
  match b.stmts.toList with
  | [.rodataLoad sz v i off len] => some (sz, v, i, off, len)
  | _ => none

/-- The unique statement of a block when it is a single `.constImm`. -/
def constOf (b : Block) : Option (VReg × UInt64) :=
  match b.stmts.toList with
  | [.constImm d val] => some (d, val)
  | _ => none

/-- The unique parameter of a block. -/
def paramOf (b : Block) : Option VReg :=
  match b.params.toList with
  | [r] => some r
  | _ => none

theorem loadOf_stmts {b : Block} {sz v i off len}
    (h : loadOf b = some (sz, v, i, off, len)) :
    b.stmts.toList = [.rodataLoad sz v i off len] := by
  unfold loadOf at h
  split at h
  next sz' v' i' off' len' heq =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    exact heq
  next => contradiction

theorem constOf_stmts {b : Block} {d val}
    (h : constOf b = some (d, val)) : b.stmts.toList = [.constImm d val] := by
  unfold constOf at h
  split at h
  next d' val' heq =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact heq
  next => contradiction

theorem paramOf_params {b : Block} {r : VReg}
    (h : paramOf b = some r) : b.params = #[r] := by
  have hl : b.params.toList = [r] := by
    unfold paramOf at h
    split at h
    next r' heq =>
      simp only [Option.some.injEq] at h
      subst h
      exact heq
    next => contradiction
  exact Array.toList_inj.mp hl

/-- Byte-for-byte equality of a source table with a target pool span. -/
def bytesEq (tgt : ByteArray) (off : Nat) (src : ByteArray) : Bool :=
  (List.range src.size).all fun i => tgt.data[off + i]? == src.data[i]?

/-- A recorded target table certificate for one span. -/
def tableCertOf (tgt : Program) (off : UInt32) (len align : Nat) : Bool :=
  tgt.rodataTables.toList.any fun tb =>
    tb.roOff == off && tb.byteLen == len && tb.align == align

/-- Validate a `rodata` node: source table application against the emitted IR diamond. -/
def checkRodataGet (ctx : LowerCtx) (n : LowerNode) : Bool :=
  (n.rule == .rodata) && match n.srcCode, n.succs with
  | .letBind dst (.app fn [tblA, idxA]) body, [j] =>
    match ctx.cert.nodes[j]? with
    | some s =>
      match rodataSizeOf fn with
      | some sz =>
        match tblIdOf n.varMap tblA with
        | some tbl =>
          match idxA with
          | .var idxVar =>
            match regIdOf n.varMap idxVar with
            | some rIdx =>
              match ctx.rodata.find? (fun t => t.1 == tbl) with
              | some (eid, bytes) =>
                match n.irLoc.func? ctx.target with
                | some f =>
                  match findBlock? f.blocks.toList n.irLoc.blockId with
                  | some b0 =>
                    match guardIdsOf b0 with
                    | some (_rG, _imm, bOob, bIn) =>
                      match findBlock? f.blocks.toList bIn with
                      | some bInBlk =>
                        match loadOf bInBlk with
                        | some (szI, v, rIdxI, off, lenI) =>
                          match findBlock? f.blocks.toList bOob with
                          | some bOobBlk =>
                            match constOf bOobBlk with
                            | some (z, zVal) =>
                              match findBlock? f.blocks.toList
                                  (match bInBlk.term with | .jmp t _ => t | _ => 0) with
                              | some bJoinBlk =>
                                match paramOf bJoinBlk with
                                | some rOut =>
                                  decide (b0.term = .brCmpImm .uge rIdx
                                      (Int32.ofNat (bytes.size / rodataStride sz)) bOob #[] bIn #[]) &&
                                  decide (n.irLoc.stmtIdx = b0.stmts.size) &&
                                  decide (bInBlk.params.toList = []) &&
                                  decide (szI = sz) && decide (rIdxI = rIdx) &&
                                  decide (lenI = bytes.size / rodataStride sz) &&
                                  decide (bInBlk.term = .jmp bJoinBlk.id #[v]) &&
                                  decide (bOobBlk.params.toList = []) &&
                                  decide (zVal = 0) &&
                                  decide (bOobBlk.term = .jmp bJoinBlk.id #[z]) &&
                                  decide (eid = tbl) &&
                                  decide (bytes.size % rodataStride sz = 0) &&
                                  decide (0 < bytes.size / rodataStride sz) &&
                                  decide (bytes.size / rodataStride sz ≤ rodataMaxElems) &&
                                  decide (off.toNat % rodataStride sz = 0) &&
                                  decide (off.toNat + bytes.size ≤ ctx.target.rodata.size) &&
                                  decide (ctx.target.rodata.size ≤ rodataMaxPoolBytes) &&
                                  bytesEq ctx.target.rodata off.toNat bytes &&
                                  tableCertOf ctx.target off bytes.size (rodataStride sz) &&
                                  !(findDecl ctx.source fn).isSome &&
                                  decide (s.srcCode = body) &&
                                  decide (s.callDepth? = none ∨ s.callDepth? = n.callDepth?) &&
                                  decide (∀ q ∈ s.jpMap, q ∈ n.jpMap) &&
                                  decide (s.irLoc.helperLabel? = n.irLoc.helperLabel?) &&
                                  decide (s.irLoc.blockId = bJoinBlk.id) &&
                                  decide (s.irLoc.stmtIdx = 0) &&
                                  decide (∃ p ∈ s.varMap, p.1 = dst) &&
                                  decide (jpProtected ctx v s.jpMap) &&
                                  decide (jpProtected ctx z s.jpMap) &&
                                  decide (jpProtected ctx rOut s.jpMap) &&
                                  s.varMap.all (fun p =>
                                    if p.1 = dst then decide (p.2 = .reg rOut)
                                    else decide (p ∈ n.varMap) && avoids v p.2 &&
                                      avoids z p.2 && avoids rOut p.2)
                                | none => false
                              | none => false
                            | none => false
                          | none => false
                        | none => false
                      | none => false
                    | none => false
                  | none => false
                | none => false
              | none => false
            | none => false
          | _ => false
        | none => false
      | none => false
    | none => false
  | _, _ => false

/-- The block found by an identifier carries that identifier. -/
theorem findBlock_id {blocks : List Block} {bid : BlockId} {b : Block}
    (h : findBlock? blocks bid = some b) : b.id = bid := by
  have hpred : (b.id == bid) = true := by simpa using List.find?_some h
  exact eq_of_beq hpred

/-- Bounds immediates up to `rodataMaxElems` survive `signExt32` exactly. -/
theorem signExt32_ofNat (len : Nat) (hlen : len ≤ rodataMaxElems) :
    (signExt32 (Int32.ofNat len)).toNat = len := by
  unfold rodataMaxElems at hlen
  have h1 : (Int32.ofNat len).toInt = (len : Int) := Int32.toInt_ofNat_of_lt (by omega)
  rw [signExt32, h1, Int64.ofInt_eq_ofNat, Int64.toUInt64_ofNat', UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by omega)

/-- The bounds branch compares the index against the element count exactly. -/
theorem bounds_branch (len : Nat) (hlen : len ≤ rodataMaxElems) (idx : UInt64) :
    CmpOp.evalU64 .uge idx (signExt32 (Int32.ofNat len)) = decide (len ≤ idx.toNat) := by
  have h := signExt32_ofNat len hlen
  simp only [CmpOp.evalU64, ge_iff_le, UInt64.le_iff_toNat_le, h]

/-- Bytes inside a validated span agree between image and source table. -/
theorem rodataByte_eq {tgt src : ByteArray} {off : Nat}
    (h : bytesEq tgt off src = true) {i : Nat} (hi : i < src.size) :
    rodataByte tgt (off + i) = rodataByte src i := by
  unfold bytesEq at h
  have hget := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  have hget2 : tgt.data[off + i]? = src.data[i]? := eq_of_beq hget
  simp [rodataByte, Array.getD_eq_getD_getElem?, hget2]

/-- A validated pool span loads exactly like the source table. -/
theorem rodataLoadVal_congr {tgt src : ByteArray} {sz : MemSize} {off : UInt32}
    {n : Nat} {idx : UInt64}
    (hmod : src.size % rodataStride sz = 0)
    (hbytes : bytesEq tgt off.toNat src = true)
    (hidx : idx.toNat < n) (hn : n = src.size / rodataStride sz) :
    rodataLoadVal tgt sz off n idx = rodataLoadVal src sz 0 n idx := by
  have hdvd : rodataStride sz ∣ src.size := Nat.dvd_of_mod_eq_zero hmod
  have hsize : n * rodataStride sz = src.size := by
    rw [hn, Nat.mul_comm]
    exact Nat.mul_div_cancel' hdvd
  have key : ∀ k : Nat, k < rodataStride sz →
      rodataByte tgt (off.toNat + idx.toNat * rodataStride sz + k) =
        rodataByte src (idx.toNat * rodataStride sz + k) := by
    intro k hk
    have hlt : idx.toNat * rodataStride sz + k < src.size := by
      rw [← hsize]
      have h1 : idx.toNat * rodataStride sz + k < (idx.toNat + 1) * rodataStride sz := by
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_lt_add_left hk _
      have h2 : (idx.toNat + 1) * rodataStride sz ≤ n * rodataStride sz :=
        Nat.mul_le_mul_right _ hidx
      omega
    have hb := rodataByte_eq hbytes hlt
    rwa [← Nat.add_assoc] at hb
  unfold rodataLoadVal
  simp only [hidx, ↓reduceIte]
  cases sz
  all_goals simp only [rodataStride] at key
  all_goals simp only [loadBytes, rodataStride, show UInt64.toNat 0 = 0 from rfl,
    show ((0 : UInt64) + 1).toNat = 1 from rfl, show ((0 : UInt64) + 2).toNat = 2 from rfl,
    show ((0 : UInt64) + 3).toNat = 3 from rfl, show ((0 : UInt64) + 4).toNat = 4 from rfl,
    show ((0 : UInt64) + 5).toNat = 5 from rfl, show ((0 : UInt64) + 6).toNat = 6 from rfl,
    show ((0 : UInt64) + 7).toNat = 7 from rfl,
    show UInt32.toNat 0 = 0 from rfl]
  all_goals try rw [key 0 (by decide)]
  all_goals try rw [key 1 (by decide)]
  all_goals try rw [key 2 (by decide)]
  all_goals try rw [key 3 (by decide)]
  all_goals try rw [key 4 (by decide)]
  all_goals try rw [key 5 (by decide)]
  all_goals try rw [key 6 (by decide)]
  all_goals try rw [key 7 (by decide)]
  all_goals simp

/-- Source evaluation of a rodata primitive application. -/
theorem eval_rodataPrim {ro : MonoRodata} {fn : Lean.Name} {sz : MemSize}
    {tbl idx : UInt64} {mc : MonoMach} {bytes : ByteArray}
    (hsz : rodataSizeOf fn = some sz)
    (hfind : ro.find? (fun t => t.1 == tbl) = some (tbl, bytes)) :
    evalPrim ro fn [.scalar tbl, .scalar idx] mc =
      .val (.scalar (rodataLoadVal bytes sz 0 (bytes.size / rodataStride sz) idx)) mc := by
  have hcases : (fn = `LeanSVM.rodataGetU8 ∧ sz = MemSize.b1) ∨
      (fn = `LeanSVM.rodataGetU16 ∧ sz = MemSize.b2) ∨
      (fn = `LeanSVM.rodataGetU32 ∧ sz = MemSize.b4) ∨
      (fn = `LeanSVM.rodataGetU64 ∧ sz = MemSize.b8) := by
    unfold rodataSizeOf at hsz
    split at hsz
    all_goals simp_all
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals simp only [evalPrim, evalMemPrim, rodataGet, hfind, loadOps, storeOps, rodataOps,
    scalarBinOps]
  all_goals rfl

/-- Register writes that avoid a representation preserve its match. -/
theorem matches_write {st : IRState} {r : VReg} {w : UInt64} {rep : VarRep} {v : MonoVal}
    (h : avoids r rep = true) (hm : rep.Matches st v) :
    rep.Matches (st.setVReg r w) v := by
  have h2 := action_preserves (.imm r w) st rep v (by simpa [Action.write] using h) hm
  simpa [Action.apply] using h2

/-- One diamond edge: a single-statement block jumping to the join block. -/
theorem branch_segs {p : Program} {c : IRCursor} {bB bJ : Block} {s : Stmt} {st1 : IRState}
    {src rOut : VReg} {tgt : BlockId}
    (hcstmts : c.stmts = [s]) (hplain : isPlainStmt s = true)
    (heval : evalIRStmt s c.st = some st1)
    (hB : findBlock? c.func.blocks.toList c.bid = some bB)
    (hterm : bB.term = .jmp tgt #[src])
    (hJ : findBlock? c.func.blocks.toList tgt = some bJ)
    (hparams : bJ.params = #[rOut]) :
    IRSegs p c ({ c with bid := tgt, stmts := bJ.stmts.toList, st := bindBlockParams bJ.params #[src] st1 }) := by
  have hstep1 : IRStep p c ({ c with stmts := [], st := st1 }) :=
    IRStep.plain hcstmts hplain heval
  have hstep2 : IRStep p ({ c with stmts := [], st := st1 })
      ({ c with bid := tgt, stmts := bJ.stmts.toList, st := bindBlockParams bJ.params #[src] st1 }) := by
    refine IRStep.jump rfl hB ?_ hJ ?_
    · simp only [hterm, evalIRTerm]
    · simp [hparams]
  exact IRSegs.step hstep1 (IRSegs.single hstep2)

/-- Every accepted `rodata` node simulates one source step for every input: the IR diamond
    reads only the immutable pool image, so no hypothesis on the input is needed. -/
theorem checkRodataGet_sound : RuleSound checkRodataGet := by
  intro ctx n h
  simp only [checkRodataGet, Bool.and_eq_true] at h
  obtain ⟨_, h⟩ := h
  split at h
  next dst fn tblA idxA body j hcode hsucc =>
    cases hn : ctx.cert.nodes[j]? with
    | none => simp [hn] at h
    | some s =>
      simp only [hn] at h
      cases hszE : rodataSizeOf fn with
      | none => simp [hszE] at h
      | some sz =>
        simp only [hszE] at h
        cases htblE : tblIdOf n.varMap tblA with
        | none => simp [htblE] at h
        | some tbl =>
          simp only [htblE] at h
          cases idxA with
          | var idxVar =>
            cases hregE : regIdOf n.varMap idxVar with
            | none => simp [hregE] at h
            | some rIdx =>
              simp only [hregE] at h
              cases hfindE : ctx.rodata.find? (fun t => t.1 == tbl) with
              | none => simp [hfindE] at h
              | some t =>
                obtain ⟨eid, bytes⟩ := t
                simp only [hfindE] at h
                cases hfuncE : n.irLoc.func? ctx.target with
                | none => simp [hfuncE] at h
                | some f =>
                  simp only [hfuncE] at h
                  cases hb0E : findBlock? f.blocks.toList n.irLoc.blockId with
                  | none => simp [hb0E] at h
                  | some b0 =>
                    simp only [hb0E] at h
                    cases hguardE : guardIdsOf b0 with
                    | none => simp [hguardE] at h
                    | some tg =>
                      obtain ⟨_g, _imm, bOob, bIn⟩ := tg
                      simp only [hguardE] at h
                      cases hbInE : findBlock? f.blocks.toList bIn with
                      | none => simp [hbInE] at h
                      | some bInBlk =>
                        simp only [hbInE] at h
                        cases hloadE : loadOf bInBlk with
                        | none => simp [hloadE] at h
                        | some tl =>
                          obtain ⟨szI, v, rIdxI, off, lenI⟩ := tl
                          simp only [hloadE] at h
                          cases hbOobE : findBlock? f.blocks.toList bOob with
                          | none => simp [hbOobE] at h
                          | some bOobBlk =>
                            simp only [hbOobE] at h
                            cases hconstE : constOf bOobBlk with
                            | none => simp [hconstE] at h
                            | some tc =>
                              obtain ⟨z, zVal⟩ := tc
                              simp only [hconstE] at h
                              cases hjoinE : findBlock? f.blocks.toList
                                  (match bInBlk.term with | .jmp t _ => t | _ => 0) with
                              | none => simp [hjoinE] at h
                              | some bJoinBlk =>
                                simp only [hjoinE] at h
                                cases hparamE : paramOf bJoinBlk with
                                | none => simp [hparamE] at h
                                | some rOut =>
                                  simp only [hparamE] at h
                                  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                                    and_assoc] at h
                                  obtain ⟨hterm0, hstmtEnd, hinP, hszI, hrIdxI, hlenI, hinTerm, hoobP,
                                    hzVal, hoobTerm, heid, hmod, -, hlenMax, -, -, -, hbytes, -, hnoDecl,
                                    hbody, hdepth, hjpsub, hhelper, hjoinId, hstmtIdx, -,
                                    hjpv, hjpz, hjpr, hvars⟩ := h
                                  have hdrop : b0.stmts.toList.drop n.irLoc.stmtIdx = [] := by
                                    simp [hstmtEnd]
                                  subst szI
                                  subst rIdxI
                                  subst lenI
                                  subst zVal
                                  subst tbl
                                  have hjoinParams : bJoinBlk.params = #[rOut] := paramOf_params hparamE
                                  have hloadStmts : bInBlk.stmts.toList =
                                      [.rodataLoad sz v rIdx off (bytes.size / rodataStride sz)] := loadOf_stmts hloadE
                                  have hconstStmts : bOobBlk.stmts.toList =
                                      [.constImm z 0] := constOf_stmts hconstE
                                  have hJf : findBlock? f.blocks.toList bJoinBlk.id =
                                      some bJoinBlk := by
                                    rw [hinTerm] at hjoinE
                                    exact hjoinE
                                  have hinParams : bInBlk.params = #[] := by
                                    rw [← Array.toList_inj]
                                    exact hinP
                                  have hoobParams : bOobBlk.params = #[] := by
                                    rw [← Array.toList_inj]
                                    exact hoobP
                                  have hnone : findDecl ctx.source fn = none := by
                                    cases hd2 : findDecl ctx.source fn with
                                    | none => rfl
                                    | some d => simp [hd2] at hnoDecl
                                  intro ks x ms ic cs hrel
                                  obtain ⟨code, env, k, mc, hms, hc, hk, hd, hf, hb,
                                    ⟨blk, hblk, hstmts⟩, hm, hh, hsp, hro, hv, hj⟩ := hrel
                                  subst ms
                                  have hfuncEq : ic.func = f := Option.some.inj (hf.symm.trans hfuncE)
                                  have hblkEq : blk = b0 := by
                                    have hh2 : findBlock? f.blocks.toList n.irLoc.blockId =
                                        some blk := by
                                      rw [← hfuncEq, ← hb]
                                      exact hblk
                                    exact Option.some.inj (hh2.symm.trans hb0E)
                                  subst blk
                                  have hblkIc : findBlock? ic.func.blocks.toList ic.bid =
                                      some b0 := by
                                    rw [hfuncEq, hb]
                                    exact hb0E
                                  have hInIc : findBlock? ic.func.blocks.toList bIn =
                                      some bInBlk := by
                                    rw [hfuncEq]
                                    exact hbInE
                                  have hOobIc : findBlock? ic.func.blocks.toList bOob =
                                      some bOobBlk := by
                                    rw [hfuncEq]
                                    exact hbOobE
                                  have hJIc : findBlock? ic.func.blocks.toList bJoinBlk.id =
                                      some bJoinBlk := by
                                    rw [hfuncEq]
                                    exact hJf
                                  obtain ⟨tv, htvE, htvM⟩ :=
                                    value_sound hv (tblIdOf_valueRel htblE)
                                  obtain ⟨iv, hivE, hivM⟩ :=
                                    value_sound hv (regIdOf_valueRel hregE)
                                  have htvEq : tv = .scalar eid := by
                                    cases tv with
                                    | scalar t =>
                                      simp only [VarRep.Matches] at htvM
                                      rw [← htvM]
                                    | nat t => simp [VarRep.Matches] at htvM
                                    | ctor t vs => simp [VarRep.Matches] at htvM
                                    | erased => simp [VarRep.Matches] at htvM
                                  subst htvEq
                                  have hivEq : iv = .scalar (ic.st.vregs rIdx) := by
                                    cases iv with
                                    | scalar t =>
                                      simp only [VarRep.Matches] at hivM
                                      rw [hivM]
                                    | nat t => simp [VarRep.Matches] at hivM
                                    | ctor t vs => simp [VarRep.Matches] at hivM
                                    | erased => simp [VarRep.Matches] at hivM
                                  subst hivEq
                                  have hevalapp :
                                      evalRhs ctx.source ctx.rodata env mc
                                          (.app fn [tblA, .var idxVar]) =
                                        .val (.scalar (rodataLoadVal bytes sz 0 (bytes.size / rodataStride sz)
                                          (ic.st.vregs rIdx))) mc := by
                                    simp only [evalRhs, evalAtoms, htvE, hivE, hnone]
                                    exact eval_rodataPrim hszE hfindE
                                  rw [hc, hcode]
                                  refine ⟨?_, ?_⟩
                                  · intro y hstep
                                    cases hstep
                                  · intro code' env' k' mc' hstep
                                    cases hstep with
                                    | letVal heval =>
                                      rw [hevalapp] at heval
                                      simp only [RhsOut.val.injEq] at heval
                                      obtain ⟨hval, hmcEq⟩ := heval
                                      subst hval
                                      subst hmcEq
                                      by_cases hlt : (ic.st.vregs rIdx).toNat < (bytes.size / rodataStride sz)
                                      · have hvalEq :
                                            rodataLoadVal ctx.target.rodata sz off (bytes.size / rodataStride sz)
                                                (ic.st.vregs rIdx) =
                                              rodataLoadVal bytes sz 0 (bytes.size / rodataStride sz)
                                                (ic.st.vregs rIdx) :=
                                          rodataLoadVal_congr hmod hbytes hlt rfl
                                        have htermEval : evalIRTerm b0.term ic.st =
                                            .jump bIn #[] := by
                                          have hnot : ¬ (bytes.size / rodataStride sz) ≤ (ic.st.vregs rIdx).toNat :=
                                            Nat.not_le_of_gt hlt
                                          simp [hterm0, evalIRTerm,
                                            bounds_branch (bytes.size / rodataStride sz) hlenMax (ic.st.vregs rIdx),
                                            hnot]
                                        have hstep0 : IRStep ctx.target ic
                                            ⟨ic.func, bIn, bInBlk.stmts.toList,
                                              bindBlockParams bInBlk.params #[] ic.st, ic.env⟩ := by
                                          refine IRStep.jump (hstmts.trans hdrop) hblkIc
                                            htermEval hInIc ?_
                                          simp [hinParams]
                                        have hevalStmt : evalIRStmt
                                            (.rodataLoad sz v rIdx off (bytes.size / rodataStride sz)) ic.st =
                                            some (ic.st.setVReg v
                                              (rodataLoadVal ctx.target.rodata sz off (bytes.size / rodataStride sz)
                                                (ic.st.vregs rIdx))) := by
                                          simp [evalIRStmt, hro]
                                        have hseg1 := branch_segs (p := ctx.target) (c :=
                                          ⟨ic.func, bIn, bInBlk.stmts.toList,
                                              bindBlockParams bInBlk.params #[] ic.st, ic.env⟩)
                                          (bB := bInBlk) (bJ := bJoinBlk)
                                          (s := .rodataLoad sz v rIdx off (bytes.size / rodataStride sz))
                                          (st1 := ic.st.setVReg v
                                            (rodataLoadVal ctx.target.rodata sz off (bytes.size / rodataStride sz)
                                              (ic.st.vregs rIdx)))
                                          (src := v) (rOut := rOut) (tgt := bJoinBlk.id)
                                          hloadStmts rfl (by simpa [hinParams] using hevalStmt) hInIc hinTerm hJIc
                                          hjoinParams
                                        have hseg := IRSegs.trans (IRSegs.single hstep0) hseg1
                                        refine ⟨j, by simp [hsucc], s, ks, _, cs, hn,
                                          StackSegs.of_segs hseg cs, ?_⟩
                                        refine ⟨body,
                                          env.bind dst (.scalar (rodataLoadVal bytes sz 0 (bytes.size / rodataStride sz)
                                            (ic.st.vregs rIdx))), k, mc, rfl, hbody.symm, hk, ?_,
                                          ?_, ?_, ?_, ?_, hh, ?_, ?_, ?_, ?_⟩
                                        · intro d hs
                                          rcases hdepth with he | he
                                          · simp [he] at hs
                                          · exact hd d (he ▸ hs)
                                        · simp only [IRLoc.func?, hhelper]
                                          exact hf
                                        · exact hjoinId.symm
                                        · refine ⟨bJoinBlk, hJIc, ?_⟩
                                          simp [hstmtIdx]
                                        · simpa [hjoinParams, hinParams] using hm
                                        · simpa [hjoinParams, hinParams] using hsp
                                        · simpa [hjoinParams, hinParams] using hro
                                        · intro p hp
                                          have hpv := hvars p hp
                                          by_cases he : p.1 = dst
                                          · simp only [he, ↓reduceIte] at hpv
                                            have hp2 : p.2 = .reg rOut :=
                                              of_decide_eq_true hpv
                                            refine ⟨.scalar (rodataLoadVal bytes sz 0 (bytes.size / rodataStride sz)
                                              (ic.st.vregs rIdx)),
                                              by simp [MonoEnv.bind, he], ?_⟩
                                            rw [hp2]
                                            simp [hvalEq, hjoinParams,
                                              VarRep.Matches]
                                          · simp only [he, ↓reduceIte, Bool.and_eq_true,
                                              decide_eq_true_eq, and_assoc] at hpv
                                            obtain ⟨valE, hev, hmatch⟩ := hv p hpv.1
                                            refine ⟨valE,
                                              by simpa [MonoEnv.bind, he] using hev, ?_⟩
                                            simp only [hjoinParams, bindBlockParams_singleton]
                                            exact matches_write hpv.2.2.2
                                              (matches_write hpv.2.1 hmatch)
                                        · have hj1 : JpEnvRel ctx s.jpMap env.jps ic.st :=
                                            jp_subset hjpsub hj
                                          have hj2 := jp_write hjpv hj1
                                            (rodataLoadVal ctx.target.rodata sz off (bytes.size / rodataStride sz)
                                              (ic.st.vregs rIdx))
                                          have hj3 := jp_write hjpr hj2
                                            ((ic.st.setVReg v
                                              (rodataLoadVal ctx.target.rodata sz off (bytes.size / rodataStride sz)
                                                (ic.st.vregs rIdx))).vregs v)
                                          simpa [hjoinParams, hinParams, MonoEnv.bind] using hj3
                                      · have hle : (bytes.size / rodataStride sz) ≤ (ic.st.vregs rIdx).toNat :=
                                          Nat.le_of_not_gt hlt
                                        have htermEval : evalIRTerm b0.term ic.st =
                                            .jump bOob #[] := by
                                          simp [hterm0, evalIRTerm,
                                            bounds_branch (bytes.size / rodataStride sz) hlenMax (ic.st.vregs rIdx),
                                            hle]
                                        have hstep0 : IRStep ctx.target ic
                                            ⟨ic.func, bOob, bOobBlk.stmts.toList,
                                              bindBlockParams bOobBlk.params #[] ic.st, ic.env⟩ := by
                                          refine IRStep.jump (hstmts.trans hdrop) hblkIc
                                            htermEval hOobIc ?_
                                          simp [hoobParams]
                                        have hevalStmt : evalIRStmt (.constImm z 0) ic.st =
                                            some (ic.st.setVReg z 0) := rfl
                                        have hseg1 := branch_segs (p := ctx.target) (c :=
                                          ⟨ic.func, bOob, bOobBlk.stmts.toList,
                                              bindBlockParams bOobBlk.params #[] ic.st, ic.env⟩)
                                          (bB := bOobBlk) (bJ := bJoinBlk)
                                          (s := .constImm z 0)
                                          (st1 := ic.st.setVReg z 0)
                                          (src := z) (rOut := rOut) (tgt := bJoinBlk.id)
                                          hconstStmts rfl (by simpa [hoobParams] using hevalStmt) hOobIc hoobTerm hJIc
                                          hjoinParams
                                        have hseg := IRSegs.trans (IRSegs.single hstep0) hseg1
                                        refine ⟨j, by simp [hsucc], s, ks, _, cs, hn,
                                          StackSegs.of_segs hseg cs, ?_⟩
                                        refine ⟨body,
                                          env.bind dst (.scalar (rodataLoadVal bytes sz 0 (bytes.size / rodataStride sz)
                                            (ic.st.vregs rIdx))), k, mc, rfl, hbody.symm, hk, ?_,
                                          ?_, ?_, ?_, ?_, hh, ?_, ?_, ?_, ?_⟩
                                        · intro d hs
                                          rcases hdepth with he | he
                                          · simp [he] at hs
                                          · exact hd d (he ▸ hs)
                                        · simp only [IRLoc.func?, hhelper]
                                          exact hf
                                        · exact hjoinId.symm
                                        · refine ⟨bJoinBlk, hJIc, ?_⟩
                                          simp [hstmtIdx]
                                        · simpa [hjoinParams, hoobParams] using hm
                                        · simpa [hjoinParams, hoobParams] using hsp
                                        · simpa [hjoinParams, hoobParams] using hro
                                        · intro p hp
                                          have hpv := hvars p hp
                                          by_cases he : p.1 = dst
                                          · simp only [he, ↓reduceIte] at hpv
                                            have hp2 : p.2 = .reg rOut :=
                                              of_decide_eq_true hpv
                                            refine ⟨.scalar (rodataLoadVal bytes sz 0 (bytes.size / rodataStride sz)
                                              (ic.st.vregs rIdx)),
                                              by simp [MonoEnv.bind, he], ?_⟩
                                            rw [hp2]
                                            have hoob2 : rodataLoadVal bytes sz 0 (bytes.size / rodataStride sz)
                                                (ic.st.vregs rIdx) = 0 :=
                                              rodataLoadVal_oob _ _ _ _ _ hle
                                            simp [hoob2, hjoinParams,
                                              VarRep.Matches]
                                          · simp only [he, ↓reduceIte, Bool.and_eq_true,
                                              decide_eq_true_eq, and_assoc] at hpv
                                            obtain ⟨valE, hev, hmatch⟩ := hv p hpv.1
                                            refine ⟨valE,
                                              by simpa [MonoEnv.bind, he] using hev, ?_⟩
                                            simp only [hjoinParams, bindBlockParams_singleton]
                                            exact matches_write hpv.2.2.2
                                              (matches_write hpv.2.2.1 hmatch)
                                        · have hj1 : JpEnvRel ctx s.jpMap env.jps ic.st :=
                                            jp_subset hjpsub hj
                                          have hj2 := jp_write hjpz hj1 0
                                          have hj3 := jp_write hjpr hj2
                                            ((ic.st.setVReg z 0).vregs z)
                                          simpa [hjoinParams, hoobParams, MonoEnv.bind] using hj3
                                    | letCall heval =>
                                      rw [hevalapp] at heval
                                      simp at heval
          | lit l => simp at h
          | erased => simp at h
  next => contradiction

/-- Little-endian serialization of the UInt16 table `[10, 20]`. -/
def witnessBytes : ByteArray := ⟨#[10, 0, 20, 0]⟩

def witnessCode : MonoCode :=
  .letBind 2 (.app `LeanSVM.rodataGetU16 [.lit (.uint64 5), .var 1]) (.ret 2)

def witnessSource (idx : UInt64) : MonoProgram :=
  mkProg (.letBind 1 (.atom (.lit (.uint64 idx))) witnessCode)

def witnessEntry (idx : UInt64) : Block :=
  { id := 0, stmts := #[.constImm 1 idx], term := .brCmpImm .uge 1 2 2 #[] 1 #[] }

def witnessJoin : Block :=
  { id := 3, params := #[2], term := .ret 2 }

/-- The production diamond, with a parameterized OOB constant for rejection testing. -/
def witnessTarget (idx : UInt64) (zero : UInt64 := 0) : Program :=
  { entry := { name := "rodata_u16", params := #[0], blocks := #[
      witnessEntry idx,
      { id := 1, stmts := #[.rodataLoad .b2 3 1 0 2], term := .jmp 3 #[3] },
      { id := 2, stmts := #[.constImm 4 zero], term := .jmp 3 #[4] },
      witnessJoin] }
    rodata := witnessBytes
    rodataTables := #[⟨0, 4, 2⟩] }

def witnessNode : LowerNode :=
  { id := 0, srcCode := witnessCode, irLoc := ⟨none, 0, 1⟩
    varMap := [(0, .reg 0), (1, .reg 1)], jpMap := [], callDepth? := some 0
    rule := .rodata, succs := [1] }

def witnessSucc : LowerNode :=
  { id := 1, srcCode := .ret 2, irLoc := ⟨none, 3, 0⟩
    varMap := [(2, .reg 2), (0, .reg 0), (1, .reg 1)]
    jpMap := [], callDepth? := some 0, rule := .ret, succs := [] }

def witnessCtx (idx : UInt64) : LowerCtx :=
  { source := witnessSource idx, rodata := [(5, witnessBytes)], target := witnessTarget idx
    cert := { nodes := #[witnessNode, witnessSucc], entry := 0, helpers := #[] } }

theorem witness_source_valid (idx : UInt64) : checkMonoProgram (witnessSource idx) = true := by
  rfl

theorem witness_cfg_valid (idx zero : UInt64) : checkProgramCFG (witnessTarget idx zero) = true := by
  simp [checkProgramCFG, witnessTarget, witnessEntry, witnessJoin]
  exact of_decide_eq_true rfl

theorem witness_accepted (idx : UInt64) : checkRodataGet (witnessCtx idx) witnessNode = true := by
  simp [checkRodataGet, witnessCtx, witnessNode, witnessSucc, witnessTarget,
    witnessEntry, witnessJoin, witnessCode, witnessSource, mkProg,
    rodataSizeOf, tblIdOf, literalRep, regIdOf, VarMap.lookup?, IRLoc.func?, findBlock?,
    guardIdsOf, loadOf, constOf, paramOf, witnessBytes, bytesEq, tableCertOf,
    rodataStride, rodataMaxElems, findDecl, jpProtected, jpClosure, avoids]
  exact of_decide_eq_true rfl

/-- The examples use the universal soundness theorem, at either index and every input. -/
theorem witness_simulation (idx : UInt64) : NodeSimulation (witnessCtx idx) witnessNode :=
  checkRodataGet_sound _ _ (witness_accepted idx)

def witnessEnv (idx : UInt64) (x : Input) : MonoEnv :=
  (MonoEnv.empty.bind 0 (.scalar x.ptr)).bind 1 (.scalar idx)

def witnessMach (x : Input) : MonoMach := ⟨x.initMem, x.hostState, x.initStackSp⟩

def witnessState (idx : UInt64) (x : Input) : MonoState :=
  .running witnessCode (witnessEnv idx x) [] (witnessMach x)

def witnessCursor (idx : UInt64) (x : Input) : IRCursor :=
  let c := initCursor (witnessTarget idx) x (witnessEntry idx)
  { c with stmts := [], st := c.st.setVReg 1 idx }

theorem witness_reachable (idx : UInt64) (x : Input) :
    MonoStep (witnessSource idx) [(5, witnessBytes)]
      (MonoState.init (witnessSource idx) x) (witnessState idx x) :=
  .letVal rfl

theorem witness_prefix (idx : UInt64) (x : Input) :
    IRSegs (witnessTarget idx) (initCursor (witnessTarget idx) x (witnessEntry idx))
      (witnessCursor idx x) :=
  .single (.plain rfl rfl rfl)

theorem witness_related (idx : UInt64) (x : Input) :
    StateRel (witnessCtx idx) witnessNode [] x (witnessState idx x) (witnessCursor idx x) [] := by
  refine ⟨witnessCode, witnessEnv idx x, [], witnessMach x, rfl, rfl, .nil, ?_, rfl, rfl,
    ⟨witnessEntry idx, rfl, rfl⟩, ?_, rfl, ?_, rfl, ?_, .nil _ _ _⟩
  · intro d hd
    have : d = 0 := Option.some.inj hd.symm
    subst d
    rfl
  · intro a _
    rfl
  · simp [witnessCursor, initCursor, IRState.setVReg, ProgramRefinement.initFuncIRState]
  · intro p hp
    simp only [witnessNode, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨.scalar x.ptr, by simp [witnessEnv, MonoEnv.bind, MonoEnv.empty], rfl⟩
    · exact ⟨.scalar idx, by simp [witnessEnv, MonoEnv.bind], rfl⟩

def witnessValue (idx : UInt64) : UInt64 := rodataLoadVal witnessBytes .b2 0 2 idx

theorem witness_read_step (idx : UInt64) (x : Input) :
    MonoStep (witnessCtx idx).source (witnessCtx idx).rodata (witnessState idx x)
      (.running (.ret 2) ((witnessEnv idx x).bind 2 (.scalar (witnessValue idx))) [] (witnessMach x)) :=
  .letVal rfl

/-- A reachable accepted node produces a related return cursor, by `checkRodataGet_sound`. -/
theorem witness_checked_result (idx : UInt64) (x : Input) :
    ∃ c, IRSegs (witnessTarget idx) (initCursor (witnessTarget idx) x (witnessEntry idx)) c ∧
      c.st.vregs 2 = witnessValue idx ∧ c.stmts = [] ∧ c.func = (witnessTarget idx).entry ∧ c.bid = 3 := by
  have sim := witness_simulation idx [] x _ _ [] (witness_related idx x)
  obtain ⟨j, hj, n, ks, c, cs, hn, hseg, hr⟩ := sim.2 _ _ _ _ (witness_read_step idx x)
  have hj1 : j = 1 := by simpa [witnessNode] using hj
  subst j
  have hn1 : n = witnessSucc := Option.some.inj hn.symm
  subst n
  obtain ⟨code, env, k, mc, hs, hc, hk, hd, hf, hb, ⟨blk, hblk, hstmts⟩,
    hm, hh, hsp, hro, hv, hJ⟩ := hr
  cases hs
  have hf1 : c.func = (witnessTarget idx).entry := Option.some.inj hf.symm
  have hb1 : c.bid = 3 := hb
  have hblk1 : blk = witnessJoin := by
    have he : findBlock? c.func.blocks.toList c.bid = some witnessJoin := by
      rw [hf1, hb1]
      rfl
    exact Option.some.inj (hblk.symm.trans he)
  have hvars := hv (2, .reg 2) (by simp [witnessSucc])
  obtain ⟨v, hv, hmatch⟩ := hvars
  have hv1 : v = .scalar (witnessValue idx) := by simpa [MonoEnv.bind] using hv.symm
  subst v
  have hnil := KontRel.nil_left hk
  obtain ⟨rfl, rfl⟩ := hnil
  have hg := hseg.good_bottom (by trivial)
  refine ⟨c, (witness_prefix idx x).trans (hg.2 _ _ _ _ rfl rfl), hmatch, ?_, hf1, hb1⟩
  simpa [hblk1, witnessSucc, witnessJoin] using hstmts

/-- Both concrete indices run from the real initial source state. -/
theorem witness_source_halts (idx : UInt64) (x : Input) :
    MonoHalts (witnessSource idx) [(5, witnessBytes)] x
      ⟨witnessValue idx, x.initMem, x.hostState⟩ := by
  refine .step (witness_reachable idx x) ?_
  refine .step (witness_read_step idx x) ?_
  exact .step (.retTop rfl) (.refl _)

theorem witness_in_bounds (x : Input) :
    ∃ c, IRSegs (witnessTarget 1) (initCursor (witnessTarget 1) x (witnessEntry 1)) c ∧
      c.Ret 20 c.st.mem c.env := by
  obtain ⟨c, hseg, hv, hs, hf, hb⟩ := witness_checked_result 1 x
  refine ⟨c, hseg, hs, witnessJoin, ?_, ?_, rfl, rfl⟩
  · rw [hf, hb]
    rfl
  · change IRTermResult.ret (c.st.vregs 2) = .ret 20
    rw [hv]
    rfl

theorem witness_oob (x : Input) :
    ∃ c, IRSegs (witnessTarget 2) (initCursor (witnessTarget 2) x (witnessEntry 2)) c ∧
      c.Ret 0 c.st.mem c.env := by
  obtain ⟨c, hseg, hv, hs, hf, hb⟩ := witness_checked_result 2 x
  refine ⟨c, hseg, hs, witnessJoin, ?_, ?_, rfl, rfl⟩
  · rw [hf, hb]
    rfl
  · change IRTermResult.ret (c.st.vregs 2) = .ret 0
    rw [hv]
    rfl

/-- Changing one byte keeps the CFG valid but invalidates the table binding. -/
def witnessBadByte : LowerCtx :=
  { witnessCtx 1 with target := { witnessTarget 1 with rodata := ⟨#[10, 0, 21, 0]⟩ } }

theorem witness_bad_byte_cfg : checkProgramCFG witnessBadByte.target = true := by rfl

theorem witness_bad_byte_rejected : checkRodataGet witnessBadByte witnessNode = false := by rfl

/-- Changing the OOB constant preserves the CFG and is rejected by the rule checker. -/
def witnessBadZero : LowerCtx :=
  { witnessCtx 2 with target := witnessTarget 2 7 }

theorem witness_bad_zero_cfg : checkProgramCFG witnessBadZero.target = true := by rfl

theorem witness_bad_zero_rejected : checkRodataGet witnessBadZero witnessNode = false := by rfl

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerRodata."

end LeanSVM.Compiler.LowerRodata
