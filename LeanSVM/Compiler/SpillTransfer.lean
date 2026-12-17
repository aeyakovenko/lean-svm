/- LeanSVM.Compiler.SpillTransfer (M11a, `#169` / `lean-svm#73`): abstract-interpretation transfer,
   join, block-entry, call, and return soundness over `SpillSafe` / `SpillSafeProofs`. -/
import LeanSVM.Compiler.SpillSafeProofs
import LeanSVM.Compiler.LowerProofs
import LeanSVM.Compiler.ProgramRefinement
import LeanSVM.Verify.Hygiene
namespace LeanSVM.Compiler.SpillTransfer
open LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.SpillSafeProofs
/-! ## 1. Abstract Environment and Lattice Ordering -/
structure SpillEnv where
  entries : List (VReg × SpillVal)
  deriving Repr, BEq, Inhabited
def SpillEnv.getList : List (VReg × SpillVal) → VReg → SpillVal
  | [], _ => .unknown
  | (k, v) :: rest, r => if k == r then v else SpillEnv.getList rest r
def SpillEnv.get (env : SpillEnv) (r : VReg) : SpillVal := SpillEnv.getList env.entries r
def SpillEnv.set (env : SpillEnv) (r : VReg) (v : SpillVal) : SpillEnv := ⟨(r, v) :: env.entries⟩
/-- Concrete `IRState` models abstract `SpillEnv` at stack frame `(sp, frameLo)`. -/
def SpillEnvModels (sp frameLo : Int) (env : SpillEnv) (st : IRState) : Prop :=
  (st.stackPtr.toNat : Int) = sp ∧ ∀ r : VReg, (env.get r).Models sp frameLo (st.vregs r)
/-- Decidable partial order on `SpillVal`. -/
def SpillVal.le (a b : SpillVal) : Bool :=
  if a == .bot || b == .unknown || a == b then true
  else match spillAddr a, spillAddr b with
  | .inputPtr l h, .inputPtr x y => decide (x ≤ l ∧ h ≤ y)
  | .stackPtr bl bh l h, .stackPtr cl ch x y => bl == cl && bh == ch && decide (cl ≤ x ∧ x ≤ l ∧ h ≤ y ∧ y ≤ ch)
  | .purePtrBox m, .purePtrBox n => decide (n ≤ m)
  | .numAccs l h, .numAccs x y => decide (x ≤ l ∧ h ≤ y)
  | .const c, .range x y => decide (x ≤ (c.toNat : Int) ∧ (c.toNat : Int) ≤ y)
  | .range l h, .range x y | .header _ _ l h, .range x y
  | .header _ _ l h, .header _ _ x y | .bits l h _ _, .range x y => decide (x ≤ l ∧ h ≤ y)
  | .bits l h m v, .bits x y n u => decide (x ≤ l ∧ h ≤ y) && m == n && v == u
  | _, _ => false
def SpillEnv.le (a b : SpillEnv) : Bool := b.entries.all (fun p => SpillVal.le (a.get p.1) (b.get p.1))
theorem spillVal_le_sound (sp frameLo : Int) (a b : SpillVal) (w : UInt64)
    (hLe : SpillVal.le a b = true) (hMod : a.Models sp frameLo w) : b.Models sp frameLo w := by
  unfold SpillVal.le at hLe
  split at hLe
  · rename_i hT
    simp only [Bool.or_eq_true, beq_iff_eq] at hT
    rcases hT with (rfl | rfl) | rfl
    · exact False.elim hMod
    · exact trivial
    · exact hMod
  · unfold SpillVal.Models at hMod ⊢
    split at hLe
    all_goals try exact Bool.noConfusion hLe
    all_goals rename_i ha hb
    all_goals rw [ha] at hMod
    all_goals rw [hb]
    all_goals simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hLe
    all_goals try omega
    all_goals try (rcases hMod with rfl
                   omega)
    all_goals try (rcases hMod with ⟨_, _, _, _, _⟩
                   rcases hLe with ⟨⟨rfl, rfl⟩, _⟩
                   omega)
    rcases hMod with ⟨_, _, h3⟩
    rcases hLe with ⟨⟨⟨_, _⟩, rfl⟩, rfl⟩
    exact ⟨by omega, by omega, h3⟩
private theorem getList_none (r : VReg) :
    ∀ xs : List (VReg × SpillVal), (∀ v, (r, v) ∉ xs) → SpillEnv.getList xs r = .unknown
  | [], _ => rfl
  | (k, v) :: rest, hNot => by
    have hbeq : (k == r) = false := beq_false_of_ne (fun hk => hNot v (hk ▸ List.mem_cons_self))
    simp only [SpillEnv.getList, hbeq, Bool.false_eq_true, ↓reduceIte]
    exact getList_none r rest (fun v' hm => hNot v' (List.mem_cons_of_mem _ hm))
theorem spillEnv_le_sound (sp frameLo : Int) (a b : SpillEnv) (st : IRState)
    (hLe : a.le b = true) (hMod : SpillEnvModels sp frameLo a st) : SpillEnvModels sp frameLo b st := by
  refine ⟨hMod.1, fun r => ?_⟩
  by_cases hMem : ∃ v, (r, v) ∈ b.entries
  · rcases hMem with ⟨v, hv⟩
    exact spillVal_le_sound sp frameLo (a.get r) (b.get r) (st.vregs r) (List.all_eq_true.mp hLe (r, v) hv) (hMod.2 r)
  · simp [SpillEnv.get, getList_none r b.entries (fun v hv => hMem ⟨v, hv⟩), SpillVal.Models, spillAddr]
/-! ## 2. Join Soundness (`spillJoin_sound`) -/
def spillValJoin (a b : SpillVal) (widen : Bool := false) : SpillVal :=
  if a == .bot then b else if b == .bot || a == b then a else
  match spillAddr a, spillAddr b with
  | .numAccs l h, .numAccs x y => .numAccs (min l x) (max h y)
  | .inputPtr l h, .inputPtr x y => if !widen || l == h then .inputPtr (min l x) (max h y)
      else if l ≤ x && y ≤ h then .inputPtr l h else .unknown
  | .stackPtr bl bh l h, .stackPtr cl ch x y => if bl == cl && bh == ch && bl ≤ min l x && max h y ≤ bh then
      .stackPtr bl bh (min l x) (max h y) else .unknown
  | .purePtrBox m, .purePtrBox n => .purePtrBox (min m n)
  | .const _, .const _ | .range .., .const _ | .const _, .range .. | .range .., .range .. =>
      .range (if widen && (spillRange b).1 < (spillRange a).1 then 0 else min (spillRange a).1 (spillRange b).1)
        (if widen && (spillRange b).2 > (spillRange a).2 then 2 ^ 64 - 1 else max (spillRange a).2 (spillRange b).2)
  | _, _ => .unknown
def SpillEnv.join (a b : SpillEnv) (widen : Bool := false) : SpillEnv :=
  ⟨a.entries.map (fun p => (p.1, spillValJoin (a.get p.1) (b.get p.1) widen))⟩
theorem spillVal_join_sound (sp frameLo : Int) (a b : SpillVal) (w : UInt64) (widen : Bool := false)
    (hBranch : a.Models sp frameLo w ∨ b.Models sp frameLo w) : (spillValJoin a b widen).Models sp frameLo w := by
  have _ := w.toNat_lt
  unfold spillValJoin
  split
  · rename_i hB
    rw [beq_iff_eq.mp hB] at hBranch
    exact hBranch.elim False.elim id
  · split
    · rename_i hT
      simp only [Bool.or_eq_true, beq_iff_eq] at hT
      rcases hT with rfl | rfl
      · exact hBranch.elim id False.elim
      · exact hBranch.elim id id
    · split
      all_goals try exact trivial
      all_goals rename_i ha hb
      all_goals try (split
                     all_goals try exact trivial
                     all_goals try split
                     all_goals try exact trivial)
      all_goals try (simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at *
                     try rcases ‹(_ ∧ _) ∧ _› with ⟨⟨⟨rfl, rfl⟩, _⟩, _⟩
                     unfold SpillVal.Models at hBranch ⊢
                     rw [ha, hb] at hBranch
                     simp only [spillAddr] at hBranch ⊢
                     omega)
      all_goals (rcases hBranch with hMod | hMod
                 all_goals have _ := spillRange_models sp frameLo _ w hMod
                 all_goals simp only [SpillVal.Models, spillAddr]
                 all_goals try split
                 all_goals try split
                 all_goals omega)
private theorem getList_map_or (f : VReg → SpillVal) (r : VReg) :
    ∀ xs : List (VReg × SpillVal), SpillEnv.getList (xs.map fun p => (p.1, f p.1)) r = f r ∨
      SpillEnv.getList (xs.map fun p => (p.1, f p.1)) r = .unknown
  | [] => Or.inr rfl
  | (k, _) :: rest => by
    simp only [List.map_cons, SpillEnv.getList]
    by_cases hkr : k = r
    · exact Or.inl (by simp [hkr])
    · simp only [beq_false_of_ne hkr, Bool.false_eq_true, ↓reduceIte]
      exact getList_map_or f r rest
/-- Pointwise join soundness lifted to `SpillEnv`: both left and right branches model `a.join b`. -/
theorem spillJoin_sound (sp frameLo : Int) (a b : SpillEnv) (st : IRState) (widen : Bool := false)
    (hBranch : SpillEnvModels sp frameLo a st ∨ SpillEnvModels sp frameLo b st) :
    SpillEnvModels sp frameLo (a.join b widen) st := by
  refine ⟨hBranch.elim And.left And.left, fun r => ?_⟩
  rcases getList_map_or (fun k => spillValJoin (a.get k) (b.get k) widen) r a.entries with hEq | hUnk
  · rw [SpillEnv.get, SpillEnv.join, hEq]
    exact spillVal_join_sound sp frameLo (a.get r) (b.get r) (st.vregs r) widen (hBranch.imp (·.2 r) (·.2 r))
  · rw [SpillEnv.get, SpillEnv.join, hUnk]
    exact trivial
/-! ## 3. Statement Transfer and Write Safety (`checkSpillStmt`, `spillTransfer_sound`) -/
private theorem toNat_add_signExt16 (w : UInt64) (off : Int16)
    (hLo : 0 ≤ (w.toNat : Int) + off.toInt) (hHi : (w.toNat : Int) + off.toInt < 2 ^ 64) :
    ((w + signExt16 off).toNat : Int) = (w.toNat : Int) + off.toInt := by
  have hExt : (signExt16 off).toNat = (off.toInt % (2 ^ 64 : Int)).toNat := by
    simp [signExt16, Int64.ofInt, UInt64.toNat]
  have ⟨_, _⟩ := And.intro off.le_toInt off.toInt_lt
  rw [UInt64.toNat_add, hExt]
  by_cases hN : 0 ≤ off.toInt
  · rw [Int.emod_eq_of_lt hN (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · have hM : off.toInt % (2 ^ 64 : Int) = 2 ^ 64 + off.toInt := by
      rw [← Int.add_emod_right off.toInt (2 ^ 64), Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    have hS : w.toNat + ((2 ^ 64 : Int) + off.toInt).toNat = 2 ^ 64 + ((w.toNat : Int) + off.toInt).toNat := by omega
    rw [hM, hS, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    omega
def spillShiftAddr (sp : Int) (p : SpillVal) (off : Int16) : SpillVal :=
  match spillAddr p with
  | .inputPtr l h => if 0 ≤ 0x400000000 + l + off.toInt && 0x400000000 + h + off.toInt < 2 ^ 64 then
      .inputPtr (l + off.toInt) (h + off.toInt) else .unknown
  | .stackPtr bl bh l h => if bl ≤ l + off.toInt && h + off.toInt ≤ bh && 0 ≤ sp + l + off.toInt &&
      sp + h + off.toInt < 2 ^ 64 then .stackPtr bl bh (l + off.toInt) (h + off.toInt) else .unknown
  | _ => .unknown
theorem spillShiftAddr_sound (sp frameLo : Int) (p : SpillVal) (w : UInt64) (off : Int16)
    (hMod : p.Models sp frameLo w) : (spillShiftAddr sp p off).Models sp frameLo (w + signExt16 off) := by
  dsimp only [spillShiftAddr]
  unfold SpillVal.Models at hMod
  split
  all_goals try exact trivial
  all_goals rename_i hp
  all_goals rw [hp] at hMod
  all_goals split
  all_goals try exact trivial
  all_goals simp only [Bool.and_eq_true, decide_eq_true_eq] at *
  all_goals have _ := toNat_add_signExt16 w off (by omega) (by omega)
  all_goals simp only [SpillVal.Models, spillAddr]
  all_goals omega
def spillBinTransfer (op : BinOp) (a b : SpillVal) : SpillVal :=
  match a, b with
  | .const x, .const y => (op.evalConst x y).map SpillVal.const |>.getD .unknown
  | _, _ => match op, spillAddr a, spillAddr b with
    | .add64, .inputPtr l h, .const c => if 0 ≤ 0x400000000 + l && 0x400000000 + h + c.toNat < 2 ^ 64 then
        .inputPtr (l + c.toNat) (h + c.toNat) else .unknown
    | .add64, .range l h, .const c => if 0 ≤ l && l ≤ h && h + c.toNat < 2 ^ 64 then
        spillBin .add64 (.range l h) (.const c) else .unknown
    | .sub64, .inputPtr l h, .const c => if (c.toNat : Int) ≤ 0x400000000 + l && 0x400000000 + h < 2 ^ 64 then
        .inputPtr (l - c.toNat) (h - c.toNat) else .unknown
    | .sub64, .range l h, .const c => if (c.toNat : Int) ≤ l && h < 2 ^ 64 then
        .range (l - c.toNat) (h - c.toNat) else .unknown
    | _, _, _ => .unknown
theorem spillBinTransfer_sound (sp frameLo : Int) (op : BinOp) (a b : SpillVal) (w z : UInt64)
    (hA : a.Models sp frameLo w) (hB : b.Models sp frameLo z) :
    (spillBinTransfer op a b).Models sp frameLo (evalBinOp op w z) := by
  unfold spillBinTransfer
  split
  · rcases hA, hB with ⟨rfl, rfl⟩
    cases hc : op.evalConst w z with
    | none => exact trivial
    | some r =>
      simp only [Option.map_some, Option.getD_some, SpillVal.Models, spillAddr]
      cases op
      all_goals simp only [BinOp.evalConst, evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64,
        evalAlu32, Bool.false_eq_true, ↓reduceIte] at hc ⊢
      all_goals try split at hc
      all_goals simp_all
  · unfold SpillVal.Models at hA hB
    split
    all_goals try exact trivial
    all_goals rename_i ha hb
    all_goals rw [ha] at hA
    all_goals rw [hb] at hB
    all_goals split
    all_goals try exact trivial
    all_goals rename_i hCond
    all_goals simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
    all_goals subst hB
    all_goals try exact spillBin_bounded_sound sp frameLo _ _ z w hCond.1.1 hCond.1.2 hCond.2 hA
    all_goals simp only [SpillVal.Models, spillAddr, evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64,
      Bool.false_eq_true, ↓reduceIte]
    all_goals try (rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
                   omega)
    all_goals rw [UInt64.toNat_sub_of_le w z (UInt64.le_iff_toNat_le.mpr (by omega))]
    all_goals omega
def spillFrameSlot (sp frameLo : Int) (stackAllocBytes : Nat) (off : Int16) : SpillVal :=
  let bl : Int := -(stackAllocBytes : Int)
  if frameLo ≤ sp + bl && bl ≤ off.toInt && off.toInt ≤ 0 && 0 ≤ sp + off.toInt && sp + off.toInt < 2 ^ 64 then
    .stackPtr bl 0 off.toInt off.toInt else .unknown
def spillStmtEnv (sp frameLo : Int) (stackAllocBytes : Nat) (env : SpillEnv) : Stmt → SpillEnv
  | .constImm d val => env.set d (.const val)
  | .constRodata d off => env.set d (.rodataPtr off.toNat)
  | .mov d src => env.set d (env.get src)
  | .binOp op d l r => env.set d (spillBinTransfer op (env.get l) (env.get r))
  | .binImm op d l i =>
      env.set d (spillBinTransfer op (env.get l) (.const (if op.is32 then zeroExt32 i else signExt32 i)))
  | .cmp op d l r =>
      env.set d ((spillCmp op (env.get l) (env.get r)).map (fun b => .const (if b then 1 else 0)) |>.getD (.range 0 1))
  | .stackAddr d off => env.set d (spillFrameSlot sp frameLo stackAllocBytes off)
  | .neg64 d _ | .load _ d _ _ | .loadStack _ d _ | .rodataLoad _ d _ _ _
  | .syscall (some d) _ _ => env.set d .unknown
  | .store .. | .storeImm .. | .storeStack .. | .storeStackImm ..
  | .syscall none _ _ | .call .. => env
/-- Check that a syscall's memory-writing arguments are verified spill-disjoint (or reject). -/
def checkSpillSyscallWrites (env : SpillEnv) (sym : String) (args : Array VReg) : Bool :=
  let a (i : Nat) := (args[i]?.map env.get).getD .unknown
  if sym == "sol_log_" || sym == "sol_log_64_" ||
      sym == "sol_log_compute_units_" || sym == "sol_set_return_data" then true
  else if sym == "sol_memcpy_" || sym == "sol_memmove_" || sym == "sol_memset_" then
    match a 2 with
    | .const n => spillWritable (a 0) n.toNat
    | .range _ h | .bits _ h _ _ => decide (0 ≤ h) && spillWritable (a 0) h.toNat
    | _ => false
  else if sym == "sol_memcmp_" then spillWritable (a 3) 4
  else if sym == "sol_sha256" || sym == "sol_keccak256" || sym == "sol_blake3" then
    spillWritable (a 2) 32
  else if sym == "sol_secp256k1_recover" then spillWritable (a 3) 64
  else if sym == "sol_get_clock_sysvar" then spillWritable (a 0) 40
  else if sym == "sol_get_rent_sysvar" then spillWritable (a 0) 24
  else if sym == "sol_create_program_address" then spillWritable (a 3) 32
  else if sym == "sol_try_find_program_address" then
    spillWritable (a 3) 32 && spillWritable (a 4) 1
  else if sym == "sol_get_return_data" then
    match a 1 with
    | .const n => n == 0 || (spillWritable (a 0) n.toNat && spillWritable (a 2) 32)
    | .range _ h | .bits _ h _ _ =>
        decide (0 ≤ h) && (h == 0 || (spillWritable (a 0) h.toNat && spillWritable (a 2) 32))
    | _ => false
  else false
def checkSpillStmt (sp frameLo : Int) (stackAllocBytes : Nat) (preEnv postEnv : SpillEnv) (s : Stmt) : Bool :=
  let writeOk := match s with
    | .store sz b o _ | .storeImm sz b o _ => spillWritable (spillShiftAddr sp (preEnv.get b) o) (rodataStride sz)
    | .storeStack sz o _ | .storeStackImm sz o _ =>
        spillWritable (spillFrameSlot sp frameLo stackAllocBytes o) (rodataStride sz)
    | .syscall _ sym args => checkSpillSyscallWrites preEnv sym args
    | _ => true
  writeOk && (spillStmtEnv sp frameLo stackAllocBytes preEnv s).le postEnv
private theorem spillEnvModels_set (sp frameLo : Int) (env : SpillEnv) (st : IRState)
    (d : VReg) (av : SpillVal) (cv : UInt64)
    (hMod : SpillEnvModels sp frameLo env st) (hVal : av.Models sp frameLo cv) :
    SpillEnvModels sp frameLo (env.set d av) (st.setVReg d cv) := by
  refine ⟨hMod.1, fun r => ?_⟩
  by_cases hrd : r = d
  · subst hrd
    simpa [SpillEnv.set, SpillEnv.get, SpillEnv.getList] using hVal
  · simp only [SpillEnv.set, SpillEnv.get, SpillEnv.getList, beq_false_of_ne (Ne.symm hrd),
      Bool.false_eq_true, ↓reduceIte, IRState.setVReg_ne st d r cv hrd]
    exact hMod.2 r
/-- Statement transfer soundness: any non-trapping `evalIRStmt` step preserves `SpillEnvModels`. -/
theorem spillTransfer_sound (sp frameLo : Int) (stackAllocBytes : Nat)
    (preEnv postEnv : SpillEnv) (s : Stmt) (st st' : IRState)
    (hPre : SpillEnvModels sp frameLo preEnv st) (hEval : evalIRStmt s st = some st')
    (hCheck : checkSpillStmt sp frameLo stackAllocBytes preEnv postEnv s = true) :
    SpillEnvModels sp frameLo postEnv st' := by
  simp only [checkSpillStmt, Bool.and_eq_true] at hCheck
  apply spillEnv_le_sound sp frameLo _ postEnv st' hCheck.2
  cases s
  all_goals simp only [evalIRStmt] at hEval
  all_goals try contradiction
  all_goals try simp only [Option.some.injEq] at hEval
  all_goals try exact hEval ▸ hPre
  all_goals try exact hEval ▸ spillEnvModels_set sp frameLo preEnv st _ _ _ hPre trivial
  all_goals try exact hEval ▸ spillEnvModels_set sp frameLo preEnv st _ _ _ hPre rfl
  all_goals try exact hEval ▸ spillEnvModels_set sp frameLo preEnv st _ _ _ hPre (hPre.2 _)
  · split at hEval
    all_goals try contradiction
    split at hEval
    all_goals try contradiction
    simp only [Option.some.injEq] at hEval
    exact hEval ▸ spillEnvModels_set sp frameLo preEnv st _ _ _ hPre
      (spillBinTransfer_sound sp frameLo _ _ _ _ _ (hPre.2 _) (hPre.2 _))
  · split at hEval
    all_goals try contradiction
    split at hEval
    all_goals try contradiction
    simp only [Option.some.injEq] at hEval
    rename_i op _ l imm _ _
    have hEq : evalBinImm op (st.vregs l) imm =
        evalBinOp op (st.vregs l) (if op.is32 then zeroExt32 imm else signExt32 imm) := by
      unfold evalBinImm evalBinOp
      cases op.is32
      all_goals rfl
    rw [← hEval, hEq]
    exact spillEnvModels_set sp frameLo preEnv st _ _ _ hPre
      (spillBinTransfer_sound sp frameLo op _ _ _ _ (hPre.2 l) rfl)
  · rw [← hEval]
    apply spillEnvModels_set sp frameLo preEnv st _ _ _ hPre
    cases hCmp : spillCmp _ (preEnv.get _) (preEnv.get _) with
    | none =>
      simp only [Option.map_none, Option.getD_none, SpillVal.Models, spillAddr]
      split
      all_goals decide
    | some b => simp [spillCmp_sound sp frameLo _ _ _ _ _ b (hPre.2 _) (hPre.2 _) hCmp, SpillVal.Models, spillAddr]
  · rw [← hEval]
    rename_i _ off
    apply spillEnvModels_set sp frameLo preEnv st _ _ _ hPre
    dsimp only [spillFrameSlot]
    have _ := hPre.1
    split
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at *
      have _ := toNat_add_signExt16 st.stackPtr off (by omega) (by omega)
      simp only [SpillVal.Models, spillAddr]
      omega
    · exact trivial
/-- Checked `.store` statements write strictly outside the caller's spill region. -/
theorem spillStore_disjoint_spills (sp frameLo : Int) (stackAllocBytes : Nat)
    (preEnv postEnv : SpillEnv) (sz : MemSize) (base val : VReg) (off : Int16) (st : IRState)
    (hFrame : frameLo ≤ 0x300000000) (hPre : SpillEnvModels sp frameLo preEnv st)
    (hCheck : checkSpillStmt sp frameLo stackAllocBytes preEnv postEnv (.store sz base off val) = true) :
    spillRegionDisjointFromSpills sp frameLo (st.vregs base + signExt16 off) (rodataStride sz) := by
  simp only [checkSpillStmt, Bool.and_eq_true] at hCheck
  exact spillWritable_disjoint_spills sp frameLo _ _ (rodataStride sz) hFrame
    (spillShiftAddr_sound sp frameLo (preEnv.get base) (st.vregs base) off (hPre.2 base)) hCheck.1
/-- Bridge from `spillRegionDisjointFromSpills` to frame-level `¬ inFrameSpill`:
    every byte of a non-wrapping region disjoint from `[STACK_MEM_LO, frameLo)` lies strictly
    outside any stack frame's spill slots when `STACK_MEM_LO + total ≤ sp` and `sp - base ≤ frameLo`. -/
theorem spillRegionDisjointFromSpills_not_inFrameSpill (spInt frameLo : Int)
    (addr : UInt64) (n : Nat) (sp : UInt64) (base total : Nat) (i : Nat)
    (hi : i < n) (hDisj : spillRegionDisjointFromSpills spInt frameLo addr n)
    (hNoWrap : addr.toNat + n ≤ 2 ^ 64)
    (hSpLo : 0x200000000 + total ≤ sp.toNat)
    (hSpHi : (sp.toNat : Int) - (base : Int) ≤ frameLo)
    (hTot : total ≤ 4096) :
    ¬ ProgramRefinement.inFrameSpill sp base total (addr + UInt64.ofNat i) := by
  intro ⟨off, k, hoLo, hoHi, hk, hEq⟩
  have hSpLt : sp.toNat < 2 ^ 64 := sp.toNat_lt
  have hMid := toNat_add_signExt16 sp off (by omega) (by omega)
  have hRhs : ((sp + signExt16 off + UInt64.ofNat k).toNat : Int) =
      (sp.toNat : Int) + off.toInt + k := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hLhs : ((addr + UInt64.ofNat i).toNat : Int) = (addr.toNat : Int) + i := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hEqNat := congrArg (fun x : UInt64 => (x.toNat : Int)) hEq
  rw [hLhs, hRhs] at hEqNat
  have hD := hDisj i hi
  omega
/-! ## 4. Block-Entry / CFG Edge Transfer (`checkSpillEdge`, `spillBlockEntry_sound`) -/
def bindSpillParams (env : SpillEnv) (params args : Array VReg) : SpillEnv :=
  (params.toList.zip (args.toList.map env.get)).foldl (fun acc kv => acc.set kv.1 kv.2) env
def checkSpillEdge (srcEnv dstEnv : SpillEnv) (params args : Array VReg) : Bool :=
  params.size == args.size && (bindSpillParams srcEnv params args).le dstEnv
private theorem bindParallel_models (sp frameLo : Int) (f : VReg → SpillVal) (g : VReg → UInt64)
    (hFG : ∀ r, (f r).Models sp frameLo (g r)) :
    ∀ (ps args : List VReg) (env : SpillEnv) (st : IRState), SpillEnvModels sp frameLo env st →
      SpillEnvModels sp frameLo ((ps.zip (args.map f)).foldl (fun acc kv => acc.set kv.1 kv.2) env)
        (bindParallelVals st (ps.zip (args.map g)))
  | [], _, _, _, hMod => hMod
  | _, [], _, _, hMod => by simp [List.zip_nil_right, bindParallelVals, hMod]
  | p :: ps, a :: args, env, st, hMod =>
      bindParallel_models sp frameLo f g hFG ps args (env.set p (f a)) (st.setVReg p (g a))
        (spillEnvModels_set sp frameLo env st p (f a) (g a) hMod (hFG a))
/-- Jumping across a CFG edge with block parameters preserves `SpillEnvModels`. -/
theorem spillBlockEntry_sound (sp frameLo : Int) (srcEnv dstEnv : SpillEnv)
    (params args : Array VReg) (st : IRState) (hSrc : SpillEnvModels sp frameLo srcEnv st)
    (hCheck : checkSpillEdge srcEnv dstEnv params args = true) :
    SpillEnvModels sp frameLo dstEnv (bindBlockParams params args st) := by
  simp only [checkSpillEdge, Bool.and_eq_true] at hCheck
  exact spillEnv_le_sound sp frameLo _ dstEnv _ hCheck.2
    (bindParallel_models sp frameLo srcEnv.get st.vregs hSrc.2 params.toList args.toList srcEnv st hSrc)
/-! ## 5. Call and Return Frame-Summary Transfer (`spillCall_sound`, `spillReturn_sound`) -/
structure SpillCallSummary where
  calleeParams : Array VReg
  calleeEntry  : SpillEnv
  calleeRetVal : SpillVal
  deriving Repr, BEq, Inhabited
def rebaseSpillVal (delta : Int) : SpillVal → SpillVal
  | .stackPtr bl bh l h => .stackPtr (bl + delta) (bh + delta) (l + delta) (h + delta) | v => v
def sanitizeReturnVal : SpillVal → SpillVal
  | .stackPtr .. | .purePtrBox _ => .unknown | v => v
def callEntryEnv (callerEnv : SpillEnv) (calleeParams args : Array VReg) (delta : Int) : SpillEnv :=
  (calleeParams.toList.zip (args.toList.map fun r => rebaseSpillVal delta (callerEnv.get r))).foldl
    (fun acc kv => acc.set kv.1 kv.2) ⟨[]⟩
def checkSpillCallSummary (callerSp calleeSp : Int) (callerEnv postEnv : SpillEnv)
    (dst? : Option VReg) (args : Array VReg) (summary : SpillCallSummary) : Bool :=
  let afterRet := match dst? with
    | some d => callerEnv.set d (sanitizeReturnVal summary.calleeRetVal) | none => callerEnv
  summary.calleeParams.size == args.size &&
  (callEntryEnv callerEnv summary.calleeParams args (callerSp - calleeSp)).le summary.calleeEntry && afterRet.le postEnv
def enterCallState (callerSt : IRState) (calleeParams args : Array VReg) (calleeSp : UInt64) : IRState :=
  bindParallelVals { callerSt with vregs := fun _ => 0, stackPtr := calleeSp }
    (calleeParams.toList.zip (args.toList.map callerSt.vregs))
def returnToCallerState (callerSt : IRState) (dst? : Option VReg) (retVal : UInt64)
    (retMem : UInt64 → UInt8) : IRState :=
  let st1 := callerSt.setMem retMem
  match dst? with | some d => st1.setVReg d retVal | none => st1
/-- Call soundness: entering a callee frame preserves `SpillEnvModels` under `checkSpillCallSummary`. -/
theorem spillCall_sound (callerSp calleeSpInt frameLo : Int) (callerEnv postEnv : SpillEnv)
    (dst? : Option VReg) (args : Array VReg) (summary : SpillCallSummary) (callerSt : IRState) (calleeSp : UInt64)
    (hCaller : SpillEnvModels callerSp frameLo callerEnv callerSt) (hCalleeSp : (calleeSp.toNat : Int) = calleeSpInt)
    (hCheck : checkSpillCallSummary callerSp calleeSpInt callerEnv postEnv dst? args summary = true) :
    SpillEnvModels calleeSpInt frameLo summary.calleeEntry
      (enterCallState callerSt summary.calleeParams args calleeSp) := by
  simp only [checkSpillCallSummary, Bool.and_eq_true] at hCheck
  have hReb : ∀ r, (rebaseSpillVal (callerSp - calleeSpInt) (callerEnv.get r)).Models calleeSpInt frameLo
      (callerSt.vregs r) := fun r => by
    have hM := hCaller.2 r
    generalize callerEnv.get r = v at hM ⊢
    cases v
    all_goals simp only [rebaseSpillVal, SpillVal.Models, spillAddr] at hM ⊢
    all_goals try exact hM
    omega
  exact spillEnv_le_sound calleeSpInt frameLo _ summary.calleeEntry _ hCheck.1.2
    (bindParallel_models calleeSpInt frameLo _ callerSt.vregs hReb
      summary.calleeParams.toList args.toList ⟨[]⟩ _ ⟨hCalleeSp, fun _ => trivial⟩)
/-- Return soundness: binding a modeled callee return value into the caller preserves `SpillEnvModels`. -/
theorem spillReturn_sound (callerSp calleeSpInt calleeFrameLo frameLo : Int)
    (callerEnv postEnv : SpillEnv) (dst? : Option VReg) (args : Array VReg) (summary : SpillCallSummary)
    (callerSt : IRState) (retVal : UInt64) (retMem : UInt64 → UInt8)
    (hCaller : SpillEnvModels callerSp frameLo callerEnv callerSt)
    (hRet : summary.calleeRetVal.Models calleeSpInt calleeFrameLo retVal)
    (hCheck : checkSpillCallSummary callerSp calleeSpInt callerEnv postEnv dst? args summary = true) :
    SpillEnvModels callerSp frameLo postEnv (returnToCallerState callerSt dst? retVal retMem) := by
  simp only [checkSpillCallSummary, Bool.and_eq_true] at hCheck
  apply spillEnv_le_sound callerSp frameLo _ postEnv _ hCheck.2
  have hSan : (sanitizeReturnVal summary.calleeRetVal).Models callerSp frameLo retVal := by
    generalize summary.calleeRetVal = v at hRet ⊢
    cases v
    all_goals simp only [sanitizeReturnVal, SpillVal.Models, spillAddr] at hRet ⊢
    all_goals try exact hRet
    all_goals exact trivial
  cases dst? with
  | none => exact hCaller
  | some d => exact spillEnvModels_set callerSp frameLo callerEnv (callerSt.setMem retMem) d _ retVal hCaller hSan
/-! ## 6. Concrete Multi-Block IR Witness and Negative Tests -/
private def wE0 : SpillEnv := ⟨[(0, .inputPtr 0 0)]⟩
private def wJ : SpillEnv := ⟨[(4, .inputPtr 0 16), (1, .const 16)]⟩
private def wP : SpillEnv := ⟨[(5, .range 0 100), (4, .inputPtr 0 16), (1, .const 16)]⟩
private def wSum : SpillCallSummary := ⟨#[10], ⟨[(10, .inputPtr 0 16)]⟩, .range 0 100⟩
/-- Multi-block witness: pointer arithmetic + 2-way branch join + spill-disjoint store + call/return,
    with non-tautological `frameLo = STACK_MEM_HI = 0x300000000`. -/
theorem witness_multiblock_sound (st0 st1 st2 st3 : IRState) (takeLeft : Bool)
    (retVal : UInt64) (retMem : UInt64 → UInt8) (h0 : SpillEnvModels 0x200001000 0x300000000 wE0 st0)
    (hS1 : evalIRStmt (.constImm 1 16) st0 = some st1) (hS2 : evalIRStmt (.binOp .add64 2 0 1) st1 = some st2)
    (hStore : evalIRStmt (.store .b8 4 0 1) (bindBlockParams #[4] (if takeLeft then #[2] else #[0]) st2) = some st3)
    (hRet : wSum.calleeRetVal.Models 0x200002000 0x300000000 retVal) :
    let stJ := bindBlockParams #[4] (if takeLeft then #[2] else #[0]) st2
    SpillEnvModels 0x200001000 0x300000000 wP (returnToCallerState st3 (some 5) retVal retMem) ∧
    spillRegionDisjointFromSpills 0x200001000 0x300000000 (stJ.vregs 4 + signExt16 0) 8 := by
  have hE1 : SpillEnvModels 0x200001000 0x300000000 ⟨[(1, .const 16), (0, .inputPtr 0 0)]⟩ st1 :=
    spillTransfer_sound _ _ 64 wE0 _ _ _ _ h0 hS1 (by decide)
  have h2 : SpillEnvModels 0x200001000 0x300000000 ⟨[(2, .inputPtr 16 16), (1, .const 16), (0, .inputPtr 0 0)]⟩ st2 :=
    spillTransfer_sound _ _ 64 _ _ _ _ _ hE1 hS2 (by decide)
  have hJ : SpillEnvModels 0x200001000 0x300000000 wJ (bindBlockParams #[4] (if takeLeft then #[2] else #[0]) st2) := by
    cases takeLeft
    · exact spillBlockEntry_sound _ _ _ _ #[4] #[0] st2 h2 (by decide)
    · exact spillBlockEntry_sound _ _ _ _ #[4] #[2] st2 h2 (by decide)
  exact ⟨spillReturn_sound 0x200001000 0x200002000 0x300000000 0x300000000 wJ wP (some 5) #[4] wSum st3
      retVal retMem (spillTransfer_sound _ _ 64 wJ wJ _ _ _ hJ hStore (by decide)) hRet (by decide),
    spillStore_disjoint_spills _ _ 64 wJ wJ .b8 4 1 0 _ (by omega) hJ (by decide)⟩
/-- Negative tests: unsound join narrowing, unsafe store, invalid transfer, syscall invalidation/writes,
    and unsound call return. -/
theorem negative_unsound_rejected :
    checkSpillEdge ⟨[(0, .inputPtr 0 16)]⟩ ⟨[(4, .inputPtr 8 16)]⟩ #[4] #[0] = false ∧
    checkSpillStmt 0x200001000 0x300000000 64 ⟨[(0, .unknown)]⟩ ⟨[(0, .unknown)]⟩ (.store .b8 0 0 0) = false ∧
    checkSpillStmt 0x200001000 0x300000000 64 ⟨[]⟩ ⟨[(1, .range 0 3)]⟩ (.constImm 1 5) = false ∧
    checkSpillStmt 0x200001000 0x300000000 64 ⟨[(0, .inputPtr 0 0)]⟩ ⟨[(0, .inputPtr 0 0)]⟩
      (.syscall (some 0) "sol_log_64_" #[]) = false ∧
    checkSpillStmt 0x200001000 0x300000000 64 ⟨[(0, .unknown), (2, .const 8)]⟩ ⟨[]⟩
      (.syscall none "sol_memcpy_" #[0, 1, 2]) = false ∧
    checkSpillStmt 0x200001000 0x300000000 64 ⟨[]⟩ ⟨[]⟩
      (.syscall none "sol_invoke_signed_c" #[]) = false ∧
    checkSpillCallSummary 0x200001000 0x200002000 ⟨[]⟩ ⟨[(5, .range 0 10)]⟩ (some 5) #[]
      ⟨#[], ⟨[]⟩, .unknown⟩ = false := by decide
open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.SpillTransfer.")
end LeanSVM.Compiler.SpillTransfer
