/-
  LeanSVM.Compiler.SpillCell (lean-svm#173): what the spill analysis must check so that the count of `alloc`'s bytes,
  in the cell at the top of the stack region, is overwritten by nothing else.
-/
import LeanSVM.Compiler.SpillTransfer
import LeanSVM.Compiler.AllocBound

set_option autoImplicit false

namespace LeanSVM.Compiler.SpillReachability

open LeanSVM LeanSVM.SBPF LeanSVM.Compiler Proofs LowerProofs
open ProgramRefinement SpillSafeProofs SpillTransfer

def spillAccessOk (spHi : Int) (p : SpillVal) (n : Nat) : Bool :=
  spillWritable p n && match spillAddr p with
  | .stackPtr _ bh _ _ => decide (spHi + bh ≤ 2 ^ 64)
  | .regionPtr _ bh _ _ => decide (0x200001000 + bh ≤ (2 : Int) ^ 64)
  | _ => true

/-- A frame or buffer pointer ends below the cell. `purePtrBox` only says "above the frames", so it is refused; the
`noFrame` may wrap, so it is no span to write (a load through it has its own clause in `stmtKeepsCell`);
the other pointers `spillWritable` takes are not at the cell. -/
def spillBelowCell (spHi : Int) (p : SpillVal) (n : Nat) : Bool :=
  match spillAddr p with
  | .stackPtr _ _ _ h => decide (spHi + h + n ≤ 0x20003FFF8)
  | .regionPtr _ _ _ h => decide (h + n ≤ 0x3EFF8)
  | .purePtrBox _ => n == 0
  | .noFrame .. => n == 0
  | _ => true

/-- A pointer into an `alloc` buffer: above the frames, so above `.rodata`. -/
def spillInBuffer (p : SpillVal) : Bool :=
  match spillAddr p with
  | .regionPtr bl .. => decide (0 ≤ bl)
  | _ => false

/-- The `n` bytes at `w` may be written in a program with `alloc`. -/
def cellSpan (spHi : Int) (p : SpillVal) (n : Nat) : Bool := spillAccessOk spHi p n && spillBelowCell spHi p n

/-- The `n` bytes at `w` do not wrap and do not contain `a`. -/
def Away (w : UInt64) (n : Nat) (a : UInt64) : Prop :=
  n = 0 ∨ w.toNat + n ≤ 2 ^ 64 ∧ (a.toNat < w.toNat ∨ w.toNat + n ≤ a.toNat)

theorem Away.ne {w a : UInt64} {n k : Nat} (h : Away w n a) (hk : k < n) : a ≠ w + UInt64.ofNat k := by
  intro eq
  rcases h with h | ⟨noWrap, out⟩
  · omega
  have := congrArg UInt64.toNat eq
  have size := w.toNat_lt
  rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (by omega)] at this
  omega

theorem cellSpan_away {sp spHi frameLo : Int} {p : SpillVal} {w a : UInt64} {n : Nat}
    (hHi : sp ≤ spHi) (hMod : p.Models sp frameLo w) (hOk : cellSpan spHi p n = true)
    (ha : stackCell.toNat ≤ a.toNat) (ha' : a.toNat < stackCell.toNat + 8) : Away w n a := by
  rw [cellSpan, Bool.and_eq_true] at hOk
  obtain ⟨hOk, hBelow⟩ := hOk
  obtain ⟨hWr, hNW⟩ := Bool.and_eq_true _ _ |>.mp hOk
  have cell : stackCell.toNat = 8590196728 := by decide
  have key : w.toNat + n ≤ 2 ^ 64 ∧ (w.toNat + n ≤ 8590196728 ∨ 8590196736 ≤ w.toNat ∨ n = 0) := by
    simp only [SpillVal.Models, spillWritable, spillBelowCell] at hMod hWr hBelow
    cases hv : spillAddr p
    all_goals rw [hv] at hMod hWr hNW hBelow
    all_goals simp only [spillInput, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hWr hNW hBelow
    all_goals have _ := w.toNat_lt
    all_goals omega
  unfold Away
  omega

private theorem writeU64_away (s : SvmState) (w a v : UInt64) (h : Away w 8 a) :
    (s.writeU64 w v).mem a = s.mem a := by
  rw [CompileProofs.svmState_writeU64_eq_storeBytes]
  exact storeBytes_eq_outside _ _ .b8 _ a fun _ hj => h.ne hj

private theorem writeU8_away (s : SvmState) (w a : UInt64) (v : UInt8) (h : Away w 1 a) :
    (s.writeU8 w v).mem a = s.mem a := by
  have ne : a ≠ w := by simpa using h.ne (k := 0) (by decide)
  exact ite_eq_right (by simpa using ne)

private theorem writeBytes_away (s : SvmState) (w a : UInt64) (bs : List UInt8) {n : Nat} (le : bs.length ≤ n)
    (h : Away w n a) : (s.writeBytes w bs).mem a = s.mem a := by
  rcases h with rfl | ⟨noWrap, out⟩
  · rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp le)]
    rfl
  · exact SvmState.writeBytes_mem_outside s w bs a (by omega) (by omega)

private theorem overlay_off {w a : UInt64} {n m : Nat} (le : m ≤ n) (h : Away w n a) : ¬ (a - w).toNat < m := by
  have := w.toNat_lt
  have := a.toNat_lt
  rw [UInt64.toNat_sub]
  rcases h with h | ⟨noWrap, out⟩ <;> omega

private theorem memset_away (dst val len a : UInt64) (s s' : SvmState) {n : Nat} (le : len.toNat ≤ n)
    (h : Away dst n a) (run : sysMemset dst val len s = .ok () s') : s'.mem a = s.mem a := by
  unfold sysMemset at run
  split at run
  · cases run
  cases run
  exact ite_eq_right (overlay_off le h)

private theorem unit_some {st : SvmStep Unit} {rv : UInt64} {mem' : UInt64 → UInt8} {env' : CompileProofs.SvmMeta}
    (h : (match st with | .ok () s' => some (0, s'.mem, s'.toMeta) | .err _ _ => none) = some (rv, mem', env')) :
    ∃ s', st = .ok () s' ∧ mem' = s'.mem := by
  cases st with
  | ok u s' =>
    cases u
    cases h
    exact ⟨s', rfl, rfl⟩
  | err _ _ => cases h

private theorem u64_some {st : SvmStep UInt64} {rv : UInt64} {mem' : UInt64 → UInt8} {env' : CompileProofs.SvmMeta}
    (h : (match st with | .ok rc s' => some (rc, s'.mem, s'.toMeta) | .err _ _ => none) = some (rv, mem', env')) :
    ∃ rc s', st = .ok rc s' ∧ mem' = s'.mem := by
  cases st with
  | ok rc s' =>
    cases h
    exact ⟨rv, s', rfl, rfl⟩
  | err _ _ => cases h

/-- The `n` bytes through a pointer of kind `p` miss the cell. -/
def missesCell (spHi : Int) (p : SpillVal) (n : Nat) : Bool :=
  cellSpan spHi p n || match p with
    | .accWalkOff kind off => decide (0 ≤ off ∧ off + (n : Int) ≤ kind.maxOff)
    | .callerBox _ bytes _ => decide (n ≤ bytes ∧ spHi ≤ 0x200040000)
    | .noFrame _ room => decide (n ≤ room)
    | _ => false

/-- What a load or store of a program with `alloc` must satisfy besides: it stays off the cell. In walk mode also the
account and caller-box accesses that `checkSpillStmtRange` allows. -/
def stmtKeepsCell (spLo spHi frameLo : Int) (stackAllocBytes : Nat) (env : SpillEnv) : Stmt → Bool
  | .load sz _ b o | .store sz b o _ | .storeImm sz b o _ =>
      missesCell spHi (spillShiftAddrRange spLo spHi (env.get b) o) (rodataStride sz)
  | .loadStack sz _ o | .storeStack sz o _ | .storeStackImm sz o _ =>
      cellSpan spHi (spillFrameSlotRange spLo spHi frameLo stackAllocBytes o) (rodataStride sz)
  | _ => true

/-- The bytes of an accepted load or store do not contain a byte of the cell. -/
theorem stmtKeepsCell_ptr {sp spHi frameLo : Int} {p : SpillVal} {w a : UInt64} {sz : MemSize}
    (hHi : sp ≤ spHi) (hMod : p.Models sp frameLo w)
    (hOk : missesCell spHi p (rodataStride sz) = true)
    (ha : stackCell.toNat ≤ a.toNat) (ha' : a.toNat < stackCell.toNat + 8) :
    ∀ k < memSizeNat sz, a ≠ w + UInt64.ofNat k := by
  have stride : rodataStride sz = memSizeNat sz := by cases sz <;> rfl
  have cell : stackCell.toNat = 8590196728 := by decide
  intro k hk
  unfold missesCell at hOk
  by_cases hNF : ∃ f r, p = .noFrame f r
  · obtain ⟨f, r, rfl⟩ := hNF
    have pos : 0 < rodataStride sz := by cases sz <;> decide
    have room : rodataStride sz ≤ r := by
      simp only [cellSpan, spillBelowCell, spillAddr, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] at hOk
      omega
    intro eq
    have m := hMod k (show k < r by omega)
    have at_ : a.toNat = (w.toNat + k) % 2 ^ 64 := by
      rw [eq, UInt64.toNat_add, UInt64.toNat_ofNat', Nat.add_mod_mod]
    rw [← at_] at m
    omega
  refine Away.ne (n := memSizeNat sz) ?_ hk
  rw [← stride]
  rw [Bool.or_eq_true] at hOk
  rcases hOk with hOk | hOk
  · exact cellSpan_away hHi hMod hOk ha ha'
  have := w.toNat_lt
  cases p
  case accWalkOff kind off =>
    cases kind
    case accRead rem =>
      simp only [SpillVal.Models, spillAddr] at hMod
      change decide (0 ≤ off ∧ off + (rodataStride sz : Int) ≤ (rem : Int)) = true at hOk
      rw [decide_eq_true_eq] at hOk
      exact Or.inr ⟨by omega, by omega⟩
    all_goals exact absurd hMod (by simp [SpillVal.Models, spillAddr])
  case callerBox =>
    simp only [SpillVal.Models, spillAddr] at hMod
    simp only [decide_eq_true_eq] at hOk
    exact Or.inr ⟨by omega, by omega⟩
  case noFrame f r => exact absurd ⟨f, r, rfl⟩ hNF
  all_goals cases hOk

/-- A value of the account walk: `syscallKeepsCell` accepts nothing about it but the upper bound of a count. -/
def Opaque (v : SpillVal) (w : UInt64) : Prop :=
  (∀ spHi n, cellSpan spHi v n = true → n = 0) ∧ (∀ n, v ≠ .const n) ∧ (∀ l h, v ≠ .range l h) ∧
  (∀ l h m c, v ≠ .bits l h m c) ∧ (∀ m h, v = .accCountGe m h ∨ v = .accRem m h → w.toNat ≤ h)

/-- In a run with an account walk, a value either has its plain model or is `Opaque`. -/
theorem walk_models_or_opaque {ws : SpillWalkSpec} {k : Nat} {sp frameLo : Int} {v : SpillVal} {w : UInt64}
    (h : v.ModelsWalk ws k sp frameLo w) : v.Models sp frameLo w ∨ Opaque v w := by
  cases v
  case callerBox cl n z =>
    cases z
    all_goals first
      | exact Or.inl h
      | exact Or.inl h.1
  all_goals first
    | exact Or.inl h
    | (refine Or.inr ⟨fun _ _ => ?_, ?_, ?_, ?_, ?_⟩
       · simp only [cellSpan, spillAccessOk, spillWritable, spillAddr, Bool.and_eq_true, beq_iff_eq]
         exact fun ok => ok.1.1
       · intro _ e
         cases e
       · intro _ _ e
         cases e
       · intro _ _ _ _ e
         cases e
       · intro _ _ e
         rcases e with e | e
         all_goals cases e
         all_goals exact h.2.2)

/-- `stmtKeepsCell_ptr` in a run with an account walk. -/
theorem stmtKeepsCell_ptr_walk {ws : SpillWalkSpec} {idx : Nat} {sp spHi frameLo : Int} {p : SpillVal}
    {w a : UInt64} {sz : MemSize} (hHi : sp ≤ spHi) (hMod : p.ModelsWalk ws idx sp frameLo w)
    (hOk : missesCell spHi p (rodataStride sz) = true)
    (ha : stackCell.toNat ≤ a.toNat) (ha' : a.toNat < stackCell.toNat + 8) :
    ∀ k < memSizeNat sz, a ≠ w + UInt64.ofNat k := by
  have stride : rodataStride sz = memSizeNat sz := by cases sz <;> rfl
  have pos : 0 < rodataStride sz := by cases sz <;> decide
  have cell : stackCell.toNat = 8590196728 := by decide
  have other : p.Models sp frameLo w ∨ Opaque p w → cellSpan spHi p (rodataStride sz) = true →
      ∀ k < memSizeNat sz, a ≠ w + UInt64.ofNat k := by
    intro model span k hk
    refine Away.ne (n := memSizeNat sz) ?_ hk
    rw [← stride]
    exact cellSpan_away hHi (model.resolve_right fun op => by have := op.1 _ _ span; omega) span ha ha'
  cases p
  case accWalkOff kind off =>
    unfold missesCell at hOk
    rw [Bool.or_eq_true] at hOk
    rcases hOk with hOk | hOk
    · exact other (walk_models_or_opaque hMod) hOk
    · simp only [decide_eq_true_eq] at hOk
      have bounds := accWalkOff_bounds pos hMod hOk
      intro k hk
      refine Away.ne (n := memSizeNat sz) (Or.inr ⟨by omega, Or.inl (by omega)⟩) hk
  case callerBox cl n z =>
    have plain : (SpillVal.callerBox cl n z).Models sp frameLo w := by
      cases z
      all_goals first
        | exact hMod
        | exact hMod.1
    exact stmtKeepsCell_ptr hHi plain hOk ha ha'
  case noFrame f r => exact stmtKeepsCell_ptr hHi (show (SpillVal.noFrame f r).Models sp frameLo w from hMod) hOk ha ha'
  all_goals
    unfold missesCell at hOk
    rw [Bool.or_eq_true] at hOk
    rcases hOk with hOk | hOk
    · exact other (walk_models_or_opaque hMod) hOk
    · cases hOk

/-- A statement that is no `alloc` and whose stores miss the cell leaves it alone. -/
theorem evalIRStmt_keeps_cell {s : Stmt} {ir ir' : IRState} {a : UInt64} (hna : s.isAlloc = false)
    (he : evalIRStmt s ir = some ir')
    (hStore : ∀ sz b o v, s = .store sz b o v →
      ∀ k < memSizeNat sz, a ≠ ir.vregs b + signExt16 o + UInt64.ofNat k)
    (hStoreImm : ∀ sz b o v, s = .storeImm sz b o v →
      ∀ k < memSizeNat sz, a ≠ ir.vregs b + signExt16 o + UInt64.ofNat k)
    (hStack : ∀ sz o v, s = .storeStack sz o v → ∀ k < memSizeNat sz, a ≠ ir.stackPtr + signExt16 o + UInt64.ofNat k)
    (hStackImm : ∀ sz o v, s = .storeStackImm sz o v →
      ∀ k < memSizeNat sz, a ≠ ir.stackPtr + signExt16 o + UInt64.ofNat k) :
    ir'.mem a = ir.mem a := by
  cases s
  case alloc => cases hna
  case store sz b o v =>
    simp only [evalIRStmt, Option.some.injEq] at he
    rw [← he]
    exact storeBytes_eq_outside _ _ _ _ _ (hStore _ _ _ _ rfl)
  case storeImm sz b o v =>
    simp only [evalIRStmt, Option.some.injEq] at he
    rw [← he]
    exact storeBytes_eq_outside _ _ _ _ _ (hStoreImm _ _ _ _ rfl)
  case storeStack sz o v =>
    simp only [evalIRStmt, Option.some.injEq] at he
    rw [← he]
    exact storeBytes_eq_outside _ _ _ _ _ (hStack _ _ _ rfl)
  case storeStackImm sz o v =>
    simp only [evalIRStmt, Option.some.injEq] at he
    rw [← he]
    exact storeBytes_eq_outside _ _ _ _ _ (hStackImm _ _ _ rfl)
  all_goals
    simp only [evalIRStmt] at he
    repeat' split at he
    all_goals first
      | cases he; rfl
      | cases he

/-- The host calls after which the stack cell is unchanged: every span that they write is below it. What they read is
not the business of this check. A call that is not listed is refused. -/
def syscallKeepsCell (spHi : Int) (env : SpillEnv) (sym : String) (args : Array VReg) : Bool :=
  let a (i : Nat) := (args[i]?.map env.get).getD .unknown
  let upTo (i : Nat) (check : Nat → Bool) : Bool :=
    match a i with
    | .const n => check n.toNat
    | .range _ h | .bits _ h _ _ => decide (0 ≤ h) && check h.toNat
    | .accCountGe _ h | .accRem _ h => check h
    | _ => false
  match sym with
  | "sol_log_64_" | "sol_log_compute_units_" => true
  | "sol_memset_" => upTo 2 fun n => cellSpan spHi (a 0) n
  | "sol_get_clock_sysvar" => cellSpan spHi (a 0) 40
  | "sol_get_rent_sysvar" => cellSpan spHi (a 0) 24
  | "sol_get_return_data" => upTo 1 fun n => n == 0 || (cellSpan spHi (a 0) n && cellSpan spHi (a 2) 32)
  | "sol_create_program_address" => cellSpan spHi (a 3) 32 && spillInBuffer (a 3)
  | "sol_try_find_program_address" =>
    cellSpan spHi (a 3) 32 && cellSpan spHi (a 4) 1 && spillInBuffer (a 3) && spillInBuffer (a 4)
  | "sol_invoke_signed_c" =>
    cellSpan spHi (a 0) 40 &&
      (a 2 == .const 0 ||
        upTo 2 fun n => cellSpan spHi (a 1) (56 * n) && spillInBuffer (a 1) && decide (n ≤ 255))
  | _ => false

/-- The records of the decoded infos array are 56 bytes apart. -/
theorem decodeCpiInfos_infoPtr (mem : UInt64 → UInt8) :
    ∀ (n : Nat) (p : UInt64) (info : CpiAccountInfo), info ∈ decodeCpiInfos mem p n →
      ∃ k < n, info.infoPtr = p + UInt64.ofNat (56 * k)
  | 0, _, _, h => by cases h
  | n + 1, p, info, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨0, Nat.succ_pos _, (UInt64.add_zero p).symm⟩
    obtain ⟨k, lt, eq⟩ := decodeCpiInfos_infoPtr mem n (p + 56) info h
    refine ⟨k + 1, Nat.succ_lt_succ lt, ?_⟩
    rw [eq, Nat.mul_succ, Nat.add_comm, UInt64.ofNat_add, UInt64.add_assoc]
    rfl

/-- An address more than 32 bytes below the input and above all that the data of an account could wrap to is in none
of the fields that a pinned account gives to the callee. -/
private theorem pinned_window_away (w : CpiWriteWindow) {a : UInt64} (high : a.toNat + 32 < ACC_MEM_LO.toNat)
    (input : ACC_MEM_LO.toNat ≤ w.lamportsPtr.toNat) (low : 0x1000000 ≤ a.toNat)
    (small : w.maxLen.toNat ≤ MAX_ACCOUNT_DATA_LEN.toNat)
    (owner : w.ownerPtr = w.lamportsPtr - 32) (data : w.dataPtr = w.lamportsPtr + 16)
    (record : ¬ a - (w.infoPtr + 16) < 8) : w.contains a = false := by
  have lo : ACC_MEM_LO.toNat = 17179869184 := by decide
  have top : MAX_ACCOUNT_DATA_LEN.toNat = 10485760 := by decide
  have n8 : (8 : UInt64).toNat = 8 := rfl
  have n16 : (16 : UInt64).toNat = 16 := rfl
  have n32 : (32 : UInt64).toNat = 32 := rfl
  have lt := w.lamportsPtr.toNat_lt
  have alt := a.toNat_lt
  have h1 : ¬ a - w.lamportsPtr < 8 := by
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub, n8]
    omega
  have h2 : ¬ a - w.ownerPtr < 32 := by
    rw [owner, UInt64.lt_iff_toNat_lt, UInt64.toNat_sub, UInt64.toNat_sub, n32]
    omega
  have h3 : ¬ a - (w.lamportsPtr + 8) < 8 := by
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub, UInt64.toNat_add, n8]
    omega
  have h4 : ¬ a - w.dataPtr < w.maxLen := by
    rw [data, UInt64.lt_iff_toNat_lt, UInt64.toNat_sub, UInt64.toNat_add, n16]
    omega
  simp [CpiWriteWindow.contains, h1, h2, h3, h4, record]

private theorem cpiWritebackDataLen_top (old new : UInt64) :
    (cpiWritebackDataLen old new).toNat ≤ MAX_ACCOUNT_DATA_LEN.toNat := by
  unfold cpiWritebackDataLen
  split
  · rename_i h
    exact UInt64.le_iff_toNat_le.mp h
  · exact Nat.le_refl _

/-- A call writes the accounts, which the model pins to the input, and the data lengths in the info array. So an
address more than 32 bytes below the input, above 16 MiB and outside that array keeps its byte. -/
theorem sysInvokeSignedC_mem_away {ix infos n seeds m rc : UInt64} {s t : SvmState} {a : UInt64}
    (run : sysInvokeSignedC ix infos n seeds m s = .ok rc t)
    (low : 0x1000000 ≤ a.toNat)
    (high : a.toNat + 32 < ACC_MEM_LO.toNat) (array : Away infos (56 * n.toNat) a) : t.mem a = s.mem a := by
  have valid := sysInvokeSignedC_account_infos_valid _ _ _ _ _ _ _ _ run
  refine (sysInvokeSignedC_preserves_non_writable _ _ _ _ _ _ _ _ run).2 a ?_
  unfold cpiAddrWritable
  rw [List.any_eq_false]
  intro info active
  have pinned : cpiAccountInfoPinned info = true := by
    unfold cpiAccountInfosValid at valid
    simp only [Bool.and_eq_true, List.all_eq_true] at valid
    exact valid.1.1 info active
  obtain ⟨k, lt, record⟩ := decodeCpiInfos_infoPtr s.mem n.toNat infos info (cpiActiveInfos_mem active)
  rcases array with h | ⟨noWrap, out⟩
  · omega
  have record' : ¬ a - (info.infoPtr + 16) < 8 := by
    have at_ : (info.infoPtr + 16).toNat = infos.toNat + 56 * k + 16 := by
      have sixteen : (16 : UInt64).toNat = 16 := rfl
      rw [record, UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_ofNat', sixteen]
      omega
    have alt := a.toNat_lt
    have eight : (8 : UInt64).toNat = 8 := rfl
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub, at_, eight]
    omega
  simp only [cpiAccountInfoPinned, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at pinned
  obtain ⟨⟨⟨input, _⟩, owner⟩, data⟩ := pinned
  unfold cpiAccountWritable cpiWriteWindowOf
  split
  · simp
  rename_i w eq
  split at eq
  · cases eq
  cases eq
  rw [Bool.not_eq_true]
  refine pinned_window_away _ high (UInt64.le_iff_toNat_le.mp input) low ?_ owner data record'
  have none_ : (0 : UInt64).toNat = 0 := rfl
  dsimp only
  split
  · exact cpiWritebackDataLen_top _ _
  · omega

/-- A register whose value is checked by its upper bound holds at most a number that passed. -/
private theorem upTo_bound {v : SpillVal} {check : Nat → Bool}
    (ok : (match v with
      | .const n => check n.toNat
      | .range _ h | .bits _ h _ _ => decide (0 ≤ h) && check h.toNat
      | .accCountGe _ h | .accRem _ h => check h
      | _ => false) = true) {sp frameLo : Int} {w : UInt64}
    (hM : v.Models sp frameLo w ∨ Opaque v w) : ∃ n, w.toNat ≤ n ∧ check n = true := by
  by_cases count : ∃ m h, v = .accCountGe m h ∨ v = .accRem m h
  · obtain ⟨m, h, eq⟩ := count
    refine ⟨h, hM.elim (fun plain => ?_) (fun op => op.2.2.2.2 m h eq), ?_⟩
    all_goals rcases eq with rfl | rfl
    all_goals first | exact ok | exact False.elim plain
  have plain : v.Models sp frameLo w := hM.resolve_right fun op => by
    cases v
    case const n => exact op.2.1 _ rfl
    case range l h => exact op.2.2.1 _ _ rfl
    case bits l h m c => exact op.2.2.2.1 _ _ _ _ rfl
    case accCountGe m h => exact count ⟨m, h, .inl rfl⟩
    case accRem m h => exact count ⟨m, h, .inr rfl⟩
    all_goals cases ok
  have inside := (spillRange_models sp frameLo v w plain).2
  cases v
  case const n => exact ⟨n.toNat, by simp only [spillRange] at inside; omega, ok⟩
  case range l h =>
    dsimp only at ok
    rw [Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ⟨_, by simp only [spillRange] at inside; omega, ok.2⟩
  case bits l h m c =>
    dsimp only at ok
    rw [Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ⟨_, by simp only [spillRange] at inside; omega, ok.2⟩
  case accCountGe m h => exact absurd ⟨m, h, .inl rfl⟩ count
  case accRem m h => exact absurd ⟨m, h, .inr rfl⟩ count
  all_goals cases ok

/-- A host call that `syscallKeepsCell` accepts leaves the cell alone. -/
theorem solanaSyscallSem_keeps_cell {sp spHi frameLo : Int} {env : SpillEnv} {sym : String} {args : Array VReg}
    {ir : IRState} {rv : UInt64} {mem' : UInt64 → UInt8} {md env' : CompileProofs.SvmMeta}
    (hHi : sp ≤ spHi) (hRegs : ∀ r, (env.get r).Models sp frameLo (ir.vregs r) ∨ Opaque (env.get r) (ir.vregs r))
    (hOk : syscallKeepsCell spHi env sym args = true)
    (hSys : CompileProofs.solanaSyscallSem.call sym (evalCallArgs ir args) ir.mem md = some (rv, mem', env')) :
    ∀ a : UInt64, stackCell.toNat ≤ a.toNat → a.toNat < stackCell.toNat + 8 → mem' a = ir.mem a := by
  intro a ha ha'
  let v (i : Nat) := (args[i]?.map env.get).getD .unknown
  let w (i : Nat) : UInt64 := if h : i < args.size then ir.vregs args[i] else 0
  have models : ∀ i, (v i).Models sp frameLo (w i) ∨ Opaque (v i) (w i) := fun i => by
    by_cases h : i < args.size
    · simp only [v, w, Array.getElem?_eq_getElem h, Option.map_some, Option.getD_some, h, ↓reduceDIte]
      exact hRegs _
    · simp only [v, w, Array.getElem?_eq_none (Nat.le_of_not_lt h), Option.map_none, Option.getD_none, h,
        ↓reduceDIte]
      exact Or.inl trivial
  have away : ∀ i n, cellSpan spHi (v i) n = true → Away (w i) n a := fun i n ok =>
    if empty : n = 0 then Or.inl empty else
    cellSpan_away hHi ((models i).resolve_right fun op => empty (op.1 _ _ ok)) ok ha ha'
  have bounded := fun i (check : Nat → Bool) ok => upTo_bound (v := v i) (check := check) ok (models i)
  have e1 : (evalCallArgs ir args).1 = w 0 := rfl
  have e2 : (evalCallArgs ir args).2.1 = w 1 := rfl
  have e3 : (evalCallArgs ir args).2.2.1 = w 2 := rfl
  have e4 : (evalCallArgs ir args).2.2.2.1 = w 3 := rfl
  have e5 : (evalCallArgs ir args).2.2.2.2 = w 4 := rfl
  unfold syscallKeepsCell at hOk
  split at hOk
  · simp only [CompileProofs.solanaSyscallSem, sysLog64] at hSys
    cases hSys
    rfl
  · simp only [CompileProofs.solanaSyscallSem, sysLogComputeUnits] at hSys
    cases hSys
    rfl
  · obtain ⟨n, le, ok⟩ := bounded 2 _ hOk
    simp only [CompileProofs.solanaSyscallSem] at hSys
    obtain ⟨s', hR, rfl⟩ := unit_some hSys
    exact memset_away _ _ _ _ _ _ (e3 ▸ le) (e1 ▸ away 0 n ok) hR
  · have out := e1 ▸ away 0 40 hOk
    have part : ∀ d : Nat, d + 8 ≤ 40 → Away ((evalCallArgs ir args).1 + UInt64.ofNat d) 8 a := by
      intro d hd
      rcases out with h | ⟨noWrap, out⟩
      · omega
      have at_ : ((evalCallArgs ir args).1 + UInt64.ofNat d).toNat = (evalCallArgs ir args).1.toNat + d := by
        rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show d < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (by omega)]
      exact Or.inr ⟨by omega, by omega⟩
    have first : Away (evalCallArgs ir args).1 8 a := by
      rcases out with h | ⟨noWrap, out⟩
      · omega
      exact Or.inr ⟨by omega, by omega⟩
    simp only [CompileProofs.solanaSyscallSem] at hSys
    obtain ⟨_, s', hR, rfl⟩ := u64_some hSys
    unfold sysGetClock at hR
    split at hR
    · cases hR
      rfl
    split at hR
    · cases hR
    cases hR
    have h32 : Away ((evalCallArgs ir args).1 + 32) 8 a := part 32 (by decide)
    have h24 : Away ((evalCallArgs ir args).1 + 24) 8 a := part 24 (by decide)
    have h16 : Away ((evalCallArgs ir args).1 + 16) 8 a := part 16 (by decide)
    have h8 : Away ((evalCallArgs ir args).1 + 8) 8 a := part 8 (by decide)
    rw [writeU64_away _ _ _ _ h32, writeU64_away _ _ _ _ h24, writeU64_away _ _ _ _ h16,
      writeU64_away _ _ _ _ h8, writeU64_away _ _ _ _ first]
    rfl
  · have out := e1 ▸ away 0 24 hOk
    simp only [CompileProofs.solanaSyscallSem] at hSys
    obtain ⟨_, s', hR, rfl⟩ := u64_some hSys
    unfold sysGetRent at hR
    split at hR
    · cases hR
      rfl
    split at hR
    · cases hR
    cases hR
    exact writeBytes_away _ _ _ _ (Nat.le_of_eq (RentSysvar.toBytes_length _)) out
  · obtain ⟨n, le, ok⟩ := bounded 1 (fun n => n == 0 || (cellSpan spHi (v 0) n && cellSpan spHi (v 2) 32)) hOk
    simp only [CompileProofs.solanaSyscallSem] at hSys
    obtain ⟨_, s', hR, rfl⟩ := u64_some hSys
    unfold sysGetReturnData at hR
    dsimp only at hR
    split at hR
    · cases hR
      rfl
    rename_i some_
    split at hR
    · cases hR
    cases hR
    have len : (evalCallArgs ir args).2.1.toNat ≤ n := e2 ▸ le
    rw [beq_iff_eq] at some_
    rw [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at ok
    rcases ok with rfl | ⟨data, id⟩
    · omega
    rw [writeBytes_away _ _ _ _ (Nat.le_of_eq (pad32_length _)) (e3 ▸ away 2 32 id),
      writeBytes_away _ _ _ _ (n := n) (by simp only [List.length_take]; omega) (e1 ▸ away 0 n data)]
    rfl
  · have out := e4 ▸ away 3 32 (Bool.and_eq_true _ _ |>.mp hOk).1
    simp only [CompileProofs.solanaSyscallSem] at hSys
    obtain ⟨_, s', hR, rfl⟩ := u64_some hSys
    unfold sysCreateProgramAddress at hR
    split at hR
    · cases hR
    split at hR
    · cases hR
    split at hR
    · cases hR
    dsimp only at hR
    split at hR
    · split at hR
      · cases hR
      cases hR
      exact writeBytes_away _ _ _ _ (Nat.le_of_eq (Sha256.hash_length _)) out
    · cases hR
      rfl
  · simp only [Bool.and_eq_true] at hOk
    have out := e4 ▸ away 3 32 hOk.1.1.1
    have bumpOut := e5 ▸ away 4 1 hOk.1.1.2
    simp only [CompileProofs.solanaSyscallSem] at hSys
    obtain ⟨_, s', hR, rfl⟩ := u64_some hSys
    unfold sysTryFindProgramAddress at hR
    split at hR
    · cases hR
    split at hR
    · cases hR
    split at hR
    · cases hR
      rfl
    unfold tryFindPdaDecoded at hR
    dsimp only at hR
    generalize hf : tryFindPda _ _ = found at hR
    cases found with
    | none =>
      cases hR
      rfl
    | some r =>
      obtain ⟨digest, bump⟩ := r
      unfold applyPdaResult at hR
      dsimp only at hR
      split at hR
      · cases hR
      cases hR
      rw [writeBytes_away _ _ _ _ (Nat.le_of_eq (tryFindPda_some_spec _ _ hf).2.2.2.1) out]
      exact writeU8_away _ _ _ _ bumpOut
  · rw [Bool.and_eq_true, Bool.or_eq_true] at hOk
    simp only [CompileProofs.solanaSyscallSem] at hSys
    obtain ⟨_, s', hR, rfl⟩ := u64_some hSys
    rcases hOk.2 with empty | array
    · have count : v 2 = .const 0 := beq_iff_eq.mp empty
      have zero : w 2 = 0 := by
        have plain := (models 2).resolve_right fun op => op.2.1 _ count
        rw [count] at plain
        exact plain
      rw [e3, zero] at hR
      exact congrFun (sysInvokeSignedC_noInfos_mem hR) a
    · obtain ⟨n, le, both⟩ := bounded 2 (fun n => cellSpan spHi (v 1) (56 * n) && spillInBuffer (v 1) && decide (n ≤ 255)) array
      have out : Away (w 1) (56 * (w 2).toNat) a := by
        rcases away 1 _ (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp both).1).1 with h | ⟨noWrap, out⟩
        · exact Or.inl (by omega)
        · exact Or.inr ⟨by omega, by omega⟩
      have cell : stackCell.toNat = 8590196728 := by decide
      have lo : ACC_MEM_LO.toNat = 17179869184 := by decide
      exact sysInvokeSignedC_mem_away hR (by omega) (by omega) (e2 ▸ e3 ▸ out)
  · cases hOk

private theorem pda_output_above {sp spHi frameLo : Int} {p : SpillVal} {w a : UInt64} {n : Nat}
    (hM : p.Models sp frameLo w ∨ Opaque p w) (hOk : cellSpan spHi p n = true) (hB : spillInBuffer p = true)
    (ha : a.toNat < 0x200001000) : Away w n a := by
  cases p with
  | regionPtr bl bh l h =>
    rcases hM with hM | op
    · simp only [cellSpan, Bool.and_eq_true] at hOk
      obtain ⟨hAcc, _⟩ := hOk
      simp only [spillAccessOk, spillWritable, spillAddr, Bool.and_eq_true, decide_eq_true_eq] at hAcc
      simp only [spillInBuffer, spillAddr, decide_eq_true_eq] at hB
      simp only [SpillVal.Models] at hM
      obtain ⟨⟨⟨_, _⟩, _⟩, _⟩ := hAcc
      obtain ⟨_, _, _, _, _⟩ := hM
      right
      omega
    · exact Or.inl (Classical.byContradiction fun nz => nz (absurd (op.1 _ _ hOk) (by omega)))
  | _ => simp [spillInBuffer, spillAddr] at hB

/-- A call to another program that `syscallKeepsCell` accepts keeps its header and its info array off the cell. -/
theorem invoke_header_of_keeps {sp spHi frameLo : Int} {env : SpillEnv} {args : Array VReg} {ir : IRState}
    (hHi : sp ≤ spHi) (hRegs : ∀ r, (env.get r).Models sp frameLo (ir.vregs r) ∨ Opaque (env.get r) (ir.vregs r))
    (hOk : syscallKeepsCell spHi env "sol_invoke_signed_c" args = true) :
    (∀ i < 56 * (evalCallArgs ir args).2.2.1.toNat, ∀ a : UInt64, stackCell.toNat ≤ a.toNat →
      a.toNat < stackCell.toNat + 8 → a ≠ (evalCallArgs ir args).2.1 + UInt64.ofNat i) ∧
    (∀ i < 40, ∀ a : UInt64, stackCell.toNat ≤ a.toNat →
      a.toNat < stackCell.toNat + 8 → a ≠ (evalCallArgs ir args).1 + UInt64.ofNat i) ∧
    ((evalCallArgs ir args).2.2.1.toNat = 0 ∨
      ∃ n, (evalCallArgs ir args).2.2.1.toNat ≤ n ∧ n ≤ 255 ∧
        cellSpan spHi ((args[1]?.map env.get).getD .unknown) (56 * n) = true ∧
        ((args[1]?.map env.get).getD .unknown).Models sp frameLo (evalCallArgs ir args).2.1) := by
  let v (i : Nat) := (args[i]?.map env.get).getD .unknown
  let w (i : Nat) : UInt64 := if h : i < args.size then ir.vregs args[i] else 0
  have models : ∀ i, (v i).Models sp frameLo (w i) ∨ Opaque (v i) (w i) := fun i => by
    by_cases h : i < args.size
    · simp only [v, w, Array.getElem?_eq_getElem h, Option.map_some, Option.getD_some, h, ↓reduceDIte]
      exact hRegs _
    · simp only [v, w, Array.getElem?_eq_none (Nat.le_of_not_lt h), Option.map_none, Option.getD_none, h,
        ↓reduceDIte]
      exact Or.inl trivial
  have e1 : (evalCallArgs ir args).1 = w 0 := rfl
  have e2 : (evalCallArgs ir args).2.1 = w 1 := rfl
  have e3 : (evalCallArgs ir args).2.2.1 = w 2 := rfl
  simp only [syscallKeepsCell, Bool.and_eq_true, Bool.or_eq_true] at hOk
  obtain ⟨header, infos⟩ := hOk
  refine ⟨fun i hi a ha ha' => ?_, fun i hi a ha ha' => ?_, ?_⟩
  rotate_left 2
  · rcases infos with empty | array
    · have eq : v 2 = .const 0 := beq_iff_eq.mp empty
      have plain : (v 2).Models sp frameLo (w 2) := (models 2).resolve_right fun op => op.2.1 _ eq
      rw [eq] at plain
      exact .inl (by rw [e3, show w 2 = 0 from plain]; rfl)
    · obtain ⟨n, le, both⟩ := upTo_bound (v := v 2)
        (check := fun n => cellSpan spHi (v 1) (56 * n) && spillInBuffer (v 1) && decide (n ≤ 255)) array (models 2)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at both
      obtain ⟨⟨ok, _⟩, few⟩ := both
      by_cases empty : n = 0
      · exact .inl (by rw [e3]; omega)
      have plain : (v 1).Models sp frameLo (w 1) := (models 1).resolve_right fun op => by
        have := op.1 _ _ ok
        omega
      exact .inr ⟨n, e3 ▸ le, few, ok, e2 ▸ plain⟩
  · rw [e3] at hi
    rcases infos with empty | array
    · have eq : v 2 = .const 0 := beq_iff_eq.mp empty
      have plain : (v 2).Models sp frameLo (w 2) := (models 2).resolve_right fun op => op.2.1 _ eq
      rw [eq] at plain
      rw [show w 2 = 0 from plain] at hi
      exact absurd hi (Nat.not_lt_zero _)
    · obtain ⟨n, le, both⟩ := upTo_bound (v := v 2)
        (check := fun n => cellSpan spHi (v 1) (56 * n) && spillInBuffer (v 1) && decide (n ≤ 255)) array (models 2)
      have ok := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp both).1).1
      have plain : (v 1).Models sp frameLo (w 1) := (models 1).resolve_right fun op => by
        have := op.1 _ _ ok
        omega
      rw [e2]
      exact (cellSpan_away hHi plain ok ha ha').ne (by omega)
  · have plain : (v 0).Models sp frameLo (w 0) := (models 0).resolve_right fun op => by
      have := op.1 _ _ header
      omega
    rw [e1]
    exact (cellSpan_away hHi plain header ha ha').ne hi

/-- A program-address call that `syscallKeepsCell` accepts writes nothing below the `alloc` buffers. -/
theorem solanaSyscallSem_pda_keeps_below {sp spHi frameLo : Int} {env : SpillEnv} {sym : String} {args : Array VReg}
    {ir : IRState} {rv : UInt64} {mem' : UInt64 → UInt8} {md env' : CompileProofs.SvmMeta}
    (hPda : sym = "sol_create_program_address" ∨ sym = "sol_try_find_program_address")
    (hRegs : ∀ r, (env.get r).Models sp frameLo (ir.vregs r) ∨ Opaque (env.get r) (ir.vregs r))
    (hOk : syscallKeepsCell spHi env sym args = true)
    (hSys : CompileProofs.solanaSyscallSem.call sym (evalCallArgs ir args) ir.mem md = some (rv, mem', env')) :
    ∀ a : UInt64, a.toNat < 0x200001000 → mem' a = ir.mem a := by
  intro a ha
  let v (i : Nat) := (args[i]?.map env.get).getD .unknown
  let w (i : Nat) : UInt64 := if h : i < args.size then ir.vregs args[i] else 0
  have models : ∀ i, (v i).Models sp frameLo (w i) ∨ Opaque (v i) (w i) := fun i => by
    by_cases h : i < args.size
    · simp only [v, w, Array.getElem?_eq_getElem h, Option.map_some, Option.getD_some, h, ↓reduceDIte]
      exact hRegs _
    · simp only [v, w, Array.getElem?_eq_none (Nat.le_of_not_lt h), Option.map_none, Option.getD_none, h,
        ↓reduceDIte]
      exact Or.inl trivial
  have e4 : (evalCallArgs ir args).2.2.2.1 = w 3 := rfl
  have e5 : (evalCallArgs ir args).2.2.2.2 = w 4 := rfl
  rcases hPda with rfl | rfl
  all_goals
    simp only [syscallKeepsCell, Bool.and_eq_true] at hOk
  · have out : Away (w 3) 32 a := pda_output_above (models 3) hOk.1 hOk.2 ha
    rw [← e4] at out
    simp only [CompileProofs.solanaSyscallSem] at hSys
    obtain ⟨_, s', hR, rfl⟩ := u64_some hSys
    unfold sysCreateProgramAddress at hR
    split at hR
    · cases hR
    split at hR
    · cases hR
    split at hR
    · cases hR
    dsimp only at hR
    split at hR
    · split at hR
      · cases hR
      cases hR
      exact writeBytes_away _ _ _ _ (Nat.le_of_eq (Sha256.hash_length _)) out
    · cases hR
      rfl
  · have out : Away (w 3) 32 a := pda_output_above (models 3) hOk.1.1.1 hOk.1.2 ha
    have bumpOut : Away (w 4) 1 a := pda_output_above (models 4) hOk.1.1.2 hOk.2 ha
    rw [← e4] at out
    rw [← e5] at bumpOut
    simp only [CompileProofs.solanaSyscallSem] at hSys
    obtain ⟨_, s', hR, rfl⟩ := u64_some hSys
    unfold sysTryFindProgramAddress at hR
    split at hR
    · cases hR
    split at hR
    · cases hR
    split at hR
    · cases hR
      rfl
    unfold tryFindPdaDecoded at hR
    dsimp only at hR
    generalize hf : tryFindPda _ _ = found at hR
    cases found with
    | none =>
      cases hR
      rfl
    | some r =>
      obtain ⟨digest, bump⟩ := r
      unfold applyPdaResult at hR
      dsimp only at hR
      split at hR
      · cases hR
      cases hR
      rw [writeBytes_away _ _ _ _ (Nat.le_of_eq (tryFindPda_some_spec _ _ hf).2.2.2.1) out]
      exact writeU8_away _ _ _ _ bumpOut

/-- The bound of `checkAllocBound` at a reached `alloc`, with the floor the gate asks for, is what the transfer of the
`alloc` assumes. -/
theorem allocRoom_of_taken {p : Program} {cert : AllocBound.AllocCert} {maxDepth : Nat} {frameLo lo : Int}
    {s : Stmt} {ss : List Stmt} {mem : UInt64 → UInt8}
    (floor : 0x200001000 + lo = (AllocBound.floorTop maxDepth : Int)) (above : frameLo ≤ 0x200001000 + lo)
    (top : AllocBound.floorTop maxDepth ≤ 0x20003FFF8) (ok : AllocBound.stmtOk p s = true)
    (fits : AllocBound.taken mem + AllocBound.stmtsBytes cert (s :: ss) ≤ AllocBound.room maxDepth) :
    AllocRoom frameLo (some lo) s mem := by
  intro d size l alloc eq
  cases eq
  subst alloc
  have nonneg : 0 ≤ size.toInt := by simpa [AllocBound.stmtOk] using ok
  simp only [AllocBound.taken, AllocBound.stmtsBytes, AllocBound.stmtBytes, AllocBound.room] at fits
  omega

/-- An `alloc` writes the cell and nothing above it. -/
theorem evalIRStmt_alloc_mem_above {d : VReg} {size : Int32} {ir ir' : IRState}
    (he : evalIRStmt (.alloc d size) ir = some ir') (a : UInt64) (above : stackCell.toNat + 8 ≤ a.toNat) :
    ir'.mem a = ir.mem a := by
  simp only [evalIRStmt, Option.some.injEq] at he
  rw [← he]
  have cell : stackCell.toNat = 8590196728 := by decide
  show storeBytes ir.mem stackCell .b8 (evalBinImm .add64 (loadBytes ir.mem stackCell .b8) size) a = ir.mem a
  refine storeBytes_eq_outside _ _ _ _ _ fun k hk eq => ?_
  have : k < 8 := hk
  have at_ := congrArg UInt64.toNat eq
  rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (by omega)] at at_
  omega

/-! ## The count along a run

`lo` is the floor of the spill certificate: `none` in a program without `alloc`, where nothing here says anything. -/

/-- What a program with `alloc` has passed besides the spill check. -/
def AllocFacts (p : Program) (c : AllocBound.AllocCert) (maxDepth : Nat) (frameLo : Int) (lo : Option Int) : Prop :=
  ∀ l, lo = some l → AllocBound.verifyAllocCert p maxDepth c = true ∧
    0x200001000 + l = (AllocBound.floorTop maxDepth : Int) ∧ frameLo ≤ 0x200001000 + l

/-- The bytes each block of the function of node `u` may still take. -/
def needOf (c : AllocBound.AllocCert) (u : Nat) (f : Func) : Array Nat :=
  if u = 0 then c.entry else c.helper f.labelPrefix

def loopsOf (c : AllocBound.AllocCert) (u : Nat) (f : Func) : AllocBound.Loops :=
  if u = 0 then c.entryLoops else c.loops f.labelPrefix

/-- The bytes a run from the head of block `bid` may still take with the registers `regs`. -/
def takeOf (c : AllocBound.AllocCert) (u : Nat) (f : Func) (bid : BlockId) (regs : VReg → UInt64) : Nat :=
  AllocBound.needAt (loopsOf c u f) (needOf c u f) bid regs

def bytesOf (c : AllocBound.AllocCert) (ss : List Stmt) : Nat :=
  AllocBound.stmtsBytes c ss

/-- The count leaves room for `n` more bytes. -/
def Room (maxDepth : Nat) (lo : Option Int) (mem : UInt64 → UInt8) (n : Nat) : Prop :=
  lo.isSome = true → AllocBound.taken mem + n ≤ AllocBound.room maxDepth

/-- The count has grown by at most `n`. -/
def Grew (lo : Option Int) (mem mem' : UInt64 → UInt8) (n : Nat) : Prop :=
  lo.isSome = true → AllocBound.taken mem' ≤ AllocBound.taken mem + n

theorem Grew.after {lo m0 m1 m2 b0 b1} (le : lo.isSome = true → AllocBound.taken m1 + b1 ≤ AllocBound.taken m0 + b0)
    (grew : Grew lo m1 m2 b1) : Grew lo m0 m2 b0 := by
  intro some
  have := le some
  have := grew some
  omega

/-- Room for the statements still to run, which are all well formed and call helpers as the certificate says. -/
def Fits (p : Program) (c : AllocBound.AllocCert) (maxDepth : Nat) (lo : Option Int) (mem : UInt64 → UInt8)
    (regs : VReg → UInt64) (ss : List Stmt) : Prop :=
  lo.isSome = true → ss.all (AllocBound.stmtOk p) = true ∧ AllocBound.Sound p c regs ss ∧
    AllocBound.taken mem + bytesOf c ss ≤ AllocBound.room maxDepth

/-- The bytes of the cell are the same. -/
def SameCell (mem mem' : UInt64 → UInt8) : Prop :=
  ∀ a : UInt64, stackCell.toNat ≤ a.toNat → a.toNat < stackCell.toNat + 8 → mem' a = mem a

theorem loadBytes_stackCell_congr {mem mem' : UInt64 → UInt8} (h : SameCell mem mem') :
    loadBytes mem' stackCell .b8 = loadBytes mem stackCell .b8 := by
  refine loadBytes_congr_bytes _ _ _ _ _ fun k hk => h _ ?_ ?_
  all_goals
    have cell : stackCell.toNat = 8590196728 := by decide
    have : k < 8 := hk
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega

theorem SameCell.taken {mem mem' : UInt64 → UInt8} (h : SameCell mem mem') :
    AllocBound.taken mem' = AllocBound.taken mem :=
  congrArg UInt64.toNat (loadBytes_stackCell_congr h)

theorem room_lt (maxDepth : Nat) : AllocBound.room maxDepth < 2 ^ 64 := by
  unfold AllocBound.room
  omega

theorem table_of {p : Program} {c : AllocBound.AllocCert} {maxDepth u : Nat} {f : Func}
    (h : AllocBound.verifyAllocCert p maxDepth c = true)
    (hf : u = 0 ∧ f = p.entry ∨ u ≠ 0 ∧ f ∈ p.helpers.toList) :
    AllocBound.Table p c f (needOf c u f) (loopsOf c u f) := by
  obtain ⟨_, entry, _, helpers⟩ := AllocBound.verify_parts h
  unfold needOf loopsOf
  rcases hf with ⟨rfl, rfl⟩ | ⟨ne, mem⟩
  · exact entry
  · rw [ite_eq_right ne, ite_eq_right ne]
    exact helpers f mem

/-- At the start of the program. -/
theorem Room.entry {p c maxDepth frameLo lo mem} (facts : AllocFacts p c maxDepth frameLo lo)
    (zero : lo.isSome = true → AllocBound.taken mem = 0) (regs : VReg → UInt64) :
    Room maxDepth lo mem (takeOf c 0 p.entry 0 regs) := by
  intro some
  obtain ⟨l, eq⟩ := Option.isSome_iff_exists.mp some
  rw [zero some, Nat.zero_add]
  exact (AllocBound.verify_parts (facts l eq).1).2.2.1 regs

theorem Fits.room {p c maxDepth frameLo lo mem regs s ss} (facts : AllocFacts p c maxDepth frameLo lo)
    (fits : Fits p c maxDepth lo mem regs (s :: ss)) : AllocRoom frameLo lo s mem := by
  intro d size l alloc eq
  obtain ⟨checked, floor, above⟩ := facts l eq
  obtain ⟨ok, _, fit⟩ := fits (by rw [eq]; rfl)
  rw [List.all_cons, Bool.and_eq_true] at ok
  have top := (AllocBound.verify_parts checked).1
  exact allocRoom_of_taken floor above top ok.1 fit d size l alloc rfl

/-- One statement that is neither a call nor a syscall. -/
theorem Fits.plain {p c maxDepth lo s ss} {ir ir1 : IRState} (fits : Fits p c maxDepth lo ir.mem ir.vregs (s :: ss))
    (keeps : lo.isSome = true → s.isAlloc = false → SameCell ir.mem ir1.mem)
    (run : evalIRStmt s ir = some ir1) :
    Fits p c maxDepth lo ir1.mem ir1.vregs ss ∧
      (lo.isSome = true → AllocBound.taken ir1.mem + bytesOf c ss ≤
        AllocBound.taken ir.mem + bytesOf c (s :: ss)) := by
  have step : lo.isSome = true → ss.all (AllocBound.stmtOk p) = true ∧
      AllocBound.taken ir1.mem ≤ AllocBound.taken ir.mem + AllocBound.stmtBytes c s := by
    intro some
    obtain ⟨ok, _, fit⟩ := fits some
    rw [List.all_cons, Bool.and_eq_true] at ok
    refine ⟨ok.2, AllocBound.plain_taken (bound := AllocBound.room maxDepth) ?_ ok.1 run ?_ (room_lt _)⟩
    · intro notAlloc _
      refine loadBytes_stackCell_congr (keeps some ?_)
      cases s
      case alloc => exact absurd rfl (notAlloc _ _)
      all_goals rfl
    · simp only [bytesOf, AllocBound.stmtsBytes] at fit
      omega
  constructor
  · intro some
    obtain ⟨ok, le⟩ := step some
    obtain ⟨_, sound, fit⟩ := fits some
    simp only [bytesOf, AllocBound.stmtsBytes] at fit ⊢
    exact ⟨ok, sound.plain run, by omega⟩
  · intro some
    have le := (step some).2
    simp only [bytesOf, AllocBound.stmtsBytes]
    omega

/-- A host call takes nothing. -/
theorem Fits.host {p c maxDepth lo dst sym args ss mem'} {ir : IRState}
    (fits : Fits p c maxDepth lo ir.mem ir.vregs (.syscall dst sym args :: ss)) (rv : UInt64)
    (keeps : lo.isSome = true → SameCell ir.mem mem') :
    Fits p c maxDepth lo mem' (ProgramCallRefinement.retState ir dst rv mem').vregs ss ∧
      (lo.isSome = true → AllocBound.taken mem' + bytesOf c ss ≤
        AllocBound.taken ir.mem + bytesOf c (.syscall dst sym args :: ss)) := by
  have same : lo.isSome = true → AllocBound.taken mem' = AllocBound.taken ir.mem := fun h => (keeps h).taken
  constructor
  · intro some
    obtain ⟨ok, sound, fit⟩ := fits some
    rw [List.all_cons, Bool.and_eq_true] at ok
    simp only [bytesOf, AllocBound.stmtsBytes, AllocBound.stmtBytes] at fit ⊢
    exact ⟨ok.2, sound.syscall rv mem', by rw [same some]; omega⟩
  · intro some
    rw [same some]
    simp only [bytesOf, AllocBound.stmtsBytes, AllocBound.stmtBytes]
    omega

/-- `s` calls the helper `name` with `args`. -/
inductive Calls (name : String) (args : Array VReg) : Stmt → Prop
  | one (dst : Option VReg) : Calls name args (.call dst name args)
  | two (t w : VReg) : Calls name args (.callTagWord t w name args)

/-- What the helper may take, with the arguments as its registers, is what the certificate counts for the call. -/
theorem Fits.whole {p c maxDepth frameLo lo s ss name args hf i mem} {ir : IRState}
    (facts : AllocFacts p c maxDepth frameLo lo) (fits : Fits p c maxDepth lo mem ir.vregs (s :: ss))
    (call : Calls name args s) (find : findHelper? p.helpers.toList name = some hf)
    (arity : (args.size == hf.params.size) = true) (m : UInt64 → UInt8) (sp rb : UInt64) (rd : ByteArray)
    (some : lo.isSome = true) :
    takeOf c (i + 1) hf 0 (initFuncIRState hf (args.toList.map ir.vregs) m sp rb rd).vregs = c.whole name ∧
      AllocBound.stmtBytes c s = c.whole name := by
  obtain ⟨l, eq⟩ := Option.isSome_iff_exists.mp some
  obtain ⟨mem, label⟩ := AllocBound.helper_of_find find
  have table := (AllocBound.verify_parts (facts l eq).1).2.2.2 hf mem
  have sound := (fits some).2.1
  refine ⟨?_, by cases call <;> rfl⟩
  unfold takeOf loopsOf needOf
  rw [ite_eq_right (Nat.succ_ne_zero i), ite_eq_right (Nat.succ_ne_zero i)]
  refine AllocBound.table_call table (by simpa using arity) find label ?_ sp rb rd m
  cases call
  · exact sound.atCall
  · exact sound.atCallTagWord

/-- Entering a helper: there is room for what it may take. -/
theorem Fits.enter {p c maxDepth frameLo lo s ss name args hf i mem} {ir : IRState}
    (fits : Fits p c maxDepth lo mem ir.vregs (s :: ss)) (facts : AllocFacts p c maxDepth frameLo lo)
    (call : Calls name args s) (find : findHelper? p.helpers.toList name = some hf)
    (arity : (args.size == hf.params.size) = true) {m : UInt64 → UInt8} {sp rb : UInt64} {rd : ByteArray} :
    Room maxDepth lo mem (takeOf c (i + 1) hf 0 (initFuncIRState hf (args.toList.map ir.vregs) m sp rb rd).vregs) := by
  intro some
  obtain ⟨whole, bytes⟩ := Fits.whole (i := i) facts fits call find arity m sp rb rd some
  have fit := (fits some).2.2
  simp only [bytesOf, AllocBound.stmtsBytes, bytes] at fit
  rw [whole]
  omega

/-- Back from a helper that took at most what its entry may. -/
private theorem Fits.after {p c maxDepth frameLo lo mem' s ss name args hf i mem} {ir : IRState}
    (fits : Fits p c maxDepth lo mem ir.vregs (s :: ss)) (facts : AllocFacts p c maxDepth frameLo lo)
    (call : Calls name args s) (find : findHelper? p.helpers.toList name = some hf)
    (arity : (args.size == hf.params.size) = true) {m : UInt64 → UInt8} {sp rb : UInt64} {rd : ByteArray}
    (grew : Grew lo mem mem' (takeOf c (i + 1) hf 0
      (initFuncIRState hf (args.toList.map ir.vregs) m sp rb rd).vregs)) (some : lo.isSome = true) :
    AllocBound.taken mem' + bytesOf c ss ≤ AllocBound.taken mem + bytesOf c (s :: ss) := by
  obtain ⟨whole, bytes⟩ := Fits.whole (i := i) facts fits call find arity m sp rb rd some
  have := grew some
  rw [whole] at this
  simp only [bytesOf, AllocBound.stmtsBytes, bytes]
  omega

theorem Fits.back {p c maxDepth frameLo lo mem' dst ss name args hf i mem} {ir : IRState}
    (fits : Fits p c maxDepth lo mem ir.vregs (.call dst name args :: ss)) (rv : UInt64)
    (facts : AllocFacts p c maxDepth frameLo lo) (find : findHelper? p.helpers.toList name = some hf)
    (arity : (args.size == hf.params.size) = true) {m : UInt64 → UInt8} {sp rb : UInt64} {rd : ByteArray}
    (grew : Grew lo mem mem' (takeOf c (i + 1) hf 0
      (initFuncIRState hf (args.toList.map ir.vregs) m sp rb rd).vregs)) :
    Fits p c maxDepth lo mem' (ProgramCallRefinement.retState ir dst rv mem').vregs ss ∧
      (lo.isSome = true → AllocBound.taken mem' + bytesOf c ss ≤
        AllocBound.taken mem + bytesOf c (.call dst name args :: ss)) := by
  have le := Fits.after fits facts (.one dst) find arity grew
  refine ⟨fun some => ?_, le⟩
  obtain ⟨ok, sound, fit⟩ := fits some
  rw [List.all_cons, Bool.and_eq_true] at ok
  exact ⟨ok.2, sound.call rv mem', Nat.le_trans (le some) fit⟩

theorem Fits.backTagWord {p c maxDepth frameLo lo mem' t w ss name args hf i mem} {ir : IRState}
    (fits : Fits p c maxDepth lo mem ir.vregs (.callTagWord t w name args :: ss)) (a b : UInt64)
    (facts : AllocFacts p c maxDepth frameLo lo) (find : findHelper? p.helpers.toList name = some hf)
    (arity : (args.size == hf.params.size) = true) {m : UInt64 → UInt8} {sp rb : UInt64} {rd : ByteArray}
    (grew : Grew lo mem mem' (takeOf c (i + 1) hf 0
      (initFuncIRState hf (args.toList.map ir.vregs) m sp rb rd).vregs)) :
    Fits p c maxDepth lo mem' (((ir.setMem mem').setVReg t a).setVReg w b).vregs ss ∧
      (lo.isSome = true → AllocBound.taken mem' + bytesOf c ss ≤
        AllocBound.taken mem + bytesOf c (.callTagWord t w name args :: ss)) := by
  have le := Fits.after fits facts (.two t w) find arity grew
  refine ⟨fun some => ?_, le⟩
  obtain ⟨ok, sound, fit⟩ := fits some
  rw [List.all_cons, Bool.and_eq_true] at ok
  exact ⟨ok.2, sound.callTagWord a b mem', Nat.le_trans (le some) fit⟩

/-- At the head of a block: the statements fit. -/
theorem Room.block {p c maxDepth frameLo lo u f bid b mem regs}
    (facts : AllocFacts p c maxDepth frameLo lo)
    (node : u = 0 ∧ f = p.entry ∨ u ≠ 0 ∧ f ∈ p.helpers.toList)
    (find : findBlock? f.blocks.toList bid = some b)
    (room : Room maxDepth lo mem (takeOf c u f bid regs)) :
    Fits p c maxDepth lo mem regs b.stmts.toList ∧
      (lo.isSome = true → bytesOf c b.stmts.toList ≤ takeOf c u f bid regs) := by
  have parts : lo.isSome = true → b.stmts.toList.all (AllocBound.stmtOk p) = true ∧
      bytesOf c b.stmts.toList ≤ takeOf c u f bid regs ∧ AllocBound.Sound p c regs b.stmts.toList := by
    intro some
    obtain ⟨l, eq⟩ := Option.isSome_iff_exists.mp some
    have := room some
    have := room_lt maxDepth
    exact AllocBound.table_block (table_of (facts l eq).1 node) find (show takeOf c u f bid regs < 2 ^ 64 by omega)
  refine ⟨fun some => ⟨(parts some).1, (parts some).2.2, ?_⟩, fun some => (parts some).2.1⟩
  have := room some
  have := (parts some).2.1
  omega

/-- Along an edge: what the block's statements took and what the successor may take fit what the block may take. -/
theorem Room.jump {p c maxDepth frameLo lo u f bid b} {ir ir1 : IRState} {σ : Type} {sys : IRSyscallSem σ}
    {fuel : Nat} {env env1 : σ} {tgt args tb}
    (room : Room maxDepth lo ir.mem (takeOf c u f bid ir.vregs)) (facts : AllocFacts p c maxDepth frameLo lo)
    (node : u = 0 ∧ f = p.entry ∨ u ≠ 0 ∧ f ∈ p.helpers.toList)
    (find : findBlock? f.blocks.toList bid = some b)
    (run : evalIRProgBlocks.evalIRProgStmts p sys fuel b.stmts.toList ir env = some (ir1, env1))
    (jump : evalIRTerm b.term ir1 = .jump tgt args) (findT : findBlock? f.blocks.toList tgt = some tb)
    (arity : (args.size == tb.params.size) = true) (body : Grew lo ir.mem ir1.mem (bytesOf c b.stmts.toList)) :
    Room maxDepth lo ir1.mem (takeOf c u f tgt (LowerProofs.bindBlockParams tb.params args ir1).vregs) ∧
      (lo.isSome = true →
        AllocBound.taken ir1.mem + takeOf c u f tgt (LowerProofs.bindBlockParams tb.params args ir1).vregs ≤
          AllocBound.taken ir.mem + takeOf c u f bid ir.vregs) := by
  have le : lo.isSome = true →
      AllocBound.taken ir1.mem + takeOf c u f tgt (LowerProofs.bindBlockParams tb.params args ir1).vregs ≤
        AllocBound.taken ir.mem + takeOf c u f bid ir.vregs := fun some => by
    obtain ⟨l, eq⟩ := Option.isSome_iff_exists.mp some
    have := body some
    have := room some
    have := room_lt maxDepth
    have : _ + takeOf c u f tgt _ ≤ takeOf c u f bid ir.vregs :=
      AllocBound.table_jump (table_of (facts l eq).1 node) find
        (show takeOf c u f bid ir.vregs < 2 ^ 64 by omega) run jump findT (by simpa using arity)
    unfold bytesOf at *
    omega
  refine ⟨fun some => ?_, le⟩
  have := le some
  have := room some
  omega

end LeanSVM.Compiler.SpillReachability
