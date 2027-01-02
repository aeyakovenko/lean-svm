/-
  LeanSVM.Compiler.CellAway (lean-svm#173): a CPI changes no byte between 16 MiB and the input, outside its array of
  account infos. The spill check and the read-bounds check use it for the count of `alloc`'s bytes.
-/
import LeanSVM.Compiler.ProgramRefinement

set_option autoImplicit false

namespace LeanSVM.Compiler.CellAway

open LeanSVM LeanSVM.Compiler Proofs ProgramRefinement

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

/-- A call passes at most 255 account infos. -/
theorem sysInvokeSignedC_infosLen_le {ix infos n seeds m rc : UInt64} {s t : SvmState}
    (run : sysInvokeSignedC ix infos n seeds m s = .ok rc t) : n.toNat ≤ 255 := by
  unfold sysInvokeSignedC at run
  split at run
  · cases run
  rename_i guard
  simp only [Bool.or_eq_true, not_or, decide_eq_true_eq] at guard
  exact Nat.not_lt.mp fun h => guard.1.1.2 (UInt64.lt_iff_toNat_lt.mpr h)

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

end LeanSVM.Compiler.CellAway
