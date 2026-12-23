import LeanSVM.Compiler.RuntimeCpiPrivacy
import LeanSVM.Verify.Cpi
import LeanSVM.Verify.CpiPolicyNested

/-!
# What `defaultCpiHandler` writes (`lean-svm#185`)

A System or SPL Token instruction other than `Assign` changes only lamports, data lengths and data of the accounts it
is given, so no owner word of accounts that do not overlap.
-/

set_option autoImplicit false

namespace LeanSVM.Verify

/-- `x` is no lamport, data length or data byte of `o`, and these do not wrap. -/
structure CpiAway (o : CpiAccountInfo) (x : UInt64) : Prop where
  lamportsFits : o.lamportsPtr.toNat + 16 ≤ 2 ^ 64
  lamports : ¬ inSpan o.lamportsPtr 16 x
  lengthFits : (o.infoPtr + 16).toNat + 8 ≤ 2 ^ 64
  length : ¬ inSpan (o.infoPtr + 16) 8 x
  dataFits : o.dataPtr.toNat + 10240 ≤ 2 ^ 64
  data : ¬ inSpanNat o.dataPtr (o.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat) x

namespace CpiAway
variable {o : CpiAccountInfo} {x : UInt64}

private theorem add_toNat {p k : UInt64} (fits : p.toNat + k.toNat < 2 ^ 64) : (p + k).toNat = p.toNat + k.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt fits]

private theorem dataPart (away : CpiAway o x) (off : UInt64) (n : Nat) (small : off.toNat + n ≤ 10240)
    (some_ : 0 < n) : (o.dataPtr + off).toNat + n ≤ 2 ^ 64 ∧ ¬ inSpanNat (o.dataPtr + off) n x := by
  have fits := away.dataFits
  have inc : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := by decide
  have no := away.data
  unfold inSpanNat at no ⊢
  by_cases inside : o.dataPtr.toNat + off.toNat < 2 ^ 64
  · rw [add_toNat inside]
    omega
  · omega

theorem data64 (away : CpiAway o x) (m : UInt64 → UInt8) (off v : UInt64) (small : off.toNat + 8 ≤ 10240) :
    memWriteU64 m (o.dataPtr + off) v x = m x := by
  have part := away.dataPart off 8 small (by decide)
  exact memWriteU64_outside m _ x v part.1 part.2

theorem data32 (away : CpiAway o x) (m : UInt64 → UInt8) (off : UInt64) (v : UInt32)
    (small : off.toNat + 4 ≤ 10240) : memWriteU32 m (o.dataPtr + off) v x = m x := by
  have part := away.dataPart off 4 small (by decide)
  exact memWriteU32_outside m _ x v part.1 part.2

theorem data8 (away : CpiAway o x) (m : UInt64 → UInt8) (off : UInt64) (v : UInt8) (small : off.toNat + 1 ≤ 10240) :
    memWriteU8 m (o.dataPtr + off) v x = m x := by
  have part := away.dataPart off 1 small (by decide)
  refine ite_eq_right fun same => part.2 ?_
  rw [beq_iff_eq] at same
  subst same
  exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩

theorem copy (away : CpiAway o x) (m : UInt64 → UInt8) (off src : UInt64) (n : Nat) (small : off.toNat + n ≤ 10240)
    (some_ : 0 < n) : memCopyBytes m (o.dataPtr + off) src n x = m x := by
  have part := away.dataPart off n small some_
  exact memCopyBytes_outside m _ src x n part.1 part.2

theorem copyHead (away : CpiAway o x) (m : UInt64 → UInt8) (src : UInt64) (n : Nat) (small : n ≤ 10240)
    (some_ : 0 < n) : memCopyBytes m o.dataPtr src n x = m x := by
  have head : o.dataPtr + 0 = o.dataPtr := UInt64.add_zero _
  rw [← head]
  exact away.copy m 0 src n (by simpa using small) some_

theorem zero (away : CpiAway o x) (m : UInt64 → UInt8) (n : Nat) (small : n ≤ 10240) :
    memZeroBytes m o.dataPtr n x = m x := by
  have fits := away.dataFits
  have inc : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := by decide
  refine memZeroBytes_outside m _ x n (by omega) fun inside => away.data ?_
  unfold inSpanNat at inside ⊢
  omega

theorem zeroAt (away : CpiAway o x) (m : UInt64 → UInt8) (off : UInt64) (n : Nat) (small : off.toNat + n ≤ 10240)
    (some_ : 0 < n) : memZeroBytes m (o.dataPtr + off) n x = m x := by
  have part := away.dataPart off n small some_
  exact memZeroBytes_outside m _ x n part.1 part.2

theorem lamport (away : CpiAway o x) (m : UInt64 → UInt8) (v : UInt64) : memWriteU64 m o.lamportsPtr v x = m x := by
  have fits := away.lamportsFits
  have no := away.lamports
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  refine memWriteU64_outside m _ x v (by omega) fun inside => no ?_
  unfold inSpan at inside ⊢
  omega

theorem slotLength (away : CpiAway o x) (m : UInt64 → UInt8) (v : UInt64) :
    memWriteU64 m (o.lamportsPtr + 8) v x = m x := by
  have fits := away.lamportsFits
  have no := away.lamports
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have at_ : (o.lamportsPtr + 8).toNat = o.lamportsPtr.toNat + 8 := by
    rw [add_toNat (by omega), h8]
  refine memWriteU64_outside m _ x v (by omega) fun inside => no ?_
  unfold inSpan at inside ⊢
  omega

theorem infoLength (away : CpiAway o x) (m : UInt64 → UInt8) (v : UInt64) :
    memWriteU64 m (o.infoPtr + 16) v x = m x :=
  memWriteU64_outside m _ x v away.lengthFits away.length

end CpiAway

/-- What holds of a successful result only. -/
private def Keeps (mem : UInt64 → UInt8) (x : UInt64) (r : UInt64 × (UInt64 → UInt8)) : Prop := r.1 = 0 → r.2 x = mem x

private theorem keeps_fail (mem m : UInt64 → UInt8) (x : UInt64) : Keeps mem x (1, m) :=
  fun ok => absurd (show (1 : UInt64) = 0 from ok) (by decide)

private theorem keeps_ite {mem : UInt64 → UInt8} {x : UInt64} {c : Prop} [Decidable c]
    {a b : UInt64 × (UInt64 → UInt8)} (yes : c → Keeps mem x a) (no : ¬ c → Keeps mem x b) :
    Keeps mem x (if c then a else b) := by
  split
  case isTrue h => exact yes h
  case isFalse h => exact no h

/-- Only `Assign` writes an owner word: any other System or SPL Token instruction that succeeds leaves every byte that
is no lamport, data length or data byte of an account it can be given. -/
theorem defaultCpiHandler_writes {mem mem' : UInt64 → UInt8} {inv : CpiInvocation} {x : UInt64}
    (run : defaultCpiHandler mem inv = (0, mem'))
    (notAssign : ¬ (isSystemProgInv mem inv ∧ memReadU32 mem inv.dataPtr = 1))
    (away : ∀ o, o ∈ inv.infos ∨ (∃ cs ∈ inv.callerSlots, cs.isExecutable = true ∧ o = cs.info) → CpiAway o x) :
    mem' x = mem x := by
  suffices kept : Keeps mem x (defaultCpiHandler mem inv) by
    rw [run] at kept
    exact kept rfl
  unfold defaultCpiHandler
  cases found : resolveDefaultCpiInfos mem inv with
  | none => exact keeps_fail _ _ _
  | some resolved =>
  have all : ∀ o ∈ resolved, CpiAway o x := fun o member =>
    away o (LeanSVM.Compiler.RuntimeCpiPrivacy.resolveDefaultCpiInfos_mem found o member)
  rcases resolved with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩
  all_goals dsimp only
  all_goals (try simp only [List.forall_mem_cons] at all)
  all_goals
    repeat' first
      | exact keeps_fail _ _ _
      | refine keeps_ite (fun _ => ?_) (fun _ => ?_)
  all_goals
    first
      | exact fun _ => rfl
      | exact fun _ => absurd ⟨by assumption, beq_iff_eq.mp (by assumption)⟩ notAssign
      -- `Allocate`: the space is at most what one call may add
      | (intro _
         rename_i no _
         simp only [Bool.or_eq_true, not_or, decide_eq_true_eq, gt_iff_lt, UInt64.not_lt] at no
         have small : (memReadU64 mem (inv.dataPtr + 4)).toNat ≤ 10240 := UInt64.le_iff_toNat_le.mp no.1.1.2
         dsimp only
         rw [all.1.zero _ _ small, all.1.slotLength, all.1.infoLength])
      | (intro _
         dsimp only
         repeat' split
         all_goals
           try simp (disch := first | decide | exact all.1 | exact all.2.1 | exact all.2.2.1) only [UInt64.add_assoc,
             CpiAway.data64, CpiAway.data32, CpiAway.data8, CpiAway.copy, CpiAway.copyHead, CpiAway.zeroAt,
             CpiAway.lamport])

/-- What an `Assign` that writes a byte did: it wrote the owner word of one account it was given, whose data was all
zero. -/
theorem defaultCpiHandler_assign {mem mem' : UInt64 → UInt8} {inv : CpiInvocation} {x : UInt64}
    (run : defaultCpiHandler mem inv = (0, mem')) (system : isSystemProgInv mem inv)
    (assign : memReadU32 mem inv.dataPtr = 1) (changed : mem' x ≠ mem x)
    (fits : ∀ o, o ∈ inv.infos ∨ (∃ cs ∈ inv.callerSlots, cs.isExecutable = true ∧ o = cs.info) →
      o.ownerPtr.toNat + 32 ≤ 2 ^ 64) :
    ∃ o, (o ∈ inv.infos ∨ ∃ cs ∈ inv.callerSlots, cs.isExecutable = true ∧ o = cs.info) ∧ inSpan o.ownerPtr 32 x ∧
      memAllZero mem o.dataPtr o.dataLen.toNat = true ∧ ∀ y, ¬ inSpan o.ownerPtr 32 y → mem' y = mem y := by
  unfold defaultCpiHandler at run
  cases found : resolveDefaultCpiInfos mem inv with
  | none =>
    rw [found] at run
    cases run
  | some resolved =>
  have known : ∀ o ∈ resolved, o ∈ inv.infos ∨ ∃ cs ∈ inv.callerSlots, cs.isExecutable = true ∧ o = cs.info :=
    fun o member => LeanSVM.Compiler.RuntimeCpiPrivacy.resolveDefaultCpiInfos_mem found o member
  rw [found] at run
  dsimp only at run
  have zero := system
  unfold isSystemProgInv memIsZero32 at zero
  rw [ite_eq_left zero, assign] at run
  simp only [show ((1 : UInt32) == 2) = false from rfl, show ((1 : UInt32) == 8) = false from rfl,
    show ((1 : UInt32) == 1) = true from rfl, Bool.false_eq_true, ↓reduceIte] at run
  by_cases short : inv.dataLen < 4
  · rw [ite_eq_left short] at run
    cases run
  rw [ite_eq_right short] at run
  rcases resolved with _ | ⟨acc, rest⟩
  · by_cases len : inv.dataLen < 36
    · rw [ite_eq_left len] at run
      cases run
    · rw [ite_eq_right len] at run
      cases run
  dsimp only at run
  by_cases len : inv.dataLen < 36
  · rw [ite_eq_left len] at run
    cases run
  rw [ite_eq_right len] at run
  by_cases same : memEq32 mem acc.ownerPtr (inv.dataPtr + 4) = true
  · rw [ite_eq_left same] at run
    cases run
    exact absurd rfl changed
  rw [ite_eq_right same] at run
  by_cases refused : (!cpiCalleeIsSigner mem inv 0 acc || !cpiCalleeIsWritable mem inv 0 acc ||
      !memIsZero32 mem acc.ownerPtr || !memAllZero mem acc.dataPtr acc.dataLen.toNat) = true
  · rw [ite_eq_left refused] at run
    cases run
  rw [ite_eq_right refused] at run
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_false] at refused
  cases run
  have member := known acc List.mem_cons_self
  have bound := fits acc member
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have outside (y : UInt64) (no : ¬ inSpan acc.ownerPtr 32 y) :
      memCopyBytes mem acc.ownerPtr (inv.dataPtr + 4) 32 y = mem y :=
    memCopyBytes_outside mem _ _ y 32 bound fun inside => no (by
      unfold inSpan
      unfold inSpanNat at inside
      omega)
  exact ⟨acc, member, Classical.byContradiction fun no => changed (outside x no), refused.2, outside⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CpiAway."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.defaultCpiHandler_writes"
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.defaultCpiHandler_assign"

end LeanSVM.Verify
