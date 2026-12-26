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

/-- A resolved account is a passed one or a recorded executable slot, but for where its key is read. -/
private theorem resolved_source {mem : UInt64 → UInt8} {inv : CpiInvocation} {resolved : List CpiAccountInfo}
    (found : resolveDefaultCpiInfos mem inv = some resolved) {o : CpiAccountInfo} (member : o ∈ resolved) :
    ∃ o', (o' ∈ inv.infos ∨ ∃ cs ∈ inv.callerSlots, cs.isExecutable = true ∧ o' = cs.info) ∧
      o = { o' with keyPtr := o.keyPtr } := by
  rcases LeanSVM.Compiler.RuntimeCpiPrivacy.resolveDefaultCpiInfos_mem found o member with
    passed | ⟨cs, slot, exec, _, _, rfl⟩
  · exact ⟨o, .inl passed, rfl⟩
  · exact ⟨cs.info, .inr ⟨cs, slot, exec, rfl⟩, rfl⟩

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
  have all : ∀ o ∈ resolved, CpiAway o x := fun o member => by
    obtain ⟨o', source, same⟩ := resolved_source found member
    have a := away o' source
    rw [same]
    exact ⟨a.lamportsFits, a.lamports, a.lengthFits, a.length, a.dataFits, a.data⟩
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
  have source : ∀ o ∈ resolved, _ := fun o member => resolved_source found (o := o) member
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
  obtain ⟨o', member, one⟩ := source acc List.mem_cons_self
  have owner : acc.ownerPtr = o'.ownerPtr := by
    have h := congrArg CpiAccountInfo.ownerPtr one
    exact h
  have data : acc.dataPtr = o'.dataPtr := by
    have h := congrArg CpiAccountInfo.dataPtr one
    exact h
  have size : acc.dataLen = o'.dataLen := by
    have h := congrArg CpiAccountInfo.dataLen one
    exact h
  rw [owner, data, size] at refused
  rw [owner] at changed ⊢
  have bound := fits o' member
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have outside (y : UInt64) (no : ¬ inSpan o'.ownerPtr 32 y) :
      memCopyBytes mem o'.ownerPtr (inv.dataPtr + 4) 32 y = mem y :=
    memCopyBytes_outside mem _ _ y 32 bound fun inside => no (by
      unfold inSpan
      unfold inSpanNat at inside
      omega)
  exact ⟨o', member, Classical.byContradiction fun no => changed (outside x no), refused.2, outside⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CpiAway."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.defaultCpiHandler_writes"
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.defaultCpiHandler_assign"

/-! ## A lamport word that the callee does not own does not fall (`lean-svm#220`) -/

/-- What one account that the callee can be given must be to the lamport word at `p`. -/
structure CpiClearOf (mem : UInt64 → UInt8) (inv : CpiInvocation) (p : UInt64) (o : CpiAccountInfo) : Prop where
  lamportsFits : o.lamportsPtr.toNat + 16 ≤ 2 ^ 64
  lengthFits : (o.infoPtr + 16).toNat + 8 ≤ 2 ^ 64
  dataFits : o.dataPtr.toNat + 10240 ≤ 2 ^ 64
  ownerFits : o.ownerPtr.toNat + 32 ≤ 2 ^ 64
  /-- No byte of the word is a data length, data or owner byte of it. -/
  apart : ∀ k : Nat, k < 8 → ¬ inSpan (o.infoPtr + 16) 8 (p + UInt64.ofNat k) ∧
    ¬ inSpanNat o.dataPtr (o.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat) (p + UInt64.ofNat k) ∧
    ¬ inSpan o.ownerPtr 32 (p + UInt64.ofNat k)
  /-- Its lamport word is this one, or neither it nor its length cell overlaps it. -/
  lamports : o.lamportsPtr = p ∨ ∀ k : Nat, k < 8 → ¬ inSpan o.lamportsPtr 16 (p + UInt64.ofNat k)
  /-- If it is this one, the callee does not own it. -/
  foreign : o.lamportsPtr = p → memEq32 mem o.ownerPtr inv.progKeyPtr = false

private theorem word_kept {m m' : UInt64 → UInt8} {p : UInt64} (fits : p.toNat + 8 ≤ 2 ^ 64)
    (same : ∀ k : Nat, k < 8 → m' (p + UInt64.ofNat k) = m (p + UInt64.ofNat k)) : memReadU64 m' p = memReadU64 m p := by
  refine readU64_eq_of_memEqRange (s1 := { SvmState.empty with mem := m' })
    (s2 := { SvmState.empty with mem := m }) fits fun x hx => ?_
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h1 := hx.1
  have h2 := hx.2
  have back : x = p + UInt64.ofNat (x.toNat - p.toNat) := by
    refine UInt64.toNat_inj.mp ?_
    have := x.toNat_lt
    rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (by omega : x.toNat - p.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
    omega
  rw [back]
  exact same _ (by omega)

private theorem at_toNat {p : UInt64} (fits : p.toNat + 8 ≤ 2 ^ 64) {k : Nat} (small : k < 8) :
    (p + UInt64.ofNat k).toNat = p.toNat + k := by
  rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]

private theorem zero_keys {mem : UInt64 → UInt8} {a b : UInt64} (ha : memIsZero32 mem a = true)
    (hb : memIsZero32 mem b = true) : memEq32 mem a b = true := by
  simp only [memIsZero32, beq_iff_eq, UInt64.or_eq_zero_iff] at ha hb
  simp [memEq32, ha.1.1.1, ha.1.1.2, ha.1.2, ha.2, hb.1.1.1, hb.1.1.2, hb.1.2, hb.2]

/-- A debit of another word, then a write that, if it is to this word, does not lower it. -/
private theorem word_moved {mem m : UInt64 → UInt8} {p src dst v w : UInt64} (fits : p.toNat + 8 ≤ 2 ^ 64)
    (srcFits : src.toNat + 8 ≤ 2 ^ 64) (dstFits : dst.toNat + 8 ≤ 2 ^ 64)
    (srcAway : ∀ k : Nat, k < 8 → ¬ inSpan src 8 (p + UInt64.ofNat k))
    (dstAt : dst = p ∨ ∀ k : Nat, k < 8 → ¬ inSpan dst 8 (p + UInt64.ofNat k))
    (kept : ∀ k : Nat, k < 8 → m (p + UInt64.ofNat k) = mem (p + UInt64.ofNat k))
    (credit : dst = p → memReadU64 mem p ≤ w) :
    memReadU64 mem p ≤ memReadU64 (memWriteU64 (memWriteU64 m src v) dst w) p := by
  rcases dstAt with same | away
  · have written : memReadU64 (memWriteU64 (memWriteU64 m src v) dst w) p = w := by
      rw [← same]
      have eq : memWriteU64 (memWriteU64 m src v) dst w =
          (({ SvmState.empty with mem := memWriteU64 m src v } : SvmState).writeU64 dst w).mem :=
        funext fun a => memWriteU64_eq_writeU64_mem { SvmState.empty with mem := memWriteU64 m src v } dst w a
      rw [eq]
      exact SvmState.readU64_writeU64_same _ _ _
    rw [written]
    exact credit same
  · have debited : memReadU64 (memWriteU64 m src v) p = memReadU64 mem p :=
      word_kept fits fun k hk => (memWriteU64_outside _ _ _ _ srcFits (srcAway k hk)).trans (kept k hk)
    rw [word_kept fits fun k hk => memWriteU64_outside _ _ _ _ dstFits (away k hk), debited]
    exact UInt64.le_refl _

/-- A credit that does not overflow, to a word that is still as it was. -/
private theorem credit_le {mem m : UInt64 → UInt8} {p dst amt : UInt64} (fits : p.toNat + 8 ≤ 2 ^ 64)
    (at_ : dst = p) (same : ∀ k : Nat, k < 8 → m (p + UInt64.ofNat k) = mem (p + UInt64.ofNat k))
    (noOverflow : ¬ memReadU64 m dst + amt < memReadU64 m dst) : memReadU64 mem p ≤ memReadU64 m dst + amt := by
  subst at_
  rw [← word_kept fits same]
  exact UInt64.not_lt.mp noOverflow

/-- What holds of a successful result only. -/
private def Grows (mem : UInt64 → UInt8) (p : UInt64) (r : UInt64 × (UInt64 → UInt8)) : Prop :=
  r.1 = 0 → memReadU64 mem p ≤ memReadU64 r.2 p

private theorem grows_fail (mem m : UInt64 → UInt8) (p : UInt64) : Grows mem p (1, m) :=
  fun ok => absurd (show (1 : UInt64) = 0 from ok) (by decide)

private theorem grows_ite {mem : UInt64 → UInt8} {p : UInt64} {c : Prop} [Decidable c]
    {a b : UInt64 × (UInt64 → UInt8)} (yes : c → Grows mem p a) (no : ¬ c → Grows mem p b) :
    Grows mem p (if c then a else b) := by
  split
  case isTrue h => exact yes h
  case isFalse h => exact no h

namespace CpiClearOf
variable {mem : UInt64 → UInt8} {inv : CpiInvocation} {p : UInt64} {o : CpiAccountInfo} {k : Nat}

/-- The fields that are no lamport word, as `CpiAway` of the account with its lamports elsewhere. -/
private theorem away (c : CpiClearOf mem inv p o) (low : 16 ≤ p.toNat) (fits : p.toNat + 8 ≤ 2 ^ 64)
    (hk : k < 8) : CpiAway { o with lamportsPtr := 0 } (p + UInt64.ofNat k) := by
  refine ⟨by change (0 : UInt64).toNat + 16 ≤ 2 ^ 64; decide, ?_, c.lengthFits, (c.apart k hk).1, c.dataFits,
    (c.apart k hk).2.1⟩
  have h0 : (0 : UInt64).toNat = 0 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have := at_toNat fits hk
  unfold inSpan
  change ¬ ((0 : UInt64).toNat ≤ _ ∧ _ < (0 : UInt64).toNat + (16 : UInt64).toNat)
  omega

private theorem data64 (c : CpiClearOf mem inv p o) (low : 16 ≤ p.toNat) (fits : p.toNat + 8 ≤ 2 ^ 64)
    (hk : k < 8) (m : UInt64 → UInt8) (off v : UInt64) (small : off.toNat + 8 ≤ 10240) :
    memWriteU64 m (o.dataPtr + off) v (p + UInt64.ofNat k) = m (p + UInt64.ofNat k) :=
  (c.away low fits hk).data64 m off v small

private theorem data32 (c : CpiClearOf mem inv p o) (low : 16 ≤ p.toNat) (fits : p.toNat + 8 ≤ 2 ^ 64)
    (hk : k < 8) (m : UInt64 → UInt8) (off : UInt64) (v : UInt32) (small : off.toNat + 4 ≤ 10240) :
    memWriteU32 m (o.dataPtr + off) v (p + UInt64.ofNat k) = m (p + UInt64.ofNat k) :=
  (c.away low fits hk).data32 m off v small

private theorem data8 (c : CpiClearOf mem inv p o) (low : 16 ≤ p.toNat) (fits : p.toNat + 8 ≤ 2 ^ 64)
    (hk : k < 8) (m : UInt64 → UInt8) (off : UInt64) (v : UInt8) (small : off.toNat + 1 ≤ 10240) :
    memWriteU8 m (o.dataPtr + off) v (p + UInt64.ofNat k) = m (p + UInt64.ofNat k) :=
  (c.away low fits hk).data8 m off v small

private theorem copy (c : CpiClearOf mem inv p o) (low : 16 ≤ p.toNat) (fits : p.toNat + 8 ≤ 2 ^ 64)
    (hk : k < 8) (m : UInt64 → UInt8) (off src : UInt64) (n : Nat) (small : off.toNat + n ≤ 10240)
    (some_ : 0 < n) : memCopyBytes m (o.dataPtr + off) src n (p + UInt64.ofNat k) = m (p + UInt64.ofNat k) :=
  (c.away low fits hk).copy m off src n small some_

private theorem copyHead (c : CpiClearOf mem inv p o) (low : 16 ≤ p.toNat) (fits : p.toNat + 8 ≤ 2 ^ 64)
    (hk : k < 8) (m : UInt64 → UInt8) (src : UInt64) (n : Nat) (small : n ≤ 10240) (some_ : 0 < n) :
    memCopyBytes m o.dataPtr src n (p + UInt64.ofNat k) = m (p + UInt64.ofNat k) :=
  (c.away low fits hk).copyHead m src n small some_

private theorem zero (c : CpiClearOf mem inv p o) (low : 16 ≤ p.toNat) (fits : p.toNat + 8 ≤ 2 ^ 64)
    (hk : k < 8) (m : UInt64 → UInt8) (n : Nat) (small : n ≤ 10240) :
    memZeroBytes m o.dataPtr n (p + UInt64.ofNat k) = m (p + UInt64.ofNat k) :=
  (c.away low fits hk).zero m n small

private theorem zeroAt (c : CpiClearOf mem inv p o) (low : 16 ≤ p.toNat) (fits : p.toNat + 8 ≤ 2 ^ 64)
    (hk : k < 8) (m : UInt64 → UInt8) (off : UInt64) (n : Nat) (small : off.toNat + n ≤ 10240) (some_ : 0 < n) :
    memZeroBytes m (o.dataPtr + off) n (p + UInt64.ofNat k) = m (p + UInt64.ofNat k) :=
  (c.away low fits hk).zeroAt m off n small some_

private theorem infoLength (c : CpiClearOf mem inv p o) (hk : k < 8) (m : UInt64 → UInt8) (v : UInt64) :
    memWriteU64 m (o.infoPtr + 16) v (p + UInt64.ofNat k) = m (p + UInt64.ofNat k) :=
  memWriteU64_outside m _ _ v c.lengthFits (c.apart k hk).1

private theorem owner (c : CpiClearOf mem inv p o) (hk : k < 8) (m : UInt64 → UInt8) (src : UInt64) :
    memCopyBytes m o.ownerPtr src 32 (p + UInt64.ofNat k) = m (p + UInt64.ofNat k) :=
  memCopyBytes_outside m _ src _ 32 c.ownerFits (c.apart k hk).2.2

/-- The length cell next to a lamport word: of this account, or of one whose words are elsewhere. -/
private theorem slotLength (c : CpiClearOf mem inv p o) (fits : p.toNat + 8 ≤ 2 ^ 64) (hk : k < 8)
    (m : UInt64 → UInt8) (v : UInt64) :
    memWriteU64 m (o.lamportsPtr + 8) v (p + UInt64.ofNat k) = m (p + UInt64.ofNat k) := by
  have room := c.lamportsFits
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have at8 : (o.lamportsPtr + 8).toNat = o.lamportsPtr.toNat + 8 := by
    rw [UInt64.toNat_add, h8, Nat.mod_eq_of_lt (by omega)]
  have here := at_toNat fits hk
  refine memWriteU64_outside m _ _ v (by omega) fun inside => ?_
  unfold inSpan at inside
  rcases c.lamports with same | away
  · rw [at8, same, here, h8] at inside
    omega
  · refine away k hk ?_
    unfold inSpan
    omega

private theorem fits8 (c : CpiClearOf mem inv p o) : o.lamportsPtr.toNat + 8 ≤ 2 ^ 64 := by
  have := c.lamportsFits
  omega

private theorem cell (c : CpiClearOf mem inv p o) :
    o.lamportsPtr = p ∨ ∀ k : Nat, k < 8 → ¬ inSpan o.lamportsPtr 8 (p + UInt64.ofNat k) := by
  refine c.lamports.imp id fun away k hk inside => away k hk ?_
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  unfold inSpan at inside ⊢
  omega

/-- The word of an account that the callee owns is elsewhere. -/
private theorem debited (c : CpiClearOf mem inv p o) (owned : memEq32 mem o.ownerPtr inv.progKeyPtr = true) :
    ∀ k : Nat, k < 8 → ¬ inSpan o.lamportsPtr 8 (p + UInt64.ofNat k) :=
  c.cell.resolve_left fun same => by
    rw [c.foreign same] at owned
    cases owned

end CpiClearOf

/-- An instruction that `defaultCpiHandler` answers with success does not lower the lamports of an account that the
called program does not own, when the fields of the accounts it can be given do not overlap the word at `p`. The
instructions it answers: of the System Program `Transfer`, `Allocate` and `Assign`; of classic SPL Token `Transfer`,
`TransferChecked`, `MintTo`, `Burn`, `SetAuthority`, `InitializeAccount3` and `UnwrapLamports`. All others fail
(`defaultCpiHandler_unmodelled_fails`), `CloseAccount` among them. `UnwrapLamports` takes lamports out of a token
account, which the token program owns, so the word at `p` is not one of those. The proof goes over every branch of the
handler. -/
theorem defaultCpiHandler_keeps_lamports {mem mem' : UInt64 → UInt8} {inv : CpiInvocation} {p : UInt64}
    (run : defaultCpiHandler mem inv = (0, mem')) (low : 16 ≤ p.toNat) (fits : p.toNat + 8 ≤ 2 ^ 64)
    (clear : ∀ o, o ∈ inv.infos ∨ (∃ cs ∈ inv.callerSlots, cs.isExecutable = true ∧ o = cs.info) →
      CpiClearOf mem inv p o) :
    memReadU64 mem p ≤ memReadU64 mem' p := by
  suffices grows : Grows mem p (defaultCpiHandler mem inv) by
    rw [run] at grows
    exact grows rfl
  unfold defaultCpiHandler
  cases found : resolveDefaultCpiInfos mem inv with
  | none => exact grows_fail _ _ _
  | some resolved =>
  have all : ∀ o ∈ resolved, CpiClearOf mem inv p o := fun o member => by
    obtain ⟨o', source, same⟩ := resolved_source found member
    have c := clear o' source
    rw [same]
    exact ⟨c.lamportsFits, c.lengthFits, c.dataFits, c.ownerFits, c.apart, c.lamports, c.foreign⟩
  rcases resolved with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩
  all_goals dsimp only
  all_goals (try simp only [List.forall_mem_cons] at all)
  all_goals
    repeat' first
      | exact grows_fail _ _ _
      | refine grows_ite (fun _ => ?_) (fun _ => ?_)
      | (dsimp only; refine grows_ite (fun _ => ?_) (fun _ => ?_))
  all_goals intro _
  all_goals dsimp only
  all_goals (try have h1 := all.1)
  all_goals (try have h2 := all.2.1)
  all_goals (try have h3 := all.2.2.1)
  -- `Allocate`: the space is at most what one call may add
  all_goals
    try
      (rename_i no _
       simp only [Bool.or_eq_true, not_or, decide_eq_true_eq, gt_iff_lt, UInt64.not_lt] at no
       have small : (memReadU64 mem (inv.dataPtr + 4)).toNat ≤ 10240 := UInt64.le_iff_toNat_le.mp no.1.1.2)
  -- the writes that move no lamports leave every byte of the word
  all_goals
    try
      (refine UInt64.le_of_eq (word_kept fits fun k hk => ?_).symm
       repeat' split
       all_goals
         simp (disch := first | decide | with_reducible assumption) only [UInt64.add_assoc, CpiClearOf.data64, CpiClearOf.data32,
           CpiClearOf.data8, CpiClearOf.copy, CpiClearOf.copyHead, CpiClearOf.zero, CpiClearOf.zeroAt,
           CpiClearOf.infoLength, CpiClearOf.owner, CpiClearOf.slotLength]
       done)
  -- the rest move lamports: the debited account, the first one, is one that the callee owns
  all_goals
    have owned : memEq32 mem a.ownerPtr inv.progKeyPtr = true := by
      first
        -- System `Transfer`: the program and the account are both zero
        | (have zero : memIsZero32 mem a.ownerPtr = true := by
             cases h : memIsZero32 mem a.ownerPtr
             · exact absurd (by simp [h]) ‹¬(_ || !memIsZero32 mem a.ownerPtr) = true›
             · rfl
           exact zero_keys zero (by assumption))
        -- SPL transfers
        | (have given := ‹¬(!(_ && memEq32 mem a.dataPtr _)) = true›
           simp only [Bool.not_eq_true, Bool.not_eq_false', Bool.and_eq_true] at given
           exact given.1.1.1.1.1.1.2)
        -- `UnwrapLamports`
        | (cases h : memEq32 mem a.ownerPtr inv.progKeyPtr
           · exact absurd (by simp [h]) ‹¬(_ || !memEq32 mem a.ownerPtr inv.progKeyPtr || _ || _ || _ || _) = true›
           · rfl)
  all_goals
    refine word_moved fits h1.fits8 ?_ (h1.debited owned) ?_ (fun k hk => ?_) (fun same => ?_)
  all_goals
    first
      -- the credited account
      | with_reducible exact h2.fits8
      | with_reducible exact h3.fits8
      | with_reducible exact h2.cell
      | with_reducible exact h3.cell
      -- the data writes before the lamports leave the word
      | (repeat' split
         all_goals
           simp (disch := first | decide | with_reducible assumption) only [CpiClearOf.data64, CpiClearOf.data32]
         done)
      -- the credit
      | (refine credit_le fits same (fun k hk => ?_) ?_
         · first
             | with_reducible exact memWriteU64_outside _ _ _ _ h1.fits8 (h1.debited owned k hk)
             | (repeat' split
                all_goals
                  simp (disch := first | decide | with_reducible assumption) only [CpiClearOf.data64, CpiClearOf.data32]
                done)
         · first
             | with_reducible assumption
             | (rename_i given _
                simp only [Bool.or_eq_true, not_or, decide_eq_true_eq] at given
                first
                  | with_reducible exact given
                  | with_reducible exact given.2))

end LeanSVM.Verify
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.defaultCpiHandler_keeps_lamports"
