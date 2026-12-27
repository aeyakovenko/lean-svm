import LeanSVM.Compiler.CpiSafe
import LeanSVM.Verify.CpiSafeBound
import LeanSVM.Verify.CpiSafeRaw
import LeanSVM.Verify.CpiSafeParse
import LeanSVM.Verify.TransactionHandlerWorks
import LeanSVM.Verify.TransactionHandler
import LeanSVM.Verify.Hygiene

/-!
# A whole entry of the SDK runs the same under the guard (`lean-svm#173`), statements

What a handler with calls owes the certificate is `RunsSameGuarded` of its entry. Here it follows from the handler's
declaration: between the start and the call the entry reads, takes stack for the clock, and writes account data, so at
the call the state is still as `Standing` says. A form of call is then proved once against `Standing`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.CpiSafeEntry

open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaExt
open LeanSVM.Compiler LeanSVM.Compiler.CpiClear LeanSVM.Compiler.CpiContract LeanSVM.Compiler.CpiSafe
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.ExecutionContract LeanSVM.Compiler.EntrypointSemantics
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerSemantics
open LeanSVM.Compiler.LowerStackCell LeanSVM.Verify.CpiInvokeClear LeanSVM.Verify.CpiSafeBound
open LeanSVM.Verify.CpiSafeRaw LeanSVM.Verify.CpiSafeSeeds LeanSVM.Verify.CpiSafeParse LeanSVM.Verify.Query
open LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.HandlerContract LeanSVM.Compiler.CompileProofs
open LeanSVM.Verify.Handler (getClockNow ClockNow)

/-- What an entry leaves true up to its call, of all the parsed accounts. `stack`: only the clock was taken. -/
structure Standing (top : Ptr) {n : Nat} (p : Query.Cursor (Fin n)) (s : SvmState) : Prop
    extends Accounts ((List.finRange n).map p.slot) s where
  stack : s.stackSp = top

@[simp] theorem mem_slots {n : Nat} (p : Query.Cursor (Fin n)) (i : Fin n) : p.slot i ∈ (List.finRange n).map p.slot :=
  List.mem_map_of_mem (List.mem_finRange i)

theorem Standing.account {top : Ptr} {n : Nat} {p : Query.Cursor (Fin n)} {s : SvmState} (standing : Standing top p s)
    (i : Fin n) : InputAccount s (p.slot i) := standing.input _ (mem_slots p i)

theorem Standing.holds {top : Ptr} {n : Nat} {p : Query.Cursor (Fin n)} {s : SvmState} (standing : Standing top p s)
    (cell : top.toNat ≤ stackCell.toNat) : Holds ((List.finRange n).map p.slot) s :=
  ⟨standing.toAccounts, by rw [standing.stack]; exact cell⟩

/-- A step after the writes that runs the same under the guard, wherever the entry can reach it. -/
def GuardedAfter [GuardCode] (C : Clear) (top : Ptr) {n : Nat} (p : Query.Cursor (Fin n)) (step : SolanaM Unit) :
    Prop :=
  ∀ s : SvmState, Standing top p s → Same C step s

/-- A step that does nothing, as the branch of an `after` that makes no call. -/
theorem guardedAfter_pure [GuardCode] {C : Clear} {top : Ptr} {n : Nat} {p : Query.Cursor (Fin n)} :
    GuardedAfter C top p (Pure.pure ()) := fun _ _ => rfl

/-! ## The accounts of the input -/

/-- The layout depends only on the account input. -/
theorem valid_above {specs : List SerializedAccSpec} {ixLen : UInt64} {s t : SvmState}
    (above : ∀ a : Ptr, ACC_MEM_LO.toNat ≤ a.toNat → t.mem a = s.mem a)
    (valid : ValidSerializedInput s ACC_MEM_LO specs ixLen) :
    ValidSerializedInput t ACC_MEM_LO specs ixLen := by
  have at_ : ∀ (p : Ptr) (off : Nat), ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + off < 2 ^ 64 →
      t.mem (p + UInt64.ofNat off) = s.mem (p + UInt64.ofNat off) := fun p off low fits => by
    refine above _ ?_
    rw [u64_add_ofNat_toNat_noWrap fits]
    omega
  have byte : ∀ (p : Ptr) (off : UInt64), ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + off.toNat < 2 ^ 64 →
      t.readU8 (p + off) = s.readU8 (p + off) := fun p off low fits => by
    have := at_ p off.toNat low fits
    rwa [UInt64.ofNat_toNat] at this
  have word : ∀ (p : Ptr), ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 8 ≤ 2 ^ 64 → t.readU64 p = s.readU64 p :=
    fun p low fits => LeanSVM.Verify.MemBytes.readU64_congr fun i small => at_ p i low (by omega)
  have part : ∀ (p : Ptr) (off : UInt64), ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + off.toNat + 8 ≤ 2 ^ 64 →
      t.readU64 (p + off) = s.readU64 (p + off) := fun p off low fits => by
    have eq : (p + off).toNat = p.toNat + off.toNat := by
      rw [UInt64.toNat_add]
      exact Nat.mod_eq_of_lt (by omega)
    exact word _ (by omega) (by omega)
  have key : ∀ (p : Ptr), ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 32 ≤ 2 ^ 64 → readPubkey t p = readPubkey s p := by
    intro p low fits
    have n8 : (8 : UInt64).toNat = 8 := rfl
    have n16 : (16 : UInt64).toNat = 16 := rfl
    have n24 : (24 : UInt64).toNat = 24 := rfl
    unfold readPubkey
    rw [word p low (by omega), part p 8 low (by omega), part p 16 low (by omega), part p 24 low (by omega)]
  have noWrap := valid.noWrap
  have input := valid.aboveAccLo
  have afterAt := valid.accPtr_toNat (k := specs.length) (Nat.le_refl _)
  refine
    { aboveAccLo := valid.aboveAccLo
      noWrap := valid.noWrap
      lenLt64 := valid.lenLt64
      numAccsEq := (word _ input (by omega)).trans valid.numAccsEq
      slotsValid := fun k h => ?_
      ixLenEq := (word (afterAccsPtr ACC_MEM_LO specs) (by
        unfold afterAccsPtr
        omega) (by
        unfold afterAccsPtr
        unfold totalAccsBytes at noWrap
        omega)).trans valid.ixLenEq }
  have slot := valid.slotsValid k h
  have here := valid.accPtr_toNat (Nat.le_of_lt h)
  have total := accOffsetNat_add_stride_le_total h
  have low : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs k).toNat := by omega
  unfold ValidAccSlot at slot ⊢
  cases dup : (specs[k]'h).isDup with
  | true =>
    simp only [dup, ↓reduceIte] at slot ⊢
    have stride : (specs[k]'h).stride.toNat = 8 := by
      unfold SerializedAccSpec.stride
      rw [dup]
      rfl
    have zero := byte _ 0 low (by
      have : (0 : UInt64).toNat = 0 := rfl
      omega)
    rw [u64_add_0] at zero
    exact ⟨zero.trans slot.1, slot.2⟩
  | false =>
    simp only [dup, Bool.false_eq_true, ↓reduceIte] at slot ⊢
    obtain ⟨marker, signer, writable, executable, theKey, owner, lamports, len, fits⟩ := slot
    have wide : 88 ≤ (specs[k]'h).stride.toNat := by
      have := (accStride_bounds _ fits).1
      unfold SerializedAccSpec.stride
      rw [dup]
      change _ ≤ (((specs[k]'h).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask).toNat
      omega
    have room : (accPtr ACC_MEM_LO specs k).toNat + 88 ≤ 2 ^ 64 := by omega
    have field : ∀ off : UInt64, off.toNat < 88 →
        t.readU8 (accPtr ACC_MEM_LO specs k + off) = s.readU8 (accPtr ACC_MEM_LO specs k + off) :=
      fun off small => byte _ off low (by omega)
    have zero := byte _ 0 low (by
      have : (0 : UInt64).toNat = 0 := rfl
      omega)
    rw [u64_add_0] at zero
    have n8 : ABI.accKeyOffset.toNat = 8 := rfl
    have n40 : ABI.accOwnerOffset.toNat = 40 := rfl
    have n72 : ABI.accLamportsOffset.toNat = 72 := rfl
    have n80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have sum : ∀ off : UInt64, off.toNat ≤ 56 →
        (accPtr ACC_MEM_LO specs k + off).toNat = (accPtr ACC_MEM_LO specs k).toNat + off.toNat := fun off small => by
      rw [UInt64.toNat_add]
      exact Nat.mod_eq_of_lt (by omega)
    have keyAt := sum ABI.accKeyOffset (by omega)
    have ownerAt := sum ABI.accOwnerOffset (by omega)
    refine ⟨zero.trans marker, (field _ (by decide)).trans signer, (field _ (by decide)).trans writable,
      (field _ (by decide)).trans executable, ?_, ?_, ?_, ?_, fits⟩
    · change readPubkey t (accPtr ACC_MEM_LO specs k + ABI.accKeyOffset) = _
      exact (key _ (by omega) (by omega)).trans theKey
    · change readPubkey t (accPtr ACC_MEM_LO specs k + ABI.accOwnerOffset) = _
      exact (key _ (by omega) (by omega)).trans owner
    · exact (part _ _ low (by omega)).trans lamports
    · exact (part _ _ low (by omega)).trans len


private theorem offset_grows {specs : List SerializedAccSpec} {ixLen : UInt64} {s : SvmState}
    (valid : ValidSerializedInput s ACC_MEM_LO specs ixLen) {i j : Nat} (less : i < j) (hj : j ≤ specs.length) :
    accOffsetNat specs i < accOffsetNat specs j := by
  have hi : i < specs.length := by omega
  have slot := valid.slotsValid i hi
  unfold ValidAccSlot at slot
  have wide : 0 < (specs[i]'hi).stride.toNat := by
    unfold SerializedAccSpec.stride
    cases dup : (specs[i]'hi).isDup with
    | true => simp
    | false =>
      simp only [dup, Bool.false_eq_true, ↓reduceIte] at slot
      obtain ⟨_, _, _, _, _, _, _, _, fits⟩ := slot
      have := (accStride_bounds _ fits).1
      change 0 < (((specs[i]'hi).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask).toNat
      omega
  have step := accOffsetNat_succ hi
  have := accOffsetNat_mono (accs := specs) (i := i + 1) (j := j) less hj
  omega

/-- The record of a parsed account is the one made of it. -/
private theorem found_slot {specs : List SerializedAccSpec} {ixLen : UInt64} {s : SvmState}
    (valid : ValidSerializedInput s ACC_MEM_LO specs ixLen) {k : Nat} (h : k < specs.length)
    (nd : (specs[k]'h).isDup = false) :
    cpiSlotAt (callerSlotsOfSpecs ACC_MEM_LO specs) (accPtr ACC_MEM_LO specs k + ABI.accLamportsOffset) =
      some (callerSlotOfSpec (accPtr ACC_MEM_LO specs k) (specs[k]'h)) := by
  unfold cpiSlotAt
  have own : callerSlotOfSpec (accPtr ACC_MEM_LO specs k) (specs[k]'h) ∈ callerSlotsOfSpecs ACC_MEM_LO specs :=
    mem_callerSlotsOfSpecs.2 ⟨k, h, nd, rfl⟩
  cases found : (callerSlotsOfSpecs ACC_MEM_LO specs).find?
      (fun c => c.info.lamportsPtr == accPtr ACC_MEM_LO specs k + ABI.accLamportsOffset) with
  | none => exact absurd (beq_self_eq_true _) (List.find?_eq_none.1 found _ own)
  | some c =>
    obtain ⟨j, hj, ndj, rfl⟩ := mem_callerSlotsOfSpecs.1 (List.mem_of_find?_eq_some found)
    have same := beq_iff_eq.1 (List.find?_some found :)
    have pointers : accPtr ACC_MEM_LO specs j = accPtr ACC_MEM_LO specs k := by
      have := congrArg (fun v => v - ABI.accLamportsOffset) same
      simpa [callerSlotOfSpec, UInt64.add_sub_cancel] using this
    have offsets := congrArg UInt64.toNat pointers
    rw [valid.accPtr_toNat (Nat.le_of_lt hj), valid.accPtr_toNat (Nat.le_of_lt h)] at offsets
    have : j = k := by
      rcases Nat.lt_trichotomy j k with less | equal | more
      · have := offset_grows valid less (Nat.le_of_lt h)
        omega
      · exact equal
      · have := offset_grows valid more (Nat.le_of_lt hj)
        omega
    subst this
    rfl

/-- A parsed account is one of the record's, with room to grow. -/
theorem parsed_account {specs : List SerializedAccSpec} {ixLen : UInt64} {s : SvmState}
    (valid : ValidSerializedInput s ACC_MEM_LO specs ixLen) {k : Nat} (h : k < specs.length)
    (fresh : dupAt specs k = false) (slots : s.callerSlots = callerSlotsOfSpecs ACC_MEM_LO specs) :
    InputAccount s (accPtr ACC_MEM_LO specs k) ∧
      (s.readU64 (accPtr ACC_MEM_LO specs k + ABI.accDataLenOffset)) = (specs[k]'h).dataLen ∧
      88 + (specs[k]'h).dataLen.toNat + 10248 ≤ (specs[k]'h).stride.toNat := by
  have nd : (specs[k]'h).isDup = false := by simpa [dupAt, h] using fresh
  have slot := valid.slotsValid k h
  unfold ValidAccSlot at slot
  simp only [nd, Bool.false_eq_true, ↓reduceIte] at slot
  obtain ⟨_, _, _, _, _, _, _, len, fits⟩ := slot
  have stride : 88 + (specs[k]'h).dataLen.toNat + 10248 ≤ (specs[k]'h).stride.toNat := by
    have := (accStride_bounds _ fits).1
    have grow : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    unfold SerializedAccSpec.stride
    rw [nd]
    change _ ≤ (((specs[k]'h).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask).toNat
    omega
  have at_ := valid.accPtr_toNat (Nat.le_of_lt h)
  have total := accOffsetNat_add_stride_le_total h
  have noWrap := valid.noWrap
  have grow : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  refine ⟨⟨by have := valid.aboveAccLo; omega, callerSlotOfSpec (accPtr ACC_MEM_LO specs k) (specs[k]'h), ?_,
    ?_, ?_⟩, len, stride⟩
  · rw [slots]
    exact found_slot valid h nd
  · change _ + 88 + (specs[k]'h).dataLen.toNat + _ ≤ _
    omega
  · rw [len]
    exact Nat.le_add_right _ _

/-- Two parsed accounts that are not duplicates lie apart: each with its room to grow. -/
private theorem parsed_apart {specs : List SerializedAccSpec} {ixLen : UInt64} {s t : SvmState}
    (valid : ValidSerializedInput s ACC_MEM_LO specs ixLen) {i j : Nat} (hi : i < specs.length)
    (hj : j < specs.length) (freshI : dupAt specs i = false) (freshJ : dupAt specs j = false)
    (slots : t.callerSlots = callerSlotsOfSpecs ACC_MEM_LO specs) :
    accPtr ACC_MEM_LO specs i = accPtr ACC_MEM_LO specs j ∨
      CpiSafeBound.Apart t (accPtr ACC_MEM_LO specs i) (accPtr ACC_MEM_LO specs j) := by
  rcases Nat.lt_trichotomy i j with less | rfl | more
  rotate_left
  · exact .inl rfl
  all_goals
    refine .inr fun cs found => ?_
    have nd : (specs[j]'hj).isDup = false := by simpa [dupAt, hj] using freshJ
    rw [slots, found_slot valid hj nd] at found
    obtain rfl := Option.some.inj found
    have atI := valid.accPtr_toNat (Nat.le_of_lt hi)
    have atJ := valid.accPtr_toNat (Nat.le_of_lt hj)
    have width : ∀ k (h : k < specs.length), dupAt specs k = false →
        88 + (specs[k]'h).dataLen.toNat + 10248 ≤ (specs[k]'h).stride.toNat := fun k h fresh =>
      (parsed_account (s := { s with callerSlots := callerSlotsOfSpecs ACC_MEM_LO specs })
        (ValidSerializedInput.of_mem_eq (s1 := s) rfl valid) h fresh rfl).2.2
    have wideI := width i hi freshI
    have wideJ := width j hj freshJ
    have grow : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
    change _ ∨ _ + 88 + (specs[j]'hj).dataLen.toNat + _ ≤ _
  · refine .inr ?_
    have step := accOffsetNat_succ hj
    have := accOffsetNat_mono (accs := specs) (i := j + 1) (j := i) more (Nat.le_of_lt hi)
    omega
  · refine .inl ?_
    have step := accOffsetNat_succ hi
    have := accOffsetNat_mono (accs := specs) (i := i + 1) (j := j) less (Nat.le_of_lt hj)
    omega

/-- A word of an account's header is outside every account's data. -/
private theorem header_apart {specs : List SerializedAccSpec} {i j : Nat} (hi : i < specs.length)
    (hj : j < specs.length) (wide : 88 ≤ (specs[i]'hi).stride.toNat) {len off : Nat}
    (inside : 88 + len ≤ (specs[j]'hj).stride.toNat) (fits : off + 8 ≤ len) :
    ACC_MEM_LO.toNat + 8 + accOffsetNat specs i + 88 ≤ ACC_MEM_LO.toNat + 8 + accOffsetNat specs j + 88 + off ∨
      ACC_MEM_LO.toNat + 8 + accOffsetNat specs j + 88 + off + 8 ≤ ACC_MEM_LO.toNat + 8 + accOffsetNat specs i + 80 := by
  rcases Nat.lt_trichotomy i j with less | rfl | more
  · have step := accOffsetNat_succ hi
    have := accOffsetNat_mono (accs := specs) (i := i + 1) (j := j) less (Nat.le_of_lt hj)
    omega
  · omega
  · have step := accOffsetNat_succ hj
    have := accOffsetNat_mono (accs := specs) (i := j + 1) (j := i) more (Nat.le_of_lt hi)
    omega

/-! ## The writes -/

private theorem words_outside (base x : UInt64) : ∀ (fs : Contract.Words) (s : SvmState),
    (∀ f ∈ fs, (base + f.1).toNat + 8 ≤ 2 ^ 64 ∧
      (x.toNat < (base + f.1).toNat ∨ (base + f.1).toNat + 8 ≤ x.toNat)) →
    (Contract.writeWords base s fs).mem x = s.mem x := by
  intro fs
  induction fs with
  | nil => exact fun _ _ => rfl
  | cons f rest ih =>
    intro s apart
    refine (ih (s.writeU64 (base + f.1) f.2) fun g h => apart g (List.mem_cons_of_mem _ h)).trans ?_
    obtain ⟨noWrap, out⟩ := apart f List.mem_cons_self
    exact LeanSVM.Verify.MemBytes.writeU64_mem_outside _ _ _ _ noWrap out

private theorem wordsN_outside (x : UInt64) : ∀ (k : Nat) (ps : Fin k → Ptr) (fs : Fin k → Contract.Words)
    (s : SvmState), (∀ i, ∀ f ∈ fs i, (ps i + f.1).toNat + 8 ≤ 2 ^ 64 ∧
      (x.toNat < (ps i + f.1).toNat ∨ (ps i + f.1).toNat + 8 ≤ x.toNat)) →
    (writeWordsN k ps fs s).mem x = s.mem x := by
  intro k
  induction k with
  | zero => exact fun _ _ _ _ => rfl
  | succ r ih =>
    intro ps fs s apart
    exact (ih _ _ _ fun i => apart i.succ).trans (words_outside _ _ _ _ (apart 0))

private theorem writeU8_handler (s : SvmState) (g : LeanSVM.Compiler.StackHostFree.Handler) (p : UInt64) (v : UInt8) :
    ({ s with cpiHandler := g } : SvmState).writeU8 p v = { s.writeU8 p v with cpiHandler := g } := rfl

private theorem writeU64_handler (s : SvmState) (g : LeanSVM.Compiler.StackHostFree.Handler) (p v : UInt64) :
    ({ s with cpiHandler := g } : SvmState).writeU64 p v = { s.writeU64 p v with cpiHandler := g } := by
  simp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, writeU8_handler]

private theorem words_handler (base : Ptr) (g : LeanSVM.Compiler.StackHostFree.Handler) :
    ∀ (fs : Contract.Words) (s : SvmState),
      Contract.writeWords base { s with cpiHandler := g } fs =
        { Contract.writeWords base s fs with cpiHandler := g } := by
  intro fs
  induction fs with
  | nil => exact fun _ => rfl
  | cons f rest ih =>
    intro s
    change Contract.writeWords base (({ s with cpiHandler := g } : SvmState).writeU64 (base + f.1) f.2) rest = _
    rw [writeU64_handler]
    exact ih _

private theorem wordsN_handler (g : LeanSVM.Compiler.StackHostFree.Handler) :
    ∀ (k : Nat) (ps : Fin k → Ptr) (fs : Fin k → Contract.Words) (s : SvmState),
      writeWordsN k ps fs { s with cpiHandler := g } = { writeWordsN k ps fs s with cpiHandler := g } := by
  intro k
  induction k with
  | zero => exact fun _ _ _ => rfl
  | succ r ih =>
    intro ps fs s
    change writeWordsN r _ _ (Contract.writeWords (ps 0) { s with cpiHandler := g } (fs 0)) = _
    rw [words_handler, ih]
    rfl

private theorem wordsN_only_mem :
    ∀ (k : Nat) (ps : Fin k → Ptr) (fs : Fin k → Contract.Words) (s : SvmState),
      writeWordsN k ps fs s = { s with mem := (writeWordsN k ps fs s).mem } := by
  intro k
  induction k with
  | zero => exact fun _ _ _ => rfl
  | succ r ih =>
    intro ps fs s
    refine (ih (fun i => ps i.succ) (fun i => fs i.succ) (Contract.writeWords (ps 0) s (fs 0))).trans ?_
    change _ = { s with mem := (writeWordsN r (fun i => ps i.succ) (fun i => fs i.succ)
      (Contract.writeWords (ps 0) s (fs 0))).mem }
    generalize (writeWordsN r (fun i => ps i.succ) (fun i => fs i.succ)
      (Contract.writeWords (ps 0) s (fs 0))).mem = m
    rw [LeanSVM.Verify.Handler.writeWords_mem_only (ps 0) (fs 0) s]

/-! ## The clock -/

private theorem writeU8_patch (s : SvmState) (g : LeanSVM.Compiler.StackHostFree.Handler) (c : List CpiCallerSlot)
    (p : UInt64) (v : UInt8) : ({ s with cpiHandler := g, callerSlots := c } : SvmState).writeU8 p v =
      { s.writeU8 p v with cpiHandler := g, callerSlots := c } := rfl

private theorem writeU64_patch (s : SvmState) (g : LeanSVM.Compiler.StackHostFree.Handler) (c : List CpiCallerSlot)
    (p v : UInt64) : ({ s with cpiHandler := g, callerSlots := c } : SvmState).writeU64 p v =
      { s.writeU64 p v with cpiHandler := g, callerSlots := c } := by
  simp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, writeU8_patch]

theorem clock_quiet : CpiSafeBound.Quiet getClockSlot := by
  unfold getClockSlot getClock
  refine (stackAlloc_quiet _).bind fun buf => CpiSafeBound.Quiet.bind ?_ fun _ => (require_quiet _ _).bind fun _ => loadU64_quiet _
  intro g c s
  change sysGetClock buf _ = patch g c (sysGetClock buf s)
  unfold sysGetClock
  split
  · rfl
  · split
    · rfl
    · simp only [writeU64_patch]
      rfl

/-- In the stack the clock read succeeds, takes 40 bytes and leaves the account input alone. -/
theorem clock_run {s : SvmState} {sp : Ptr} (top : s.stackSp = sp) (zero : ((sp - 40) == 0) = false)
    (inStack : (decide ((sp - 40).toNat ≥ ACC_MEM_LO.toNat) || (sp - 40).toNat % 8 != 0) = false)
    (buf : (sp - 40).toNat + 40 ≤ ACC_MEM_LO.toNat) :
    ∃ now w, getClockSlot s = .ok now w ∧ w.stackSp = sp - 40 ∧
      ∀ a : Ptr, ACC_MEM_LO.toNat ≤ a.toNat → w.mem a = s.mem a := by
  have alloc : stackAlloc 40 s = .ok (sp - 40) { s with stackSp := sp - 40 } := by
    rw [DslBoundCpiExt.stackAlloc_ok_ext s 40 (by decide), top]
  unfold getClockSlot getClock
  rw [CheckedDispatch.bind_ok alloc]
  unfold sysGetClock
  simp only [Bind.bind, SolanaM.bind, zero, inStack, Bool.false_eq_true, ↓reduceIte, SolanaM.require, beq_self_eq_true,
    rawLoadU64]
  refine ⟨_, _, rfl, rfl, fun a high => ?_⟩
  have small : ACC_MEM_LO.toNat < 2 ^ 63 := by decide
  have field : ∀ k : UInt64, k.toNat ≤ 32 →
      (sp - 40 + k).toNat = (sp - 40).toNat + k.toNat := fun k h => by
    rw [UInt64.toNat_add]
    exact Nat.mod_eq_of_lt (by omega)
  have past : ∀ (t : SvmState) (p v : UInt64), p.toNat + 8 ≤ ACC_MEM_LO.toNat → (t.writeU64 p v).mem a = t.mem a :=
    fun t p v h => LeanSVM.Verify.MemBytes.writeU64_mem_outside _ _ _ _ (by omega) (Or.inr (by omega))
  have at8 := field 8 (by decide)
  have at16 := field 16 (by decide)
  have at24 := field 24 (by decide)
  have at32 := field 32 (by decide)
  have n8 : (8 : UInt64).toNat = 8 := rfl
  have n16 : (16 : UInt64).toNat = 16 := rfl
  have n24 : (24 : UInt64).toNat = 24 := rfl
  have n32 : (32 : UInt64).toNat = 32 := rfl
  rw [past _ _ _ (by omega), past _ _ _ (by omega), past _ _ _ (by omega), past _ _ _ (by omega),
    past _ _ _ (by omega)]

theorem now_quiet : CpiSafeBound.Quiet getClockNow := by
  unfold getClockNow getClock
  have load : ∀ p, CpiSafeBound.Quiet (rawLoadU64 p) := fun _ _ _ _ => rfl
  refine (stackAlloc_quiet _).bind fun buf => CpiSafeBound.Quiet.bind ?_ fun _ => (require_quiet _ _).bind fun _ =>
    (load _).bind fun _ => (load _).bind fun _ => Quiet.pure _
  intro g c s
  change sysGetClock buf _ = patch g c (sysGetClock buf s)
  unfold sysGetClock
  split
  · rfl
  · split
    · rfl
    · simp only [writeU64_patch]
      rfl

/-- The same for the read that keeps the unix time. -/
theorem now_run {s : SvmState} {sp : Ptr} (top : s.stackSp = sp) (zero : ((sp - 40) == 0) = false)
    (inStack : (decide ((sp - 40).toNat ≥ ACC_MEM_LO.toNat) || (sp - 40).toNat % 8 != 0) = false)
    (buf : (sp - 40).toNat + 40 ≤ ACC_MEM_LO.toNat) :
    ∃ now w, getClockNow s = .ok now w ∧ w.stackSp = sp - 40 ∧
      ∀ a : Ptr, ACC_MEM_LO.toNat ≤ a.toNat → w.mem a = s.mem a := by
  have alloc : stackAlloc 40 s = .ok (sp - 40) { s with stackSp := sp - 40 } := by
    rw [DslBoundCpiExt.stackAlloc_ok_ext s 40 (by decide), top]
  unfold getClockNow getClock
  rw [CheckedDispatch.bind_ok alloc]
  unfold sysGetClock
  simp only [Bind.bind, SolanaM.bind, zero, inStack, Bool.false_eq_true, ↓reduceIte, SolanaM.require, beq_self_eq_true,
    rawLoadU64]
  refine ⟨_, _, rfl, rfl, fun a high => ?_⟩
  have small : ACC_MEM_LO.toNat < 2 ^ 63 := by decide
  have field : ∀ k : UInt64, k.toNat ≤ 32 →
      (sp - 40 + k).toNat = (sp - 40).toNat + k.toNat := fun k h => by
    rw [UInt64.toNat_add]
    exact Nat.mod_eq_of_lt (by omega)
  have past : ∀ (t : SvmState) (p v : UInt64), p.toNat + 8 ≤ ACC_MEM_LO.toNat → (t.writeU64 p v).mem a = t.mem a :=
    fun t p v h => LeanSVM.Verify.MemBytes.writeU64_mem_outside _ _ _ _ (by omega) (Or.inr (by omega))
  have at8 := field 8 (by decide)
  have at16 := field 16 (by decide)
  have at24 := field 24 (by decide)
  have at32 := field 32 (by decide)
  have n8 : (8 : UInt64).toNat = 8 := rfl
  have n16 : (16 : UInt64).toNat = 16 := rfl
  have n24 : (24 : UInt64).toNat = 24 := rfl
  have n32 : (32 : UInt64).toNat = 32 := rfl
  rw [past _ _ _ (by omega), past _ _ _ (by omega), past _ _ _ (by omega), past _ _ _ (by omega),
    past _ _ _ (by omega)]

/-! ## The entry -/

/-- A guarded step, then one that does not look at the handler. -/
private theorem then_blind [GuardCode] {C : Clear} {α β : Type} {act : SolanaM α} {next : α → SolanaM β}
    {s : SvmState}
    (first : act { s with cpiHandler := guardHandler C s.cpiHandler } =
      setHandler (guardHandler C s.cpiHandler) (act s)) (rest : ∀ a, Blind (next a)) :
    (act >>= next) { s with cpiHandler := guardHandler C s.cpiHandler } =
      setHandler (guardHandler C s.cpiHandler) ((act >>= next) s) := by
  change SolanaM.bind act next _ = setHandler _ (SolanaM.bind act next s)
  unfold SolanaM.bind
  rw [first]
  cases act s with
  | ok a t => exact rest a _ t
  | err c t => rfl

private theorem emit_blind (e : Event) : Blind e.emit := fun _ _ => rfl

/-- **The body of a handler**, from any state in which the input is laid out, the record is the input's and the
stack is at `top`: it runs the same under the guard, if its `after` does. -/
theorem run_runsSame [GuardCode] {C : Clear} {top : Ptr} {k n : Nat} {len : UInt64} {α β : Type}
    (h : Handler k (Fin n) len α β) (safe : h.toUpdateN.Safe) (bounded : h.toUpdateN.Bounded)
    {specs : List SerializedAccSpec} {ixLen : UInt64} {w : SvmState} {g : LeanSVM.Compiler.StackHostFree.Handler}
    (validW : ValidSerializedInput w ACC_MEM_LO specs ixLen)
    (slotsW : w.callerSlots = callerSlotsOfSpecs ACC_MEM_LO specs) (stack : w.stackSp = top)
    (count : n ≤ specs.length) (fresh : ∀ i : Fin n, dupAt specs i.val = false) (guarded : guardHandler C w.cpiHandler = g)
    (now : UInt64) (after : ∀ a new, GuardedAfter C top (parsedCursor specs ixLen n)
      (h.after a now new (parsedCursor specs ixLen n))) :
    h.run (pure now) (parsedCursor specs ixLen n) { w with cpiHandler := g } =
      setHandler g (h.run (pure now) (parsedCursor specs ixLen n) w) := by
  generalize cursor : parsedCursor specs ixLen n = p at after ⊢
  unfold Handler.run
  by_cases long : p.ix.len >= len
  case neg =>
    change (SolanaM.require _ _ >>= _) _ = setHandler g ((SolanaM.require _ _ >>= _) w)
    simp only [Bind.bind, SolanaM.bind, SolanaM.require, long, decide_false, Bool.false_eq_true, ↓reduceIte]
    rfl
  have longNat : len.toNat ≤ ixLen.toNat := by
    subst cursor
    exact UInt64.le_iff_toNat_le.1 long
  have pass : ∀ (t : SvmState) (next : Unit → SolanaM Unit),
      (SolanaM.require (p.ix.len >= len) Err.invalidInstructionData >>= next) t = next () t := fun t next => by
    rw [decide_eq_true long]
    rfl
  rw [pass, pass]
  have dec : Query.Decodes len.toNat (parsedInputs w specs ixLen n) p w := by
    subst cursor
    exact decodes validW count longNat
  have decG : Query.Decodes len.toNat (parsedInputs w specs ixLen n) p { w with cpiHandler := g } := by
    subst cursor
    exact decodes (s := { w with cpiHandler := g }) (ValidSerializedInput.of_mem_eq (s1 := w) (s2 := { w with cpiHandler := g }) rfl validW)
      count longNat
  have inputSize : (parsedInputs w specs ixLen n).ix.size = ixLen.toNat := bytes_size _ _ _
  have readable := bounded (parsedInputs w specs ixLen n) (by omega)
  have readRun : h.toUpdateN.read.run p w = Query.result w (h.toUpdateN.read.eval _) :=
    h.toUpdateN.read.valid dec readable
  have readRunG : h.toUpdateN.read.run p { w with cpiHandler := g } =
      Query.result { w with cpiHandler := g } (h.toUpdateN.read.eval _) :=
    h.toUpdateN.read.valid decG readable
  cases found : h.toUpdateN.read.eval (parsedInputs w specs ixLen n) with
  | error c =>
    rw [found] at readRun readRunG
    change SolanaM.bind _ _ _ = setHandler g (SolanaM.bind _ _ w)
    unfold SolanaM.bind
    rw [readRun, readRunG]
    rfl
  | ok a =>
    rw [found] at readRun readRunG
    rw [CheckedDispatch.bind_ok (show h.toUpdateN.read.run p { w with cpiHandler := g } =
        .ok a { w with cpiHandler := g } from readRunG),
      CheckedDispatch.bind_ok (show h.toUpdateN.read.run p w = .ok a w from readRun),
      pure_bind]
    cases computed : (h.compute a now).eval with
    | error c =>
      change SolanaM.bind _ _ _ = setHandler g (SolanaM.bind _ _ w)
      unfold SolanaM.bind
      rw [(h.compute a now).valid, (h.compute a now).valid, computed]
      rfl
    | ok new =>
      have run : ∀ t : SvmState, (h.compute a now).run t = .ok new t := fun t => by
        rw [(h.compute a now).valid, computed]
        rfl
      rw [CheckedDispatch.bind_ok (run _), CheckedDispatch.bind_ok (run _), emitTargets_valid,
        LeanSVM.Verify.Handler.wordStoresN_run, LeanSVM.Verify.Handler.wordStoresN_run]
      generalize ptrs : (fun i => AccountView.dataPtr (p.slot (h.targets i))) = ps
      generalize words : (fun i => (h.fields i a now new).words) = fs
      rw [wordsN_handler g k ps fs w]
      have evaluated : h.toUpdateN.eval (parsedInputs w specs ixLen n) now = .ok fs := by
        rw [UpdateN.eval_ok]
        exact ⟨by omega, a, found, new, computed, words⟩
      have fit := (safe _ _ _ evaluated).2
      have standing : Standing top p (writeWordsN k ps fs w) := by
        have only := wordsN_only_mem k ps fs w
        have stackKept : (writeWordsN k ps fs w).stackSp = w.stackSp := by rw [only]
        have slotsKept : (writeWordsN k ps fs w).callerSlots = w.callerSlots := by rw [only]
        have all : (∀ i, InputAccount (writeWordsN k ps fs w) (p.slot i)) ∧
            ∀ i j, p.slot i = p.slot j ∨ Apart (writeWordsN k ps fs w) (p.slot i) (p.slot j) := by
          refine ⟨fun i => ?_, fun i j => ?_⟩
          rotate_left
          · have hi : i.val < specs.length := by omega
            have hj : j.val < specs.length := by omega
            have slotI : p.slot i = accPtr ACC_MEM_LO specs i.val := by
              subst cursor
              rfl
            have slotJ : p.slot j = accPtr ACC_MEM_LO specs j.val := by
              subst cursor
              rfl
            rw [slotI, slotJ]
            exact parsed_apart validW hi hj (fresh i) (fresh j) (slotsKept.trans slotsW)
          have here : i.val < specs.length := by omega
          obtain ⟨account, length, wide⟩ := parsed_account validW here (fresh i) slotsW
          have slotAt : p.slot i = accPtr ACC_MEM_LO specs i.val := by
            subst cursor
            rfl
          rw [slotAt]
          have same : (writeWordsN k ps fs w).readU64 (accPtr ACC_MEM_LO specs i.val + ABI.accDataLenOffset) =
              w.readU64 (accPtr ACC_MEM_LO specs i.val + ABI.accDataLenOffset) := by
            refine LeanSVM.Verify.MemBytes.readU64_congr fun b bSmall => wordsN_outside _ _ _ _ _ fun t f inside => ?_
            have targetHere : (h.targets t).val < specs.length := by omega
            obtain ⟨_, targetLength, targetWide⟩ := parsed_account validW targetHere (fresh _) slotsW
            have fits : f.1.toNat + 8 ≤ (specs[(h.targets t).val]'targetHere).dataLen.toNat := by
              have := (fit t).2.2 f inside
              change f.1.toNat + 8 ≤ (bytes w _ _).size at this
              rw [bytes_size] at this
              change f.1.toNat + 8 ≤
                (w.readU64 (accPtr ACC_MEM_LO specs (h.targets t).val + ABI.accDataLenOffset)).toNat at this
              rwa [targetLength] at this
            have noWrap := validW.noWrap
            have total := accOffsetNat_add_stride_le_total targetHere
            have totalHere := accOffsetNat_add_stride_le_total here
            have targetAt := validW.accPtr_toNat (Nat.le_of_lt targetHere)
            have selfAt := validW.accPtr_toNat (Nat.le_of_lt here)
            have n88 : ABI.accDataOffset.toNat = 88 := rfl
            have n80 : ABI.accDataLenOffset.toNat = 80 := rfl
            have dataAt : (AccountView.dataPtr (p.slot (h.targets t)) + f.1).toNat =
                ACC_MEM_LO.toNat + 8 + accOffsetNat specs (h.targets t).val + 88 + f.1.toNat := by
              have slot : p.slot (h.targets t) = accPtr ACC_MEM_LO specs (h.targets t).val := by
                subst cursor
                rfl
              rw [slot]
              unfold AccountView.dataPtr
              rw [UInt64.toNat_add, UInt64.toNat_add, targetAt, n88, Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_of_lt (by omega)]
            have byteAt : (accPtr ACC_MEM_LO specs i.val + ABI.accDataLenOffset + UInt64.ofNat b).toNat =
                ACC_MEM_LO.toNat + 8 + accOffsetNat specs i.val + 80 + b := by
              rw [u64_add_ofNat_toNat_noWrap (by rw [UInt64.toNat_add, selfAt, n80, Nat.mod_eq_of_lt (by omega)]; omega),
                UInt64.toNat_add, selfAt, n80, Nat.mod_eq_of_lt (by omega)]
            subst ptrs
            have apart := header_apart here targetHere (by omega) (len := (specs[(h.targets t).val]'targetHere).dataLen.toNat)
              (off := f.1.toNat) (by omega) fits
            dsimp only
            rw [dataAt, byteAt]
            omega
          obtain ⟨low, cs, found, high, current⟩ := account
          exact ⟨low, cs, slotsKept ▸ found, high, by rw [same]; exact current⟩
        refine ⟨⟨fun cs inside => ?_, fun a inside => ?_, fun a ha b hb => ?_⟩, stackKept.trans stack⟩
        · rw [slotsKept, slotsW] at inside
          exact slot_of_valid validW cs inside
        · obtain ⟨i, -, rfl⟩ := List.mem_map.1 inside
          exact all.1 i
        · obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
          obtain ⟨j, -, rfl⟩ := List.mem_map.1 hb
          exact all.2 i j
      subst guarded
      have keptHandler : (writeWordsN k ps fs w).cpiHandler = w.cpiHandler := by
        rw [wordsN_only_mem k ps fs w]
      have step := after a new _ standing
      unfold Same at step
      rw [keptHandler] at step
      have whole := then_blind (C := C) (s := writeWordsN k ps fs w)
        (next := fun _ => (h.event a now new).emit) (act := h.after a now new p)
        (by rw [keptHandler]; exact step) (fun _ => emit_blind _)
      rw [keptHandler] at whole
      exact whole

/-- **The entry, for any form of call.** `safe` and `bounded` are the handler's own, as `TransactionHandler.ran`
takes them: its writes lie in its accounts' data, and its reads lie in the accounts. -/
theorem entry_runsSame (C : Input → Clear) {k n : Nat} {len : UInt64} {α β : Type}
    (h : UInt64 → Handler k (Fin n) len α β) (small : n < 2 ^ 64)
    (safe : ∀ now, (h now).toUpdateN.Safe) (bounded : ∀ now, (h now).toUpdateN.Bounded)
    (after : ∀ (x : Input) [GuardCode] now a slot new p, GuardedAfter (C x) (STACK_MEM_HI - 40) p ((h now).after a slot new p))
    (dupErr : UInt64) :
    RunsSameGuarded C (Handler.entry h getClockSlot dupErr) := by
  intro x s contract _ _
  obtain ⟨specs, ixLen, valid, records⟩ := contract.callerSlotsValid
  rw [contract.ptrEq] at valid records
  have slots : s.callerSlots = callerSlotsOfSpecs ACC_MEM_LO specs :=
    (congrArg SvmMeta.callerSlots contract.inputRep.2.symm).trans records
  generalize guarded : guardHandler (C x) s.cpiHandler = g
  unfold Handler.entry
  rcases parsed valid n small dupErr with fails | ⟨count, fresh, goes⟩
  · rw [fails { s with cpiHandler := g } rfl, fails s rfl]
    rfl
  rw [goes { s with cpiHandler := g } rfl, goes s rfl]
  generalize cursor : parsedCursor specs ixLen n = p
  obtain ⟨now, w, clock, stack, above⟩ := clock_run contract.modelStackStart (by decide) (by decide) (by decide)
  have kept := clock_quiet.kept clock
  have clockGuarded : getClockSlot { s with cpiHandler := g } = .ok now { w with cpiHandler := g } := by
    have run : getClockSlot { s with cpiHandler := g } = patch g s.callerSlots (getClockSlot s) :=
      clock_quiet g s.callerSlots s
    rw [run, clock, ← kept.2]
    rfl
  rw [CheckedDispatch.bind_ok clockGuarded, CheckedDispatch.bind_ok clock]
  have validW : ValidSerializedInput w ACC_MEM_LO specs ixLen := valid_above above valid
  have slotsW : w.callerSlots = callerSlotsOfSpecs ACC_MEM_LO specs := kept.2.trans slots
  have finalRun := run_runsSame (C := C x) (top := STACK_MEM_HI - 40) (g := g) (h now) (safe now) (bounded now) validW slotsW stack
    count fresh (by rw [show w.cpiHandler = s.cpiHandler from (kept.1)]; exact guarded) now
    (fun a new => by rw [cursor]; exact after x now a now new p)
  rw [cursor] at finalRun
  exact finalRun


/-- **A timed entry, for a handler whose `after` runs the same under the guard.** -/
theorem entryTimed_runsSame (C : Input → Clear) {k n : Nat} {len : UInt64} {α β : Type}
    (h : ClockNow → Handler k (Fin n) len α β) (small : n < 2 ^ 64)
    (safe : ∀ now, (h now).toUpdateN.Safe) (bounded : ∀ now, (h now).toUpdateN.Bounded)
    (after : ∀ (x : Input) [GuardCode] now a slot new p,
      GuardedAfter (C x) (STACK_MEM_HI - 40) p ((h now).after a slot new p))
    (dupErr : UInt64) :
    RunsSameGuarded C (Handler.entryTimed h getClockNow dupErr) := by
  intro x s contract _ _
  obtain ⟨specs, ixLen, valid, records⟩ := contract.callerSlotsValid
  rw [contract.ptrEq] at valid records
  have slots : s.callerSlots = callerSlotsOfSpecs ACC_MEM_LO specs :=
    (congrArg SvmMeta.callerSlots contract.inputRep.2.symm).trans records
  generalize guarded : guardHandler (C x) s.cpiHandler = g
  unfold Handler.entryTimed
  rcases parsed valid n small dupErr with fails | ⟨count, fresh, goes⟩
  · rw [fails { s with cpiHandler := g } rfl, fails s rfl]
    rfl
  rw [goes { s with cpiHandler := g } rfl, goes s rfl]
  generalize cursor : parsedCursor specs ixLen n = p
  obtain ⟨now, w, clock, stack, above⟩ := now_run contract.modelStackStart (by decide) (by decide) (by decide)
  have kept := now_quiet.kept clock
  have clockGuarded : getClockNow { s with cpiHandler := g } = .ok now { w with cpiHandler := g } := by
    have run : getClockNow { s with cpiHandler := g } = patch g s.callerSlots (getClockNow s) :=
      now_quiet g s.callerSlots s
    rw [run, clock, ← kept.2]
    rfl
  rw [CheckedDispatch.bind_ok clockGuarded, CheckedDispatch.bind_ok clock]
  have validW : ValidSerializedInput w ACC_MEM_LO specs ixLen := valid_above above valid
  have slotsW : w.callerSlots = callerSlotsOfSpecs ACC_MEM_LO specs := kept.2.trans slots
  have finalRun := run_runsSame (C := C x) (top := STACK_MEM_HI - 40) (g := g) (h now) (safe now) (bounded now) validW
    slotsW stack count fresh (by rw [show w.cpiHandler = s.cpiHandler from (kept.1)]; exact guarded) now.slot
    (fun a new => by rw [cursor]; exact after x now a now.slot new p)
  rw [cursor] at finalRun
  exact finalRun

/-- What a handler with calls of a `BoundCpiSpecExt` declares: its step is that call, or that call signed with
`signer`, or none. -/
def Declares {k n : Nat} {len : UInt64} {α β : Type} (h : Handler k (Fin n) len α β)
    (spec : BoundCpiSpecExt (Fin n) α β) (signer : Option (PdaSigner (Fin n))) : Prop :=
  ∀ a slot new p, h.after a slot new p = Pure.pure () ∨ h.after a slot new p = spec.toAfter a slot new p ∨
    ∃ with_, signer = some with_ ∧ h.after a slot new p = spec.toAfterSigned with_ a slot new p

/-- What a declared step owes wherever the stack is high enough for the call. -/
theorem declared_guarded {C : Clear} [GuardCode] (covers : ∀ m inv, Seen cpiPriv m inv → C m inv)
    {k n : Nat} {len : UInt64} {α β : Type} {h : Handler k (Fin n) len α β} {spec : BoundCpiSpecExt (Fin n) α β}
    {signer : Option (PdaSigner (Fin n))} (declared : Declares h spec signer) (sized : ∀ a slot new, Sized spec a slot new) {top : Ptr}
    (cell : top.toNat ≤ stackCell.toNat) (stack : AllocBound.frameTop callDepthCpi + need spec ≤ top.toNat)
    (a : α) (slot : UInt64) (new : β) (p : Query.Cursor (Fin n))
    (shown : SignerShown p (CallSigner.ofSeeds (spec.signer a slot new)))
    (signerShown : ∀ s, signer = some s → s.toPdaSeeds.ptrsAbove p ACC_MEM_LO) :
    GuardedAfter C top p (h.after a slot new p) := by
  intro s standing
  have ready : Ready p (spec.entries a slot new) spec.progSlot (need spec) s := by
    refine ⟨?_, ?_, standing.slots, standing.account _, fun e _ => standing.account _⟩ <;>
      rw [standing.stack] <;> omega
  rcases declared a slot new p with none | call | ⟨with_, same, call⟩
  · rw [none]
    rfl
  · rw [call]
    exact toAfter_guarded covers (sized a slot new) ready shown
  · rw [call]
    exact toAfterSigned_guarded covers (sized a slot new) ready (signerShown with_ same)

/-- One call of a declared specification, the step a handler's `after` names. -/
theorem toAfter_guardedAfter {C : Clear} [GuardCode] (covers : ∀ m inv, Seen cpiPriv m inv → C m inv)
    {n : Nat} {α β : Type} {spec : BoundCpiSpecExt (Fin n) α β} {a : α} {slot : UInt64} {new : β}
    (sized : Sized spec a slot new) {top : Ptr} (cell : top.toNat ≤ stackCell.toNat)
    (stack : AllocBound.frameTop callDepthCpi + need spec ≤ top.toNat) (p : Query.Cursor (Fin n))
    (shown : SignerShown p (CallSigner.ofSeeds (spec.signer a slot new))) :
    GuardedAfter C top p (spec.toAfter a slot new p) := by
  intro s standing
  refine toAfter_guarded covers sized ⟨?_, ?_, standing.slots, standing.account _, fun e _ => standing.account _⟩
    shown <;> rw [standing.stack] <;> omega

theorem toAfterSigned_guardedAfter {C : Clear} [GuardCode] (covers : ∀ m inv, Seen cpiPriv m inv → C m inv)
    {n : Nat} {α β : Type} {spec : BoundCpiSpecExt (Fin n) α β} {signer : PdaSigner (Fin n)} {a : α}
    {slot : UInt64} {new : β} (sized : Sized spec a slot new) {top : Ptr} (cell : top.toNat ≤ stackCell.toNat)
    (stack : AllocBound.frameTop callDepthCpi + need spec ≤ top.toNat) (p : Query.Cursor (Fin n))
    (shown : signer.toPdaSeeds.ptrsAbove p ACC_MEM_LO) :
    GuardedAfter C top p (spec.toAfterSigned signer a slot new p) := by
  intro s standing
  refine toAfterSigned_guarded covers sized
    ⟨?_, ?_, standing.slots, standing.account _, fun e _ => standing.account _⟩ shown <;>
    rw [standing.stack] <;> omega

/-- A call written out as `invokeBoundExt` over accounts `q` that are among the handler's, as a hand-written `after`
makes it: `spec` holds its numbers. `shown` may use that the key and the owner of each account lie in the input, which
seeds such as a stored bump's name. -/
theorem invoke_guardedAfter {C : Clear} [GuardCode] (covers : ∀ m inv, Seen cpiPriv m inv → C m inv)
    {n m : Nat} {target : TargetKey (Fin m)} {reserve ixReserve : UInt64} {program : Fin m} {data : IxBytes}
    {entries : BoundEntries (Fin m)} {signer : Option (CallSigner (Fin m))} {err : UInt64}
    {q : Query.Cursor (Fin m)} {p : Query.Cursor (Fin n)} (among : ∀ i, ∃ j, q.slot i = p.slot j)
    (dataAligned : ((ixReserve + 7) &&& 0xfffffffffffffff8) = ixReserve) (dataFits : data.byteLen ≤ ixReserve.toNat)
    (aligned : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve) (fits : 40 + 72 * entries.list.length ≤ reserve.toNat)
    {top : Ptr} (cell : top.toNat ≤ stackCell.toNat)
    (stack : AllocBound.frameTop callDepthCpi + (ixReserve.toNat + 160 + reserve.toNat) ≤ top.toNat)
    (shown : (∀ i, KeyShown (AccountView.keyPtr (q.slot i)) ∧ KeyShown (AccountView.ownerPtr (q.slot i))) →
      SignerShown q signer) :
    GuardedAfter C top p (invokeBoundExt target reserve ixReserve (q.slot program) data entries signer q err) := by
  intro s standing
  let spec : BoundCpiSpecExt (Fin m) Unit Unit :=
    { target := target, progSlot := program, reserve := reserve, ixReserve := ixReserve, data := fun _ _ _ => data,
      entries := fun _ _ _ => entries, err := err }
  have account : ∀ i, InputAccount s (q.slot i) := fun i => by
    obtain ⟨j, same⟩ := among i
    rw [same]
    exact standing.account j
  have ready : Ready q (spec.entries () 0 ()) spec.progSlot (need spec) s := by
    refine ⟨?_, ?_, standing.slots, account _, fun e _ => account _⟩ <;>
      rw [standing.stack]
    · omega
    · exact stack
  have body : invokeBoundExt target reserve ixReserve (q.slot program) data entries signer q err =
      (requireProgTarget (q.slot program) target q err >>= fun _ =>
        stackAlloc ixReserve >>= fun buf => data.emit buf 0
          (CallSigner.withOpt signer q fun groups count => Handler.callBody spec q () 0 () buf groups count)) := by
    unfold invokeBoundExt
    simp only [Handler.callBody, spec, invokeBody_eq_invokeSigned]
  rw [body]
  exact guarded covers (spec := spec) (p := q) (v := ()) (slot := 0) (new := ())
    ⟨rfl, dataAligned, dataFits, aligned, fits⟩ ready signer (shown fun i => (account i).keys)

/-- **Form 2, a whole entry.** Besides `safe` and `bounded`, all premises are the declaration and numbers of the
specification. -/
theorem bound_entry_runsSame (C : Input → Clear)
    (covers : ∀ x m inv, Seen cpiPriv m inv → C x m inv)
    {k n : Nat} {len : UInt64} {α β : Type} (h : UInt64 → Handler k (Fin n) len α β)
    (spec : BoundCpiSpecExt (Fin n) α β) (declared : ∀ now, Declares (h now) spec none)
    (sized : ∀ a slot new, Sized spec a slot new)
    (shown : ∀ a slot new (p : Query.Cursor (Fin n)), SignerShown p (CallSigner.ofSeeds (spec.signer a slot new)))
    (small : n < 2 ^ 64)
    (stack : AllocBound.frameTop callDepthCpi + need spec + 40 ≤ STACK_MEM_HI.toNat)
    (safe : ∀ now, (h now).toUpdateN.Safe) (bounded : ∀ now, (h now).toUpdateN.Bounded) (dupErr : UInt64) :
    RunsSameGuarded C (Handler.entry h getClockSlot dupErr) := by
  have cell : (STACK_MEM_HI - 40).toNat ≤ stackCell.toNat := by decide
  have top : (STACK_MEM_HI - 40).toNat + 40 = STACK_MEM_HI.toNat := by decide
  exact entry_runsSame C h small safe bounded
    (fun x _ now a slot new p => declared_guarded (covers x) (declared now) sized cell (by omega) a slot new p
      (shown a slot new p) (fun _ h => nomatch h)) dupErr

/-- **A timed entry whose calls are of one `BoundCpiSpecExt`.** -/
theorem bound_entryTimed_runsSame (C : Input → Clear)
    (covers : ∀ x m inv, Seen cpiPriv m inv → C x m inv)
    {k n : Nat} {len : UInt64} {α β : Type} (h : ClockNow → Handler k (Fin n) len α β)
    (spec : BoundCpiSpecExt (Fin n) α β) (declared : ∀ now, Declares (h now) spec none)
    (sized : ∀ a slot new, Sized spec a slot new)
    (shown : ∀ a slot new (p : Query.Cursor (Fin n)), SignerShown p (CallSigner.ofSeeds (spec.signer a slot new)))
    (small : n < 2 ^ 64)
    (stack : AllocBound.frameTop callDepthCpi + need spec + 40 ≤ STACK_MEM_HI.toNat)
    (safe : ∀ now, (h now).toUpdateN.Safe) (bounded : ∀ now, (h now).toUpdateN.Bounded) (dupErr : UInt64) :
    RunsSameGuarded C (Handler.entryTimed h getClockNow dupErr) := by
  have cell : (STACK_MEM_HI - 40).toNat ≤ stackCell.toNat := by decide
  have top : (STACK_MEM_HI - 40).toNat + 40 = STACK_MEM_HI.toNat := by decide
  exact entryTimed_runsSame C h small safe bounded
    (fun x _ now a slot new p => declared_guarded (covers x) (declared now) sized cell (by omega) a slot new p
      (shown a slot new p) (fun _ h => nomatch h)) dupErr

end LeanSVM.Verify.CpiSafeEntry

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CpiSafeEntry."
