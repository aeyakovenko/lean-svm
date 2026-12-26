import LeanSVM.Compiler.RuntimeHostSafety
import LeanSVM.Compiler.SpillCell

/-!
# `HostMemoryContract` for a call that reads nothing private (`lean-svm#173`), first fields

The contract compares the run of a call on two memories field by field. Every field is a function of bytes at
pointers of the decoded call, so it follows from two facts about one memory: what the program built (header, info
array, metas, data) lies outside `priv`, and every account the call names lies in the account input, which `priv`
never reaches.
-/

set_option autoImplicit false

namespace LeanSVM.Compiler.CpiContract

open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.Proofs LeanSVM.Compiler.LowerSyscallFraming
open LeanSVM.Compiler.RuntimeCpiPrivacy LeanSVM.Compiler.RuntimeHostSafety
open LeanSVM.Verify LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.ProgramRefinement

private theorem any_same {α : Type} {f g : α → Bool} (l : List α) (h : ∀ x ∈ l, f x = g x) : l.any f = l.any g := by
  induction l with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.any_cons, h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- An account of the decoded call lies in the account input, in the serialized geometry. Its length is the one the
program passes: only that the data does not wrap is asked. -/
structure Account (info : CpiAccountInfo) : Prop where
  low : ACC_MEM_LO.toNat + 72 ≤ info.lamportsPtr.toNat
  high : info.lamportsPtr.toNat + 16 + info.dataLen.toNat ≤ 2 ^ 64
  key : info.keyPtr = info.lamportsPtr - 64
  owner : info.ownerPtr = info.lamportsPtr - 32
  data : info.dataPtr = info.lamportsPtr + 16

/-- A record the runtime made of an account when it serialized it: the room to grow behind the data lies in the
input too. -/
structure Slot (cs : CpiCallerSlot) : Prop where
  account : Account cs.info
  room : cs.info.lamportsPtr.toNat + 16 + cs.info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat ≤ 2 ^ 64

/-- Recorded accounts do not overlap: all that one record's account may grow to ends before the fields of the next,
whose owner lies 32 bytes before its lamports (hence the `+ 32`). -/
def Apart (slots : List CpiCallerSlot) : Prop :=
  ∀ a ∈ slots, ∀ b ∈ slots, a.info.lamportsPtr = b.info.lamportsPtr ∨
    a.info.lamportsPtr.toNat + 16 + a.info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat + 32
      ≤ b.info.lamportsPtr.toNat ∨
    b.info.lamportsPtr.toNat + 16 + b.info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat + 32
      ≤ a.info.lamportsPtr.toNat

/-- **The records of a serialized input are apart.** -/
theorem apart_of_valid {s : SvmState} {accs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s ACC_MEM_LO accs ixLen) : Apart (callerSlotsOfSpecs ACC_MEM_LO accs) := by
  have hNoWrap := hv.noWrap
  have hAccLo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hGrow : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have hMaxInc : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have lamports : ∀ k (hk : k < accs.length), accs[k].isDup = false →
      (accPtr ACC_MEM_LO accs k + ABI.accLamportsOffset).toNat = (accPtr ACC_MEM_LO accs k).toNat + 72 := by
    intro k hk hDup
    have hL : ABI.accLamportsOffset.toNat = 72 := rfl
    have slot := hv.slotsValid k hk
    unfold ValidAccSlot at slot
    simp only [hDup, Bool.false_eq_true, ↓reduceIte] at slot
    have bound := (accStride_bounds (accs[k]'hk).dataLen slot.2.2.2.2.2.2.2.2).1
    have stride : (accs[k]'hk).stride = ((accs[k]'hk).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
      simp [SerializedAccSpec.stride, hDup]
    rw [← stride] at bound
    have := accOffsetNat_add_stride_le_total hk
    have := hv.accPtr_toNat (Nat.le_of_lt hk)
    rw [UInt64.toNat_add, hL, Nat.mod_eq_of_lt (by omega)]
  have before : ∀ i j (hi : i < accs.length) (hj : j < accs.length), i < j → accs[i].isDup = false →
      (accPtr ACC_MEM_LO accs i).toNat + 88 + accs[i].dataLen.toNat + 10240 ≤ (accPtr ACC_MEM_LO accs j).toNat := by
    intro i j hi hj lt hDup
    have slot := hv.slotsValid i hi
    unfold ValidAccSlot at slot
    simp only [hDup, Bool.false_eq_true, ↓reduceIte] at slot
    have bound := (accStride_bounds (accs[i]'hi).dataLen slot.2.2.2.2.2.2.2.2).1
    have stride : (accs[i]'hi).stride = ((accs[i]'hi).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
      simp [SerializedAccSpec.stride, hDup]
    rw [← stride] at bound
    have step := accOffsetNat_succ hi
    have mono := accOffsetNat_mono (accs := accs) (i := i + 1) (j := j) lt (Nat.le_of_lt hj)
    have := hv.accPtr_toNat (Nat.le_of_lt hi)
    have := hv.accPtr_toNat (Nat.le_of_lt hj)
    omega
  intro a ha b hb
  obtain ⟨i, hi, dupI, rfl⟩ := mem_callerSlotsOfSpecs.mp ha
  obtain ⟨j, hj, dupJ, rfl⟩ := mem_callerSlotsOfSpecs.mp hb
  simp only [callerSlotOfSpec]
  rcases Nat.lt_trichotomy i j with lt | rfl | gt
  · have := before i j hi hj lt dupI
    have := lamports i hi dupI
    have := lamports j hj dupJ
    exact .inr (.inl (by omega))
  · exact .inl rfl
  · have := before j i hj hi gt dupJ
    have := lamports i hi dupI
    have := lamports j hj dupJ
    exact .inr (.inr (by omega))

/-- **The records of a serialized input are slots.** -/
theorem slot_of_valid {s : SvmState} {accs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s ACC_MEM_LO accs ixLen) :
    ∀ cs ∈ callerSlotsOfSpecs ACC_MEM_LO accs, Slot cs := by
  intro cs member
  obtain ⟨k, hk, hDup, rfl⟩ := mem_callerSlotsOfSpecs.mp member
  have hNoWrap := hv.noWrap
  have hTot := accOffsetNat_add_stride_le_total hk
  have hPk := hv.accPtr_toNat (Nat.le_of_lt hk)
  have hAbv := hv.aboveAccLo
  have hAccLo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hSlot := hv.slotsValid k hk
  unfold ValidAccSlot at hSlot
  simp only [hDup, Bool.false_eq_true, ↓reduceIte] at hSlot
  obtain ⟨_, _, _, _, _, _, _, _, hSmall⟩ := hSlot
  obtain ⟨hB1, _⟩ := accStride_bounds (accs[k]'hk).dataLen hSmall
  have hMaxInc : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hGrow : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have hStrideNat : (accs[k]'hk).stride.toNat =
      (((accs[k]'hk).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask).toNat := by
    simp [SerializedAccSpec.stride, hDup]
  have hp88 : (accPtr ACC_MEM_LO accs k).toNat + 88 + (accs[k]'hk).dataLen.toNat + 10240 ≤ 2 ^ 64 := by omega
  have at_ : ∀ off : UInt64, off.toNat ≤ 88 →
      (accPtr ACC_MEM_LO accs k + off).toNat = (accPtr ACC_MEM_LO accs k).toNat + off.toNat := by
    intro off h
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hLam := at_ ABI.accLamportsOffset (by decide)
  have hL : ABI.accLamportsOffset.toNat = 72 := rfl
  have rel : ∀ off : UInt64, off.toNat ≤ 88 → ∀ back : UInt64, off + back = ABI.accLamportsOffset →
      accPtr ACC_MEM_LO accs k + off = accPtr ACC_MEM_LO accs k + ABI.accLamportsOffset - back := by
    intro off _ back h
    rw [← h, ← UInt64.add_assoc, UInt64.add_sub_cancel]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals simp only [callerSlotOfSpec]
  · omega
  · omega
  · exact rel ABI.accKeyOffset (by decide) 64 rfl
  · exact rel ABI.accOwnerOffset (by decide) 32 rfl
  · rw [UInt64.add_assoc]; rfl
  · omega

/-- What the decoded call points to is outside `priv`, and the accounts it names lie in the account input. The call's
    header and its info array are not here: their addresses are arguments, and the static check has them. It says nothing
about the signer seeds, because a call with seeds is refused. -/
structure _root_.LeanSVM.Compiler.CpiSafe.Seen (priv : Ptr → Prop) (m : UInt64 → UInt8) (inv : CpiInvocation) : Prop where
  program : SpanVis priv inv.progKeyPtr 32
  data : SpanVis priv inv.dataPtr inv.dataLen.toNat
  metas : SpanVis priv inv.metasPtr (inv.metasLen.toNat * 16)
  metaKeys : ∀ k ∈ decodeCpiMetas m inv.metasPtr inv.metasLen.toNat, SpanVis priv k.pubkeyPtr 32
  infos : ∀ i ∈ inv.infos, Account i
  recorded : ∀ i ∈ inv.infos, ∃ cs, cpiSlotAt inv.callerSlots i.lamportsPtr = some cs
  slots : ∀ cs ∈ inv.callerSlots, Slot cs
  apart : Apart inv.callerSlots

/-- A call that is clear of a region is clear of every part of it. -/
theorem _root_.LeanSVM.Compiler.CpiSafe.Seen.mono {priv part : Ptr → Prop} (sub : ∀ a, part a → priv a) {m : UInt64 → UInt8} {inv : CpiInvocation}
    (seen : LeanSVM.Compiler.CpiSafe.Seen priv m inv) :
    LeanSVM.Compiler.CpiSafe.Seen part m inv := by
  have vis : ∀ {p n}, SpanVis priv p n → SpanVis part p n := fun h off lt no => h off lt (sub _ no)
  exact { seen with
    program := vis seen.program
    data := vis seen.data
    metas := vis seen.metas
    metaKeys := fun k hk => vis (seen.metaKeys k hk) }

/-- What the program built lies outside `priv`, and the accounts lie in the input. One memory. -/
structure CallSeen (priv : Ptr → Prop) (env : SvmMeta) (a : Args) (m : Memory) : Prop where
  header : SpanVis priv a.1 40
  infoArray : SpanVis priv a.2.1 (56 * a.2.2.1.toNat)
  unsigned : a.2.2.2.2 = 0
  program : SpanVis priv (invocation m env a).progKeyPtr 32
  data : SpanVis priv (invocation m env a).dataPtr (invocation m env a).dataLen.toNat
  metas : SpanVis priv (invocation m env a).metasPtr ((invocation m env a).metasLen.toNat * 16)
  metaKeys : ∀ k ∈ decodeCpiMetas m (invocation m env a).metasPtr (invocation m env a).metasLen.toNat,
    SpanVis priv k.pubkeyPtr 32
  infos : ∀ i ∈ (invocation m env a).infos, Account i
  /-- Every account passed is one the runtime recorded. -/
  recorded : ∀ i ∈ (invocation m env a).infos, ∃ cs, cpiSlotAt (invocation m env a).callerSlots i.lamportsPtr = some cs
  slots : ∀ cs ∈ (invocation m env a).callerSlots, Slot cs
  apart : Apart (invocation m env a).callerSlots

variable {priv : Ptr → Prop}

/-- Memories that agree outside `priv` agree on the account input. -/
theorem above_agree {m₁ m₂ : Memory} (low : ∀ a, priv a → a.toNat < ACC_MEM_LO.toNat)
    (agree : MemAgreeOutside priv m₁ m₂) : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → m₁ x = m₂ x :=
  fun x h => agree x fun hx => by have := low x hx; omega

/-- A span that starts in the account input and does not wrap is not private. -/
theorem input_span (low : ∀ a, priv a → a.toNat < ACC_MEM_LO.toNat) {p : UInt64} {n : Nat}
    (lo : ACC_MEM_LO.toNat ≤ p.toNat) (hi : p.toNat + n ≤ 2 ^ 64) : SpanVis priv p n := by
  intro off h hp
  have eq : (p + UInt64.ofNat off).toNat = p.toNat + off := by
    have : (UInt64.ofNat off).toNat = off := Nat.mod_eq_of_lt (by omega)
    rw [UInt64.toNat_add, this, Nat.mod_eq_of_lt (by omega)]
  have := low _ hp
  omega

/-- The spans of an account that the call reads are not private. -/
theorem account_spans (low : ∀ a, priv a → a.toNat < ACC_MEM_LO.toNat) {i : CpiAccountInfo} (h : Account i) :
    SpanVis priv i.keyPtr 32 ∧ SpanVis priv i.ownerPtr 32 ∧ SpanVis priv i.lamportsPtr 16 ∧
      SpanVis priv i.dataPtr i.dataLen.toNat ∧ SpanVis priv (i.lamportsPtr - 72) 8 := by
  obtain ⟨lo, hi, k, o, d⟩ := h
  have acc : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have sub : ∀ c : UInt64, c.toNat ≤ 72 → (i.lamportsPtr - c).toNat = i.lamportsPtr.toNat - c.toNat :=
    fun c hc => UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega))
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h72 : (72 : UInt64).toNat = 72 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have data : SpanVis priv i.dataPtr i.dataLen.toNat := by
    by_cases empty : i.dataLen.toNat = 0
    · rw [empty]
      exact fun off h => absurd h (Nat.not_lt_zero _)
    have dat : i.dataPtr.toNat = i.lamportsPtr.toNat + 16 := by
      rw [d, UInt64.toNat_add, h16, Nat.mod_eq_of_lt (by omega)]
    exact input_span low (by omega) (by omega)
  have := i.lamportsPtr.toNat_lt
  refine ⟨?_, ?_, input_span low (by omega) (by omega), data, ?_⟩
  · rw [k]
    exact input_span low (by rw [sub 64 (by omega), h64]; omega) (by rw [sub 64 (by omega), h64]; omega)
  · rw [o]
    exact input_span low (by rw [sub 32 (by omega), h32]; omega) (by rw [sub 32 (by omega), h32]; omega)
  · exact input_span low (by rw [sub 72 (by omega), h72]; omega) (by rw [sub 72 (by omega), h72]; omega)

/-! ## The short fields -/

theorem decodeInfos_agree {m₁ m₂ : Memory} (agree : MemAgreeOutside priv m₁ m₂) (p : UInt64) (n : Nat)
    (seen : SpanVis priv p (56 * n)) : decodeCpiInfos m₁ p n = decodeCpiInfos m₂ p n := by
  induction n generalizing p with
  | zero => rfl
  | succ k ih =>
    have word : ∀ off : UInt64, off.toNat + 8 ≤ 56 → memReadU64 m₁ (p + off) = memReadU64 m₂ (p + off) :=
      fun off h => eqU64 agree (vsh off 8 seen (by omega))
    have byte : ∀ off : UInt64, off.toNat < 56 → m₁ (p + off) = m₂ (p + off) :=
      fun off h => eqAt off agree seen (by omega)
    have first : memReadU64 m₁ p = memReadU64 m₂ p := eqU64 agree (vsh0 8 seen (by omega))
    have rest := ih (p + 56) (vsh 56 (56 * k) seen (by
      have : (56 : UInt64).toNat = 56 := rfl
      omega))
    simp only [decodeCpiInfos, first, word 8 (by decide), word 16 (by decide), word 24 (by decide),
      word 32 (by decide), byte 48 (by decide), byte 49 (by decide), rest]

/-- **`invEq`**: both memories decode the same call. -/
theorem invocation_agree {env : SvmMeta} {a : Args} {m₁ m₂ : Memory} (header : SpanVis priv a.1 40)
    (infoArray : SpanVis priv a.2.1 (56 * a.2.2.1.toNat))
    (agree : MemAgreeOutside priv m₁ m₂) : invocation m₁ env a = invocation m₂ env a := by
  have word : ∀ off : UInt64, off.toNat + 8 ≤ 40 → memReadU64 m₁ (a.1 + off) = memReadU64 m₂ (a.1 + off) :=
    fun off h => eqU64 agree (vsh off 8 header (by omega))
  have first : memReadU64 m₁ a.1 = memReadU64 m₂ a.1 := eqU64 agree (vsh0 8 header (by omega))
  simp only [invocation, decodeCpiInvocation, first, word 8 (by decide), word 16 (by decide),
    word 24 (by decide), word 32 (by decide), decodeInfos_agree agree a.2.1 _ infoArray]

/-- **`inputsVisible`**. -/
theorem inputs_visible {env : SvmMeta} {a : Args} {m₁ m₂ : Memory} (low : ∀ a, priv a → a.toNat < ACC_MEM_LO.toNat)
    (seen : CallSeen priv env a m₁) (agree : MemAgreeOutside priv m₁ m₂) :
    CpiInputsVisible priv m₁ m₂ (invocation m₁ env a) := by
  have metas := eqDecodeCpiMetas agree seen.metas
  have none : (invocation m₁ env a).seedsLen = 0 := seen.unsigned
  have signed : ∀ (idx : Nat) (info : CpiAccountInfo), SpanVis priv info.keyPtr 32 →
      SpanVis priv (info.lamportsPtr - 72) 8 →
      cpiCalleeIsSigner m₁ (invocation m₁ env a) idx info = cpiCalleeIsSigner m₂ (invocation m₁ env a) idx info ∧
      cpiCalleeIsWritable m₁ (invocation m₁ env a) idx info = cpiCalleeIsWritable m₂ (invocation m₁ env a) idx info := by
    intro idx info keySpan flags
    have header : ∀ off : UInt64, off.toNat < 8 → m₁ (info.lamportsPtr - 72 + off) = m₂ (info.lamportsPtr - 72 + off) :=
      fun off h => eqAt off agree flags h
    have privileges : cpiCallerPrivileges (invocation m₁ env a).callerSlotPrivileges m₁ info =
        cpiCallerPrivileges (invocation m₁ env a).callerSlotPrivileges m₂ info := by
      have at1 : info.lamportsPtr - 71 = info.lamportsPtr - 72 + 1 := by
        rw [UInt64.sub_eq_add_neg, UInt64.sub_eq_add_neg, UInt64.add_assoc]; rfl
      have at2 : info.lamportsPtr - 70 = info.lamportsPtr - 72 + 2 := by
        rw [UInt64.sub_eq_add_neg, UInt64.sub_eq_add_neg, UInt64.add_assoc]; rfl
      unfold cpiCallerPrivileges
      rw [at1, at2, header 1 (by decide), header 2 (by decide)]
    have keyEq : ∀ k ∈ decodeCpiMetas m₁ (invocation m₁ env a).metasPtr (invocation m₁ env a).metasLen.toNat,
        memEq32 m₁ info.keyPtr k.pubkeyPtr = memEq32 m₂ info.keyPtr k.pubkeyPtr :=
      fun k hk => eq32 agree keySpan (seen.metaKeys k hk)
    have seeds : ∀ m : Memory, cpiSignedBySeeds m (invocation m₁ env a).callerProgramId info.keyPtr
        (invocation m₁ env a).seedsPtr (invocation m₁ env a).seedsLen = false := fun m => by
      unfold cpiSignedBySeeds
      simp [none]
    constructor
    · unfold cpiCalleeIsSigner
      split
      · rfl
      dsimp only
      rw [privileges, seeds m₁, seeds m₂, ← metas]
      split
      case h_2 => rfl
      case h_1 k hk =>
        have inside := List.mem_of_getElem? hk
        rw [keyEq k inside]
        refine congrArg _ (any_same _ fun k' hk' => ?_)
        rw [keyEq k' hk']
    · unfold cpiCalleeIsWritable
      rw [privileges]
      split
      · rfl
      dsimp only
      rw [← metas]
      split
      case h_2 => rfl
      case h_1 k hk =>
        rw [keyEq k (List.mem_of_getElem? hk)]
        refine congrArg _ (any_same _ fun k' hk' => ?_)
        rw [keyEq k' hk']
  refine ⟨seen.program, seen.data, seen.metas, seen.metaKeys, fun idx info h => ?_, fun cs h => ?_⟩
  · have acc := seen.infos info h
    have spans := account_spans low acc
    have flags := signed idx info spans.1 spans.2.2.2.2
    exact ⟨flags.1, flags.2, spans.1, spans.2.1, vsh0 8 spans.2.2.1 (by omega), spans.2.2.2.1⟩
  · have acc := seen.slots cs h
    have spans := account_spans low acc.account
    exact ⟨spans.1, fun _ idx => ⟨fun k hk =>
      signed idx { cs.info with keyPtr := k.pubkeyPtr } (seen.metaKeys k hk) spans.2.2.2.2,
      spans.2.1, vsh0 8 spans.2.2.1 (by omega), spans.2.2.2.1⟩⟩

/-! ## The hard fields -/

/-- **`windowsDisjoint`** (one of the two hard ones): a write window of an account in the input, whose info record
    is outside `priv`, contains no private byte, if the window's data does not wrap. -/

theorem window_misses (low : ∀ a, priv a → a.toNat < ACC_MEM_LO.toNat) (w : CpiWriteWindow)
    (lo : ACC_MEM_LO.toNat + 72 ≤ w.lamportsPtr.toNat)
    (hi : w.lamportsPtr.toNat + 16 + w.maxLen.toNat ≤ 2 ^ 64)
    (owner : w.ownerPtr = w.lamportsPtr - 32) (data : w.dataPtr = w.lamportsPtr + 16)
    (record : SpanVis priv w.infoPtr 56) :
    ∀ addr, priv addr → w.contains addr = false := by
  intro addr private'
  have below := low addr private'
  have acc : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have miss : ∀ (p : UInt64) (n : UInt64), ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + n.toNat ≤ 2 ^ 64 →
      ¬ addr - p < n := by
    intro p n plo phi inside
    have lt := UInt64.lt_iff_toNat_lt.1 inside
    have wrap : (addr - p).toNat = addr.toNat + 2 ^ 64 - p.toNat := by
      rw [UInt64.toNat_sub]
      have := p.toNat_lt
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    omega
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have ownerNat : w.ownerPtr.toNat = w.lamportsPtr.toNat - 32 := by
    rw [owner, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), h32]
  have := w.lamportsPtr.toNat_lt
  have slotNat : (w.lamportsPtr + 8).toNat = w.lamportsPtr.toNat + 8 := by
    rw [UInt64.toNat_add, h8, Nat.mod_eq_of_lt (by omega)]
  have info : ¬ addr - (w.infoPtr + 16) < 8 := by
    intro inside
    have lt := UInt64.lt_iff_toNat_lt.1 inside
    have at_ : addr = w.infoPtr + UInt64.ofNat (16 + (addr - (w.infoPtr + 16)).toNat) := by
      rw [UInt64.ofNat_add, UInt64.ofNat_toNat, ← UInt64.add_assoc,
        show UInt64.ofNat 16 = 16 from rfl]
      rw [UInt64.add_comm, UInt64.sub_add_cancel]
    exact record _ (by rw [h8] at lt; omega) (at_ ▸ private')
  have a := miss w.lamportsPtr 8 (by omega) (by rw [h8]; omega)
  have b := miss w.ownerPtr 32 (by omega) (by rw [h32]; omega)
  have c := miss (w.lamportsPtr + 8) 8 (by omega) (by rw [h8]; omega)
  have d : ¬ addr - w.dataPtr < w.maxLen := by
    by_cases empty : w.maxLen.toNat = 0
    · intro inside
      have := UInt64.lt_iff_toNat_lt.1 inside
      omega
    have dataNat : w.dataPtr.toNat = w.lamportsPtr.toNat + 16 := by
      rw [data, UInt64.toNat_add, h16, Nat.mod_eq_of_lt (by omega)]
    exact miss w.dataPtr w.maxLen (by omega) (by omega)
  simp only [CpiWriteWindow.contains, a, b, c, d, info, decide_false, Bool.or_false, Bool.and_false]

/-- The length written back is at most a bound that the old length and the new one keep. -/
private theorem writeback_le {old new : UInt64} {bound : Nat} (kept : old.toNat ≤ bound)
    (grown : new ≤ old ∨ new.toNat ≤ bound) (noWrap : bound + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64) :
    (cpiWritebackDataLen old new).toNat ≤ bound := by
  have capped : (cpiCappedDataLen old new).toNat ≤ bound := by
    unfold cpiCappedDataLen
    split
    case isFalse => exact kept
    case isTrue more =>
      have le : new.toNat ≤ bound := by
        rcases grown with no | le
        · exact absurd more (UInt64.not_lt.2 no)
        · exact le
      split
      case isTrue => exact le
      case isFalse over =>
        have lt := UInt64.lt_iff_toNat_lt.1 (UInt64.not_le.1 over)
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)] at lt ⊢
        omega
  unfold cpiWritebackDataLen
  split
  · exact capped
  · next over => exact Nat.le_trans (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.1 (UInt64.not_le.1 over))) capped

/-- The window of an account the runtime recorded, in a call whose length checks passed, ends in the input. -/
theorem window_in_input {m p : Memory} {inv : CpiInvocation} {i : CpiAccountInfo} {cs : CpiCallerSlot}
    (acc : Account i) (slot : cpiSlotAt inv.callerSlots i.lamportsPtr = some cs) (found : Slot cs)
    (checked : cpiDataLensValid m p inv (cpiActiveInfos m inv) = true) (active : i ∈ cpiActiveInfos m inv)
    (write : cpiMetaAllowsWrite m inv i = true) :
    i.lamportsPtr.toNat + 16 + (cpiWritebackDataLen i.dataLen (memReadU64 p (i.infoPtr + 16))).toNat ≤ 2 ^ 64 := by
  have one := List.all_eq_true.1 checked i active
  simp only [slot, write, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at one
  obtain ⟨⟨_, kept⟩, rest⟩ := one
  have grown : cpiGrowthOk inv i (memReadU64 p (i.infoPtr + 16)) = true := by
    cases h : cpiGrowthOk inv i (memReadU64 p (i.infoPtr + 16))
    · rw [h] at rest
      simp at rest
    · rfl
  unfold cpiGrowthOk at grown
  rw [slot, Bool.or_eq_true, decide_eq_true_eq] at grown
  simp only [decide_eq_true_eq] at grown
  have same : cs.info.lamportsPtr = i.lamportsPtr := by
    have := List.find?_some slot
    simpa using this
  have room := found.room
  rw [same] at room
  have low := acc.low
  have accLo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have inc : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have := writeback_le (bound := cs.info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat) kept grown (by omega)
  omega

private theorem filterMap_same {α β : Type} {f g : α → Option β} (l : List α) (h : ∀ x ∈ l, f x = g x) :
    l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.filterMap_cons, h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

private theorem all_same {α : Type} {f g : α → Bool} (l : List α) (h : ∀ x ∈ l, f x = g x) : l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.all_cons, h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

private theorem find_same {α : Type} {f g : α → Bool} (l : List α) (h : ∀ x ∈ l, f x = g x) :
    l.find? f = l.find? g := by
  induction l with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.find?_cons, h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

private theorem flags_agree {m₁ m₂ : Memory} (agree : MemAgreeOutside priv m₁ m₂) (p : UInt64) (n : Nat)
    (seen : SpanVis priv p (n * 16)) : cpiMetaFlagsValid m₁ p n = cpiMetaFlagsValid m₂ p n := by
  induction n generalizing p with
  | zero => rfl
  | succ k ih =>
    have rest := ih (p + 16) (vsh 16 (k * 16) seen (by
      have : (16 : UInt64).toNat = 16 := rfl
      omega))
    have a : m₁ (p + 8) = m₂ (p + 8) := eqAt 8 agree seen (by
      have : (8 : UInt64).toNat = 8 := rfl
      omega)
    have b : m₁ (p + 9) = m₂ (p + 9) := eqAt 9 agree seen (by
      have : (9 : UInt64).toNat = 9 := rfl
      omega)
    simp only [cpiMetaFlagsValid, a, b, rest]

/-- The facts about the two memories that every remaining field uses. -/
private theorem privileges_agree (low : ∀ a, priv a → a.toNat < ACC_MEM_LO.toNat) {m₁ m₂ : Memory}
    (agree : MemAgreeOutside priv m₁ m₂) (slots : UInt64 → Option (Bool × Bool)) {info : CpiAccountInfo}
    (acc : Account info) : cpiCallerPrivileges slots m₁ info = cpiCallerPrivileges slots m₂ info := by
  have at1 : info.lamportsPtr - 71 = info.lamportsPtr - 72 + 1 := by
    rw [UInt64.sub_eq_add_neg, UInt64.sub_eq_add_neg, UInt64.add_assoc]; rfl
  have at2 : info.lamportsPtr - 70 = info.lamportsPtr - 72 + 2 := by
    rw [UInt64.sub_eq_add_neg, UInt64.sub_eq_add_neg, UInt64.add_assoc]; rfl
  have header := (account_spans low acc).2.2.2.2
  unfold cpiCallerPrivileges
  rw [at1, at2, eqAt 1 agree header (by decide), eqAt 2 agree header (by decide)]

section Fields

variable {env : SvmMeta} {a : Args} {m₁ m₂ : Memory} (low : ∀ a, priv a → a.toNat < ACC_MEM_LO.toNat)
  (seen : CallSeen priv env a m₁) (agree : MemAgreeOutside priv m₁ m₂)

include low seen agree

/-- **`privValidEq`**. -/
theorem privileges_valid_agree :
    cpiPrivilegesValid m₁ (invocation m₁ env a) = cpiPrivilegesValid m₂ (invocation m₁ env a) := by
  have metas := eqDecodeCpiMetas agree seen.metas
  have none : (invocation m₁ env a).seedsLen = 0 := seen.unsigned
  unfold cpiPrivilegesValid cpiSignerSeedsValid
  simp only [none, beq_self_eq_true, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
  split
  · rfl
  split
  · rfl
  rw [flags_agree agree _ _ seen.metas, metas]
  split
  · rfl
  refine all_same _ fun k hk => ?_
  have key := seen.metaKeys k (metas ▸ hk)
  have found : (invocation m₁ env a).infos.find? (fun i => memEq32 m₁ i.keyPtr k.pubkeyPtr) =
      (invocation m₁ env a).infos.find? (fun i => memEq32 m₂ i.keyPtr k.pubkeyPtr) :=
    find_same _ fun i hi => eq32 agree (account_spans low (seen.infos i hi)).1 key
  have looked : cpiCallerSlotLookup m₁ (invocation m₁ env a) k.pubkeyPtr =
      cpiCallerSlotLookup m₂ (invocation m₁ env a) k.pubkeyPtr := by
    unfold cpiCallerSlotLookup
    rw [eqReadBytes agree key]
  have seeds : ∀ (m : Memory) (p : UInt64), cpiSignedBySeeds m (invocation m₁ env a).callerProgramId p
      (invocation m₁ env a).seedsPtr 0 = false := fun m p => by
    unfold cpiSignedBySeeds
    simp
  split
  · rw [found]
    cases h : (invocation m₁ env a).infos.find? (fun i => memEq32 m₂ i.keyPtr k.pubkeyPtr) with
    | none => rfl
    | some i => simp only [privileges_agree low agree _ (seen.infos i (List.mem_of_find?_eq_some h)), seeds]
  · rw [← looked]
    cases h : cpiCallerSlotLookup m₁ (invocation m₁ env a) k.pubkeyPtr with
    | none => rfl
    | some cs =>
      simp only [found, privileges_agree low agree _ (seen.slots cs (List.mem_of_find?_eq_some h)).account, seeds]

private theorem active_agree :
    cpiActiveInfos m₁ (invocation m₁ env a) = cpiActiveInfos m₂ (invocation m₁ env a) :=
  eqActiveInfos agree (inputs_visible low seen agree)

omit low agree in
private theorem active_account {i : CpiAccountInfo} (h : i ∈ cpiActiveInfos m₁ (invocation m₁ env a)) :
    Account i := seen.infos i (cpiActiveInfos_mem h)

/-- **`infosValidEq`**. -/
theorem infos_valid_agree :
    cpiAccountInfosValid m₁ (invocation m₁ env a) = cpiAccountInfosValid m₂ (invocation m₁ env a) := by
  have keyed : (cpiActiveInfos m₂ (invocation m₁ env a)).all (cpiInfoKeyed m₁ (invocation m₁ env a)) =
      (cpiActiveInfos m₂ (invocation m₁ env a)).all (cpiInfoKeyed m₂ (invocation m₁ env a)) := by
    refine all_same _ fun i hi => ?_
    have acc := active_account seen (active_agree low seen agree ▸ hi)
    unfold cpiInfoKeyed
    rw [eqReadBytes agree (account_spans low acc).1]
  simp only [cpiAccountInfosValid, active_agree low seen agree, keyed]

private theorem allows_agree {i : CpiAccountInfo} (acc : Account i) :
    cpiMetaAllowsWrite m₁ (invocation m₁ env a) i = cpiMetaAllowsWrite m₂ (invocation m₁ env a) i := by
  have metas := eqDecodeCpiMetas agree seen.metas
  unfold cpiMetaAllowsWrite
  rw [privileges_agree low agree _ acc]
  split
  · rfl
  rw [← metas]
  exact any_same _ fun k hk => by rw [eq32 agree (account_spans low acc).1 (seen.metaKeys k hk)]

private theorem owned_agree {i : CpiAccountInfo} (acc : Account i) :
    memEq32 m₁ i.ownerPtr (invocation m₁ env a).progKeyPtr =
      memEq32 m₂ i.ownerPtr (invocation m₁ env a).progKeyPtr :=
  eq32 agree (account_spans low acc).2.1 seen.program

/-- **`balancedEq`**, for any two proposals of the handler that agree outside `priv`. -/
theorem balanced_agree {p₁ p₂ : Memory} (props : MemAgreeOutside priv p₁ p₂) :
    cpiLamportsBalanced m₁ p₁ (invocation m₁ env a) = cpiLamportsBalanced m₂ p₂ (invocation m₁ env a) := by
  have sum : ∀ (n₁ n₂ : Memory), MemAgreeOutside priv n₁ n₂ → ∀ l : List CpiAccountInfo, (∀ i ∈ l, Account i) →
      cpiLamportsSumDedup m₁ p₁ (invocation m₁ env a) n₁ l =
        cpiLamportsSumDedup m₂ p₂ (invocation m₁ env a) n₂ l := by
    intro n₁ n₂ hn l
    induction l with
    | nil => exact fun _ => rfl
    | cons i rest ih =>
      intro all
      have acc := all i List.mem_cons_self
      have others := fun j hj => all j (List.mem_cons_of_mem _ hj)
      have dup : rest.any (fun j => cpiMetaAllowsWrite m₁ (invocation m₁ env a) j && j.lamportsPtr == i.lamportsPtr) =
          rest.any (fun j => cpiMetaAllowsWrite m₂ (invocation m₁ env a) j && j.lamportsPtr == i.lamportsPtr) :=
        any_same _ fun j hj => by rw [allows_agree low seen agree (others j hj)]
      have word : memReadU64 n₁ i.lamportsPtr = memReadU64 n₂ i.lamportsPtr :=
        eqU64 hn (vsh0 8 (account_spans low acc).2.2.1 (by omega))
      simp only [cpiLamportsSumDedup, allows_agree low seen agree acc, dup, word, ih others]
  unfold cpiLamportsBalanced
  rw [← active_agree low seen agree]
  dsimp only
  rw [sum m₁ m₂ agree _ fun i h => active_account seen h,
    sum p₁ p₂ props _ fun i h => active_account seen h]

private theorem lengths_agree {p₁ p₂ : Memory} (props : MemAgreeOutside priv p₁ p₂)
    (records : ∀ i ∈ (invocation m₁ env a).infos, SpanVis priv i.infoPtr 56) {i : CpiAccountInfo}
    (h : i ∈ (invocation m₁ env a).infos) :
    memReadU64 m₁ (i.lamportsPtr + 8) = memReadU64 m₂ (i.lamportsPtr + 8) ∧
    memReadU64 p₁ (i.lamportsPtr + 8) = memReadU64 p₂ (i.lamportsPtr + 8) ∧
    memReadU64 p₁ (i.infoPtr + 16) = memReadU64 p₂ (i.infoPtr + 16) := by
  have slot : SpanVis priv (i.lamportsPtr + 8) 8 :=
    vsh 8 8 (account_spans low (seen.infos i h)).2.2.1
  exact ⟨eqU64 agree slot, eqU64 props slot, eqU64 props (vsh 16 8 (records i h))⟩

/-- **`dataLensEq`**. -/
theorem data_lengths_agree {p₁ p₂ : Memory} (props : MemAgreeOutside priv p₁ p₂)
    (records : ∀ i ∈ (invocation m₁ env a).infos, SpanVis priv i.infoPtr 56) :
    cpiDataLensValid m₁ p₁ (invocation m₁ env a) (cpiActiveInfos m₁ (invocation m₁ env a)) =
      cpiDataLensValid m₂ p₂ (invocation m₁ env a) (cpiActiveInfos m₂ (invocation m₁ env a)) := by
  rw [← active_agree low seen agree]
  unfold cpiDataLensValid
  refine all_same _ fun i h => ?_
  have acc := active_account seen h
  obtain ⟨old, slot, record⟩ := lengths_agree low seen agree props records (cpiActiveInfos_mem h)
  simp only [old, slot, record, allows_agree low seen agree acc, owned_agree low seen agree acc]

/-- **`dataIncEq`**. -/
theorem data_increase_agree {p₁ p₂ : Memory} (props : MemAgreeOutside priv p₁ p₂)
    (records : ∀ i ∈ (invocation m₁ env a).infos, SpanVis priv i.infoPtr 56) :
    cpiTotalDataIncrease m₁ p₁ (invocation m₁ env a) (cpiActiveInfos m₁ (invocation m₁ env a)) =
      cpiTotalDataIncrease m₂ p₂ (invocation m₁ env a) (cpiActiveInfos m₂ (invocation m₁ env a)) := by
  rw [← active_agree low seen agree]
  have all : ∀ l : List CpiAccountInfo, (∀ i ∈ l, i ∈ (invocation m₁ env a).infos) →
      cpiTotalDataIncrease m₁ p₁ (invocation m₁ env a) l = cpiTotalDataIncrease m₂ p₂ (invocation m₁ env a) l := by
    intro l
    induction l with
    | nil => exact fun _ => rfl
    | cons i rest ih =>
      intro inside
      have h := inside i List.mem_cons_self
      have record := (lengths_agree low seen agree props records h).2.2
      simp only [cpiTotalDataIncrease, record, allows_agree low seen agree (seen.infos i h),
        owned_agree low seen agree (seen.infos i h), ih fun j hj => inside j (List.mem_cons_of_mem _ hj)]
  exact all _ fun i h => cpiActiveInfos_mem h

/-- **`windowsEq`**. -/
theorem windows_agree {p₁ p₂ : Memory} (props : MemAgreeOutside priv p₁ p₂)
    (records : ∀ i ∈ (invocation m₁ env a).infos, SpanVis priv i.infoPtr 56) :
    cpiWindows m₁ p₁ env (invocation m₁ env a) = cpiWindows m₂ p₂ env (invocation m₁ env a) := by
  have mode : cpiModeOf (SvmState.ofMemMeta m₁ env) (invocation m₁ env a) =
      cpiModeOf (SvmState.ofMemMeta m₂ env) (invocation m₁ env a) := by
    have key : memReadBytes m₁ (invocation m₁ env a).progKeyPtr 32 =
        memReadBytes m₂ (invocation m₁ env a).progKeyPtr 32 := eqReadBytes agree seen.program
    change (if env.linkedCalleeProgs.contains (memReadBytes m₁ _ 32) then _ else _) =
      (if env.linkedCalleeProgs.contains (memReadBytes m₂ _ 32) then _ else _)
    rw [key]
  unfold cpiWindows
  rw [← active_agree low seen agree, ← mode]
  refine filterMap_same _ fun i h => ?_
  have acc := active_account seen h
  have record := (lengths_agree low seen agree props records (cpiActiveInfos_mem h)).2.2
  simp only [cpiWriteWindowOf, allows_agree low seen agree acc, owned_agree low seen agree acc, record]

/-- **`returnedEq`**, the second hard one, for lengths after the call that stay in the input. The record reads each
account's data with the length in its slot after the call, so a length near `2 ^ 64` reads around into private
addresses. `lengths_fit` gives the premise. -/
theorem returned_agree {n₁ n₂ : Memory} (committed : MemAgreeOutside priv n₁ n₂)
    (short : ∀ i ∈ cpiActiveInfos m₁ (invocation m₁ env a),
      i.lamportsPtr.toNat + 16 + (memReadU64 n₁ (i.lamportsPtr + 8)).toNat ≤ 2 ^ 64) :
    (cpiActiveInfos m₁ (invocation m₁ env a)).map (cpiSnapshotLeft n₁) =
      (cpiActiveInfos m₂ (invocation m₁ env a)).map (cpiSnapshotLeft n₂) := by
  rw [← active_agree low seen agree]
  refine List.map_congr_left fun i h => ?_
  have acc := active_account seen h
  have spans := account_spans low acc
  have len : memReadU64 n₁ (i.lamportsPtr + 8) = memReadU64 n₂ (i.lamportsPtr + 8) :=
    eqU64 committed (vsh 8 8 spans.2.2.1)
  have fits := short i h
  have data : SpanVis priv i.dataPtr (memReadU64 n₁ (i.lamportsPtr + 8)).toNat := by
    by_cases empty : (memReadU64 n₁ (i.lamportsPtr + 8)).toNat = 0
    · rw [empty]
      exact fun off h => absurd h (Nat.not_lt_zero _)
    have dat : i.dataPtr.toNat = i.lamportsPtr.toNat + 16 := by
      have h16 : (16 : UInt64).toNat = 16 := rfl
      rw [acc.data, UInt64.toNat_add, h16, Nat.mod_eq_of_lt (by omega)]
    have := acc.low
    exact input_span low (by omega) (by omega)
  simp only [cpiSnapshotLeft, cpiSnapshot, ← len, eqReadBytes committed spans.1,
    eqReadBytes committed spans.2.1, eqReadBytes committed data,
    eqU64 committed (vsh0 8 spans.2.2.1 (by omega))]

end Fields

/-! ## The lengths after a call -/

private theorem sameCells {slots : List CpiCallerSlot} {p : UInt64} {x y : CpiCallerSlot}
    (first : cpiSlotAt slots p = some x) (second : cpiSlotAt slots p = some y) : x = y :=
  Option.some.inj (first.symm.trans second)

/-- **After a call whose length checks passed, the data of each account ends in the address space.** The length in its
slot is the one it had, or one the call wrote there for a record of the same account. The info array lies below the
input, so writing the lengths back to it changes no account. -/
theorem lengths_fit {env : SvmMeta} {a : Args} {m p : Memory}
    (infos : ∀ i ∈ (invocation m env a).infos, Account i)
    (recorded : ∀ i ∈ (invocation m env a).infos, ∃ cs,
      cpiSlotAt (invocation m env a).callerSlots i.lamportsPtr = some cs)
    (slots : ∀ cs ∈ (invocation m env a).callerSlots, Slot cs)
    (apart : Apart (invocation m env a).callerSlots)
    (below : a.2.2.1.toNat = 0 ∨ a.2.1.toNat + 56 * a.2.2.1.toNat ≤ ACC_MEM_LO.toNat)
    (checked : cpiDataLensValid m p (invocation m env a) (cpiActiveInfos m (invocation m env a)) = true) :
    ∀ i ∈ cpiActiveInfos m (invocation m env a),
      i.lamportsPtr.toNat + 16 + (memReadU64 (cpiMemory m p env (invocation m env a)) (i.lamportsPtr + 8)).toNat
        ≤ 2 ^ 64 := by
  intro i active
  have accLo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have inc : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have acc := infos i (cpiActiveInfos_mem active)
  obtain ⟨cs, slot⟩ := recorded i (cpiActiveInfos_mem active)
  have member := List.mem_of_find?_eq_some slot
  have found := slots cs member
  have same : cs.info.lamportsPtr = i.lamportsPtr := by
    have := List.find?_some slot
    simpa using this
  have room := found.room
  have iLo := acc.low
  have iHi := acc.high
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have word : (i.lamportsPtr + 8).toNat = i.lamportsPtr.toNat + 8 := by
    rw [UInt64.toNat_add, h8, Nat.mod_eq_of_lt (by omega)]
  -- what the checks say of an account the call may write
  have written : ∀ k ∈ cpiActiveInfos m (invocation m env a), cpiMetaAllowsWrite m (invocation m env a) k = true →
      ∀ ck, cpiSlotAt (invocation m env a).callerSlots k.lamportsPtr = some ck →
      (memReadU64 p (k.lamportsPtr + 8)).toNat ≤ ck.info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat ∧
      (cpiWritebackDataLen k.dataLen (memReadU64 p (k.infoPtr + 16))).toNat ≤
        ck.info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat := by
    intro k hk write ck slotK
    have one := List.all_eq_true.1 checked k hk
    simp only [slotK, write, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      decide_eq_true_eq] at one
    obtain ⟨⟨_, kept⟩, rest⟩ := one
    have grown : cpiGrowthOk (invocation m env a) k (memReadU64 p (k.infoPtr + 16)) = true := by
      cases h : cpiGrowthOk (invocation m env a) k (memReadU64 p (k.infoPtr + 16))
      · rw [h] at rest
        simp at rest
      · rfl
    have slotLen : memReadU64 p (k.infoPtr + 16) = memReadU64 p (k.lamportsPtr + 8) := by
      rw [grown] at rest
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at rest
      split at rest
      · exact beq_iff_eq.1 rest
      · simp only [Bool.and_eq_true] at rest
        exact beq_iff_eq.1 rest.1.1.2
    unfold cpiGrowthOk at grown
    rw [slotK, Bool.or_eq_true, decide_eq_true_eq] at grown
    simp only [decide_eq_true_eq] at grown
    have roomK := (slots ck (List.mem_of_find?_eq_some slotK)).room
    have lowK := (slots ck (List.mem_of_find?_eq_some slotK)).account.low
    refine ⟨?_, writeback_le kept grown (by omega)⟩
    rw [← slotLen]
    rcases grown with no | le
    · exact Nat.le_trans (UInt64.le_iff_toNat_le.1 no) kept
    · exact le
  by_cases hit : ∃ j < 8, ∃ w ∈ cpiWindows m p env (invocation m env a),
      w.contains (i.lamportsPtr + 8 + UInt64.ofNat j) = true
  case neg =>
    have kept : memReadU64 (cpiMemory m p env (invocation m env a)) (i.lamportsPtr + 8) =
        memReadU64 m (i.lamportsPtr + 8) := by
      refine eqU64 (priv := fun x => ∀ j < 8, x ≠ i.lamportsPtr + 8 + UInt64.ofNat j) (fun x h => ?_)
        (fun off lt no => no off lt rfl)
      obtain ⟨j, lt, rfl⟩ : ∃ j < 8, x = i.lamportsPtr + 8 + UInt64.ofNat j :=
        Classical.byContradiction fun no => h fun j lt eq => no ⟨j, lt, eq⟩
      unfold cpiMemory
      rw [ite_eq_right]
      intro any
      obtain ⟨w, hw, contains⟩ := List.any_eq_true.1 any
      exact hit ⟨j, lt, w, hw, contains⟩
    have one := List.all_eq_true.1 checked i active
    simp only [Bool.and_eq_true, beq_iff_eq] at one
    rw [kept, ← one.1.1]
    exact iHi
  obtain ⟨j, lt, w, hw, contains⟩ := hit
  obtain ⟨k, hk, built⟩ := List.mem_filterMap.1 hw
  have insideK := cpiActiveInfos_mem hk
  have accK := infos k insideK
  obtain ⟨ck, slotK⟩ := recorded k insideK
  have memberK := List.mem_of_find?_eq_some slotK
  have sameK : ck.info.lamportsPtr = k.lamportsPtr := by
    have := List.find?_some slotK
    simpa using this
  unfold cpiWriteWindowOf at built
  split at built
  · cases built
  rename_i write
  have write : cpiMetaAllowsWrite m (invocation m env a) k = true := by simpa using write
  have facts := written k hk write ck slotK
  cases built
  have maxLen : ∀ (owned : Bool), (if owned = true then
      cpiWritebackDataLen k.dataLen (memReadU64 p (k.infoPtr + 16)) else 0).toNat ≤
      ck.info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat := by
    intro owned
    cases owned
    · exact Nat.zero_le _
    · exact facts.2
  obtain ⟨t, small, record⟩ := SpillReachability.decodeCpiInfos_infoPtr m a.2.2.1.toNat a.2.1 k insideK
  have array : a.2.1.toNat + 56 * a.2.2.1.toNat ≤ ACC_MEM_LO.toNat := below.resolve_left (by omega)
  have at_ : (k.infoPtr + 16).toNat = a.2.1.toNat + 56 * t + 16 := by
    have sixteen : (16 : UInt64).toNat = 16 := rfl
    rw [record, UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_ofNat', sixteen]
    omega
  have x_ : (i.lamportsPtr + 8 + UInt64.ofNat j).toNat = i.lamportsPtr.toNat + 8 + j := by
    rw [UInt64.toNat_add, word, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (by omega)]
  have kLo := accK.low
  have kHi := accK.high
  have roomK := (slots ck memberK).room
  rw [sameK] at roomK
  have kOwner : k.ownerPtr.toNat = k.lamportsPtr.toNat - 32 := by
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have := k.lamportsPtr.toNat_lt
    rw [accK.owner, UInt64.toNat_sub, h32]
    omega
  have kData : k.dataPtr.toNat = k.lamportsPtr.toNat + 16 := by
    have h16 : (16 : UInt64).toNat = 16 := rfl
    rw [accK.data, UInt64.toNat_add, h16, Nat.mod_eq_of_lt (by omega)]
  have kWord : (k.lamportsPtr + 8).toNat = k.lamportsPtr.toNat + 8 := by
    rw [UInt64.toNat_add, h8, Nat.mod_eq_of_lt (by omega)]
  have one : k.lamportsPtr = i.lamportsPtr := by
    refine Classical.byContradiction fun other => ?_
    have sep := apart cs member ck memberK
    rw [same, sameK] at sep
    have sep := sep.resolve_left fun eq => other eq.symm
    simp only [CpiWriteWindow.contains, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      UInt64.lt_iff_toNat_lt, UInt64.toNat_sub, x_, at_, kOwner, kData, kWord, h8,
      show (32 : UInt64).toNat = 32 from rfl] at contains
    rcases contains with lamports | ⟨_, fields⟩
    · omega
    rcases fields with ((owner | info) | slotWord) | data
    · omega
    · omega
    · omega
    · have := maxLen (cpiModeOf (SvmState.ofMemMeta m env) (invocation m env a) == .committed ||
        memEq32 m k.ownerPtr (invocation m env a).progKeyPtr)
      simp only [Bool.or_eq_true] at this
      omega
  have slots_ : ck = cs := sameCells (one ▸ slotK) slot
  have all : ∀ j' < 8, (cpiWindows m p env (invocation m env a)).any
      (·.contains (i.lamportsPtr + 8 + UInt64.ofNat j')) = true := by
    intro j' lt'
    refine List.any_eq_true.2 ⟨_, hw, ?_⟩
    have y_ : (i.lamportsPtr + 8 + UInt64.ofNat j').toNat = i.lamportsPtr.toNat + 8 + j' := by
      rw [UInt64.toNat_add, word, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show j' < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (by omega)]
    have kWordAt : (i.lamportsPtr + 8 + UInt64.ofNat j' - (k.lamportsPtr + 8)) < 8 := by
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub, y_, kWord, h8, one]
      omega
    simp only [CpiWriteWindow.contains, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at contains ⊢
    rcases contains with lamports | ⟨owned, _⟩
    · rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub, x_, h8, one] at lamports
      omega
    · exact .inr ⟨owned, .inl (.inr kWordAt)⟩
  have taken : memReadU64 (cpiMemory m p env (invocation m env a)) (i.lamportsPtr + 8) =
      memReadU64 p (i.lamportsPtr + 8) := by
    refine eqU64 (priv := fun x => ∀ j < 8, x ≠ i.lamportsPtr + 8 + UInt64.ofNat j) (fun x h => ?_)
      (fun off lt no => no off lt rfl)
    obtain ⟨j', lt', rfl⟩ : ∃ j' < 8, x = i.lamportsPtr + 8 + UInt64.ofNat j' :=
      Classical.byContradiction fun no => h fun j' lt' eq => no ⟨j', lt', eq⟩
    unfold cpiMemory
    rw [ite_eq_left (all j' lt')]
  have bound := facts.1
  rw [one, slots_] at bound
  rw [taken]
  rw [same] at room
  omega

/-! ## The contract -/

/-- **The contract of a call whose arguments are not private.** The info array lies below the input, which the spill
check has. -/
theorem contract_of_seen (low : ∀ a, priv a → a.toNat < ACC_MEM_LO.toNat) {env : SvmMeta} {a : Args}
    {m₁ m₂ : Memory} (agree : MemAgreeOutside priv m₁ m₂)
    (handler : RuntimeCpiPrivacy.HostRespectsPrivate priv env.cpiHandler env.cpiReturnDataHandler)
    (baseline : env.cpiBaselineMem = none) (seen : CallSeen priv env a m₁)
    (below : a.2.2.1.toNat = 0 ∨ a.2.1.toNat + 56 * a.2.2.1.toNat ≤ ACC_MEM_LO.toNat) :
    HostMemoryContract priv env a m₁ m₂ := by
  have inv : invocation m₁ env a = invocation m₂ env a :=
    invocation_agree seen.header seen.infoArray agree
  have records : ∀ i ∈ (invocation m₁ env a).infos, SpanVis priv i.infoPtr 56 := by
    intro i h
    have mem : ∀ (n : Nat) (p : UInt64), SpanVis priv p (56 * n) → ∀ i ∈ decodeCpiInfos m₁ p n,
        SpanVis priv i.infoPtr 56 := by
      intro n
      induction n with
      | zero => exact fun _ _ i h => by cases h
      | succ k ih =>
        intro p span i h
        rcases List.mem_cons.1 h with h | h
        · subst h
          exact vsh0 56 span (by omega)
        · exact ih _ (vsh 56 (56 * k) span (by
            have : (56 : UInt64).toNat = 56 := rfl
            omega)) i h
    exact mem _ _ seen.infoArray i h
  have proposed : MemAgreeOutside priv (pOf env m₁ m₁ a) (pOf env m₁ m₂ a) :=
    (handler.cpi m₁ m₂ (invocation m₁ env a) agree (inputs_visible low seen agree)).2
  have windows := windows_agree low seen agree proposed records
  have committed : MemAgreeOutside priv (cpiMemory m₁ (pOf env m₁ m₁ a) env (invocation m₁ env a))
      (cpiMemory m₂ (pOf env m₁ m₂ a) env (invocation m₁ env a)) := by
    intro x h
    unfold cpiMemory
    rw [← windows]
    split
    · exact proposed x h
    · exact agree x h
  refine
    { handler := handler, baselineNone := baseline, invEq := inv
      inputsVisible := inputs_visible low seen agree
      privValidEq := privileges_valid_agree low seen agree
      infosValidEq := infos_valid_agree low seen agree
      balancedEq := balanced_agree low seen agree proposed
      dataLensEq := data_lengths_agree low seen agree proposed records
      dataIncEq := data_increase_agree low seen agree proposed records
      returnedEq := fun checked => returned_agree low seen agree committed
        (lengths_fit seen.infos seen.recorded seen.slots seen.apart below checked)
      windowsEq := windows
      windowsDisjoint := fun checked w h => ?_ }
  rw [← windows] at h
  obtain ⟨i, active, built⟩ := List.mem_filterMap.1 h
  have inside := cpiActiveInfos_mem active
  have acc := seen.infos i inside
  obtain ⟨cs, slot⟩ := seen.recorded i inside
  have found := seen.slots cs (List.mem_of_find?_eq_some slot)
  unfold cpiWriteWindowOf at built
  split at built
  · cases built
  rename_i write
  cases built
  refine window_misses low _ acc.low ?_ acc.owner acc.data (records i inside)
  dsimp only
  split
  · exact window_in_input acc slot found checked active (by simpa using write)
  · have := acc.high
    change i.lamportsPtr.toNat + 16 + 0 ≤ 2 ^ 64
    omega

end LeanSVM.Compiler.CpiContract
