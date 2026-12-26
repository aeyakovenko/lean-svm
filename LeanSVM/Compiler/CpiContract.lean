import LeanSVM.Compiler.RuntimeHostSafety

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

/-- An account of the decoded call lies in the account input, in the serialized geometry. -/
structure Account (info : CpiAccountInfo) : Prop where
  low : ACC_MEM_LO.toNat + 72 ≤ info.lamportsPtr.toNat
  high : info.lamportsPtr.toNat + 16 + 2 * MAX_ACCOUNT_DATA_LEN.toNat ≤ 2 ^ 64
  key : info.keyPtr = info.lamportsPtr - 64
  owner : info.ownerPtr = info.lamportsPtr - 32
  data : info.dataPtr = info.lamportsPtr + 16
  len : info.dataLen.toNat ≤ MAX_ACCOUNT_DATA_LEN.toNat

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
  slots : ∀ cs ∈ (invocation m env a).callerSlots, Account cs.info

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
  obtain ⟨lo, hi, k, o, d, len⟩ := h
  have big : MAX_ACCOUNT_DATA_LEN.toNat = 10485760 := rfl
  have acc : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have sub : ∀ c : UInt64, c.toNat ≤ 72 → (i.lamportsPtr - c).toNat = i.lamportsPtr.toNat - c.toNat :=
    fun c hc => UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega))
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h72 : (72 : UInt64).toNat = 72 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have dat : i.dataPtr.toNat = i.lamportsPtr.toNat + 16 := by
    rw [d, UInt64.toNat_add, h16, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, ?_, input_span low (by omega) (by omega), input_span low (by omega) (by omega), ?_⟩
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
theorem invocation_agree {env : SvmMeta} {a : Args} {m₁ m₂ : Memory} (seen : CallSeen priv env a m₁)
    (agree : MemAgreeOutside priv m₁ m₂)
    (slots : decodeCpiCallerSlots m₁ env.callerSlotOrigDataLens =
      decodeCpiCallerSlots m₂ env.callerSlotOrigDataLens) : invocation m₁ env a = invocation m₂ env a := by
  have word : ∀ off : UInt64, off.toNat + 8 ≤ 40 → memReadU64 m₁ (a.1 + off) = memReadU64 m₂ (a.1 + off) :=
    fun off h => eqU64 agree (vsh off 8 seen.header (by omega))
  have first : memReadU64 m₁ a.1 = memReadU64 m₂ a.1 := eqU64 agree (vsh0 8 seen.header (by omega))
  simp only [invocation, decodeCpiInvocation, first, word 8 (by decide), word 16 (by decide),
    word 24 (by decide), word 32 (by decide), decodeInfos_agree agree a.2.1 _ seen.infoArray, slots]

/-- **`inputsVisible`**. -/
theorem inputs_visible {env : SvmMeta} {a : Args} {m₁ m₂ : Memory} (low : ∀ a, priv a → a.toNat < ACC_MEM_LO.toNat)
    (seen : CallSeen priv env a m₁) (agree : MemAgreeOutside priv m₁ m₂) :
    CpiInputsVisible priv m₁ m₂ (invocation m₁ env a) := by
  have metas := eqDecodeCpiMetas agree seen.metas
  have none : (invocation m₁ env a).seedsLen = 0 := seen.unsigned
  have signed : ∀ (idx : Nat) (info : CpiAccountInfo), Account info →
      cpiCalleeIsSigner m₁ (invocation m₁ env a) idx info = cpiCalleeIsSigner m₂ (invocation m₁ env a) idx info ∧
      cpiCalleeIsWritable m₁ (invocation m₁ env a) idx info = cpiCalleeIsWritable m₂ (invocation m₁ env a) idx info := by
    intro idx info acc
    have spans := account_spans low acc
    have header : ∀ off : UInt64, off.toNat < 8 → m₁ (info.lamportsPtr - 72 + off) = m₂ (info.lamportsPtr - 72 + off) :=
      fun off h => eqAt off agree spans.2.2.2.2 h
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
      fun k hk => eq32 agree spans.1 (seen.metaKeys k hk)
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
    exact ⟨(signed idx info acc).1, (signed idx info acc).2, spans.1, spans.2.1,
      vsh0 8 spans.2.2.1 (by omega), spans.2.2.2.1⟩
  · have acc := seen.slots cs h
    have spans := account_spans low acc
    exact ⟨spans.1, fun _ idx => ⟨(signed idx cs.info acc).1, (signed idx cs.info acc).2, spans.2.1,
      vsh0 8 spans.2.2.1 (by omega), spans.2.2.2.1⟩⟩

/-! ## The hard fields -/

/-- **`windowsDisjoint`** (one of the two hard ones): a write window of an account in the input, whose info record
    is outside `priv`, contains no private byte. The data length of a window is clamped by the runtime. -/
theorem window_misses (low : ∀ a, priv a → a.toNat < ACC_MEM_LO.toNat) (w : CpiWriteWindow)
    (lo : ACC_MEM_LO.toNat + 72 ≤ w.lamportsPtr.toNat)
    (hi : w.lamportsPtr.toNat + 16 + 2 * MAX_ACCOUNT_DATA_LEN.toNat ≤ 2 ^ 64)
    (owner : w.ownerPtr = w.lamportsPtr - 32) (data : w.dataPtr = w.lamportsPtr + 16)
    (len : w.maxLen.toNat ≤ MAX_ACCOUNT_DATA_LEN.toNat) (record : SpanVis priv w.infoPtr 56) :
    ∀ addr, priv addr → w.contains addr = false := by
  intro addr private'
  have below := low addr private'
  have big : MAX_ACCOUNT_DATA_LEN.toNat = 10485760 := rfl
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
  have dataNat : w.dataPtr.toNat = w.lamportsPtr.toNat + 16 := by
    rw [data, UInt64.toNat_add, h16, Nat.mod_eq_of_lt (by omega)]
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
  have d := miss w.dataPtr w.maxLen (by omega) (by omega)
  simp only [CpiWriteWindow.contains, a, b, c, d, info, decide_false, Bool.or_false, Bool.and_false]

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
      cpiCallerSlotLookup m₂ (invocation m₁ env a) k.pubkeyPtr :=
    find_same _ fun cs hcs => eq32 agree (account_spans low (seen.slots cs hcs)).1 key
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
      simp only [found, privileges_agree low agree _ (seen.slots cs (List.mem_of_find?_eq_some h)), seeds]

private theorem active_agree :
    cpiActiveInfos m₁ (invocation m₁ env a) = cpiActiveInfos m₂ (invocation m₁ env a) :=
  eqActiveInfos agree (inputs_visible low seen agree)

omit low agree in
private theorem active_account {i : CpiAccountInfo} (h : i ∈ cpiActiveInfos m₁ (invocation m₁ env a)) :
    Account i := seen.infos i (cpiActiveInfos_mem h)

/-- **`infosValidEq`**. -/
theorem infos_valid_agree :
    cpiAccountInfosValid m₁ (invocation m₁ env a) = cpiAccountInfosValid m₂ (invocation m₁ env a) := by
  simp only [cpiAccountInfosValid, active_agree low seen agree]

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
addresses. The checks of a successful call do not exclude that in two cases, both open: a writable account the
caller does not own, in committed mode, with no recorded original length; and a length slot inside the data
window of another account (whose declared length the program raised). -/
theorem returned_agree {n₁ n₂ : Memory} (committed : MemAgreeOutside priv n₁ n₂)
    (short : ∀ i ∈ cpiActiveInfos m₁ (invocation m₁ env a),
      (memReadU64 n₁ (i.lamportsPtr + 8)).toNat ≤ MAX_ACCOUNT_DATA_LEN.toNat) :
    (cpiActiveInfos m₁ (invocation m₁ env a)).map (cpiSnapshotLeft n₁) =
      (cpiActiveInfos m₂ (invocation m₁ env a)).map (cpiSnapshotLeft n₂) := by
  rw [← active_agree low seen agree]
  refine List.map_congr_left fun i h => ?_
  have acc := active_account seen h
  have spans := account_spans low acc
  have len : memReadU64 n₁ (i.lamportsPtr + 8) = memReadU64 n₂ (i.lamportsPtr + 8) :=
    eqU64 committed (vsh 8 8 spans.2.2.1)
  have big : MAX_ACCOUNT_DATA_LEN.toNat = 10485760 := rfl
  have fits := short i h
  have data : SpanVis priv i.dataPtr (memReadU64 n₁ (i.lamportsPtr + 8)).toNat := by
    have dat : i.dataPtr.toNat = i.lamportsPtr.toNat + 16 := by
      have h16 : (16 : UInt64).toNat = 16 := rfl
      have := acc.high
      rw [acc.data, UInt64.toNat_add, h16, Nat.mod_eq_of_lt (by omega)]
    have := acc.low
    have := acc.high
    exact input_span low (by omega) (by omega)
  simp only [cpiSnapshotLeft, cpiSnapshot, ← len, eqReadBytes committed spans.1,
    eqReadBytes committed spans.2.1, eqReadBytes committed data,
    eqU64 committed (vsh0 8 spans.2.2.1 (by omega))]

end Fields

/-! ## The walk over the caller's serialized accounts

The model finds the caller's accounts by walking the input memory as it is at the call. Both memories find the
same ones if the walk stays in the input. -/

/-- Every slot the walk visits lies in the account input. -/
def WalkSeen (m : Memory) (origLens : UInt64 → Option UInt64) : Nat → UInt64 → Prop
  | 0, _ => True
  | k + 1, p => ACC_MEM_LO.toNat ≤ p.toNat ∧ p.toNat + 96 ≤ 2 ^ 64 ∧
      if m p == ABI.nonDupMarker then
        WalkSeen m origLens k (p + ((((origLens p).getD (memReadU64 m (p + ABI.accDataLenOffset))) +
          ABI.accStrideRoundAdd) &&& ABI.align8Mask))
      else WalkSeen m origLens k (p + 8)

theorem walk_agree (low : ∀ a, priv a → a.toNat < ACC_MEM_LO.toNat) {m₁ m₂ : Memory}
    (agree : MemAgreeOutside priv m₁ m₂) (origLens : UInt64 → Option UInt64) (n : Nat) (p : UInt64)
    (walk : WalkSeen m₁ origLens n p) :
    decodeCpiCallerSlotsLoop m₁ p n origLens = decodeCpiCallerSlotsLoop m₂ p n origLens := by
  induction n generalizing p with
  | zero => rfl
  | succ k ih =>
    obtain ⟨lo, hi, rest⟩ := walk
    have slot : SpanVis priv p 96 := input_span low lo hi
    have marker : m₁ p = m₂ p := agree p (by
      have := slot 0 (by omega)
      simpa using this)
    have byte : ∀ off : UInt64, off.toNat < 96 → m₁ (p + off) = m₂ (p + off) :=
      fun off h => eqAt off agree slot h
    have len : memReadU64 m₁ (p + ABI.accDataLenOffset) = memReadU64 m₂ (p + ABI.accDataLenOffset) :=
      eqU64 agree (vsh ABI.accDataLenOffset 8 slot (by
        have : ABI.accDataLenOffset.toNat = 80 := rfl
        omega))
    have signer : m₁ (p + ABI.accIsSignerOffset) = m₂ (p + ABI.accIsSignerOffset) := byte _ (by decide)
    have writable : m₁ (p + ABI.accIsWritableOffset) = m₂ (p + ABI.accIsWritableOffset) := byte _ (by decide)
    have executable : m₁ (p + ABI.accIsExecutableOffset) = m₂ (p + ABI.accIsExecutableOffset) :=
      byte _ (by decide)
    simp only [decodeCpiCallerSlotsLoop, ← marker, ← len, ← signer, ← writable, ← executable]
    split at rest
    · next h => simp only [h, ↓reduceIte, ih _ rest]
    · next h => simp only [h, Bool.false_eq_true, ↓reduceIte, ih _ rest]

theorem slots_agree (low : ∀ a, priv a → a.toNat < ACC_MEM_LO.toNat) {m₁ m₂ : Memory}
    (agree : MemAgreeOutside priv m₁ m₂) (origLens : UInt64 → Option UInt64)
    (walk : WalkSeen m₁ origLens (memReadU64 m₁ ACC_MEM_LO).toNat (ACC_MEM_LO + 8)) :
    decodeCpiCallerSlots m₁ origLens = decodeCpiCallerSlots m₂ origLens := by
  have count : memReadU64 m₁ ACC_MEM_LO = memReadU64 m₂ ACC_MEM_LO :=
    eqU64 agree (input_span low (Nat.le_refl _) (by decide))
  simp only [decodeCpiCallerSlots, ← count, walk_agree low agree origLens _ _ walk]

/-! ## The contract -/

/-- **The contract of a call whose arguments are not private**, up to two facts that are about the program's
input memory at the call and not about `priv`: the walk stays in the input, and the lengths after the call do. -/
theorem contract_of_seen (low : ∀ a, priv a → a.toNat < ACC_MEM_LO.toNat) {env : SvmMeta} {a : Args}
    {m₁ m₂ : Memory} (agree : MemAgreeOutside priv m₁ m₂)
    (handler : RuntimeCpiPrivacy.HostRespectsPrivate priv env.cpiHandler env.cpiReturnDataHandler)
    (baseline : env.cpiBaselineMem = none) (seen : CallSeen priv env a m₁)
    (walk : WalkSeen m₁ env.callerSlotOrigDataLens (memReadU64 m₁ ACC_MEM_LO).toNat (ACC_MEM_LO + 8))
    (short : cpiDataLensValid m₁ (pOf env m₁ m₁ a) (invocation m₁ env a)
        (cpiActiveInfos m₁ (invocation m₁ env a)) = true →
      ∀ i ∈ cpiActiveInfos m₁ (invocation m₁ env a),
        (memReadU64 (cpiMemory m₁ (pOf env m₁ m₁ a) env (invocation m₁ env a)) (i.lamportsPtr + 8)).toNat ≤
          MAX_ACCOUNT_DATA_LEN.toNat) :
    HostMemoryContract priv env a m₁ m₂ := by
  have inv : invocation m₁ env a = invocation m₂ env a :=
    invocation_agree seen agree (slots_agree low agree _ walk)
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
      returnedEq := fun checked => returned_agree low seen agree committed (short checked)
      windowsEq := windows
      windowsDisjoint := fun w h => ?_ }
  rw [← windows] at h
  obtain ⟨i, active, built⟩ := List.mem_filterMap.1 h
  have inside := cpiActiveInfos_mem active
  have acc := seen.infos i inside
  unfold cpiWriteWindowOf at built
  split at built
  · cases built
  cases built
  refine window_misses low _ acc.low acc.high acc.owner acc.data ?_ (records i inside)
  dsimp only
  split
  · have capped : ∀ x y : UInt64, x.toNat ≤ MAX_ACCOUNT_DATA_LEN.toNat →
        (cpiWritebackDataLen x y).toNat ≤ MAX_ACCOUNT_DATA_LEN.toNat := by
      intro x y _
      unfold cpiWritebackDataLen
      split
      · next h => exact UInt64.le_iff_toNat_le.1 h
      · exact Nat.le_refl _
    exact capped _ _ acc.len
  · exact Nat.zero_le _

end LeanSVM.Compiler.CpiContract
