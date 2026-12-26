import LeanSVM.Verify.CpiSafeBound
import LeanSVM.Verify.Hygiene

/-!
# A call whose tables the program writes itself (`lean-svm#173`)

The System program's calls of a creation and the token calls write the instruction, the metas and the infos on the stack
and then call. `call_then` proves one such call under the guard, and hands on what still holds after it: the runtime's
record of the accounts, the stack pointer, and for every account that its length is within what the record allows. So a
handler can make several calls in a row.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.CpiSafeRaw

open LeanSVM LeanSVM.Verify
open LeanSVM.Compiler LeanSVM.Compiler.CpiClear LeanSVM.Compiler.CpiContract LeanSVM.Compiler.CpiSafe
open LeanSVM.Compiler.LowerStackCell LeanSVM.Verify.CpiInvokeClear LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.CpiSafeBound LeanSVM.Verify.MathSpecs
open LeanSVM.Compiler.RuntimeCpiPrivacy LeanSVM.Compiler.LowerSyscallFraming
open LeanSVM.Compiler.CompileProofs

/-- The account `a`'s length word is outside what a call may write of the account `b`. -/
def Apart (s : SvmState) (a b : AccountView) : Prop :=
  ∀ cs, cpiSlotAt s.callerSlots (b + ABI.accLamportsOffset) = some cs →
    a.toNat + 88 ≤ b.toNat ∨
      b.toNat + 88 + cs.info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat ≤ a.toNat + 80

/-- What a sequence of calls on the accounts `accs` needs of a state. -/
structure Holds (accs : List AccountView) (s : SvmState) : Prop where
  stack : s.stackSp.toNat ≤ stackCell.toNat
  slots : ∀ cs ∈ s.callerSlots, Slot cs
  input : ∀ a ∈ accs, InputAccount s a
  apart : ∀ a ∈ accs, ∀ b ∈ accs, a = b ∨ Apart s a b

/-- A state with the same account input and record holds the same, with a lower or equal stack. -/
theorem Holds.of_same {accs : List AccountView} {s t : SvmState} (holds : Holds accs s)
    (input : ∀ a : Ptr, ACC_MEM_LO.toNat ≤ a.toNat → t.mem a = s.mem a) (slots : t.callerSlots = s.callerSlots)
    (stack : t.stackSp.toNat ≤ stackCell.toNat) : Holds accs t := by
  have recorded : ∀ a, InputAccount s a → InputAccount t a := fun a at_ => by
    obtain ⟨cs, found, high, length⟩ := at_.recorded
    have low := at_.low
    refine ⟨low, cs, slots ▸ found, high, ?_⟩
    have field : (a + ABI.accDataLenOffset).toNat = a.toNat + 80 :=
      u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
    have same : t.readU64 (a + ABI.accDataLenOffset) = s.readU64 (a + ABI.accDataLenOffset) := by
      refine LeanSVM.Verify.MemBytes.readU64_congr fun k small => input _ ?_
      have : (a + ABI.accDataLenOffset + UInt64.ofNat k).toNat = a.toNat + 80 + k := by
        rw [u64_add_ofNat_toNat_noWrap (by omega), field]
      omega
    rw [same]
    exact length
  refine ⟨stack, fun cs h => holds.slots cs (slots ▸ h), fun a h => recorded a (holds.input a h), fun a ha b hb => ?_⟩
  exact (holds.apart a ha b hb).imp id fun apart cs h => apart cs (slots ▸ h)

/-! ## What a call leaves -/

/-- A call that returns: what changed, with the lengths the runtime checked. -/
private theorem call_ok {a b c d e rc : UInt64} {s w : SvmState} (run : sysInvokeSignedC a b c d e s = .ok rc w) :
    ∃ (inv : CpiInvocation) (prop : Ptr → UInt8) (mode : CpiWritebackMode),
      inv = invocation s.mem s.toMeta (a, b, c, d, e) ∧
      w.stackSp = s.stackSp ∧ w.callerSlots = s.callerSlots ∧ w.cpiHandler = s.cpiHandler ∧
      cpiDataLensValid s.mem prop inv (cpiActiveInfos s.mem inv) = true ∧
      ∀ x, w.mem x = if ((cpiActiveInfos s.mem inv).filterMap (cpiWriteWindowOf s.mem prop inv · mode)).any
        (·.contains x) then prop x else s.mem x := by
  unfold sysInvokeSignedC at run
  split at run
  · cases run
  dsimp only at run
  split at run
  · cases run
  split at run
  · cases run
  generalize decoded : decodeCpiInvocation s.mem a b c d e s.callerProgramId s.txDataAllocated
    s.callerSlotPrivileges s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch s.unixTimestamp s.rent
    s.callerSlots = inv at run
  have same : invocation s.mem s.toMeta (a, b, c, d, e) = inv := decoded
  split at run
  · cases run
  split at run
  · cases run
  split at run
  · cases run
  rename_i valid
  split at run
  · cases run
  injection run with _ state
  subst state
  exact ⟨inv, (s.cpiHandler s.mem inv).2, cpiModeOf s inv, same.symm, rfl, rfl, rfl, by simpa using valid, fun x => rfl⟩

private theorem near {x p n : UInt64} (fits : p.toNat + n.toNat ≤ 2 ^ 64) (h : x - p < n) :
    p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + n.toNat := by
  have lt := UInt64.lt_iff_toNat_lt.1 h
  rw [UInt64.toNat_sub] at lt
  have := x.toNat_lt
  have := p.toNat_lt
  have := n.toNat_lt
  omega

private theorem writeback_le (old new : UInt64) (bound : Nat) (small : old.toNat + 10240 < 2 ^ 64)
    (kept : old.toNat ≤ bound) (grown : new.toNat ≤ old.toNat ∨ new.toNat ≤ bound) :
    (cpiWritebackDataLen old new).toNat ≤ bound := by
  have grow : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have capped : (cpiCappedDataLen old new).toNat ≤ bound := by
    have sum : (old + MAX_PERMITTED_DATA_INCREASE).toNat = old.toNat + 10240 := by
      rw [UInt64.toNat_add, grow]
      exact Nat.mod_eq_of_lt small
    unfold cpiCappedDataLen
    split
    · rename_i more
      have gt := UInt64.lt_iff_toNat_lt.1 more
      split
      · omega
      · rename_i over
        rw [UInt64.le_iff_toNat_le] at over
        omega
    · exact kept
  unfold cpiWritebackDataLen
  split
  · exact capped
  · rename_i over
    rw [UInt64.le_iff_toNat_le] at over
    omega

/-- A call's infos are those of accounts of `accs`, as the input has them when it is made. -/
def InfosOf (accs : List AccountView) (s : SvmState) (inv : CpiInvocation) : Prop :=
  ∀ info ∈ inv.infos, ∃ b ∈ accs, info.lamportsPtr = b + ABI.accLamportsOffset ∧
    info.ownerPtr = b + ABI.accOwnerOffset ∧ info.dataPtr = b + ABI.accDataOffset ∧
    info.dataLen = s.readU64 (b + ABI.accDataLenOffset) ∧ info.infoPtr.toNat + 24 ≤ ACC_MEM_LO.toNat

/-- **After a call the accounts still hold**: a length grows at most to what the runtime recorded allows. -/
private theorem Holds.after {accs : List AccountView} {a b c d e rc : UInt64} {s w : SvmState} (holds : Holds accs s)
    (infos : InfosOf accs s (invocation s.mem s.toMeta (a, b, c, d, e)))
    (run : sysInvokeSignedC a b c d e s = .ok rc w) : Holds accs w := by
  obtain ⟨inv, prop, mode, rfl, stack, slots, -, valid, mem⟩ := call_ok run
  generalize hinv : invocation s.mem s.toMeta (a, b, c, d, e) = inv at infos valid mem
  have callerSlots : inv.callerSlots = s.callerSlots := by
    rw [← hinv]
    rfl
  have recorded : ∀ x ∈ accs, InputAccount w x := by
    intro x hx
    have at_ := holds.input x hx
    obtain ⟨cs, found, high, length⟩ := at_.recorded
    have low := at_.low
    have grow : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
    have accLo : ACC_MEM_LO.toNat = 0x400000000 := rfl
    have n72 : ABI.accLamportsOffset.toNat = 72 := rfl
    have n40 : ABI.accOwnerOffset.toNat = 40 := rfl
    have n88 : ABI.accDataOffset.toNat = 88 := rfl
    have n80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have field : (x + ABI.accDataLenOffset).toNat = x.toNat + 80 :=
      u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
    have byteAt : ∀ k, k < 8 → (x + ABI.accDataLenOffset + UInt64.ofNat k).toNat = x.toNat + 80 + k :=
      fun k small => by rw [u64_add_ofNat_toNat_noWrap (by omega), field]
    refine ⟨low, cs, slots ▸ found, high, ?_⟩
    -- either the whole word is the handler's, and the runtime checked it, or none of it changed
    have word : w.readU64 (x + ABI.accDataLenOffset) = s.readU64 (x + ABI.accDataLenOffset) ∨
        (w.readU64 (x + ABI.accDataLenOffset)).toNat ≤ cs.info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat := by
      by_cases own : ∃ info ∈ cpiActiveInfos s.mem inv, info.lamportsPtr = x + ABI.accLamportsOffset ∧
          ∃ window, cpiWriteWindowOf s.mem prop inv info mode = some window ∧ window.isOwned = true
      · obtain ⟨info, active, lamportsAt, window, made, owned⟩ := own
        refine .inr ?_
        have listed : info ∈ inv.infos := by
          unfold cpiActiveInfos at active
          obtain ⟨⟨j, i⟩, inside, picked⟩ := List.mem_filterMap.1 active
          dsimp only at picked
          split at picked
          · cases picked
            exact List.fst_mem_of_mem_zipIdx inside
          · cases picked
        have allows : cpiMetaAllowsWrite s.mem inv info = true := by
          unfold cpiWriteWindowOf at made
          split at made
          · cases made
          · rename_i h
            simpa using h
        have fieldsAt : window.lamportsPtr = info.lamportsPtr := by
          unfold cpiWriteWindowOf at made
          split at made
          · cases made
          · cases made
            rfl
        have covered : ∀ k, k < 8 → w.mem (x + ABI.accDataLenOffset + UInt64.ofNat k) =
            prop (x + ABI.accDataLenOffset + UInt64.ofNat k) := by
          intro k small
          rw [mem, ite_eq_left]
          refine List.any_eq_true.2 ⟨window, List.mem_filterMap.2 ⟨info, active, made⟩, ?_⟩
          unfold CpiWriteWindow.contains
          have hit : x + ABI.accDataLenOffset + UInt64.ofNat k - (window.lamportsPtr + 8) < 8 := by
            have eq : x + ABI.accDataLenOffset + UInt64.ofNat k - (window.lamportsPtr + 8) = UInt64.ofNat k := by
              rw [fieldsAt, lamportsAt, show x + ABI.accLamportsOffset + 8 = x + ABI.accDataLenOffset from by
                rw [UInt64.add_assoc]; rfl, UInt64.add_comm, UInt64.add_sub_cancel]
            have short : (UInt64.ofNat k).toNat = k := Nat.mod_eq_of_lt (by omega)
            rw [eq, UInt64.lt_iff_toNat_lt, short]
            exact small
          simp [owned, hit]
        have read : w.readU64 (x + ABI.accDataLenOffset) = memReadU64 prop (info.lamportsPtr + 8) := by
          rw [lamportsAt, show x + ABI.accLamportsOffset + 8 = x + ABI.accDataLenOffset from by
            rw [UInt64.add_assoc]; rfl, memReadU64_eq_readU64 { s with mem := prop }]
          exact LeanSVM.Verify.MemBytes.readU64_congr (s1 := w) (s2 := { s with mem := prop }) covered
        obtain ⟨y, hy, yl, -, -, ylen, -⟩ := infos info listed
        have xy : y + ABI.accLamportsOffset = x + ABI.accLamportsOffset := yl.symm.trans lamportsAt
        have yx : y = x := by
          have := congrArg (fun v => v - ABI.accLamportsOffset) xy
          simpa [UInt64.add_sub_cancel] using this
        rw [yx] at ylen
        have checked := List.all_eq_true.1 valid info active
        rw [Bool.and_eq_true, Bool.and_eq_true] at checked
        have rest := checked.2
        rw [allows] at rest
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at rest
        split at rest
        · cases rest
        rename_i grown
        have grown : cpiGrowthOk inv info (memReadU64 prop (info.infoPtr + 16)) = true := by simpa using grown
        have equal : memReadU64 prop (info.infoPtr + 16) = memReadU64 prop (info.lamportsPtr + 8) := by
          split at rest
          · exact eq_of_beq rest
          · simp only [Bool.and_eq_true] at rest
            exact eq_of_beq rest.1.1.2
        have bounded : (memReadU64 prop (info.infoPtr + 16)).toNat ≤
            cs.info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat := by
          unfold cpiGrowthOk at grown
          rw [Bool.or_eq_true] at grown
          rcases grown with kept | limited
          · have := UInt64.le_iff_toNat_le.1 (of_decide_eq_true kept)
            rw [ylen] at this
            omega
          · rw [callerSlots, lamportsAt, found] at limited
            exact of_decide_eq_true limited
        rw [read, ← equal]
        exact bounded
      · refine .inl (LeanSVM.Verify.MemBytes.readU64_congr fun k small => ?_)
        rw [mem, ite_eq_right]
        intro hit
        obtain ⟨window, inside, contains⟩ := List.any_eq_true.1 hit
        obtain ⟨info, active, made⟩ := List.mem_filterMap.1 inside
        have listed : info ∈ inv.infos := by
          unfold cpiActiveInfos at active
          obtain ⟨⟨j, i⟩, inside, picked⟩ := List.mem_filterMap.1 active
          dsimp only at picked
          split at picked
          · cases picked
            exact List.fst_mem_of_mem_zipIdx inside
          · cases picked
        obtain ⟨y, hy, yl, yo, yd, ylen, yinfo⟩ := infos info listed
        have yat := holds.input y hy
        obtain ⟨ycs, yfound, yhigh, ylength⟩ := yat.recorded
        have ylow := yat.low
        have allows : cpiMetaAllowsWrite s.mem inv info = true := by
          unfold cpiWriteWindowOf at made
          split at made
          · cases made
          · rename_i h
            simpa using h
        have checked := List.all_eq_true.1 valid info active
        rw [Bool.and_eq_true, Bool.and_eq_true] at checked
        have rest := checked.2
        rw [allows] at rest
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at rest
        split at rest
        · cases rest
        rename_i grown
        have grown : cpiGrowthOk inv info (memReadU64 prop (info.infoPtr + 16)) = true := by simpa using grown
        have at_ := byteAt k small
        have ylt := y.toNat_lt
        have p72 : info.lamportsPtr.toNat = y.toNat + 72 := by
          rw [yl]
          exact u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
        have p40 : info.ownerPtr.toNat = y.toNat + 40 := by
          rw [yo]
          exact u64_add_ofNat_toNat_noWrap (k := 40) (by omega)
        have p88 : info.dataPtr.toNat = y.toNat + 88 := by
          rw [yd]
          exact u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
        have p16 : (info.infoPtr + 16).toNat = info.infoPtr.toNat + 16 :=
          u64_add_ofNat_toNat_noWrap (k := 16) (by omega)
        have p8 : (info.lamportsPtr + 8).toNat = info.lamportsPtr.toNat + 8 :=
          u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
        have len : info.dataLen.toNat ≤ ycs.info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat := by
          rw [ylen]
          exact ylength
        have written : (cpiWritebackDataLen info.dataLen (memReadU64 prop (info.infoPtr + 16))).toNat ≤
            ycs.info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat := by
          refine writeback_le _ _ _ (by omega) len ?_
          unfold cpiGrowthOk at grown
          rw [Bool.or_eq_true] at grown
          rcases grown with kept | limited
          · exact .inl (UInt64.le_iff_toNat_le.1 (of_decide_eq_true kept))
          · rw [callerSlots, yl, yfound] at limited
            exact .inr (of_decide_eq_true limited)
        -- where the window can reach: from the owner of `y` to the end of what `y` may grow to
        have far : y ≠ x → x.toNat + 88 ≤ y.toNat ∨
            y.toNat + 88 + ycs.info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat ≤ x.toNat + 80 := fun ne =>
          ((holds.apart x hx y hy).resolve_left fun h => ne h.symm) ycs yfound
        have whole := made
        unfold cpiWriteWindowOf at made
        rw [allows] at made
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at made
        subst made
        simp only [CpiWriteWindow.contains, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at contains
        have eight : (8 : UInt64).toNat = 8 := rfl
        have thirtyTwo : (32 : UInt64).toNat = 32 := rfl
        have other : y = x ∨ x.toNat + 88 ≤ y.toNat ∨
            y.toNat + 88 + ycs.info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat ≤ x.toNat + 80 :=
          (Decidable.em (y = x)).imp id far
        have samy : y = x → y.toNat = x.toNat := congrArg _
        rcases contains with h | ⟨owned, ((h | h) | h) | h⟩
        · have := near (by omega) h
          rcases other with e | o | o
          · have := samy e
            omega
          · omega
          · omega
        · have := near (by omega) h
          rcases other with e | o | o
          · have := samy e
            omega
          · omega
          · omega
        · have := near (by omega) h
          omega
        · rcases other with e | o | o
          · subst e
            exact own ⟨info, active, yl, _, whole, (by rw [Bool.or_eq_true]; exact owned)⟩
          · have := near (by omega) h
            omega
          · have := near (by omega) h
            omega
        · have bound : ∀ n : UInt64, (n = 0 ∨ n = cpiWritebackDataLen info.dataLen
              (memReadU64 prop (info.infoPtr + 16))) →
              x + ABI.accDataLenOffset + UInt64.ofNat k - info.dataPtr < n → False := by
            intro n is inside
            have short : n.toNat ≤ ycs.info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat := by
              rcases is with rfl | rfl
              · exact Nat.zero_le _
              · exact written
            have := near (by omega) inside
            rcases other with e | o | o
            · have := samy e
              omega
            · omega
            · omega
          refine bound _ ?_ h
          split
          · exact .inr rfl
          · exact .inl rfl
    rcases word with same | bounded
    · rw [same]
      exact length
    · exact bounded
  refine ⟨stack ▸ holds.stack, fun cs h => holds.slots cs (slots ▸ h), recorded, fun a ha b hb => ?_⟩
  exact (holds.apart a ha b hb).imp id fun apart cs h => apart cs (slots ▸ h)

/-! ## One call -/

theorem setHandler_eq {α : Type} (g : LeanSVM.Compiler.StackHostFree.Handler) (step : SvmStep α) :
    setHandler g step = withCpi g step := by
  cases step <;> rfl

private theorem tables_blind (order : CpiMarshalOrder) (L : CpiBufLayout) (program : AccountView) (ix : ByteSlice) :
    Blind (marshalLayout order L program ix) := by
  unfold marshalLayout
  cases order
  · exact (writeMetasList_blind _ _).bind fun _ => (writeInfosList_blind _ _).bind fun _ =>
      writeInstruction_blind _ _ _ _ _ _
  · exact (writeInfosList_blind _ _).bind fun _ => (writeMetasList_blind _ _).bind fun _ =>
      writeInstruction_blind _ _ _ _ _ _

/-- The last store of the tables is the instruction: its header names the metas. -/
private theorem header_words {order : CpiMarshalOrder} {L : CpiBufLayout} {program : AccountView} {ix : ByteSlice}
    {s u : SvmState} (top : L.ixPtr.toNat + 40 ≤ 2 ^ 64) (run : marshalLayout order L program ix s = .ok () u) :
    u.readU64 (L.ixPtr + 8) = L.metasPtr ∧ u.readU64 (L.ixPtr + 16) = UInt64.ofNat L.entries.length := by
  have last : ∃ w, CPI.writeInstruction L.ixPtr program.keyPtr L.metasPtr (UInt64.ofNat L.entries.length) ix.ptr
      ix.len w = .ok () u := by
    unfold marshalLayout at run
    cases order <;> dsimp only at run <;>
      (obtain ⟨⟨⟩, _, _, run⟩ := (bind_ok_iff ..).mp run
       obtain ⟨⟨⟩, w, _, run⟩ := (bind_ok_iff ..).mp run
       exact ⟨w, run⟩)
  obtain ⟨w, instr⟩ := last
  obtain ⟨_, _, _, _, _, mp, num, _⟩ := LeanSVM.Verify.writeInstruction_ok_spec _ _ _ _ _ _ w u top instr
  exact ⟨mp, num⟩

/-- **One call whose tables the program writes**: it runs the same under the guard, and the rest of the run gets a
state in which the accounts still hold. -/
theorem call_then [GuardCode] {C : Clear} (covers : ∀ m inv, Seen (CellByte true) m inv → C m inv)
    {order : CpiMarshalOrder} {L : CpiBufLayout} {program : AccountView} {ix : ByteSlice} {accs : List AccountView}
    {t : SvmState} {lo hi : Ptr} {next : UInt64 → SolanaM Unit} (holds : Holds accs t) (fit : L.Fits lo hi)
    (sp : t.stackSp = lo) (hiCell : hi.toNat ≤ stackCell.toNat) (programIn : program ∈ accs)
    (entriesIn : ∀ e ∈ L.entries, e.1 ∈ accs) (viewsIn : ∀ a ∈ L.views, a ∈ accs)
    (data : ix.ptr.toNat + ix.len.toNat ≤ stackCell.toNat)
    (rest : ∀ rc w, Holds accs w → w.stackSp = lo → w.cpiHandler = t.cpiHandler →
      next rc { w with cpiHandler := guardHandler C w.cpiHandler } =
        withCpi (guardHandler C w.cpiHandler) (next rc w)) :
    (marshalLayout order L program ix >>= fun _ =>
        sysInvokeSignedC L.ixPtr L.infosPtr (UInt64.ofNat L.views.length) L.groups L.count >>= next)
        { t with cpiHandler := guardHandler C t.cpiHandler } =
      withCpi (guardHandler C t.cpiHandler) ((marshalLayout order L program ix >>= fun _ =>
        sysInvokeSignedC L.ixPtr L.infosPtr (UInt64.ofNat L.views.length) L.groups L.count >>= next) t) := by
  change SolanaM.bind _ _ _ = withCpi _ (SolanaM.bind _ _ t)
  unfold SolanaM.bind
  rw [tables_blind order L program ix _ t]
  cases wrote : marshalLayout order L program ix t with
  | err c u => rfl
  | ok unit u =>
    dsimp only [withCpi]
    have cellTop : stackCell.toNat ≤ STACK_MEM_HI.toNat := by decide
    have cellAcc : stackCell.toNat + 8 ≤ ACC_MEM_LO.toNat := by decide
    have low : ∀ a : Ptr, CellByte true a → a.toNat < ACC_MEM_LO.toNat := fun a h => by have := h.2.2; omega
    have stackVis : ∀ (q : Ptr) (n : Nat), q.toNat + n ≤ stackCell.toNat → SpanVis (CellByte true) q n := by
      intro q n small off h cell
      have : (q + UInt64.ofNat off).toNat = q.toNat + off :=
        u64_add_ofNat_toNat_noWrap (by have := stackCell.toNat_lt; omega)
      have := cell.2.1
      omega
    have windows : ∀ a ∈ L.views, AccWindow a := fun a h => by
      have at_ := holds.input a (viewsIn a h)
      obtain ⟨cs, _, high, _⟩ := at_.recorded
      have := at_.low
      have gap : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      exact ⟨by omega, by omega⟩
    have scratch : CpiScratchFrame lo hi { t with stackSp := hi } t :=
      { sp := sp, handler := rfl, caller := rfl, txAlloc := rfl, slot := rfl, trace := rfl, privileges := rfl,
        outside := fun _ _ => rfl }
    obtain ⟨spec, frame⟩ := marshalLayout_spec (s₀ := { t with stackSp := hi }) fit scratch (Nat.le_refl _)
      windows wrote
    have input : ∀ a, InputAccount t a → InputAccount { t with stackSp := hi } a := fun a at_ =>
      ⟨at_.low, at_.recorded⟩
    have ix40 := fit.ixBounds.2
    have metas := fit.metasBounds.2
    have few := fit.metasCount
    have header := header_words (by have := hi.toNat_lt; omega) wrote
    have seen : Seen (CellByte true) u.mem (L.call.inv u) := by
      refine seen_of_spec (s := { t with stackSp := hi }) low spec (metasPtr := L.metasPtr) header.1 header.2
        (by omega) (stackVis _ _ (by omega)) (stackVis _ _ data) (input _ (holds.input _ programIn))
        (fun e h => input _ (holds.input _ (entriesIn e h))) (fun a h => input _ (holds.input _ (viewsIn a h)))
        holds.slots
    have kept : u.cpiHandler = t.cpiHandler := frame.handler
    have same := invoke_same L.ixPtr L.infosPtr (UInt64.ofNat L.views.length) L.groups L.count
      (guardHandler C t.cpiHandler) u (by
        rw [kept]
        exact ite_eq_left (covers _ _ seen))
    change SolanaM.bind _ _ _ = withCpi _ (SolanaM.bind _ _ u)
    unfold SolanaM.bind
    rw [same]
    cases run : sysInvokeSignedC L.ixPtr L.infosPtr (UInt64.ofNat L.views.length) L.groups L.count u with
    | err c w => rfl
    | ok rc w =>
      change next rc { w with cpiHandler := guardHandler C t.cpiHandler } =
        withCpi (guardHandler C t.cpiHandler) (next rc w)
      have above : ∀ a : Ptr, ACC_MEM_LO.toNat ≤ a.toNat → u.mem a = t.mem a := fun a h =>
        frame.outside a (.inr (by omega))
      have heldAt : Holds accs u := holds.of_same above frame.origDataLens (by rw [frame.sp, ← sp]; exact holds.stack)
      have infos : InfosOf accs u (invocation u.mem u.toMeta
          (L.ixPtr, L.infosPtr, UInt64.ofNat L.views.length, L.groups, L.count)) := by
        intro info h
        change info ∈ (L.call.inv u).infos at h
        rw [spec.infos] at h
        obtain ⟨a, inside, i, small, rfl⟩ := infos_at _ L.views _ info h
        have at_ := holds.input a (viewsIn a inside)
        obtain ⟨cs, _, high, _⟩ := at_.recorded
        have alow := at_.low
        refine ⟨a, viewsIn a inside, rfl, rfl, rfl, ?_, ?_⟩
        · have field : (a + ABI.accDataLenOffset).toNat = a.toNat + 80 :=
            u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
          refine LeanSVM.Verify.MemBytes.readU64_congr (s1 := { t with stackSp := hi }) (s2 := u) fun k small => ?_
          refine (above _ ?_).symm
          have : (a + ABI.accDataLenOffset + UInt64.ofNat k).toNat = a.toNat + 80 + k := by
            rw [u64_add_ofNat_toNat_noWrap (by omega), field]
          omega
        · have infosTop := fit.infosBounds.2
          have infosNum := fit.viewsCount
          have base := L.infosPtr.toNat_lt
          change (L.infosPtr + UInt64.ofNat (56 * i)).toNat + 24 ≤ _
          rw [u64_add_ofNat_toNat_noWrap (by omega)]
          omega
      have held : Holds accs w := heldAt.after infos run
      obtain ⟨_, _, _, _, stackKept, _, handlerKept, _⟩ := call_ok run
      have wHandler : w.cpiHandler = t.cpiHandler := handlerKept.trans kept
      have := rest rc w held (stackKept.trans frame.sp) wHandler
      rwa [wHandler] at this

end LeanSVM.Verify.CpiSafeRaw

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CpiSafeRaw."
