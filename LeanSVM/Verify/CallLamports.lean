import LeanSVM.Verify.TransactionHandlerCall
import LeanSVM.Verify.DslCreateRecordSlots

/-!
How many lamports two accounts can hold after a call that the runtime's writeback guard accepts
(`cpiCommittedWritebackOk`, which `Accepts` asks for).

The guard keeps the sum over the accounts the call may write. For a called program that is not linked, the writeback
drops a debit of an account that program does not own and keeps the matching credit, so the model alone only gives twice
the bound.
-/
set_option autoImplicit false

namespace LeanSVM.Verify
open LeanSVM

/-- If the writeback guard holds for what the call proposes, `mem'`, and any different accounts of the instruction held
less than `bound` lamports together before it, then two of them hold less than `2 * bound` after it. -/
def FundsKept (mem mem' : UInt64 → UInt8) (inv : CpiInvocation) (keys : List Pubkey) (c c' : Chain) : Prop :=
  cpiCommittedWritebackOk mem mem' inv = true → ∀ bound : Nat,
    (∀ ks : List Pubkey, ks.Nodup → (∀ k ∈ ks, k ∈ keys) →
      (ks.map fun k => (c.acctOrEmpty k).lamports.toNat).sum < bound) →
    ∀ a ∈ keys, ∀ b ∈ keys, a ≠ b →
      (c'.acctOrEmpty a).lamports.toNat + (c'.acctOrEmpty b).lamports.toNat < 2 * bound

namespace Handler
open LeanSVM.Verify ConstructiveChainAuto HandlerContract TxForward TxCommitFrame
open LeanSVM.Verify.CpiInvokeAuto (MetaEntry AccWindow SignedCpiCallSpec)

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- The accounts the guard sums, one for each lamport cell. -/
private theorem sum_listed (origMem prop : UInt64 → UInt8) (inv : CpiInvocation) :
    ∀ l : List CpiAccountInfo, ∃ l' : List CpiAccountInfo,
      (∀ i ∈ l', i ∈ l ∧ cpiMetaAllowsWrite origMem inv i = true) ∧ (l'.map (·.lamportsPtr)).Nodup ∧
      (∀ i ∈ l, cpiMetaAllowsWrite origMem inv i = true → ∃ i' ∈ l', i'.lamportsPtr = i.lamportsPtr) ∧
      ∀ mem, cpiLamportsSumDedup origMem prop inv mem l = (l'.map fun i => (memReadU64 mem i.lamportsPtr).toNat).sum
  | [] => ⟨[], fun _ h => (nomatch h), List.nodup_nil, fun _ h => (nomatch h), fun _ => rfl⟩
  | info :: rest => by
    obtain ⟨l', inside, nodup, covered, sum⟩ := sum_listed origMem prop inv rest
    have keep : (∀ i ∈ l', i ∈ info :: rest ∧ cpiMetaAllowsWrite origMem inv i = true) :=
      fun i h => ⟨List.mem_cons_of_mem _ (inside i h).1, (inside i h).2⟩
    cases writes : cpiMetaAllowsWrite origMem inv info with
    | false =>
      refine ⟨l', keep, nodup, fun i member w => ?_, fun mem => ?_⟩
      · rcases List.mem_cons.mp member with rfl | later
        · rw [writes] at w
          cases w
        · exact covered i later w
      · simp only [cpiLamportsSumDedup, writes, Bool.not_false, ↓reduceIte]
        exact sum mem
    | true =>
      cases again : rest.any (fun j => cpiMetaAllowsWrite origMem inv j && j.lamportsPtr == info.lamportsPtr) with
      | true =>
        refine ⟨l', keep, nodup, fun i member w => ?_, fun mem => ?_⟩
        · rcases List.mem_cons.mp member with rfl | later
          · obtain ⟨j, listed, both⟩ := List.any_eq_true.mp again
            simp only [Bool.and_eq_true, beq_iff_eq] at both
            obtain ⟨i', member', same⟩ := covered j listed both.1
            exact ⟨i', member', same.trans both.2⟩
          · exact covered i later w
        · simp only [cpiLamportsSumDedup, writes, Bool.not_true, Bool.false_eq_true, ↓reduceIte, again]
          exact sum mem
      | false =>
        have new : info.lamportsPtr ∉ l'.map (·.lamportsPtr) := by
          intro listed
          obtain ⟨j, member, same⟩ := List.mem_map.mp listed
          have := List.any_eq_false.mp again j (inside j member).1
          simp [(inside j member).2, same] at this
        refine ⟨info :: l', fun i member => ?_, ?_, fun i member w => ?_, fun mem => ?_⟩
        · rcases List.mem_cons.mp member with rfl | later
          · exact ⟨List.mem_cons_self, writes⟩
          · exact keep i later
        · rw [List.map_cons, List.nodup_cons]
          exact ⟨new, nodup⟩
        · rcases List.mem_cons.mp member with rfl | later
          · exact ⟨_, List.mem_cons_self, rfl⟩
          · obtain ⟨i', member', same⟩ := covered i later w
            exact ⟨i', List.mem_cons_of_mem _ member', same⟩
        · simp only [cpiLamportsSumDedup, writes, Bool.not_true, Bool.false_eq_true, ↓reduceIte, again,
            List.map_cons, List.sum_cons, sum mem]

private theorem two_parts {α : Type} (f : α → Nat) (p q : α → Bool) (apart : ∀ x, p x = true → q x = true → False) :
    ∀ l : List α, ((l.filter p).map f).sum + ((l.filter q).map f).sum ≤ (l.map f).sum
  | [] => Nat.le_refl 0
  | x :: l => by
    have rest := two_parts f p q apart l
    cases hp : p x <;> cases hq : q x <;>
      simp only [List.filter_cons, hp, hq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
    · omega
    · omega
    · omega
    · exact (apart x hp hq).elim

private theorem le_sum_map {α : Type} (f : α → Nat) {x : α} : ∀ {l : List α}, x ∈ l → f x ≤ (l.map f).sum
  | y :: l, member => by
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp member with rfl | later
    · omega
    · have := le_sum_map f later
      omega

theorem commitIx_untouched (s : SvmState) (k : Pubkey) (readonly : metaIsWritable ms k = false) :
    (commitIx c ms sg s).accts k = c.accts k := by
  have go : ∀ (list : List TxAccMeta) (idx : Nat) (specs : List SerializedAccSpec) (acc : Pubkey → Option ChainAcct),
      commitIxAcctsGo ms (txAccSpecs c ms sg) s idx list specs acc k = acc k := by
    intro list
    induction list with
    | nil => intros; rfl
    | cons m list ih =>
      intro idx specs acc
      cases specs with
      | nil => rfl
      | cons spec specs =>
        unfold commitIxAcctsGo
        dsimp only
        rw [ih]
        split
        · next writes =>
          have other : (k == m.key) = false := by
            refine beq_eq_false_iff_ne.mpr fun same => ?_
            simp only [Bool.and_eq_true] at writes
            rw [← same, readonly] at writes
            exact nomatch writes.1
          simp only [other, Bool.false_eq_true, ↓reduceIte]
        · rfl
  exact go _ _ _ _

/-- One slot, with the room to grow behind it, is outside every window that the info of another slot allows. -/
theorem off_slot (b : TxSlotBundle c ms sg ix pid ms.length) {J K : Fin ms.length}
    (ndJ : b.nonDup J = true) (ndK : b.nonDup K = true) (differ : K ≠ J)
    {w : SvmState} (mem prop : Ptr → UInt8) (inv : CpiInvocation) (mode : CpiWritebackMode) {r y : Ptr}
    (low : r.toNat + 24 ≤ STACK_MEM_HI.toNat)
    (len : (w.readU64 (b.slotPtr K.val + ABI.accDataLenOffset)).toNat = (b.acct K).data.size)
    (lo : (b.slotPtr J.val).toNat ≤ y.toNat)
    (hi : y.toNat < (b.slotPtr J.val).toNat + 88 + (b.acct J).data.size + 10240) :
    cpiAccountWritable mem prop inv (expectedCpiInfo w r (b.slotPtr K.val)) y mode = false := by
  have ySlot : inSlotFull (b.slotPtr J.val) (b.acct J).data.size y := by
    unfold inSlotFull inSpanNat
    have room : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    omega
  have outside : ¬ inSlotFull (b.slotPtr K.val) (b.acct K).data.size y :=
    inSlotFull_disjoint_of_ne c ms sg ix pid b.hB K.isLt J.isLt (fun h => differ (Fin.ext h))
      (b.hNonDup _ ndK) (b.hNonDup _ ndJ) ySlot
  unfold inSlotFull inSpanNat at outside
  have room : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have room' : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have high : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have J_ := (b.slot_info ndJ).1
  have K_ : ACC_MEM_LO.toNat ≤ (b.slotPtr K.val).toNat ∧
      (b.slotPtr K.val).toNat + 88 + (b.acct K).data.size + 10240 < 2 ^ 64 :=
    ⟨(b.slot_info ndK).1, (b.slot_info ndK).2.1⟩
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have l8 : (b.slotPtr K.val + ABI.accLamportsOffset).toNat = (b.slotPtr K.val).toNat + 72 :=
    (u64_add_toNat_noWrap (by omega)).trans (by rw [h72])
  have l16 : (b.slotPtr K.val + ABI.accLamportsOffset + 8).toNat = (b.slotPtr K.val).toNat + 80 :=
    (u64_add_toNat_noWrap (by omega)).trans (by rw [l8, h8])
  have o8 : (AccountView.ownerPtr (b.slotPtr K.val)).toNat = (b.slotPtr K.val).toNat + 40 :=
    ownerPtr_toNat_of_lt (by omega)
  have d8 : (AccountView.dataPtr (b.slotPtr K.val)).toNat = (b.slotPtr K.val).toNat + 88 :=
    dataPtr_toNat_of_lt (by omega)
  have K88 : (b.slotPtr K.val).toNat + 88 ≤ 2 ^ 64 := by omega
  have window : AccWindow (b.slotPtr K.val) := ⟨by omega, K88⟩
  refine CpiInvokeAuto.cpiAccountWritable_false_of_outside (s := w) low (Or.inr (by omega)) window mode
    (Or.inr ⟨by rw [l8]; omega, Or.inr ⟨by omega, by omega, ?_, ?_⟩⟩)
  · rw [d8, len]
    omega
  · rw [d8, len]
    omega

/-- The lamports and the length of one slot are outside every window that the info of another slot allows. -/
theorem off_header (b : TxSlotBundle c ms sg ix pid ms.length) {J K : Fin ms.length}
    (ndJ : b.nonDup J = true) (ndK : b.nonDup K = true) (differ : K ≠ J)
    {w : SvmState} (mem prop : Ptr → UInt8) (inv : CpiInvocation) (mode : CpiWritebackMode) {r y : Ptr}
    (low : r.toNat + 24 ≤ STACK_MEM_HI.toNat)
    (len : (w.readU64 (b.slotPtr K.val + ABI.accDataLenOffset)).toNat = (b.acct K).data.size)
    (lo : (b.slotPtr J.val).toNat + 72 ≤ y.toNat) (hi : y.toNat < (b.slotPtr J.val).toNat + 88) :
    cpiAccountWritable mem prop inv (expectedCpiInfo w r (b.slotPtr K.val)) y mode = false :=
  off_slot b ndJ ndK differ mem prop inv mode low len (by omega) (by omega)

/-- What holds of every first-occurrence slot when the call is made. -/
theorem slot_facts (b : TxSlotBundle c ms sg ix pid ms.length) {before w u : SvmState}
    {dirty : List (Fin ms.length)}
    (memory : MemStackOr b.sPre before (dirtyData b dirty))
    (keep : ∀ a : Ptr, STACK_MEM_HI.toNat ≤ a.toNat → w.mem a = before.mem a)
    (stackHigh : w.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {call : CpiCallArgs} {program : AccountView} {ixSlice : ByteSlice} {entries : List MetaEntry}
    {views : List AccountView}
    (wire : CpiInvokeAuto.CpiInvokeSpec w u call program ixSlice entries views) (J : Fin ms.length)
    (nd : b.nonDup J = true) :
    (ACC_MEM_LO.toNat ≤ (b.slotPtr J.val).toNat ∧
      (b.slotPtr J.val).toNat + 88 + (b.acct J).data.size + 10240 < 2 ^ 64) ∧
    u.readU64 (b.slotPtr J.val + ABI.accLamportsOffset) = (c.acctOrEmpty (b.key J)).lamports ∧
    readPubkey u (AccountView.keyPtr (b.slotPtr J.val)) = b.key J ∧
    (w.readU64 (b.slotPtr J.val + ABI.accDataLenOffset)).toNat = (b.acct J).data.size := by
  have high : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have info := b.slot_info nd
  have slot : ACC_MEM_LO.toNat ≤ (b.slotPtr J.val).toNat ∧
      (b.slotPtr J.val).toNat + 88 + (b.acct J).data.size + 10240 < 2 ^ 64 := ⟨info.1, info.2.1⟩
  have header : AccMemUnchanged b.sPre u (b.slotPtr J.val) 88 := by
    intro x inside
    have was := b.hdr_unchanged_of_inDirtyDataSlots memory nd x inside
    have far : STACK_MEM_HI.toNat ≤ x.toNat := by
      have := slot.1
      have := inside.1
      omega
    exact was.trans ((wire.above x (by omega)).trans (keep x far)).symm
  have here := b.slot_hdr_info_of_unchanged nd header
  refine ⟨slot, ?_, here.1, ?_⟩
  · have span : SpanValid (b.slotPtr J.val) 88 := by
      have := slot.2
      have h88 : (88 : UInt64).toNat = 88 := rfl
      exact ⟨by omega, by omega⟩
    have held : b.sPre.readU64 (b.slotPtr J.val + ABI.accLamportsOffset) = (c.acctOrEmpty (b.key J)).lamports :=
      info.2.2.2.2.2.1
    exact (header.readU64 (off := ABI.accLamportsOffset) span (by decide)).symm.trans held
  · have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have at_ : (b.slotPtr J.val + ABI.accDataLenOffset).toNat = (b.slotPtr J.val).toNat + 80 :=
      (u64_add_toNat_noWrap (by omega)).trans (by rw [h80])
    have eq : memEqRange w.mem u.mem (b.slotPtr J.val + ABI.accDataLenOffset) 8 := fun z inside => by
      have := inside.1
      exact (wire.above z (by omega)).symm
    have held : w.readU64 (b.slotPtr J.val + ABI.accDataLenOffset) =
        u.readU64 (b.slotPtr J.val + ABI.accDataLenOffset) := readU64_eq_of_memEqRange (by omega) eq
    rw [held, here.2.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt]
    omega

/-- Each active info of the call is the info of a first-occurrence slot. -/
theorem info_slot (b : TxSlotBundle c ms sg ix pid ms.length) {w u : SvmState}
    {call : CpiCallArgs} {program : AccountView} {ixSlice : ByteSlice} {entries : List MetaEntry}
    {views : List AccountView}
    (wire : CpiInvokeAuto.CpiInvokeSpec w u call program ixSlice entries views)
    (named : ∀ a ∈ views, ∃ J : Fin ms.length, b.nonDup J = true ∧ a = b.slotPtr J.val)
    (info : CpiAccountInfo) (member : info ∈ cpiActiveInfos u.mem (call.inv u)) :
    ∃ J : Fin ms.length, b.nonDup J = true ∧ info = expectedCpiInfo w info.infoPtr (b.slotPtr J.val) ∧
      info.infoPtr.toNat + 24 ≤ STACK_MEM_HI.toNat := by
  have listed := cpiActiveInfos_mem member
  rw [wire.infos] at listed
  obtain ⟨view, viewIn, same, -, hi⟩ := CallRecord.info_of_mem _ views wire.infosEnd listed
  obtain ⟨J, nd, rfl⟩ := named view viewIn
  have := wire.infosEnd
  exact ⟨J, nd, same, by omega⟩

/-- A lamport cell of a first-occurrence slot holds, after the call, what the call proposes if some info may write
it, and what it held otherwise. -/
private theorem lamports_after (b : TxSlotBundle c ms sg ix pid ms.length) {before w u : SvmState}
    {dirty : List (Fin ms.length)}
    (memory : MemStackOr b.sPre before (dirtyData b dirty))
    (keep : ∀ a : Ptr, STACK_MEM_HI.toNat ≤ a.toNat → w.mem a = before.mem a)
    (stackHigh : w.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {call : CpiCallArgs} {program : AccountView} {ixSlice : ByteSlice} {entries : List MetaEntry}
    {views : List AccountView}
    (wire : CpiInvokeAuto.CpiInvokeSpec w u call program ixSlice entries views)
    (named : ∀ a ∈ views, ∃ J : Fin ms.length, b.nonDup J = true ∧ a = b.slotPtr J.val)
    {done : SvmState} (signed : SignedCpiCallSpec call u done) (J : Fin ms.length) (nd : b.nonDup J = true) :
    done.readU64 (b.slotPtr J.val + ABI.accLamportsOffset) =
      if cpiAddrWritable u.mem (CpiInvokeAuto.proposal call u) (call.inv u) (b.slotPtr J.val + ABI.accLamportsOffset)
        (cpiModeOf u (call.inv u)) then
        memReadU64 (CpiInvokeAuto.proposal call u) (b.slotPtr J.val + ABI.accLamportsOffset)
      else u.readU64 (b.slotPtr J.val + ABI.accLamportsOffset) := by
  let prop := CpiInvokeAuto.proposal call u
  let inv := call.inv u
  let mode := cpiModeOf u inv
  let lamCell : Fin ms.length → Ptr := fun J => b.slotPtr J.val + ABI.accLamportsOffset
  have facts := slot_facts b memory keep stackHigh wire
  have cellNat : ∀ J : Fin ms.length, b.nonDup J = true → (lamCell J).toNat = (b.slotPtr J.val).toNat + 72 :=
    fun J nd => by
      have := (facts J nd).1.2
      have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
      exact (u64_add_toNat_noWrap (by omega)).trans (by rw [h72])
  have dataLen := fun K ndK => (facts K ndK).2.2.2
  have shape := info_slot b wire named
  change done.readU64 (lamCell J) =
    if cpiAddrWritable u.mem prop inv (lamCell J) mode then memReadU64 prop (lamCell J) else u.readU64 (lamCell J)
  -- the eight bytes of a lamport cell are written back together
  have uniform : ∀ J : Fin ms.length, b.nonDup J = true → ∀ x : Ptr, (lamCell J).toNat ≤ x.toNat →
      x.toNat < (lamCell J).toNat + 8 →
      cpiAddrWritable u.mem prop inv x mode = cpiAddrWritable u.mem prop inv (lamCell J) mode := by
    intro J nd x lo hi
    unfold cpiAddrWritable
    have each : ∀ info ∈ cpiActiveInfos u.mem inv,
        cpiAccountWritable u.mem prop inv info x mode = cpiAccountWritable u.mem prop inv info (lamCell J) mode := by
      intro info member
      obtain ⟨K, ndK, same, low⟩ := shape info member
      have cell := cellNat J nd
      by_cases mine : K = J
      · subst mine
        have ptr : info.lamportsPtr = lamCell K := by
          rw [same]
          rfl
        have within : ∀ y : Ptr, (lamCell K).toNat ≤ y.toNat → y.toNat < (lamCell K).toNat + 8 →
            y - info.lamportsPtr < 8 := fun y l h => by
          have h8 : (8 : UInt64).toNat = 8 := rfl
          rw [ptr, UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le y _ (UInt64.le_iff_toNat_le.mpr l)]
          omega
        unfold cpiAccountWritable cpiWriteWindowOf
        split
        · rfl
        · next made =>
          split at made
          · cases made
          · cases made
            dsimp only [CpiWriteWindow.contains]
            rw [decide_eq_true (within x lo hi), decide_eq_true (within _ (Nat.le_refl _) (by omega))]
            cases committed : (mode == CpiWritebackMode.committed) <;>
              cases owned : memEq32 u.mem info.ownerPtr inv.progKeyPtr <;> simp
      · have other : ∀ y : Ptr, (lamCell J).toNat ≤ y.toNat → y.toNat < (lamCell J).toNat + 8 →
            cpiAccountWritable u.mem prop inv info y mode = false := by
          intro y l h
          rw [same]
          exact off_header b nd ndK mine u.mem prop inv mode low (dataLen K ndK) (by omega) (by omega)
        rw [other x lo hi, other _ (Nat.le_refl _) (by omega)]
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    exact ⟨fun ⟨i, m, h⟩ => ⟨i, m, (each i m).symm.trans h⟩, fun ⟨i, m, h⟩ => ⟨i, m, (each i m).trans h⟩⟩
  have size := (facts J nd).1.2
  have cell := cellNat J nd
  have pick : ∀ (flag : Bool), cpiAddrWritable u.mem prop inv (lamCell J) mode = flag →
      done.readU64 (lamCell J) = ({ u with mem := if flag then prop else u.mem } : SvmState).readU64 (lamCell J) := by
    intro flag is
    refine readU64_eq_of_memEqRange (by omega) fun x inside => ?_
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have same := uniform J nd x inside.1 (by have := inside.2; omega)
    refine (signed.writeback x).trans ?_
    change (if cpiAddrWritable u.mem prop inv x mode then prop x else u.mem x) = _
    rw [same, is]
    cases flag <;> rfl
  cases flag : cpiAddrWritable u.mem prop inv (lamCell J) mode with
  | true =>
    refine (pick true flag).trans ?_
    rw [memReadU64_eq_readU64 { u with mem := prop }]
    rfl
  | false => exact pick false flag

/-- Writes to account data leave every account its lamports. -/
theorem commitIx_lamports_of_data (bounds : AgaveTxBounds c ms sg ix) {s : SvmState} {dirty : List (Fin ms.length)}
    (memory : MemStackOr (canonical (ix := ix) (sg := sg) bounds pid).sPre s
      (dirtyData (canonical (ix := ix) (sg := sg) bounds pid) dirty)) (k : Pubkey) :
    ((commitIx c ms sg s).acctOrEmpty k).lamports = (c.acctOrEmpty k).lamports := by
  cases writable : metaIsWritable ms k with
  | false =>
    unfold Chain.acctOrEmpty
    rw [commitIx_untouched s k writable]
  | true =>
    obtain ⟨j, hj, key, nodup, committed⟩ := DslCreateRecord.commitIx_writable_slot c ms sg s writable
    let b : TxSlotBundle c ms sg ix pid ms.length := canonical bounds pid
    let J : Fin ms.length := ⟨j, hj⟩
    have nd : b.nonDup J = true := by simp only [b, J, canonical, nodup, Bool.not_false]
    have held : (commitIx c ms sg s).acctOrEmpty k =
        readChainAcctFromSlot s k (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) (c.acctOrEmpty k).executable := by
      unfold Chain.acctOrEmpty at committed ⊢
      rw [committed]
    have info := b.slot_info nd
    have span : SpanValid (b.slotPtr J.val) 88 := by
      have high : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      have := info.1
      have := info.2.1
      have h88 : (88 : UInt64).toNat = 88 := rfl
      exact ⟨by omega, by omega⟩
    have header := b.hdr_unchanged_of_inDirtyDataSlots memory nd
    have before_ : b.sPre.readU64 (b.slotPtr J.val + ABI.accLamportsOffset) = (c.acctOrEmpty (b.key J)).lamports :=
      info.2.2.2.2.2.1
    have now : s.readU64 (b.slotPtr J.val + ABI.accLamportsOffset) = (c.acctOrEmpty (b.key J)).lamports :=
      (header.readU64 (off := ABI.accLamportsOffset) span (by decide)).symm.trans before_
    have keyJ : b.key J = k := key
    rw [held, ← keyJ]
    exact now

/-- `FundsKept` for the call that the tables of `views` describe, each view the slot of a first occurrence. -/
theorem funds_of_tables (bounds : AgaveTxBounds c ms sg ix) {dirty : List (Fin ms.length)}
    {before w u done : SvmState}
    (memory : MemStackOr (canonical (ix := ix) (sg := sg) bounds pid).sPre before
      (dirtyData (canonical (ix := ix) (sg := sg) bounds pid) dirty))
    (keep : ∀ a : Ptr, STACK_MEM_HI.toNat ≤ a.toNat → w.mem a = before.mem a)
    (stackHigh : w.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {call : CpiCallArgs} {program : AccountView} {ixSlice : ByteSlice} {entries : List MetaEntry}
    {views : List AccountView}
    (wire : CpiInvokeAuto.CpiInvokeSpec w u call program ixSlice entries views)
    (named : ∀ a ∈ views, ∃ J : Fin ms.length, (canonical (ix := ix) (sg := sg) bounds pid).nonDup J = true ∧
      a = (canonical (ix := ix) (sg := sg) bounds pid).slotPtr J.val)
    (signed : SignedCpiCallSpec call u done) :
    FundsKept u.mem (CpiInvokeAuto.proposal call u) (call.inv u) (ms.map (·.key)) c (commitIx c ms sg done) := by
  intro accepted bound fit a aIn b' bIn ne
  let b : TxSlotBundle c ms sg ix pid ms.length := canonical bounds pid
  let prop := CpiInvokeAuto.proposal call u
  let inv := call.inv u
  let mode := cpiModeOf u inv
  have high : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have facts := slot_facts b memory keep stackHigh wire
  have shape := info_slot b wire (w := w) (u := u) named
  have after := fun J nd => lamports_after b memory keep stackHigh wire named signed J nd
  let lamCell : Fin ms.length → Ptr := fun J => b.slotPtr J.val + ABI.accLamportsOffset
  have slotAt := fun J nd => (facts J nd).1
  have cellNat : ∀ J : Fin ms.length, b.nonDup J = true → (lamCell J).toNat = (b.slotPtr J.val).toNat + 72 :=
    fun J nd => by
      have := (slotAt J nd).2
      have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
      exact (u64_add_toNat_noWrap (by omega)).trans (by rw [h72])
  have lamOld : ∀ J : Fin ms.length, b.nonDup J = true →
      u.readU64 (lamCell J) = (c.acctOrEmpty (b.key J)).lamports := fun J nd => (facts J nd).2.1
  have keyAt := fun J nd => (facts J nd).2.2.1
  have dataLen := fun J nd => (facts J nd).2.2.2
  have sameKey : ∀ J K : Fin ms.length, b.nonDup J = true → b.nonDup K = true → b.key J = b.key K → J = K := by
    intro J K ndJ ndK same
    refine Fin.ext (Classical.byContradiction fun apart => ?_)
    exact txAccSpecs_nonDup_key_ne c ms sg (Nat.lt_of_lt_of_le J.isLt b.hLen) (Nat.lt_of_lt_of_le K.isLt b.hLen)
      apart (b.hNonDup _ ndJ) (b.hNonDup _ ndK) same
  obtain ⟨l', inside, nodup, covered, sum⟩ := sum_listed u.mem prop inv (cpiActiveInfos u.mem inv)
  have conserved := committed_lamports_conserved_nat u.mem prop inv accepted
  rw [sum, sum] at conserved
  let keyOf : CpiAccountInfo → Pubkey := fun i => readPubkey u i.keyPtr
  let new : CpiAccountInfo → Nat := fun i => (memReadU64 prop i.lamportsPtr).toNat
  have slotOf : ∀ i ∈ l', ∃ J : Fin ms.length, b.nonDup J = true ∧ i.lamportsPtr = lamCell J ∧
      keyOf i = b.key J := by
    intro i member
    obtain ⟨J, nd, same, -⟩ := shape i (inside i member).1
    refine ⟨J, nd, by rw [same]; rfl, ?_⟩
    change readPubkey u i.keyPtr = _
    rw [same]
    exact keyAt J nd
  have inKeys : ∀ J : Fin ms.length, b.key J ∈ ms.map (·.key) := fun J =>
    List.mem_map.mpr ⟨_, List.getElem_mem (Nat.lt_of_lt_of_le J.isLt b.hLen), rfl⟩
  have keysNodup : (l'.map keyOf).Nodup := by
    have distinct : l'.Pairwise fun i j => i.lamportsPtr ≠ j.lamportsPtr := List.pairwise_map.mp nodup
    refine List.pairwise_map.mpr (distinct.imp_of_mem fun {i j} mi mj apart same => apart ?_)
    obtain ⟨J, ndJ, ptrJ, keyJ⟩ := slotOf i mi
    obtain ⟨K, ndK, ptrK, keyK⟩ := slotOf j mj
    rw [keyJ, keyK] at same
    rw [ptrJ, ptrK, sameKey J K ndJ ndK same]
  have total : (l'.map new).sum < bound := by
    have olds : (l'.map fun i => (memReadU64 u.mem i.lamportsPtr).toNat) =
        (l'.map keyOf).map fun k => (c.acctOrEmpty k).lamports.toNat := by
      rw [List.map_map]
      refine List.map_congr_left fun i member => ?_
      obtain ⟨J, nd, ptr, key⟩ := slotOf i member
      change _ = (c.acctOrEmpty (keyOf i)).lamports.toNat
      rw [ptr, key, memReadU64_eq_readU64 u]
      exact congrArg UInt64.toNat (lamOld J nd)
    change (l'.map fun i => (memReadU64 prop i.lamportsPtr).toNat).sum < bound
    rw [conserved, olds]
    refine fit _ keysNodup fun k member => ?_
    obtain ⟨i, listed, rfl⟩ := List.mem_map.mp member
    obtain ⟨J, -, -, key⟩ := slotOf i listed
    rw [key]
    exact inKeys J
  let part : Pubkey → Nat := fun k => ((l'.filter fun i => decide (keyOf i = k)).map new).sum
  have bounded : ∀ k ∈ ms.map (·.key), ((commitIx c ms sg done).acctOrEmpty k).lamports.toNat ≤
      (c.acctOrEmpty k).lamports.toNat + part k := by
    intro k _
    cases writable : metaIsWritable ms k with
    | false =>
      unfold Chain.acctOrEmpty
      rw [commitIx_untouched done k writable]
      exact Nat.le_add_right _ _
    | true =>
      obtain ⟨j, hj, key, nodup_, committed⟩ := DslCreateRecord.commitIx_writable_slot c ms sg done writable
      let J : Fin ms.length := ⟨j, hj⟩
      have nd : b.nonDup J = true := by simp only [b, J, canonical, nodup_, Bool.not_false]
      have keyJ : b.key J = k := key
      have held : (commitIx c ms sg done).acctOrEmpty k =
          readChainAcctFromSlot done k (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) (c.acctOrEmpty k).executable := by
        unfold Chain.acctOrEmpty at committed ⊢
        rw [committed]
      rw [held]
      change (done.readU64 (lamCell J)).toNat ≤ _
      rw [after J nd]
      split
      · next flag =>
        obtain ⟨info, member, allows⟩ := List.any_eq_true.mp flag
        obtain ⟨K, ndK, same, low⟩ := shape info member
        have writes : cpiMetaAllowsWrite u.mem inv info = true := by
          cases h : cpiMetaAllowsWrite u.mem inv info with
          | true => rfl
          | false =>
            unfold cpiAccountWritable cpiWriteWindowOf at allows
            rw [h] at allows
            cases allows
        -- only the info of this slot reaches its lamport cell
        have mine : K = J := by
          refine Classical.byContradiction fun differ => ?_
          have cell := cellNat J nd
          have no : cpiAccountWritable u.mem prop inv (expectedCpiInfo w info.infoPtr (b.slotPtr K.val)) (lamCell J)
              mode = false :=
            off_header b nd ndK differ u.mem prop inv mode low (dataLen K ndK) (by omega) (by omega)
          rw [← same, allows] at no
          exact nomatch no
        have ptr : info.lamportsPtr = lamCell J := by
          rw [same, mine]
          rfl
        obtain ⟨i', member', samePtr⟩ := covered info member writes
        have keyi : keyOf i' = k := by
          obtain ⟨M, ndM, ptrM, keyM⟩ := slotOf i' member'
          have cellEq : lamCell M = lamCell J := ptrM.symm.trans (samePtr.trans ptr)
          have : M = J := by
            refine Classical.byContradiction fun differ => ?_
            have cJ := cellNat J nd
            have cM := cellNat M ndM
            have ySlot : inSlotFull (b.slotPtr J.val) (b.acct J).data.size (lamCell J) := by
              unfold inSlotFull inSpanNat
              have room : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
              omega
            have outside := inSlotFull_disjoint_of_ne c ms sg ix pid b.hB M.isLt J.isLt
              (fun h => differ (Fin.ext h)) (b.hNonDup _ ndM) (b.hNonDup _ nd) ySlot
            change ¬ inSlotFull (b.slotPtr M.val) (b.acct M).data.size (lamCell J) at outside
            unfold inSlotFull inSpanNat at outside
            have room : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
            have := congrArg UInt64.toNat cellEq
            omega
          rw [keyM, this, keyJ]
        have value : (memReadU64 prop (lamCell J)).toNat = new i' := by
          change _ = (memReadU64 prop i'.lamportsPtr).toNat
          rw [samePtr, ptr]
        rw [value]
        refine Nat.le_trans (le_sum_map new ((List.mem_filter (p := fun i => decide (keyOf i = k))).mpr
          ⟨member', decide_eq_true keyi⟩)) ?_
        exact Nat.le_add_left _ _
      · rw [lamOld J nd, keyJ]
        exact Nat.le_add_right _ _
  have parts : part a + part b' ≤ (l'.map new).sum :=
    two_parts new _ _ (fun i p q => ne ((of_decide_eq_true p).symm.trans (of_decide_eq_true q))) l'
  have before_ : (c.acctOrEmpty a).lamports.toNat + (c.acctOrEmpty b').lamports.toNat < bound := by
    have := fit [a, b'] (by simp [ne]) (fun k member => by
      rcases List.mem_cons.mp member with rfl | later
      · exact aIn
      · rw [List.mem_singleton.mp later]
        exact bIn)
    simpa using this
  have := bounded a aIn
  have := bounded b' bIn
  omega

/-- A writable account that the called program does not own keeps its owner and data through a call to a program that
is not linked: only its lamports can grow. -/
theorem foreign_of_tables (bounds : AgaveTxBounds c ms sg ix) {dirty : List (Fin ms.length)}
    {before w u done : SvmState}
    (memory : MemStackOr (canonical (ix := ix) (sg := sg) bounds pid).sPre before
      (dirtyData (canonical (ix := ix) (sg := sg) bounds pid) dirty))
    (keep : ∀ a : Ptr, STACK_MEM_HI.toNat ≤ a.toNat → w.mem a = before.mem a)
    (stackHigh : w.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {call : CpiCallArgs} {program : AccountView} {ixSlice : ByteSlice} {entries : List MetaEntry}
    {views : List AccountView}
    (wire : CpiInvokeAuto.CpiInvokeSpec w u call program ixSlice entries views)
    (named : ∀ a ∈ views, ∃ J : Fin ms.length, (canonical (ix := ix) (sg := sg) bounds pid).nonDup J = true ∧
      a = (canonical (ix := ix) (sg := sg) bounds pid).slotPtr J.val)
    (signed : SignedCpiCallSpec call u done) (direct : cpiModeOf u (call.inv u) = .direct)
    (J : Fin ms.length) (nd : (canonical (ix := ix) (sg := sg) bounds pid).nonDup J = true)
    (writable : metaIsWritable ms ((canonical (ix := ix) (sg := sg) bounds pid).key J) = true)
    (other : memEq32 u.mem (AccountView.ownerPtr ((canonical (ix := ix) (sg := sg) bounds pid).slotPtr J.val))
      (call.inv u).progKeyPtr = false) :
    let k := (canonical (ix := ix) (sg := sg) bounds pid).key J
    ∃ l : UInt64, ((commitIx c ms sg before).acctOrEmpty k).lamports.toNat ≤ l.toNat ∧
      (commitIx c ms sg done).acctOrEmpty k = { (commitIx c ms sg before).acctOrEmpty k with lamports := l } := by
  intro k
  let b : TxSlotBundle c ms sg ix pid ms.length := canonical bounds pid
  let prop := CpiInvokeAuto.proposal call u
  let inv := call.inv u
  have high : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have facts := slot_facts b memory keep stackHigh wire
  have shape := info_slot b wire (w := w) (u := u) named
  obtain ⟨⟨slotLo, slotHi⟩, lamOld, -, lenW⟩ := facts J nd
  -- above the stack, the call was made on what the handler left
  have same : ∀ x : Ptr, (b.slotPtr J.val).toNat ≤ x.toNat → u.mem x = before.mem x := fun x far => by
    have : STACK_MEM_HI.toNat ≤ x.toNat := by omega
    exact (wire.above x (by omega)).trans (keep x this)
  have kept : ∀ x : Ptr, (b.slotPtr J.val).toNat + 40 ≤ x.toNat →
      x.toNat < (b.slotPtr J.val).toNat + 88 + (b.acct J).data.size →
      (x.toNat < (b.slotPtr J.val).toNat + 72 ∨ (b.slotPtr J.val).toNat + 80 ≤ x.toNat) → done.mem x = u.mem x := by
    intro x lo hi notLamports
    have no : cpiAddrWritable u.mem prop inv x (cpiModeOf u inv) = false := by
      unfold cpiAddrWritable
      rw [List.any_eq_false]
      intro info member
      rw [Bool.not_eq_true]
      obtain ⟨K, ndK, shaped, low⟩ := shape info member
      rw [shaped]
      by_cases mine : K = J
      · subst mine
        have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
        have l8 : (b.slotPtr K.val + ABI.accLamportsOffset).toNat = (b.slotPtr K.val).toNat + 72 :=
          (u64_add_toNat_noWrap (by omega)).trans (by rw [h72])
        have window : AccWindow (b.slotPtr K.val) := ⟨by omega, by omega⟩
        refine CpiInvokeAuto.cpiAccountWritable_false_of_outside (s := w) low (Or.inr (by omega)) window _
          (Or.inr ⟨by rw [l8]; omega, Or.inl ⟨other, direct⟩⟩)
      · exact off_slot b nd ndK mine u.mem prop inv _ low (facts K ndK).2.2.2 (by omega) (by omega)
    refine (signed.writeback x).trans ?_
    change (if cpiAddrWritable u.mem prop inv x (cpiModeOf u inv) then prop x else u.mem x) = _
    rw [no]
    rfl
  have grew : (u.readU64 (b.slotPtr J.val + ABI.accLamportsOffset)).toNat ≤
      (done.readU64 (b.slotPtr J.val + ABI.accLamportsOffset)).toNat := by
    rw [lamports_after b memory keep stackHigh wire named signed J nd]
    split
    · next yes =>
      unfold cpiAddrWritable at yes
      obtain ⟨info, member, may⟩ := List.any_eq_true.mp yes
      obtain ⟨K, ndK, shaped, low⟩ := shape info member
      have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
      have cell : (b.slotPtr J.val + ABI.accLamportsOffset).toNat = (b.slotPtr J.val).toNat + 72 :=
        (u64_add_toNat_noWrap (by omega)).trans (by rw [h72])
      have mine : K = J := Classical.byContradiction fun differ => by
        rw [shaped, off_header b nd ndK differ u.mem prop inv _ low (facts K ndK).2.2.2 (by omega) (by omega)] at may
        exact Bool.false_ne_true may
      subst mine
      have owner : info.ownerPtr = AccountView.ownerPtr (b.slotPtr K.val) := by
        rw [shaped]
        rfl
      have ptr : info.lamportsPtr = b.slotPtr K.val + ABI.accLamportsOffset := by
        rw [shaped]
        rfl
      unfold cpiAccountWritable cpiWriteWindowOf at may
      split at may
      · cases may
      · next made =>
        split at made
        · cases made
        · cases made
          dsimp only [CpiWriteWindow.contains] at may
          have unowned : memEq32 u.mem info.ownerPtr inv.progKeyPtr = false := owner ▸ other
          have mode : cpiModeOf u inv = .direct := direct
          rw [unowned, mode, ptr] at may
          simp only [show (CpiWritebackMode.direct == CpiWritebackMode.committed) = false from rfl, Bool.false_or,
            Bool.false_and, Bool.or_false, Bool.and_eq_true, decide_eq_true_eq] at may
          have le := UInt64.le_iff_toNat_le.mp may.1
          rw [memReadU64_eq_readU64 u] at le
          exact le
    · exact Nat.le_refl _
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have cellLam : (b.slotPtr J.val + ABI.accLamportsOffset).toNat = (b.slotPtr J.val).toNat + 72 :=
    (u64_add_toNat_noWrap (by omega)).trans (by rw [h72])
  have cellLen : (b.slotPtr J.val + ABI.accDataLenOffset).toNat = (b.slotPtr J.val).toNat + 80 :=
    (u64_add_toNat_noWrap (by omega)).trans (by rw [h80])
  have lamBefore : before.readU64 (b.slotPtr J.val + ABI.accLamportsOffset) =
      u.readU64 (b.slotPtr J.val + ABI.accLamportsOffset) :=
    readU64_eq_of_memEqRange (by omega) fun x inside => by
      have := inside.1
      exact (same x (by omega)).symm
  have lenBefore : done.readU64 (b.slotPtr J.val + ABI.accDataLenOffset) =
      before.readU64 (b.slotPtr J.val + ABI.accDataLenOffset) :=
    readU64_eq_of_memEqRange (by omega) fun x inside => by
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have := inside.1
      have := inside.2
      exact (kept x (by omega) (by omega) (by omega)).trans (same x (by omega))
  have size : (before.readU64 (b.slotPtr J.val + ABI.accDataLenOffset)).toNat = (b.acct J).data.size := by
    have : before.readU64 (b.slotPtr J.val + ABI.accDataLenOffset) =
        w.readU64 (b.slotPtr J.val + ABI.accDataLenOffset) :=
      readU64_eq_of_memEqRange (by omega) fun x inside => (keep x (by
        have := inside.1
        omega)).symm
    rw [this, lenW]
  have ownerAt : (AccountView.ownerPtr (b.slotPtr J.val)).toNat = (b.slotPtr J.val).toNat + 40 :=
    ownerPtr_toNat_of_lt (by omega)
  have dataAt : (AccountView.dataPtr (b.slotPtr J.val)).toNat = (b.slotPtr J.val).toNat + 88 :=
    dataPtr_toNat_of_lt (by omega)
  have owners : readPubkey done (AccountView.ownerPtr (b.slotPtr J.val)) =
      readPubkey before (AccountView.ownerPtr (b.slotPtr J.val)) := by
    refine readPubkey_eq_of_memEqRange (by omega) fun x inside => ?_
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have := inside.1
    have := inside.2
    exact (kept x (by omega) (by omega) (by omega)).trans (same x (by omega))
  have datas : ∀ n, n = (b.acct J).data.size → readByteArray done (AccountView.dataPtr (b.slotPtr J.val)) n =
      readByteArray before (AccountView.dataPtr (b.slotPtr J.val)) n := fun n is => by
    unfold readByteArray
    refine congrArg (fun f => ByteArray.mk (Array.ofFn f)) (funext fun j => ?_)
    have small : j.val < (b.acct J).data.size := is ▸ j.isLt
    have at_ : (AccountView.dataPtr (b.slotPtr J.val) + UInt64.ofNat j.val).toNat =
        (b.slotPtr J.val).toNat + 88 + j.val := by
      have : (UInt64.ofNat j.val).toNat = j.val := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      rw [u64_add_toNat_noWrap (by omega), this, dataAt]
    exact (kept _ (by omega) (by omega) (by omega)).trans (same _ (by omega))
  -- both commits read the account from its one slot
  have slot : ∀ s : SvmState, (commitIx c ms sg s).acctOrEmpty k = readChainAcctFromSlot s k (b.slotPtr J.val)
      (c.acctOrEmpty k).executable := fun s => by
    obtain ⟨j, hj, key, nodup, committed⟩ := DslCreateRecord.commitIx_writable_slot c ms sg s writable
    have mine : (⟨j, hj⟩ : Fin ms.length) = J := Classical.byContradiction fun differ =>
      txAccSpecs_nonDup_key_ne c ms sg (Nat.lt_of_lt_of_le hj b.hLen) (Nat.lt_of_lt_of_le J.isLt b.hLen)
        (fun h => differ (Fin.ext h)) nodup (b.hNonDup _ nd) key
    have at_ : accPtr ACC_MEM_LO (txAccSpecs c ms sg) j = b.slotPtr J.val :=
      congrArg (fun k : Fin ms.length => b.slotPtr k.val) mine
    unfold Chain.acctOrEmpty
    rw [committed, at_]
    rfl
  refine ⟨done.readU64 (b.slotPtr J.val + ABI.accLamportsOffset), ?_, ?_⟩
  · rw [slot before]
    change (before.readU64 (b.slotPtr J.val + ABI.accLamportsOffset)).toNat ≤ _
    rw [lamBefore]
    exact grew
  · rw [slot done, slot before]
    unfold readChainAcctFromSlot
    dsimp only
    rw [owners, lenBefore, datas _ size]

end Handler
end LeanSVM.Verify
