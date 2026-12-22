import LeanSVM.Verify.DslUnrollAttr
import LeanSVM.Verify.FrameAutoCore
import LeanSVM.Verify.QueryUpdate
import LeanSVM.Verify.QueryTrailing

/-!
# Serialized transactions satisfy `Query.Decodes` with their trailing accounts (lean-svm#188)

`trailingEntries` is what a handler with `n` declared accounts sees after them: every further account of the
transaction, in order, `dup` when the same key was passed before. `decodeTrailing` proves that the
serialized input decodes to exactly that list.
-/

namespace LeanSVM.Verify.Query
open ConstructiveChainAuto HandlerContract TxForward AccountView

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {ι : Type} {l : Nat}

/-- Transaction position `j` as a trailing entry. -/
def trailingEntry (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (j : Fin ms.length) : TrailEntry :=
  let key := ms[j].key
  ⟨key, c.acctOrEmpty key, metaIsWritable ms key, decide (key ∈ sg),
    decide (key ∈ (ms.take j.val).map (·.key))⟩

/-- The entries from position `n` on. -/
def trailingEntries (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (n : Nat) : List TrailEntry :=
  (List.finRange ms.length |>.drop n).map (trailingEntry c ms sg)

theorem mem_trailingEntries {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {n : Nat} {e : TrailEntry}
    (h : e ∈ trailingEntries c ms sg n) : ∃ j : Fin ms.length, n ≤ j.val ∧ e = trailingEntry c ms sg j := by
  obtain ⟨j, mem, rfl⟩ := List.mem_map.mp h
  obtain ⟨k, lt, eq⟩ := List.mem_iff_getElem.mp mem
  rw [List.getElem_drop, List.getElem_finRange] at eq
  refine ⟨j, ?_, rfl⟩
  have := congrArg Fin.val eq
  simp only [Fin.val_cast] at this
  omega

def trailingInputs (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (index : ι → Fin ms.length) (n : Nat) : Inputs ι :=
  { inputs c ms sg ix pid index with rest := trailingEntries c ms sg n }

def trailingCursor (b : TxSlotBundle c ms sg ix pid ms.length) (index : ι → Fin ms.length) (n : Nat) : Cursor ι :=
  { slotCursor b index with rest := ⟨b.slotPtr n, UInt64.ofNat (ms.length - n)⟩ }

private theorem findKeyIdx_isSome (k : Pubkey) (xs : List Pubkey) :
    (findKeyIdx k xs).isSome = decide (k ∈ xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [findKeyIdx]
    by_cases h : x = k
    · simp [h]
    · have h' : ¬ k = x := fun e => h e.symm
      simp [h, h', ih]

private theorem txAccSpecsAux_isDup (all : List TxAccMeta) (tail : List TxAccMeta) :
    ∀ (seenRev : List Pubkey) (j : Nat) (hj : j < (txAccSpecsAux c all sg seenRev tail).length)
      (hj' : j < tail.length),
      ((txAccSpecsAux c all sg seenRev tail)[j]).isDup =
        decide (tail[j].key ∈ seenRev.reverse ++ (tail.take j).map (·.key)) := by
  induction tail with
  | nil => intro _ j _ h; cases h
  | cons m rest ih =>
    intro seenRev j hj hj'
    cases j with
    | zero =>
      simp only [txAccSpecsAux, List.getElem_cons_zero, List.take_zero, List.map_nil, List.append_nil]
      rw [← findKeyIdx_isSome]
      cases findKeyIdx m.key seenRev.reverse <;> rfl
    | succ j =>
      simp only [txAccSpecsAux, List.getElem_cons_succ]
      rw [ih (m.key :: seenRev) j]
      · simp
      · simpa using hj'

private theorem isDup_eq (j : Fin ms.length) (h : j.val < (txAccSpecs c ms sg).length) :
    ((txAccSpecs c ms sg)[j.val]).isDup = (trailingEntry c ms sg j).dup := by
  have := txAccSpecsAux_isDup (c := c) (sg := sg) ms ms [] j.val h j.isLt
  simp only [List.reverse_nil, List.nil_append] at this
  refine this.trans (decide_eq_decide.mpr ?_)
  exact Iff.rfl

/-- The bundle that marks every first occurrence as a full record. -/
private def firsts (b : TxSlotBundle c ms sg ix pid ms.length) : TxSlotBundle c ms sg ix pid ms.length where
  hB := b.hB
  hLen := b.hLen
  nonDup := fun i => !(trailingEntry c ms sg i).dup
  hNonDup := fun i h => by
    rw [isDup_eq i]
    simpa using h

private theorem nextCursor_slot (b : TxSlotBundle c ms sg ix pid ms.length) {t : SvmState}
    (frame : MemStackOr b.sPre t (fun _ => False)) {n : Nat} (lt : n < ms.length) :
    AccountView.nextCursor (b.slotPtr n) t = .ok (b.slotPtr (n + 1)) t := by
  have specLt : n < b.specs.length := by
    rw [TxSlotBundle.specs, txAccSpecs_length]; exact lt
  have valid := b.validInput.slotsValid n specLt
  have dupEq : (b.specs[n]'specLt).isDup = (trailingEntry c ms sg ⟨n, lt⟩).dup :=
    isDup_eq (c := c) (sg := sg) ⟨n, lt⟩ specLt
  have span : SpanValid (b.slotPtr n) 1 := by
    have at_ : (b.slotPtr n).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat b.specs n :=
      b.validInput.accPtr_toNat (Nat.le_of_lt specLt)
    have total := accOffsetNat_add_stride_le_total specLt
    have bound := b.validInput.noWrap
    have pos : 8 ≤ ((b.specs[n]'specLt).stride).toNat := by
      unfold SerializedAccSpec.stride
      cases h : (b.specs[n]'specLt).isDup with
      | true => simp
      | false =>
        have valid' := valid
        unfold ValidAccSlot at valid'
        simp only [h, Bool.false_eq_true, ite_false] at valid'
        have := accStride_bounds (b.specs[n]'specLt).dataLen valid'.2.2.2.2.2.2.2.2
        simp only [Bool.false_eq_true, ite_false]
        omega
    have stack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    refine ⟨by omega, ?_⟩
    change (b.slotPtr n).toNat + 1 < 2 ^ 64
    change ACC_MEM_LO.toNat + 8 + totalAccsBytes b.specs + 8 + (UInt64.ofNat ix.size).toNat + 32 < 2 ^ 64 at bound
    omega
  have marker : t.readU8 (b.slotPtr n) = b.sPre.readU8 (b.slotPtr n) := by
    have := frame.readU8_outside span (off := 0) (by decide) id
    rwa [u64_add_0] at this
  have pre := (nextCursor_ok_iff ..).mp (b.nextCursor_at lt)
  refine (nextCursor_ok_iff ..).mpr ⟨rfl, ?_⟩
  rw [pre.2, marker]
  split
  · rename_i full
    have nd : (b.specs[n]'specLt).isDup = false := by
      cases h : (b.specs[n]'specLt).isDup with
      | false => rfl
      | true =>
        unfold ValidAccSlot at valid
        simp only [h, ite_true] at valid
        change b.sPre.readU8 (b.slotPtr n) = _ ∧ _ at valid
        exact absurd (valid.1.symm.trans (beq_iff_eq.mp full)) valid.2
    have fact := slotFacts (firsts b) lt (by
      simp [firsts, ← dupEq, nd])
    have hdr : SpanValid (b.slotPtr n) 88 := by
      have fit : (b.slotPtr n).toNat + 88 + (b.acct ⟨n, lt⟩).data.size + ABI.maxPermittedDataIncrease.toNat <
          2 ^ 64 := fact.fits
      have above : STACK_MEM_HI.toNat ≤ (b.slotPtr n).toNat := fact.above
      refine ⟨above, ?_⟩
      change (b.slotPtr n).toNat + 88 < 2 ^ 64
      omega
    rw [frame.readU64_outside hdr (off := ABI.accDataLenOffset) (by decide) (fun _ _ => id)]
  · rfl

private theorem walks (b : TxSlotBundle c ms sg ix pid ms.length) {t : SvmState}
    (frame : MemStackOr b.sPre t (fun _ => False)) (len : l ≤ ix.size) :
    ∀ (k n : Nat), ms.length - n = k → n ≤ ms.length →
      Walks t (b.slotPtr n) (trailingEntries c ms sg n) := by
  intro k
  induction k with
  | zero =>
    intro n hk hn
    have : trailingEntries c ms sg n = [] := by
      simp [trailingEntries, List.drop_eq_nil_iff, show ms.length ≤ n by omega]
    rw [this]
    trivial
  | succ k ih =>
    intro n hk hn
    have lt : n < ms.length := by omega
    have split : trailingEntries c ms sg n =
        trailingEntry c ms sg ⟨n, lt⟩ :: trailingEntries c ms sg (n + 1) := by
      unfold trailingEntries
      rw [List.drop_eq_getElem_cons (by simpa using lt), List.map_cons, List.getElem_finRange]
      rfl
    rw [split]
    have specLt : n < b.specs.length := by
      rw [TxSlotBundle.specs, txAccSpecs_length]; exact lt
    have valid := b.validInput.slotsValid n specLt
    have dupEq : (b.specs[n]'specLt).isDup = (trailingEntry c ms sg ⟨n, lt⟩).dup :=
      isDup_eq (c := c) (sg := sg) ⟨n, lt⟩ specLt
    have span : SpanValid (b.slotPtr n) 1 := by
      have at_ : (b.slotPtr n).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat b.specs n :=
        b.validInput.accPtr_toNat (Nat.le_of_lt specLt)
      have total := accOffsetNat_add_stride_le_total specLt
      have bound := b.validInput.noWrap
      have pos : 8 ≤ ((b.specs[n]'specLt).stride).toNat := by
        unfold SerializedAccSpec.stride
        cases h : (b.specs[n]'specLt).isDup with
        | true => simp
        | false =>
          have valid' := valid
          unfold ValidAccSlot at valid'
          simp only [h, Bool.false_eq_true, ite_false] at valid'
          have := accStride_bounds (b.specs[n]'specLt).dataLen valid'.2.2.2.2.2.2.2.2
          simp only [Bool.false_eq_true, ite_false]
          omega
      have stack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      refine ⟨by omega, ?_⟩
      change (b.slotPtr n).toNat + 1 < 2 ^ 64
      change ACC_MEM_LO.toNat + 8 + totalAccsBytes b.specs + 8 + (UInt64.ofNat ix.size).toNat + 32 < 2 ^ 64 at bound
      omega
    have marker : t.readU8 (b.slotPtr n) = b.sPre.readU8 (b.slotPtr n) := by
      have := frame.readU8_outside span (off := 0) (by decide) id
      rwa [u64_add_0] at this
    have step := nextCursor_slot b frame lt
    refine ⟨fun err => ?_, fun first => ?_, b.slotPtr (n + 1), step, ih (n + 1) (by omega) (by omega)⟩
    · have run : AccountView.requireNonDup (b.slotPtr n) err t =
          SolanaM.require (t.readU8 (b.slotPtr n) == ABI.nonDupMarker) err t := by
        simp only [AccountView.requireNonDup, Bind.bind, SolanaM.bind, rawLoadU8]
      rw [run, marker]
      unfold ValidAccSlot at valid
      rw [dupEq] at valid
      cases h : (trailingEntry c ms sg ⟨n, lt⟩).dup with
      | true =>
        simp only [h, ite_true] at valid
        change b.sPre.readU8 (b.slotPtr n) = _ ∧ _ at valid
        have ne : (b.sPre.readU8 (b.slotPtr n) == ABI.nonDupMarker) = false := by
          rw [valid.1]; simpa using valid.2
        rw [ne]; rfl
      | false =>
        simp only [h, Bool.false_eq_true, ite_false] at valid
        change b.sPre.readU8 (b.slotPtr n) = _ ∧ _ at valid
        rw [valid.1]; rfl
    · have view := decodeSlots (l := l) (ι := Unit) (firsts b) (fun _ => ⟨n, lt⟩)
        (fun _ => by simp [firsts, first]) frame len
      have fact := slotFacts (firsts b) lt (by simp [firsts, first])
      have hdr : SpanValid (b.slotPtr n) 88 := by
        have fit : (b.slotPtr n).toNat + 88 + (b.acct ⟨n, lt⟩).data.size + ABI.maxPermittedDataIncrease.toNat <
            2 ^ 64 := fact.fits
        have above : STACK_MEM_HI.toNat ≤ (b.slotPtr n).toNat := fact.above
        refine ⟨above, ?_⟩
        change (b.slotPtr n).toNat + 88 < 2 ^ 64
        omega
      have balance : AccountView.lamports (b.slotPtr n) t =
          .ok (trailingEntry c ms sg ⟨n, lt⟩).acct.lamports t := by
        change SvmStep.ok (t.readU64 (b.slotPtr n + ABI.accLamportsOffset)) t = _
        rw [frame.readU64_outside hdr (off := ABI.accLamportsOffset) (by decide) (fun _ _ => id)]
        exact congrArg (fun v => SvmStep.ok v _) fact.lamports
      exact
        { lamports := balance
          key := view.key (.account ()) trivial
          owner := view.key (.owner ()) trivial
          field := fun o fit => view.key (.field () o) fit
          writable := view.writable ()
          signer := view.signer ()
          size := view.size ()
          byte := view.byte ()
          tag := view.tag ()
          word := view.word () }

/-- The serializer supplies the declared slots and every trailing account. -/
theorem decodeTrailing (b : TxSlotBundle c ms sg ix pid ms.length) (index : ι → Fin ms.length)
    (full : ∀ i, b.nonDup (index i) = true) {t : SvmState} (frame : MemStackOr b.sPre t (fun _ => False))
    (len : l ≤ ix.size) (n : Nat) (hn : n ≤ ms.length) :
    Decodes l (trailingInputs c ms sg ix pid index n) (trailingCursor b index n) t := by
  have base := decodeSlots (l := l) b index full frame len
  refine { base with restCount := ?_, restWalk := walks b frame len _ n rfl hn }
  have small : ms.length - n < 2 ^ 64 := by
    have := b.hB.1
    omega
  simp [trailingCursor, trailingInputs, trailingEntries, Nat.mod_eq_of_lt small]

/-- The lookup returns the record of a later transaction position: the one the model finds. -/
theorem findRun_slot (b : TxSlotBundle c ms sg ix pid ms.length) {t : SvmState}
    (frame : MemStackOr b.sPre t (fun _ => False)) {key : Ptr} {k : Pubkey} {missing dupErr : UInt64}
    (hk : readPubkey t key = k) {acc : AccountView} {u : SvmState} :
    ∀ (m n : Nat), ms.length - n = m → n ≤ ms.length →
      findRun key missing dupErr (b.slotPtr n) (UInt64.ofNat m) t = .ok acc u →
      ∃ j : Fin ms.length, n ≤ j.val ∧ acc = b.slotPtr j.val ∧
        findEval k missing dupErr (trailingEntries c ms sg n) = .ok (trailingEntry c ms sg j) := by
  have big : ms.length < 2 ^ 64 := by
    have := b.hB.1
    omega
  intro m
  induction m with
  | zero =>
    intro n _ _ run
    rw [findRun, dite_eq_left (show UInt64.ofNat 0 = 0 from rfl)] at run
    cases run
  | succ m ih =>
    intro n hm hn run
    have lt : n < ms.length := by omega
    have split : trailingEntries c ms sg n =
        trailingEntry c ms sg ⟨n, lt⟩ :: trailingEntries c ms sg (n + 1) := by
      unfold trailingEntries
      rw [List.drop_eq_getElem_cons (by simpa using lt), List.map_cons, List.getElem_finRange]
      rfl
    have some_ : (UInt64.ofNat (m + 1)) ≠ 0 := by
      intro h
      have := congrArg UInt64.toNat h
      rw [UInt64.toNat_ofNat_of_lt' (by change _ < 2 ^ 64; omega)] at this
      exact absurd this (Nat.succ_ne_zero m)
    have less : UInt64.ofNat (m + 1) - 1 = UInt64.ofNat m := by
      rw [UInt64.ofNat_add]
      exact UInt64.add_sub_cancel ..
    have walk := walks (c := c) (sg := sg) b frame (l := 0) (Nat.zero_le _) _ n rfl hn
    rw [split] at walk
    obtain ⟨marker, reads, _⟩ := walk
    rw [findRun, dite_eq_right some_] at run
    cases hd : (trailingEntry c ms sg ⟨n, lt⟩).dup with
    | true =>
      simp only [Bind.bind, SolanaM.bind, marker, hd, ite_true] at run
      cases run
    | false =>
      have eq : pubkeyEq (AccountView.keyPtr (b.slotPtr n)) key t =
          .ok (decide ((trailingEntry c ms sg ⟨n, lt⟩).key = k)) t :=
        (pubkeyEq_ok_iff ..).mpr ⟨by rw [(reads hd).key, hk], rfl⟩
      simp only [Bind.bind, SolanaM.bind, marker, hd, Bool.false_eq_true, ite_false, eq, decide_eq_true_eq] at run
      rw [split, findEval]
      simp only [hd, Bool.false_eq_true, ite_false]
      split at run
      · rename_i hit
        cases run
        exact ⟨⟨n, lt⟩, Nat.le_refl _, rfl, ite_eq_left hit⟩
      · rename_i miss
        simp only [SolanaM.bind, nextCursor_slot b frame lt, less] at run
        obtain ⟨j, after, same, found⟩ := ih (n + 1) (by omega) (by omega) run
        exact ⟨j, by omega, same, (ite_eq_right miss).trans found⟩

open FrameAuto TxCommitFrame in
/-- The frame fact for a found account of a serialized transaction: after writes to the data of other accounts
(and to the stack) it reads as before. -/
theorem readsAs_trailing (b : TxSlotBundle c ms sg ix pid ms.length) {j : Fin ms.length}
    (first : (trailingEntry c ms sg j).dup = false) {dirty : List (Fin ms.length)} (clean : j ∉ dirty)
    {t : SvmState} (frame : MemStackOr b.sPre t (dirtyData b dirty)) :
    ReadsAs t (b.slotPtr j.val) (trailingEntry c ms sg j) := by
  have split : trailingEntries c ms sg j.val =
      trailingEntry c ms sg j :: trailingEntries c ms sg (j.val + 1) := by
    unfold trailingEntries
    rw [List.drop_eq_getElem_cons (by simp), List.map_cons, List.getElem_finRange]
    rfl
  have walk := walks (c := c) (sg := sg) b (MemStackOr.refl b.sPre _) (l := 0) (Nat.zero_le _) _ j.val rfl
    (Nat.le_of_lt j.isLt)
  rw [split] at walk
  have view := walk.2.1 first
  have full : (firsts b).nonDup j = true := by simp [firsts, first]
  have fact := slotFacts (firsts b) j.isLt full
  have fit : (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size + ABI.maxPermittedDataIncrease.toNat <
      2 ^ 64 := fact.fits
  have above : STACK_MEM_HI.toNat ≤ (b.slotPtr j.val).toNat := fact.above
  have size : (trailingEntry c ms sg j).acct.data.size = (b.acct j).data.size := rfl
  refine view.frame (by omega) fun x lo hi => frame x ?_
  rintro (stack | written)
  · change x.toNat < STACK_MEM_HI.toNat at stack
    omega
  · have base : b.slotPtr j.val = (firsts b).slotPtr j.val := rfl
    have same : ((firsts b).acct j).data.size = (b.acct j).data.size := rfl
    have within : WithinSlot (firsts b) j x 1 := by
      unfold WithinSlot slotSize
      rw [← base, same]
      have one : (1 : UInt64).toNat = 1 := rfl
      omega
    have also : dirtyData (firsts b) dirty x := by
      obtain ⟨j', listed, nd, inside⟩ := written
      have := b.hNonDup j' nd
      rw [isDup_eq] at this
      exact ⟨j', listed, by simp [firsts, this], inside⟩
    exact not_dirtyData_of_clean_slot (b := firsts b) within full clean
      (show inSpan x 1 x from ⟨Nat.le_refl _, by change x.toNat < x.toNat + 1; omega⟩) also

/-- A query over the trailing accounts computes its result on the serialized input and leaves it unchanged. -/
theorem run_trailing_eq {α : Type} (q : Query ι l α) (b : TxSlotBundle c ms sg ix pid ms.length)
    (index : ι → Fin ms.length) (full : ∀ i, b.nonDup (index i) = true) (len : l ≤ ix.size) (n : Nat)
    (hn : n ≤ ms.length) (bound : q.bounded (trailingInputs c ms sg ix pid index n)) :
    q.run (trailingCursor b index n) b.sPre =
      result b.sPre (q.eval (trailingInputs c ms sg ix pid index n)) :=
  q.valid (decodeTrailing b index full (MemStackOr.refl b.sPre _) len n hn) bound

/-- The serialized input stays valid at every stack pointer. -/
theorem _root_.LeanSVM.Verify.ValidSerializedInput.atStack {s : SvmState} {input : Ptr}
    {accs : List SerializedAccSpec} {ixLen : UInt64} (v : ValidSerializedInput s input accs ixLen) (sp : UInt64) :
    ValidSerializedInput { s with stackSp := sp } input accs ixLen :=
  ⟨v.aboveAccLo, v.noWrap, v.lenLt64, v.numAccsEq, v.slotsValid, v.ixLenEq⟩

/-- The entry parser hands its continuation `trailingCursor`. -/
theorem withPrefixTrailing_run {β : Type} (n : Nat) (dupErr : UInt64) (kont : Cursor (Fin n) → SolanaM β)
    (b : TxSlotBundle c ms sg ix pid ms.length) {t : SvmState}
    (hv : ValidSerializedInput t ACC_MEM_LO b.specs (UInt64.ofNat ix.size)) (hn : n ≤ ms.length)
    (full : ∀ j : Fin n, b.nonDup (VerifiedHandler.prefixIndex n hn j) = true) :
    withPrefixTrailing n ACC_MEM_LO dupErr kont t =
      kont (trailingCursor b (VerifiedHandler.prefixIndex n hn) n) t := by
  have lenEq : b.specs.length = ms.length := by rw [TxSlotBundle.specs, txAccSpecs_length]
  have hLen : n ≤ b.specs.length := by omega
  have hLt64 : b.specs.length < 2 ^ 64 := hv.lenLt64
  have nd : ∀ j : Fin n, (b.specs[j.val]'(Nat.lt_of_lt_of_le j.isLt hLen)).isDup = false :=
    fun j => b.hNonDup _ (full j)
  have hNum : Input.numAccounts ACC_MEM_LO t = .ok (UInt64.ofNat b.specs.length) t := by
    change SvmStep.ok (t.readU64 ACC_MEM_LO) t = _
    rw [hv.numAccsEq]
  have hReq : SolanaM.require (UInt64.ofNat b.specs.length >= UInt64.ofNat n) Err.notEnoughAccountKeys =
      Pure.pure () := by
    have ge : decide (UInt64.ofNat b.specs.length >= UInt64.ofNat n) = true := by
      rw [decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt hLt64, Nat.mod_eq_of_lt (by omega)]
      exact hLen
    simp only [SolanaM.require, ge, ite_true]
    rfl
  have hFirst : Input.firstAccount ACC_MEM_LO = accPtr ACC_MEM_LO b.specs 0 := by
    rw [b.firstAcc_eq]; rfl
  have hSlots : VerifiedHandler.parseSlotsStrict n (accPtr ACC_MEM_LO b.specs 0) dupErr t =
      .ok (fun j : Fin n => accPtr ACC_MEM_LO b.specs j.val, accPtr ACC_MEM_LO b.specs n) t := by
    simpa [Nat.zero_add] using VerifiedHandler.parseSlotsStrict_valid dupErr hv n 0 (by omega)
      (fun j => by simpa [Nat.zero_add] using nd j)
  have hSub : UInt64.ofNat b.specs.length - UInt64.ofNat n = UInt64.ofNat (b.specs.length - n) := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_sub_of_le, UInt64.toNat_ofNat', UInt64.toNat_ofNat', UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt hLt64, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt64,
      Nat.mod_eq_of_lt (by omega)]
    exact hLen
  have hIxLen : rawLoadU64 (afterAccsPtr ACC_MEM_LO b.specs) t = .ok (UInt64.ofNat ix.size) t := by
    change SvmStep.ok (t.readU64 (afterAccsPtr ACC_MEM_LO b.specs)) t = _
    rw [hv.ixLenEq]
  unfold withPrefixTrailing
  simp only [DslGenericEntry.parseSlotsFlat_eq_parseSlotsStrict]
  rw [CheckedDispatch.bind_ok hNum, hReq, pure_bind, hFirst, CheckedDispatch.bind_ok hSlots]
  dsimp only
  rw [hSub, CheckedDispatch.bind_ok (hv.skipAccounts_valid n hLen), CheckedDispatch.bind_ok hIxLen, lenEq]
  rfl

open Contract TxCommitFrame in
/-- The chain-level statement of `Update.verifySlots` for a handler that reads trailing accounts. -/
theorem Update.verifyTrailing {β γ : Type} {len : UInt64} (u : Update ι len β γ) (safe : u.Safe)
    (bound : u.Bounded) (b : TxSlotBundle c ms sg ix pid ms.length) (index : ι → Fin ms.length)
    (full : ∀ j, b.nonDup (index j) = true) (n : Nat) (hn : n ≤ ms.length) (sp slot : UInt64)
    {clock : SolanaM UInt64} {w : SvmState} {prog : SolanaM Unit}
    (time : TxExecState (fun _ => False) clock { b.sPre with stackSp := sp } slot w)
    (route : let st := { b.sPre with stackSp := sp }
      prog st = u.run clock (trailingCursor b index n) st) :
    let i := index u.target
    let x := trailingInputs c ms sg ix pid index n
    Verified (u.model x slot) (fun _ _ => False) ⟨pid, ms, sg⟩ c { b.sPre with stackSp := sp }
      prog (dirtyData b [i]) (u.Written x slot (b.dataPtr i) b.sPre) :=
  u.verifyDecoded safe bound b index full (trailingEntries c ms sg n) ⟨b.slotPtr n, UInt64.ofNat (ms.length - n)⟩
    { b.sPre with stackSp := sp } rfl
    (fun len => decodeTrailing b index full (t := { b.sPre with stackSp := sp }) (MemStackOr.refl _ _) len n hn)
    slot time route

end LeanSVM.Verify.Query

namespace LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify LeanSVM.Verify.Query ConstructiveChainAuto HandlerContract TxForward TxCommitFrame

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {α β : Type} {len : UInt64}

namespace VerifiedHandler

/-- `entry` for a handler whose read looks accounts up among those after the declared ones. -/
@[inline, dsl_unroll] def entryTrailing {n : Nat} (h : VerifiedHandler (Fin n) len α β) (clock : SolanaM UInt64)
    (dupErr : UInt64 := Err.invalidAccountData) (input : Ptr) : SolanaM Unit :=
  withPrefixTrailing n input dupErr fun cur => h.run clock cur

/-- `verify_prefix` for `entryTrailing`: the model reads the declared accounts and the list of all others. -/
theorem verify_trailing {n : Nat} (h : VerifiedHandler (Fin n) len α β) (safe : h.toUpdate.Safe)
    (bound : h.toUpdate.Bounded) (b : TxSlotBundle c ms sg ix pid ms.length) (hn : n ≤ ms.length)
    (full : ∀ j : Fin n, b.nonDup (prefixIndex n hn j) = true) (dupErr sp slot : UInt64)
    {clock : SolanaM UInt64} {w : SvmState}
    (time : TxExecState (fun _ => False) clock { b.sPre with stackSp := sp } slot w) :
    let idx := prefixIndex n hn
    let x := trailingInputs c ms sg ix pid idx n
    Verified (h.model x slot) (fun _ _ => False) ⟨pid, ms, sg⟩ c { b.sPre with stackSp := sp }
      (h.entryTrailing clock dupErr ACC_MEM_LO) (dirtyData b [idx h.target])
      (h.toUpdate.Written x slot (b.dataPtr (idx h.target)) b.sPre) :=
  h.toUpdate.verifyTrailing safe bound b (prefixIndex n hn) full n hn sp slot
    (prog := h.entryTrailing clock dupErr ACC_MEM_LO) time
    (withPrefixTrailing_run n dupErr (fun cur => h.run clock cur) b (b.validInput.atStack sp) hn full)

/-- A successful run means that the specs, the distinctness rules and the read all passed. -/
theorem accepted {ι : Type} (h : VerifiedHandler ι len α β) {x : Inputs ι} {slot : UInt64}
    {pda : Pubkey → Pubkey → Prop} {s : Scope} {st t : SvmState} {prog : SolanaM Unit} {W : Ptr → Prop}
    {view : SvmState → Prop} (v : Verified (h.model x slot) pda s c st prog W view) (ok : prog st = .ok () t) :
    (∀ p ∈ h.specs, p.2.Sat x p.1) ∧ (∀ p ∈ h.distinct, x.key p.1 ≠ x.key p.2) ∧ ∃ a, h.read.eval x = .ok a := by
  have valid := v.valid
  rw [ok] at valid
  cases valid with
  | ok enabled _ =>
    cases eq : h.toUpdate.eval x slot with
    | error e =>
      rw [VerifiedHandler.model, Query.Update.model, eq] at enabled
      simp [Query.Update.contract, Contract.Enabled] at enabled
    | ok fs =>
      obtain ⟨_, a, read, _⟩ := (Query.Update.eval_ok ..).mp eq
      change (guardedRead h.specs h.errAlias h.distinct h.read).eval x = .ok a at read
      unfold guardedRead at read
      obtain ⟨⟨⟩, specs, rest⟩ := Query.query_bind.mp read
      obtain ⟨_, apart, body⟩ := Query.query_bind.mp rest
      exact ⟨(checkSpecs_eval_ok_iff _ _).mp specs, (checkDistinct_eval_ok_iff _ _ _).mp apart, a, body⟩

end VerifiedHandler
end LeanSVM.Verify.VerifiedHandler

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.VerifiedHandler."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.Query."
