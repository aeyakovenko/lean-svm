import LeanSVM.Verify.HandlerForm
import LeanSVM.Verify.Hygiene
import LeanSVM.Verify.QueryTrailingDecode

/-!
# Bytes behind an account's data do not matter (`lean-svm#136`)

The runtime keeps 10,240 bytes free behind the data of every account, so that the account can grow. A program that
reads them sees zeros or rubbish today, and stops with a fault once the runtime maps accounts directly (SIMD-0460).

`Handler.behind_ignored`: whatever these bytes hold, a handler with a `Bounded` theorem decides the same. It refuses
with the same error, or it goes on with the same values.
-/
set_option autoImplicit false

namespace LeanSVM.Verify
open LeanSVM ConstructiveChainAuto HandlerContract TxForward
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- Address `a` is in the free bytes behind the data of an account of the transaction. -/
def BehindData (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (a : Ptr) : Prop :=
  ∃ j : Fin ms.length, (trailingEntry c ms sg j).dup = false ∧
    (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j.val).toNat + 88 + (c.acctOrEmpty ms[j].key).data.size ≤ a.toNat ∧
    a.toNat < (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j.val).toNat + 88 + (c.acctOrEmpty ms[j].key).data.size +
      ABI.maxPermittedDataIncrease.toNat

namespace Handler
variable {k n : Nat} {len : UInt64} {α β : Type}

/-- What the checks and the calculation of `h` decide on the accounts and data `x`: an error, or the values that were
read and calculated. -/
def decision (h : Handler k (Fin n) len α β) (x : Query.Inputs (Fin n)) (slot : UInt64) : Except UInt64 (α × β) := do
  if x.ix.size < len.toNat then throw Err.invalidInstructionData
  let v ← h.toUpdateN.read.eval x
  let new ← (h.compute v slot).eval
  return (v, new)

/-- What `h` does once it has decided: the writes, then `after`, then the log line. -/
def carryOut (h : Handler k (Fin n) len α β) (slot : UInt64) (p : Query.Cursor (Fin n)) (found : α × β) :
    SolanaM Unit :=
  emitTargets k h.targets (fun i => h.fields i found.1 slot found.2) p
    (h.after found.1 slot found.2 p >>= fun _ => (h.event found.1 slot found.2).emit)

end Handler

private theorem specs_lt (b : TxSlotBundle c ms sg ix pid ms.length) {j : Nat} (lt : j < ms.length) :
    j < b.specs.length := by
  rw [TxSlotBundle.specs, txAccSpecs_length]
  exact lt

private theorem slot_at (b : TxSlotBundle c ms sg ix pid ms.length) {j : Nat} (le : j ≤ ms.length) :
    (b.slotPtr j).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat b.specs j :=
  b.validInput.accPtr_toNat (by rwa [TxSlotBundle.specs, txAccSpecs_length])

/-- The account at `j`, where it is not a repetition: its size, and where the next one starts. -/
private theorem first_slot (b : TxSlotBundle c ms sg ix pid ms.length) (j : Fin ms.length)
    (first : (trailingEntry c ms sg j).dup = false) :
    (b.slotPtr j.val).toNat + 88 + (c.acctOrEmpty ms[j].key).data.size + ABI.maxPermittedDataIncrease.toNat ≤
      (b.slotPtr (j.val + 1)).toNat := by
  let f : TxSlotBundle c ms sg ix pid ms.length :=
    { hB := b.hB, hLen := b.hLen, nonDup := fun i => !(trailingEntry c ms sg i).dup
      hNonDup := fun i h => by
        rw [isDup_eq i]
        simpa using h }
  have full : f.nonDup j = true := by simp [f, first]
  have lt := specs_lt b j.isLt
  have valid := b.validInput.slotsValid j.val lt
  have once : (b.specs[j.val]'lt).isDup = false := (isDup_eq (c := c) (sg := sg) j lt).trans first
  unfold ValidAccSlot at valid
  simp only [once, Bool.false_eq_true, ite_false] at valid
  have stride := (accStride_bounds (b.specs[j.val]'lt).dataLen valid.2.2.2.2.2.2.2.2).1
  have size : (b.specs[j.val]'lt).dataLen.toNat = (c.acctOrEmpty ms[j].key).data.size := by
    have info := f.slot_info full
    have same : (b.specs[j.val]'lt).dataLen = UInt64.ofNat (c.acctOrEmpty ms[j].key).data.size :=
      valid.2.2.2.2.2.2.2.1.symm.trans info.2.2.2.2.2.2.1
    have room := info.2.1
    change _ + 88 + (c.acctOrEmpty ms[j].key).data.size + _ < _ at room
    rw [same, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have step := accOffsetNat_succ lt
  have form : (b.specs[j.val]'lt).stride =
      ((b.specs[j.val]'lt).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
    unfold SerializedAccSpec.stride
    rw [once]
    rfl
  rw [form] at step
  rw [slot_at b (Nat.le_of_lt j.isLt), slot_at b j.isLt, step]
  omega

/-- A free byte lies between the data of one account and the next account. -/
private theorem BehindData.between (b : TxSlotBundle c ms sg ix pid ms.length) {a : Ptr} (h : BehindData c ms sg a) :
    ∃ j : Fin ms.length, (b.slotPtr j.val).toNat + 88 + (c.acctOrEmpty ms[j].key).data.size ≤ a.toNat ∧
      a.toNat < (b.slotPtr (j.val + 1)).toNat := by
  obtain ⟨j, first, lo, hi⟩ := h
  exact ⟨j, lo, Nat.lt_of_lt_of_le hi (first_slot b j first)⟩

private theorem slot_mono (b : TxSlotBundle c ms sg ix pid ms.length) {i j : Nat} (le : i ≤ j) (le' : j ≤ ms.length) :
    (b.slotPtr i).toNat ≤ (b.slotPtr j).toNat := by
  have := accOffsetNat_mono (accs := b.specs) le (by rwa [TxSlotBundle.specs, txAccSpecs_length])
  rw [slot_at b (Nat.le_trans le le'), slot_at b le']
  omega

/-- The header and the data of an account hold no free byte. -/
private theorem slot_kept (b : TxSlotBundle c ms sg ix pid ms.length) (i : Fin ms.length) {a : Ptr}
    (lo : (b.slotPtr i.val).toNat ≤ a.toNat)
    (hi : a.toNat < (b.slotPtr i.val).toNat + 88 + (c.acctOrEmpty ms[i].key).data.size)
    (own : (trailingEntry c ms sg i).dup = false ∨ a = b.slotPtr i.val) : ¬ BehindData c ms sg a := by
  intro h
  obtain ⟨j, above, below⟩ := h.between b
  rcases Nat.lt_trichotomy i.val j.val with lt | eq | gt
  · have next : a.toNat < (b.slotPtr (i.val + 1)).toNat ∨ a = b.slotPtr i.val := own.imp_left fun first => by
      have := first_slot b i first
      omega
    have mono := slot_mono b (show i.val + 1 ≤ j.val from lt) (Nat.le_of_lt j.isLt)
    have self := slot_mono b (Nat.le_of_lt lt) (Nat.le_of_lt j.isLt)
    rcases next with next | rfl
    · omega
    · omega
  · cases Fin.ext eq
    omega
  · have mono := slot_mono b (show j.val + 1 ≤ i.val from gt) (Nat.le_of_lt i.isLt)
    omega

private theorem stack_low : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide

/-- From the instruction data on there is no free byte. -/
private theorem after_kept (b : TxSlotBundle c ms sg ix pid ms.length) {a : Ptr}
    (lo : (b.slotPtr ms.length).toNat ≤ a.toNat) : ¬ BehindData c ms sg a := by
  intro h
  obtain ⟨j, _, below⟩ := h.between b
  have := slot_mono b (show j.val + 1 ≤ ms.length from j.isLt) (Nat.le_refl _)
  omega

section Reads
variable (b : TxSlotBundle c ms sg ix pid ms.length) {t : SvmState} (frame : MemStackOr b.sPre t (BehindData c ms sg))
include frame

private theorem reads_slot (i : Fin ms.length) (first : (trailingEntry c ms sg i).dup = false) :
    ReadsAs t (b.slotPtr i.val) (trailingEntry c ms sg i) := by
  have view := readsAs_trailing b first (dirty := []) List.not_mem_nil (MemStackOr.refl b.sPre _)
  have next := first_slot b i first
  have size : (trailingEntry c ms sg i).acct.data.size = (c.acctOrEmpty ms[i].key).data.size := rfl
  have wrap := (b.slotPtr (i.val + 1)).toNat_lt
  have grow : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  refine view.frame (by omega) fun a lo hi => frame a ?_
  rintro (stack | free)
  · have at_ := slot_at b (Nat.le_of_lt i.isLt)
    have low := stack_low
    change a.toNat < STACK_MEM_HI.toNat at stack
    omega
  · exact slot_kept b i lo (by omega) (.inl first) free

private theorem walks_free : ∀ (m j : Nat), ms.length - j = m → j ≤ ms.length →
    Walks b.sPre (b.slotPtr j) (trailingEntries c ms sg j) → Walks t (b.slotPtr j) (trailingEntries c ms sg j) := by
  intro m
  induction m with
  | zero =>
    intro j hm _ _
    have none : trailingEntries c ms sg j = [] := by
      simp [trailingEntries, List.drop_eq_nil_iff, show ms.length ≤ j by omega]
    rw [none]
    trivial
  | succ m ih =>
    intro j hm le walk
    have lt : j < ms.length := by omega
    have split : trailingEntries c ms sg j =
        trailingEntry c ms sg ⟨j, lt⟩ :: trailingEntries c ms sg (j + 1) := by
      unfold trailingEntries
      rw [List.drop_eq_getElem_cons (by simpa using lt), List.map_cons, List.getElem_finRange]
      rfl
    rw [split] at walk ⊢
    obtain ⟨marked, _, next, step, rest⟩ := walk
    have step' := nextCursor_slot b (MemStackOr.refl b.sPre _) lt
    rw [step'] at step
    obtain rfl : b.slotPtr (j + 1) = next := (SvmStep.ok.inj step).1
    have marker : t.readU8 (b.slotPtr j) = b.sPre.readU8 (b.slotPtr j) := by
      refine frame _ ?_
      rintro (stack | free)
      · have at_ := slot_at b le
        have low := stack_low
        change (b.slotPtr j).toNat < STACK_MEM_HI.toNat at stack
        omega
      · have inside : (b.slotPtr j).toNat < (b.slotPtr j).toNat + 88 + (c.acctOrEmpty ms[j].key).data.size := by omega
        exact slot_kept b ⟨j, lt⟩ (Nat.le_refl _) inside (.inr rfl) free
    have run (s : SvmState) (err : UInt64) : AccountView.requireNonDup (b.slotPtr j) err s =
        SolanaM.require (s.readU8 (b.slotPtr j) == ABI.nonDupMarker) err s := by
      simp only [AccountView.requireNonDup, Bind.bind, SolanaM.bind, rawLoadU8]
    refine ⟨fun err => ?_, fun first => reads_slot b frame ⟨j, lt⟩ first, b.slotPtr (j + 1), ?_,
      ih (j + 1) (by omega) (by omega) rest⟩
    · have was := marked err
      rw [run] at was ⊢
      rw [marker]
      cases same : b.sPre.readU8 (b.slotPtr j) == ABI.nonDupMarker with
      | true =>
        rw [same] at was
        cases hd : (trailingEntry c ms sg ⟨j, lt⟩).dup with
        | true =>
          rw [hd] at was
          cases was
        | false => rfl
      | false =>
        rw [same] at was
        cases hd : (trailingEntry c ms sg ⟨j, lt⟩).dup with
        | true => rfl
        | false =>
          rw [hd] at was
          cases was
    · have found := step'
      unfold AccountView.nextCursor at found ⊢
      simp only [Bind.bind, SolanaM.bind, rawLoadU8] at found ⊢
      rw [marker]
      cases same : b.sPre.readU8 (b.slotPtr j) == ABI.nonDupMarker with
      | false =>
        simp only [same, Bool.false_eq_true, ite_false] at found ⊢
        exact congrArg (fun v => SvmStep.ok v t) (SvmStep.ok.inj found).1
      | true =>
        simp only [same, ite_true] at found ⊢
        have first : (trailingEntry c ms sg ⟨j, lt⟩).dup = false := by
          cases hd : (trailingEntry c ms sg ⟨j, lt⟩).dup with
          | false => rfl
          | true =>
            have was := marked 0
            rw [run, same, hd] at was
            cases was
        have new := (reads_slot b frame ⟨j, lt⟩ first).size
        have old := (readsAs_trailing b first (dirty := []) List.not_mem_nil (MemStackOr.refl b.sPre _)).size
        simp only [AccountView.dataLen, rawLoadU64, SvmStep.ok.injEq, and_true] at new old
        change SvmStep.ok (b.slotPtr j + ((b.sPre.readU64 (b.slotPtr j + ABI.accDataLenOffset) +
          ABI.accStrideRoundAdd) &&& ABI.align8Mask)) b.sPre = _ at found
        change SvmStep.ok (b.slotPtr j + ((t.readU64 (b.slotPtr j + ABI.accDataLenOffset) +
          ABI.accStrideRoundAdd) &&& ABI.align8Mask)) t = _
        rw [new]
        rw [old] at found
        exact congrArg (fun v => SvmStep.ok v t) (SvmStep.ok.inj found).1

/-- The checks of a handler find the same accounts, whatever is behind their data. -/
theorem decodeBehind {ι : Type} {l : Nat} (index : ι → Fin ms.length) (full : ∀ i, b.nonDup (index i) = true)
    (long : l ≤ ix.size) (n : Nat) (hn : n ≤ ms.length) :
    Decodes l (trailingInputs c ms sg ix pid index n) (trailingCursor b index n) t := by
  have base := decodeTrailing (l := l) b index full (MemStackOr.refl b.sPre _) long n hn
  have slot (i : ι) : ReadsAs t (b.slotPtr (index i).val) (trailingEntry c ms sg (index i)) :=
    reads_slot b frame (index i) ((isDup_eq (c := c) (sg := sg) (index i) (specs_lt b (index i).isLt)).symm.trans
      (b.hNonDup _ (full i)))
  have wrap := b.validInput.noWrap
  have ixAt : b.ixSlice.ptr.toNat = (b.slotPtr ms.length).toNat + 8 := by
    have at_ := slot_at b (Nat.le_refl _)
    have total := accOffsetNat_le_total (accs := b.specs) (Nat.le_of_eq (txAccSpecs_length c ms sg).symm)
    have same : afterAccsPtr ACC_MEM_LO b.specs = b.slotPtr ms.length := by
      unfold afterAccsPtr TxSlotBundle.slotPtr
      rw [TxSlotBundle.specs, txAccSpecs_length]
    have h8 : (8 : UInt64).toNat = 8 := rfl
    unfold TxSlotBundle.ixSlice
    rw [same, u64_add_toNat_noWrap (by omega), h8]
  have ixLen : b.ixSlice.len.toNat = ix.size := b.ixSlice_len_toNat
  have total : (b.slotPtr ms.length).toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes b.specs := by
    have same : afterAccsPtr ACC_MEM_LO b.specs = b.slotPtr ms.length := by
      unfold afterAccsPtr TxSlotBundle.slotPtr
      rw [TxSlotBundle.specs, txAccSpecs_length]
    rw [← same]
    exact b.validInput.accPtr_toNat (Nat.le_refl _)
  have sized : (UInt64.ofNat ix.size).toNat = ix.size := ixLen
  rw [sized] at wrap
  have tail (a : Ptr) (lo : b.ixSlice.ptr.toNat ≤ a.toNat) : t.mem a = b.sPre.mem a := by
    refine frame a ?_
    rintro (stack | free)
    · have low := stack_low
      change a.toNat < STACK_MEM_HI.toNat at stack
      omega
    · exact after_kept b (by omega) free
  have near (o : UInt64) (w : Nat) (fit : o.toNat + w ≤ ix.size + 32) (d : Nat) (lt : d < w) :
      t.mem (b.ixSlice.ptr + o + UInt64.ofNat d) = b.sPre.mem (b.ixSlice.ptr + o + UInt64.ofNat d) := by
    have one : (b.ixSlice.ptr + o).toNat = b.ixSlice.ptr.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
    refine tail _ ?_
    rw [u64_add_ofNat_toNat_noWrap (by omega), one]
    omega
  have word (o : UInt64) (fit : o.toNat + 8 ≤ ix.size + 32) :
      t.readU64 (b.ixSlice.ptr + o) = b.sPre.readU64 (b.ixSlice.ptr + o) :=
    readU64_eq_of_mem_eq fun d lt => near o 8 fit d lt
  refine
    { key := fun key fit => ?_
      writable := fun i => (slot i).writable
      signer := fun i => (slot i).signer
      size := fun i => (slot i).size
      byte := fun i => (slot i).byte
      tag := fun i => (slot i).tag
      word := fun i => (slot i).word
      arg := fun o fit => ?_
      ixLen := base.ixLen
      argByteAt := fun o fit => ?_
      argAt := fun o fit => ?_
      lamports := fun i => (slot i).lamports
      restCount := base.restCount
      restWalk := walks_free b frame _ n rfl hn base.restWalk }
  · cases key with
    | program =>
      refine Eq.trans ?_ (base.key .program trivial)
      have at_ : (b.ixSlice.ptr + b.ixSlice.len).toNat = b.ixSlice.ptr.toNat + ix.size := by
        rw [u64_add_toNat_noWrap (by omega), ixLen]
      change readPubkey t (b.ixSlice.ptr + b.ixSlice.len) = readPubkey b.sPre (b.ixSlice.ptr + b.ixSlice.len)
      refine readPubkey_eq_of_memEqRange (by omega) fun a inside => tail a ?_
      have lo := inside.1
      omega
    | account i => exact (slot i).key
    | owner i => exact (slot i).owner
    | field i o => exact (slot i).field o fit
  · have was := base.arg o fit
    simp only [loadU64, rawLoadU64, SvmStep.ok.injEq, and_true] at was ⊢
    exact (word o (by omega)).trans was
  · have was := base.argByteAt o fit
    simp only [loadU8, rawLoadU8, SvmStep.ok.injEq, and_true] at was ⊢
    change o.toNat + 1 ≤ ix.size at fit
    refine Eq.trans (tail _ ?_) was
    change _ ≤ (b.ixSlice.ptr + o).toNat
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  · have was := base.argAt o fit
    change o.toNat + 8 ≤ ix.size at fit
    simp only [loadU64, rawLoadU64, SvmStep.ok.injEq, and_true] at was ⊢
    exact (word o (by omega)).trans was

end Reads

/-- The bytes behind the data of the accounts change nothing in what `h` decides.

`t` is any memory that holds the transaction, with anything at all in the free bytes behind the data of any number of
accounts. The run is then the same function of `t` for all of them: refused with an error that does not depend on
these bytes, or carried out with values that do not depend on them. So the program writes the same words, and hands the
same values to `after` and to the log.

What this does not say:
* It does not say that no such byte is read. A program may read one and drop it, and such a program faults where the
  runtime maps accounts directly. `Bounded` cannot exclude that, only a check of the compiled program can
  (`lean-svm#136`).
* It says nothing about reads in `after`, such as the call of another program or the loop of `StepHandler`, beyond
  the values it is given.
* It starts after the accounts are parsed and the clock is read. `signedEntry`, `entryPda` and `createEntry` run a
  `Handler` too, so it holds for them, but their address checks come before that and are not part of it. -/
def Handler.IgnoresBehind {k n : Nat} {len : UInt64} {α β : Type} (h : Handler k (Fin n) len α β) : Prop :=
  ∀ {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c ms sg ix pid ms.length) (count : n ≤ ms.length)
    (_ : ∀ j : Fin n, b.nonDup (prefixIndex n count j) = true) (slot : UInt64) {t : SvmState},
    MemStackOr b.sPre t (BehindData c ms sg) →
    h.run (pure slot) (trailingCursor b (prefixIndex n count) n) t =
      match h.decision (trailingInputs c ms sg ix pid (prefixIndex n count) n) slot with
      | .error e => .err e t
      | .ok found => h.carryOut slot (trailingCursor b (prefixIndex n count) n) found t

/-- Every handler with a `Bounded` theorem ignores the bytes behind the data of the accounts. -/
theorem Handler.behind_ignored {k n : Nat} {len : UInt64} {α β : Type} (h : Handler k (Fin n) len α β)
    (bounded : h.toUpdateN.Bounded) : h.IgnoresBehind := by
  intro c ms sg ix pid b count full slot t same
  have enough : ((trailingCursor b (prefixIndex n count) n).ix.len >= len) ↔ len.toNat ≤ ix.size := by
    rw [ge_iff_le, UInt64.le_iff_toNat_le]
    change len.toNat ≤ b.ixSlice.len.toNat ↔ _
    rw [b.ixSlice_len_toNat]
  unfold Handler.run Handler.decision
  change SolanaM.bind _ _ t = _
  by_cases long : len.toNat ≤ ix.size
  · have reads := decodeBehind (l := len.toNat) b same (prefixIndex n count) full long n count
    have ran := h.toUpdateN.read.valid reads (bounded _ long)
    have short : ¬ (trailingInputs c ms sg ix pid (prefixIndex n count) n).ix.size < len.toNat := Nat.not_lt.mpr long
    simp only [SolanaM.bind, SolanaM.require, enough.mpr long, decide_true, ite_true, short, ite_false, Bind.bind,
      Pure.pure, SolanaM.pure, ran]
    cases h.toUpdateN.read.eval (trailingInputs c ms sg ix pid (prefixIndex n count) n) with
    | error e => rfl
    | ok v =>
      simp only [Query.result, (h.compute v slot).valid, Except.bind]
      cases (h.compute v slot).eval with
      | error e => rfl
      | ok new => rfl
  · have short : (trailingInputs c ms sg ix pid (prefixIndex n count) n).ix.size < len.toNat := Nat.lt_of_not_le long
    simp only [SolanaM.bind, SolanaM.require, mt enough.mp long, decide_false, Bool.false_eq_true, ite_false, short,
      ite_true]
    rfl

/-- `Handler.IgnoresBehind` for the handler that `signedEntry` and `createEntry` make of `h`, whatever step they add
after the writes. -/
def DslMultiWrite.VerifiedHandlerN.IgnoresBehind {k n : Nat} {len : UInt64} {α β : Type}
    (h : VerifiedHandlerN k (Fin n) len α β) : Prop :=
  ∀ after : α → UInt64 → β → Query.Cursor (Fin n) → SolanaM Unit, Handler.IgnoresBehind { h with after := after }

theorem DslMultiWrite.VerifiedHandlerN.behind_ignored {k n : Nat} {len : UInt64} {α β : Type}
    (h : VerifiedHandlerN k (Fin n) len α β) (bounded : h.toUpdateN.Bounded) : h.IgnoresBehind :=
  fun after => Handler.behind_ignored { h with after := after } bounded

end LeanSVM.Verify

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.Handler."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslMultiWrite.VerifiedHandlerN."
