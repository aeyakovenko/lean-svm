import LeanSVM.Verify.TransactionDsl
import LeanSVM.Verify.QueryTrailingDecode

/-!
# Two written accounts and any number of read ones (lean-svm#188)

The chain-level statements for a `VerifiedHandler2` that looks accounts up among those after the declared ones:

```
def queue (now : UInt64) : VerifiedHandler2 (Fin 5) 17 Request Queued := ..

def queueEntry (input : Ptr) : SolanaM Unit := unroll_entry_flat [..] (entryTrailingAt queue getClockSlot 1 input)
```

`ran_trailing_at` says what a successful run did to the chain. It writes only the two declared accounts `first` and
`second`; accounts after the declared ones are only read.
-/

namespace LeanSVM.Verify.HandlerContract.StrictInput
open LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler ConstructiveChainAuto TxForward TxCommitFrame

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- An entry that succeeds got its `n` declared accounts, and they are distinct. -/
theorem Prefix.of_ok {n : Nat} {α' : Type} (dupErr : UInt64) (bounds : AgaveTxBounds c ms sg ix)
    {st post : SvmState} (same : st.mem = (serializeTx c ms sg ix pid).mem) (fits : n < 2 ^ 64) {value : α'}
    {rest : Query.Cursor (Fin n) → SolanaM α'}
    (run : withPrefixTrailing n ACC_MEM_LO dupErr rest st = .ok value post) :
    ∃ _ : n ≤ ms.length, Prefix n c ms sg ix pid := by
  have valid : ValidSerializedInput st ACC_MEM_LO (txAccSpecs c ms sg) (UInt64.ofNat ix.size) :=
    validSerializedInput_of_mem_eq same (serializeTx_valid_input_of_bounds c ms sg ix pid bounds)
  have count : n ≤ ms.length := by
    refine Classical.byContradiction fun few => ?_
    have small : decide (st.readU64 ACC_MEM_LO ≥ UInt64.ofNat n) = false := by
      refine decide_eq_false fun enough => ?_
      have le := UInt64.le_iff_toNat_le.mp enough
      have length := bounds.1
      rw [valid.numAccsEq, txAccSpecs_length, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt fits, Nat.mod_eq_of_lt (by omega)] at le
      exact few le
    unfold withPrefixTrailing Input.numAccounts rawLoadU64 at run
    simp only [Bind.bind, SolanaM.bind, SolanaM.require, small, Bool.false_eq_true, ↓reduceIte] at run
    cases run
  have unique : ((ms.take n).map TxAccMeta.key).Nodup := by
    refine Classical.byContradiction fun alias => ?_
    have le : n ≤ (txAccSpecs c ms sg).length := by rwa [txAccSpecs_length]
    obtain ⟨hNum, hReq, hFirst⟩ := parsePrefix_head n valid le
    unfold withPrefixTrailing at run
    rw [CheckedDispatch.bind_ok hNum, hReq, pure_bind, hFirst, DslGenericEntry.parseSlotsFlat_eq_parseSlotsStrict,
      bind_error (parseSlotsStrict_reject_alias n dupErr valid alias count)] at run
    cases run
  exact ⟨count, bounds, unique⟩

end LeanSVM.Verify.HandlerContract.StrictInput

namespace LeanSVM.Verify.Query
open ConstructiveChainAuto HandlerContract TxForward TxCommitFrame

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {ι α β : Type} {len : UInt64}

open Contract in
/-- The chain-level statement of `Update2.verifySlots` for a handler that reads trailing accounts. -/
theorem Update2.verifyTrailing (u : Update2 ι len α β) (safe : u.Safe) (bound : u.Bounded)
    (b : TxSlotBundle c ms sg ix pid ms.length) (index : ι → Fin ms.length)
    (full : ∀ j, b.nonDup (index j) = true) (n : Nat) (hn : n ≤ ms.length) (sp slot : UInt64)
    {clock : SolanaM UInt64} {w : SvmState} {prog : SolanaM Unit}
    (time : TxExecState (fun _ => False) clock { b.sPre with stackSp := sp } slot w)
    (route : let st := { b.sPre with stackSp := sp }
      prog st = u.run clock (trailingCursor b index n) st) :
    let i := index u.first
    let j := index u.second
    let x := trailingInputs c ms sg ix pid index n
    Verified (u.model x slot) (fun _ _ => False) ⟨pid, ms, sg⟩ c { b.sPre with stackSp := sp }
      prog (dirtyData b [i, j]) (u.Written x slot (b.dataPtr i) (b.dataPtr j) b.sPre) :=
  u.verifyDecoded safe bound b index full (trailingEntries c ms sg n) ⟨b.slotPtr n, UInt64.ofNat (ms.length - n)⟩
    { b.sPre with stackSp := sp } (MemStackOr.refl _ _)
    (fun len => decodeTrailing b index full (t := { b.sPre with stackSp := sp }) (MemStackOr.refl _ _) len n hn)
    slot time route

end LeanSVM.Verify.Query

namespace LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify LeanSVM.Verify.Query ConstructiveChainAuto HandlerContract TxForward TxCommitFrame

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {α β : Type} {len : UInt64}

namespace VerifiedHandler2

/-- `entry` for a handler that looks accounts up among those after the declared ones and whose read needs the
clock slot: the slot is read first. `h` may use it in its checks; it is the same slot that `compute` gets. -/
@[inline, dsl_unroll] def entryTrailingAt {n : Nat} (h : UInt64 → VerifiedHandler2 (Fin n) len α β)
    (clock : SolanaM UInt64) (dupErr : UInt64 := Err.invalidAccountData) (input : Ptr) : SolanaM Unit :=
  withPrefixTrailing n input dupErr fun cur => clock >>= fun now => (h now).run (Pure.pure now) cur

/-- What one successful instruction did: the handler's checks on the accounts as they were, and every account
afterwards. The first conjuncts say what `x` is. -/
theorem ran_trailing_at {n : Nat} (h : UInt64 → VerifiedHandler2 (Fin n) len α β)
    (safe : (h c.slot).toUpdate2.Safe) (bound : (h c.slot).toUpdate2.Bounded)
    (dupErr : UInt64) (bounds : AgaveTxBounds c ms sg ix) {st post : SvmState}
    (same : st.mem = (serializeTx c ms sg ix pid).mem) (stack : st.stackSp = STACK_MEM_HI) (now : st.slot = c.slot)
    (run : entryTrailingAt h getClockSlot dupErr ACC_MEM_LO st = .ok () post) (fits : n < 2 ^ 64 := by decide) :
    ∃ count : n ≤ ms.length,
      let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
      (∀ i : Fin n, x.key i = (ms[(prefixIndex n count i).val]).key ∧ x.acct i = c.acctOrEmpty (x.key i)) ∧
      (∀ p ∈ (h c.slot).specs, p.2.signer = true → x.key p.1 ∈ sg) ∧
      (∀ p ∈ (h c.slot).specs, p.2.owner.needsLamports = true →
        ∃ r, c.accts (x.key p.1) = some r ∧ r.lamports ≠ 0) ∧
      (∀ e ∈ x.rest, e.key ∈ (ms.drop n).map TxAccMeta.key ∧ e.acct = c.acctOrEmpty e.key ∧
        (e.signer = true → e.key ∈ sg)) ∧
      ∃ v new, (∀ p ∈ (h c.slot).specs, p.2.Sat x p.1) ∧ (h c.slot).read.eval x = .ok v ∧
        ((h c.slot).compute v c.slot).eval = .ok new ∧
        x.key (h c.slot).first ≠ x.key (h c.slot).second ∧
        (∀ k, (commitIx c ms sg post).accts k =
          if metaIsWritable ms k then
            some (((Contract.words (x.key (h c.slot).second) ((h c.slot).fields₂ v c.slot new).words).apply
              ((Contract.words (x.key (h c.slot).first) ((h c.slot).fields₁ v c.slot new).words).apply
                c.acctOrEmpty)) k)
          else c.accts k) ∧
        ∀ k, k ≠ x.key (h c.slot).first → k ≠ x.key (h c.slot).second →
          (commitIx c ms sg post).acctOrEmpty k = c.acctOrEmpty k := by
  obtain ⟨count, distinct⟩ := StrictInput.Prefix.of_ok dupErr bounds same fits run
  have valid : ValidSerializedInput st ACC_MEM_LO distinct.slots.specs (UInt64.ofNat ix.size) := by
    have v := validSerializedInput_of_mem_eq same (serializeTx_valid_input_of_bounds c ms sg ix pid bounds)
    rwa [TxSlotBundle.specs]
  have full : ∀ j : Fin n, distinct.slots.nonDup (prefixIndex n count j) = true := fun j => distinct.full _ j.isLt
  obtain ⟨value, w, clock, rfl⟩ := fwd_getClockSlot_at_entry st stack
  let u := (h st.slot).toUpdate2
  let cursor := trailingCursor distinct.slots (prefixIndex n count) n
  have route : entryTrailingAt h getClockSlot dupErr ACC_MEM_LO st = u.run (Pure.pure st.slot) cursor w := by
    unfold entryTrailingAt
    rw [withPrefixTrailing_run n dupErr _ distinct.slots valid count full]
    exact CheckedDispatch.bind_ok clock.run
  have frame : MemStackOr distinct.slots.sPre w (fun _ => False) := fun a ha =>
    (clock.mem a ha).trans (congrFun same a)
  have slotEq : c.slot = st.slot := now.symm
  rw [slotEq] at safe bound ⊢
  have verified := u.verifyDecoded safe bound distinct.slots (prefixIndex n count) full
    (trailingEntries c ms sg n) ⟨distinct.slots.slotPtr n, UInt64.ofNat (ms.length - n)⟩ w frame
    (fun len => decodeTrailing distinct.slots (prefixIndex n count) full (t := w) frame len n count)
    st.slot (prog := u.run (Pure.pure st.slot) cursor) (TxForward.fwd_of_eq rfl) rfl
  refine ⟨count, ?_⟩
  dsimp only
  have chain : (∀ p ∈ (h st.slot).specs, p.2.Sat
        (trailingInputs c ms sg ix pid (prefixIndex n count) n) p.1) →
      (∀ p ∈ (h st.slot).specs, p.2.signer = true →
        (trailingInputs c ms sg ix pid (prefixIndex n count) n).key p.1 ∈ sg) ∧
      (∀ p ∈ (h st.slot).specs, p.2.owner.needsLamports = true →
        ∃ r, c.accts ((trailingInputs c ms sg ix pid (prefixIndex n count) n).key p.1) = some r ∧
          r.lamports ≠ 0) := by
    intro sat
    refine ⟨fun p hp signer => of_decide_eq_true ((sat p hp).signer signer), fun p hp needs => ?_⟩
    have lamports := (sat p hp).lamports needs
    change (c.acctOrEmpty ((trailingInputs c ms sg ix pid (prefixIndex n count) n).key p.1)).lamports ≠ 0
      at lamports
    unfold Chain.acctOrEmpty at lamports
    cases found : c.accts ((trailingInputs c ms sg ix pid (prefixIndex n count) n).key p.1) with
    | none =>
      rw [found] at lamports
      exact absurd rfl lamports
    | some r =>
      rw [found] at lamports
      exact ⟨r, rfl, lamports⟩
  have rest : ∀ e ∈ (trailingInputs c ms sg ix pid (prefixIndex n count) n).rest,
      e.key ∈ (ms.drop n).map TxAccMeta.key ∧ e.acct = c.acctOrEmpty e.key ∧ (e.signer = true → e.key ∈ sg) := by
    intro e he
    obtain ⟨j, after, rfl⟩ := mem_trailingEntries he
    refine ⟨?_, rfl, of_decide_eq_true⟩
    refine List.mem_map.mpr ⟨ms[j], ?_, rfl⟩
    exact List.mem_drop_iff_getElem.mpr ⟨j.val - n, by omega, by simp [Nat.add_sub_cancel' after]⟩
  suffices out : ∃ v new, (∀ p ∈ (h st.slot).specs,
        p.2.Sat (trailingInputs c ms sg ix pid (prefixIndex n count) n) p.1) ∧
      (h st.slot).read.eval (trailingInputs c ms sg ix pid (prefixIndex n count) n) = .ok v ∧
      ((h st.slot).compute v st.slot).eval = .ok new ∧
      (trailingInputs c ms sg ix pid (prefixIndex n count) n).key u.first ≠
        (trailingInputs c ms sg ix pid (prefixIndex n count) n).key u.second ∧
      (∀ k, (commitIx c ms sg post).accts k =
        if metaIsWritable ms k then
          some (((Contract.words ((trailingInputs c ms sg ix pid (prefixIndex n count) n).key u.second)
              ((h st.slot).fields₂ v st.slot new).words).apply
            ((Contract.words ((trailingInputs c ms sg ix pid (prefixIndex n count) n).key u.first)
              ((h st.slot).fields₁ v st.slot new).words).apply c.acctOrEmpty)) k)
        else c.accts k) ∧
      ∀ k, k ≠ (trailingInputs c ms sg ix pid (prefixIndex n count) n).key u.first →
        k ≠ (trailingInputs c ms sg ix pid (prefixIndex n count) n).key u.second →
        (commitIx c ms sg post).acctOrEmpty k = c.acctOrEmpty k by
    obtain ⟨v, new, sat, more⟩ := out
    exact ⟨fun i => ⟨rfl, rfl⟩, (chain sat).1, (chain sat).2, rest, v, new, sat, more⟩
  have valid' := verified.valid
  rw [← route, run] at valid'
  cases valid' with
  | ok enabled bytes =>
    have accts := fun k => commitIx_of_encodes bytes k
    change (Query.Update2.contract ((trailingInputs c ms sg ix pid (prefixIndex n count) n).key u.first)
      ((trailingInputs c ms sg ix pid (prefixIndex n count) n).key u.second)
      (u.eval (trailingInputs c ms sg ix pid (prefixIndex n count) n) st.slot)).Enabled _ _ _ at enabled
    change ∀ k, (commitIx c ms sg post).accts k = if metaIsWritable ms k then
      some ((Query.Update2.contract ((trailingInputs c ms sg ix pid (prefixIndex n count) n).key u.first)
        ((trailingInputs c ms sg ix pid (prefixIndex n count) n).key u.second)
        (u.eval (trailingInputs c ms sg ix pid (prefixIndex n count) n) st.slot)).apply c.acctOrEmpty k)
      else c.accts k at accts
    generalize trailingInputs c ms sg ix pid (prefixIndex n count) n = x at enabled accts ⊢
    cases eq : u.eval x st.slot with
    | error e =>
      rw [eq] at enabled
      simp [Query.Update2.contract, Contract.Enabled] at enabled
    | ok fields =>
      obtain ⟨fields₁, fields₂⟩ := fields
      rw [eq] at accts
      have apart := (safe x st.slot fields₁ fields₂ eq).1
      obtain ⟨_, v, read, new, compute, rfl, rfl⟩ := (Query.Update2.eval_ok ..).mp eq
      obtain ⟨sat, _, read⟩ := (guardedRead_eval_ok_iff _ _ _ _ x v).mp read
      refine ⟨v, new, sat, read, compute, apart, fun k => accts k, fun k ne₁ ne₂ => ?_⟩
      have kept : (commitIx c ms sg post).accts k = some (c.acctOrEmpty k) ∨
          (commitIx c ms sg post).accts k = c.accts k := by
        rw [accts k]
        split
        · refine .inl (congrArg some ?_)
          exact (Contract.words_other _ k _ _ ne₂).trans (Contract.words_other _ k _ _ ne₁)
        · exact .inr rfl
      rcases kept with kept | kept
      all_goals simp [Chain.acctOrEmpty, kept]

end VerifiedHandler2

end LeanSVM.Verify.VerifiedHandler
