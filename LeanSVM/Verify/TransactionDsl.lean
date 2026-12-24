import LeanSVM.Verify.CallRecordAccounts
import LeanSVM.Verify.DslPostStage
import LeanSVM.Verify.Transaction
import LeanSVM.Verify.TxForward
import LeanSVM.Verify.DslMultiWrite
import LeanSVM.Verify.DslEvent
import LeanSVM.Verify.VerifiedCpiHandler
import LeanSVM.Verify.VerifiedHandler
import LeanSVM.Verify.Specs

/-!
# DSL handlers without calls inside `Transactions` (`lean-svm#196`)
-/

set_option autoImplicit false

namespace LeanSVM.Verify
open LeanSVM LeanSVM.Verify ConstructiveChainAuto HandlerContract TxForward TxCommitFrame
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {ι α β : Type} {len : UInt64}

/-! ### The accounts after one entry, before any 0-lamport account is removed -/

private theorem commitIxAcctsGo_at (all : List TxAccMeta) (specs : List SerializedAccSpec) (post : SvmState)
    (k : Pubkey) (writable : metaIsWritable all k = true) :
    ∀ (ms : List TxAccMeta) (idx : Nat) (ss : List SerializedAccSpec) (acc : Pubkey → Option ChainAcct) (j : Nat)
      (hj : j < ms.length) (len : ms.length = ss.length), (ms[j]'hj).key = k → (ss[j]'(len ▸ hj)).isDup = false →
      (∀ (i : Nat) (hi : i < ms.length), i ≠ j → (ms[i]'hi).key = k → (ss[i]'(len ▸ hi)).isDup = true) →
      commitIxAcctsGo all specs post idx ms ss acc k = some (readChainAcctFromSlot post k
        (accPtr ACC_MEM_LO specs (idx + j)) ((ss[j]'(len ▸ hj)).isExecutable != 0)) := by
  intro ms
  induction ms with
  | nil =>
    intro _ _ _ j hj
    exact absurd hj (Nat.not_lt_zero _)
  | cons m rest ih =>
    intro idx ss acc j hj len key first others
    cases ss with
    | nil => simp at len
    | cons sp ss =>
      have len' : rest.length = ss.length := by simpa using len
      unfold commitIxAcctsGo
      dsimp only
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero] at key first ⊢
        subst key
        simp only [writable, first, Bool.not_false, Bool.and_self, ↓reduceIte, Nat.add_zero]
        rcases commitIxAcctsGo_lookup all specs post (idx + 1) rest ss _ m.key with
          same | ⟨i, hi, hi', ikey, _, inodup, _⟩
        · rw [same]
          simp only [BEq.rfl, ↓reduceIte]
        · have dup := others (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_ne_zero i) ikey
          simp only [List.getElem_cons_succ] at dup
          rw [dup] at inodup
          cases inodup
      | succ j =>
        have shift : idx + (j + 1) = idx + 1 + j := by omega
        rw [shift]
        exact ih (idx + 1) ss _ j (Nat.lt_of_succ_lt_succ hj) len' key first
          (fun i hi ne ikey => others (i + 1) (Nat.succ_lt_succ hi) (fun h => ne (Nat.succ.inj h)) ikey)

/-- A writable key holds afterwards what its one serialized slot held at the end. -/
theorem commitIx_slot {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} (t : SvmState) (k : Pubkey)
    (writable : metaIsWritable ms k = true) (v : ChainAcct)
    (read : ∀ j (hj : j < ms.length), (ms[j]'hj).key = k →
      ((txAccSpecs c ms sg)[j]'(txAccSpecs_length c ms sg ▸ hj)).isDup = false →
      readChainAcctFromSlot t k (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) (c.acctOrEmpty k).executable = v) :
    (commitIx c ms sg t).accts k = some v := by
  obtain ⟨j, hj, key, nodup, _⟩ := commitTx_writable_slot c ms sg t writable
  have len := (txAccSpecs_length c ms sg).symm
  have others : ∀ (i : Nat) (hi : i < ms.length), i ≠ j → (ms[i]'hi).key = k →
      ((txAccSpecs c ms sg)[i]'(len ▸ hi)).isDup = true := fun i hi ne ikey => by
    cases dup : ((txAccSpecs c ms sg)[i]'(len ▸ hi)).isDup with
    | true => rfl
    | false => exact absurd (ikey.trans key.symm) (txAccSpecs_nonDup_key_ne c ms sg hi hj ne dup nodup)
  have exec : (((txAccSpecs c ms sg)[j]'(len ▸ hj)).isExecutable != 0) = (c.acctOrEmpty k).executable := by
    have h := (txAccSpecs_nonDup_fields c ms sg hj nodup).2.2.2.2.2.1
    rw [key] at h
    rw [h]
    cases (c.acctOrEmpty k).executable
    all_goals rfl
  have written := commitIxAcctsGo_at ms (txAccSpecs c ms sg) t k writable ms 0 _ c.accts j hj len key nodup others
  rw [Nat.zero_add, exec] at written
  exact written.trans (congrArg some (read j hj key nodup))

/-- `commitIx` writes the working accounts that `Encodes` names into every writable key. -/
theorem commitIx_of_encodes {c : Chain} {scope : Scope} {db : AccountDb} {t : SvmState}
    (bytes : Contract.Encodes c scope db t) (k : Pubkey) :
    (commitIx c scope.metas scope.signers t).accts k =
      if metaIsWritable scope.metas k then some (db k) else c.accts k := by
  cases writable : metaIsWritable scope.metas k with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rcases commitIx_accts_cases c scope.metas scope.signers t k with same | ⟨_, _, _, w, _⟩
    · exact same
    · rw [writable] at w
      cases w
  | true =>
    simp only [↓reduceIte]
    refine commitIx_slot t k writable _ fun j hj key nodup => ?_
    have slot := bytes j hj (key ▸ writable) nodup
    rw [key] at slot
    exact slot

/-- Reading the clock at the start of an entry succeeds and returns the slot. -/
theorem fwd_getClockSlot_at_entry (st : SvmState) (stack : st.stackSp = STACK_MEM_HI) :
    ∃ value w, TxExecState (fun _ => False) getClockSlot st value w ∧ value = st.slot := by
  have room : MathSpecs.StackRoom st 41 := by
    unfold MathSpecs.StackRoom
    rw [stack]
    decide
  have align : st.stackSp.toNat % 8 = 0 := by
    rw [stack]
    decide
  obtain ⟨value, w, clock, now, _⟩ := TxForward.fwd_getClockSlot st room align
  exact ⟨value, w, clock, now⟩

/-- Reading the clock changes only memory and the stack pointer. -/
theorem getClockSlot_frame {st w : SvmState} {v : UInt64} (run : getClockSlot st = .ok v w) :
    w = { st with mem := w.mem, stackSp := st.stackSp - 40 } := by
  have size : (40 + 7 &&& 0xfffffffffffffff8 : UInt64) = 40 := by decide
  obtain ⟨buf, s1, alloc, rest⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rc, s2, clock, rest⟩ := (bind_ok_iff ..).mp rest
  obtain ⟨_, s3, check, read⟩ := (bind_ok_iff ..).mp rest
  obtain ⟨_, same⟩ := (require_ok_iff ..).mp check
  cases same
  cases alloc
  cases read
  unfold getClock sysGetClock at clock
  split at clock
  · simp only [SvmStep.ok.injEq] at clock
    rw [← clock.2, size]
  · split at clock
    · cases clock
    · simp only [SvmStep.ok.injEq] at clock
      rw [← clock.2, size]
      simp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8]

/-! ### What a successful entry of a handler means -/

/-- Another program's entry can only add lamports to an account of this program. This does not speak of a closed
    account: it belongs to the System program. -/
theorem EntryStep.other_keeps_owned {d : Deployment} {c c' : Chain} {p key : Pubkey} {a : ChainAcct}
    (step : EntryStep d c (.other p) c') (get : c.accts key = some a) (own : a.owner = d.progId) :
    ∃ lamports, a.lamports.toNat ≤ lamports.toNat ∧ c'.accts key = some { a with lamports } := by
  cases step with
  | other notOurs rules _ =>
    exact rules.ownerRule key a get (by
      rw [own]
      exact fun h => notOurs h.symm)

end LeanSVM.Verify
