import LeanSVM.Svm.WitnessKit
import LeanSVM.Verify.CallLamports
import LeanSVM.Verify.DslCreateStepRun
import LeanSVM.Verify.PromiseCreate
import LeanSVM.Verify.PromiseHistory
import LeanSVM.Verify.RecordAddress
import LeanSVM.Verify.TokenWords
import LeanSVM.Verify.TypedRecordLemmas

/-!
# A concrete history, without running the program

A promise with premises needs an example in which they hold together, often a whole history of calls. The kernel can
run a program on a concrete chain, but that can take minutes and many GB for each call. Here the calls come from what is
proved about the program instead: that such a call succeeds, and what it writes. The statements below turn this into
the chain that the call leaves, `update` of the chain before, and the kernel only compares the written accounts.

Say what a call does for ANY call of the handler, and use it at the concrete one: if the chain in a statement is
concrete, the kernel may run the program to compare two chains. `ExampleHistoryTest` shows the whole way.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.ExampleHistory
open LeanSVM LeanSVM.Verify.HandlerContract LeanSVM.Verify.DslCreateRecord LeanSVM.Verify.DslLifecycle
open LeanSVM.Svm.WitnessKit (patchBytes byteArrayRead_patchBytes size_patchBytes)

-- Lets the kernel compare whole accounts. Every file that imports this one gets the instance.
deriving instance DecidableEq for ChainAcct

/-! ### Words written into data, one pass for each -/

/-- `applyWordsBytes`, as the kernel runs it quickly: that one builds an array, which costs the square of its length. -/
def applyFast (data : ByteArray) : Contract.Words → ByteArray
  | [] => data
  | (off, val) :: rest => applyFast (patchBytes data off.toNat (u64ToLeBytes val)) rest

private theorem patch_eq (data : ByteArray) (offset : Nat) (bytes : List UInt8) :
    patch data offset bytes = patchBytes data offset bytes := by
  refine byteArray_ext_of_read_eq ((patch_size ..).trans (size_patchBytes ..).symm) fun i inside => ?_
  have small : i < data.size := patch_size data offset bytes ▸ inside
  rw [patch_byte small, byteArrayRead_patchBytes small, byteArrayRead, dite_eq_left small]

/-- Rewrite with this before the kernel decides something about written data. -/
theorem apply_fast (data : ByteArray) (ws : Contract.Words) : applyWordsBytes data ws = applyFast data ws := by
  induction ws generalizing data with
  | nil => rfl
  | cons p ws ih => rw [applyWordsBytes, applyFast, patch_eq, ih]

/-! ### Chains and calls -/

/-- `c` with the accounts `new`. -/
def update (c : Chain) (new : List ChainAcct) : Chain :=
  { c with
    accts := fun k => (new.find? fun a => a.key == k).or (c.accts k)
    keysConsistent := fun k a h => by
      cases found : new.find? fun a => a.key == k with
      | none =>
        rw [found] at h
        exact c.keysConsistent k a h
      | some b =>
        rw [found] at h
        obtain rfl := Option.some.inj h
        simpa using List.find?_some found }

variable {entry : Ptr → SolanaM Unit} {pid : Pubkey}

/-- A call, with the runtime's own handler for the calls that it makes. -/
def call (entry : Ptr → SolanaM Unit) (pid : Pubkey) (op : UInt8) (n : Nat) (c : Chain) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) (enough : n ≤ ms.length) (fits : AgaveTxBounds c ms sg ix)
    (opcode : 0 < ix.size ∧ byteArrayRead ix 0 = op) : Attempt entry op n :=
  { c, pid, sg, ix, metas := ms, cpi := defaultCpiHandler, linked := [], returns := fun _ _ => none,
    enough, fits, opcode, policy := defaultCpiHandler_satisfies_cpiPolicyNested _, unlinked := unlinked_nil }

variable {op : UInt8} {n : Nat}

/-- Proves the conditions of a call on a concrete chain. `facts! [defs]` unfolds `defs` and the common words for
accounts, and the kernel decides each condition on its own. -/
scoped syntax "facts!" (" [" ident,* "]")? : tactic
macro_rules
  | `(tactic| facts!) => `(tactic| facts! [])
  | `(tactic| facts! [$defs,*]) => `(tactic| (
      try dsimp only [IsRecord, Unused, ChainAcct.isInitSplTokenV1, UsualRent, CanPay, Attempt.Distinct,
        $[$defs:ident],*]
      and_intros
      all_goals first
        | decide +kernel
        | (change metaIsWritable _ _ = true
           decide +kernel)
        | (change _ ∈ (_ : List Pubkey)
           decide +kernel)))

/-- `k` is the address of `seeds`, if the search that the kernel runs finds it. The bump need not be known. -/
theorem canonical {seeds : List UInt8} {pid k : Pubkey}
    (found : (tryFindPda seeds (pubkeyToBytes pid)).map (·.1) = some (pubkeyToBytes k)) : AtCanonical seeds pid k := by
  obtain ⟨⟨_, bump⟩, is, rfl⟩ := Option.map_eq_some_iff.mp found
  exact ⟨bump, is⟩

/-! ### What the program sees -/

/-- What a program sees of a call whose first `n` accounts are `key`. The accounts after them, `rest`, are left out.
Unlike `Attempt.inputs` it needs no attempt, only the parts of the call. -/
def seenBy {n : Nat} (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (key : Fin n → Pubkey) : Query.Inputs (Fin n) :=
  { key, acct := fun i => c.acctOrEmpty (key i), writable := fun i => metaIsWritable ms (key i),
    signer := fun i => decide (key i ∈ sg), ix, pid }

/-- What a handler reads (`Saw`) is `seenBy` of the call, for any further accounts. So a fact about `seenBy` that the
kernel decides holds for the handler. -/
theorem sees {n : Nat} {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {x : Query.Inputs (Fin n)} (saw : Saw x c ms sg ix pid) {key : Fin n → Pubkey}
    (keys : (ms.take n).map TxAccMeta.key = List.ofFn key) :
    x = { seenBy c ms sg ix pid key with rest := x.rest } := by
  have same : x.key = key := by
    funext i
    have at_ := congrArg (·[i.val]?) (saw.keys.symm.trans keys)
    simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq] at at_
    exact at_
  obtain ⟨key', acct, writable, signer, ix', pid', rest⟩ := x
  obtain rfl : key' = key := same
  obtain rfl : acct = (seenBy c ms sg ix pid key').acct := funext saw.acct
  obtain rfl : writable = (seenBy c ms sg ix pid key').writable := funext saw.writable
  obtain rfl : signer = (seenBy c ms sg ix pid key').signer := funext saw.signer
  obtain rfl : ix' = ix := saw.data
  obtain rfl : pid' = pid := saw.program
  rfl

/-! ### The chain after a call -/

/-- An account with lamports is there. -/
theorem accts_of {c : Chain} {k : Pubkey} (live : (c.acctOrEmpty k).lamports ≠ 0) :
    c.accts k = some (c.acctOrEmpty k) := by
  cases found : c.accts k with
  | some a => simp only [Chain.acctOrEmpty, found]
  | none => exact absurd (by simp only [Chain.acctOrEmpty, found]) live

/-- A call that succeeds commits the memory in which it ended. -/
theorem committed_eq {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} {d : Attempt entry op n} (ok : d.ok) :
    ∃ post, d.committed = commitIx d.c d.metas d.sg post := by
  obtain ⟨post, run⟩ := ok
  refine ⟨post, ?_⟩
  unfold Attempt.committed
  rw [run]

private theorem commit_eq {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {post : SvmState}
    (others : c = { c' with accts := c.accts, keysConsistent := c.keysConsistent })
    (accts : (commitIx c ms sg post).accts = c'.accts) : commitIx c ms sg post = c' := by
  obtain ⟨⟩ := c
  obtain ⟨⟩ := c'
  simp only [commitIx, Chain.mk.injEq] at others accts ⊢
  exact ⟨accts, others.2⟩

/-- The call leaves `c'` if `c'` differs from the chain before in its accounts only, and the accounts are those of
the call. -/
theorem committed_accts {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} {d : Attempt entry op n} (ok : d.ok)
    {c' : Chain} (others : d.c = { c' with accts := d.c.accts, keysConsistent := d.c.keysConsistent })
    (accts : d.committed.accts = c'.accts) : d.committed = c' := by
  obtain ⟨post, is⟩ := committed_eq ok
  rw [is] at accts ⊢
  exact commit_eq others accts

/-- The call leaves `update c new` if it leaves the accounts `new` and changes no others. -/
theorem committed_update {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} {d : Attempt entry op n} (ok : d.ok)
    {new : List ChainAcct} (there : ∀ a ∈ new, d.committed.acctOrEmpty a.key = a)
    (only : d.OnlyChanges (new.map (·.key)))
    (live : (∀ a ∈ new, a.lamports ≠ 0) ∧
      ∀ m ∈ d.metas, m.isWritable = true → m.key ∈ new.map (·.key) ∨ (d.c.acctOrEmpty m.key).lamports ≠ 0) :
    d.committed = update d.c new := by
  obtain ⟨post, is⟩ := committed_eq ok
  have accts : d.committed.accts = (update d.c new).accts := by
    funext k
    cases found : new.find? fun a => a.key == k with
    | some a =>
      have listed := List.mem_of_find?_eq_some found
      obtain rfl : a.key = k := by simpa using List.find?_some found
      have now := there a listed
      have alive : (d.committed.acctOrEmpty a.key).lamports ≠ 0 := by
        rw [now]
        exact live.1 a listed
      rw [accts_of alive, now]
      simp only [update, found, Option.some_or]
    | none =>
      have out : k ∉ new.map (·.key) := fun member => by
        obtain ⟨a, listed, rfl⟩ := List.mem_map.mp member
        simpa using List.find?_eq_none.mp found a listed
      simp only [update, found, Option.none_or]
      by_cases passed : metaIsWritable d.metas k = true
      · obtain ⟨m, listed, same⟩ := List.any_eq_true.mp passed
        obtain rfl : m.key = k := by simpa using (Bool.and_eq_true_iff.mp same).1
        have old := (live.2 m listed (Bool.and_eq_true_iff.mp same).2).resolve_left out
        rw [accts_of (only m.key out ▸ old), accts_of old, only m.key out]
      · rw [is]
        exact Handler.commitIx_untouched post k (by simpa using passed)
  exact committed_accts ok rfl accts

/-! ### Steps of a history -/

/-- Another program changes one of its accounts, or gives a zeroed one away. The System program keeps it here: it
gives an account away only with that account's signature. -/
theorem other {dep : Deployment} {c : Chain} {p : Pubkey} {a old : ChainAcct} (notOurs : p ≠ dep.progId)
    (notToken : p ≠ splTokenProgId) (found : c.accts a.key = some old) (owns : old.owner = p)
    (zeroed : a.owner ≠ p → ∀ i, byteArrayRead a.data i = 0) (stays : p = systemProgId → a.owner = systemProgId) :
    EntryStep dep c (.other p) (update c [a]) := by
  have same : ∀ k, k ≠ a.key → (update c [a]).accts k = c.accts k := fun k h => by
    simp only [update, List.find?_cons, beq_false_of_ne (Ne.symm h), List.find?_nil, Option.none_or]
  have this_ : (update c [a]).accts a.key = some a := by
    simp only [update, List.find?_cons, beq_self_eq_true, Option.some_or]
  refine .other notOurs ⟨Nat.le_refl _, fun k b here foreign => ?_, fun target k b new before there owned i _ => ?_,
    fun k own other => ?_, fun token => absurd token notToken⟩ rfl
  · by_cases h : k = a.key
    · subst h
      obtain rfl := Option.some.inj (found.symm.trans here)
      exact absurd owns foreign
    · exact ⟨b.lamports, Nat.le_refl _, (same k h).trans here⟩
  · by_cases h : k = a.key
    · subst h
      obtain rfl := Option.some.inj (this_.symm.trans there)
      exact zeroed (fun e => new (owned.symm.trans e)) i
    · rw [same k h] at there
      rcases before with none_ | ⟨x, was, different⟩
      · exact nomatch none_.symm.trans there
      · obtain rfl := Option.some.inj (was.symm.trans there)
        exact absurd owned different
  · refine absurd ?_ other
    by_cases h : k = a.key
    · subst h
      simp only [Chain.acctOrEmpty, found] at own
      simpa only [Chain.acctOrEmpty, this_] using stays (owns.symm.trans own)
    · simpa only [Chain.acctOrEmpty, same k h] using own

/-- A successful call, with signers that Solana would accept, is a step of a history. -/
theorem stepped {dep : Deployment} (d : Attempt entry op n) (ours : d.pid = dep.progId) (ok : d.ok)
    (runs : dep.entrypoint = entry) (signed : ExtendedSignerOk dep.isOffCurve dep.userSigns dep.pdaSigns d.sg) :
    Stepped dep d := by
  obtain ⟨post, run⟩ := ok
  have committed : d.committed = commitIx d.c d.metas d.sg post := by
    unfold Attempt.committed
    rw [run]
  have calls : d.calls = post.cpiCalls := by
    unfold Attempt.calls
    rw [run]
  refine ⟨ours, ?_⟩
  rw [committed, calls]
  refine .ours (cpi := d.cpi) (linked := d.linked) (returns := d.returns) (ours ▸ d.policy) signed d.fits d.unlinked
    ?_ rfl
  have start : d.start = { serializeTxWithCpi d.c d.metas d.sg d.ix d.pid d.cpi with
      linkedCalleeProgs := d.linked, cpiReturnDataHandler := d.returns } := rfl
  rw [runs, ← ours, ← run, start]

/-- Two parts of a history, one after the other. -/
theorem _root_.LeanSVM.Verify.HistoryPath.append {step : Chain → TxEntry → Chain → Prop} {a b c : Chain}
    {es fs : List TxEntry} (first : HistoryPath step a es b) (second : HistoryPath step b fs c) :
    HistoryPath step a (es ++ fs) c := by
  induction first with
  | nil => exact second
  | entry step _ ih => exact .entry step (ih second)
  | reap _ ih => exact .reap (ih second)
  | time slot accts _ ih => exact .time slot accts (ih second)

/-- Time passes until `slot`. Said of any chain: on a concrete one the kernel would run the program to compare. -/
theorem waited {step : Chain → TxEntry → Chain → Prop} (c : Chain) {slot : UInt64} (later : c.slot.toNat ≤ slot.toNat)
    {c' : Chain} {es : List TxEntry} (path : HistoryPath step { c with slot } es c') : HistoryPath step c es c' :=
  .time (c' := { c with slot }) later rfl path

/-! ### One account after a call -/

/-- An account that the program wrote words into. -/
theorem wrote_at {c c' : Chain} {pid k : Pubkey} {writes : List (Pubkey × Contract.Words)} {passed : List Pubkey}
    {words : Contract.Words} (wrote : WroteBut c c' pid writes passed) (listed : (k, words) ∈ writes)
    (free : k ∉ passed) (live : (c.acctOrEmpty k).lamports ≠ 0) :
    c'.acctOrEmpty k = { c.acctOrEmpty k with data := applyFast (c.acctOrEmpty k).data words } := by
  have written := wrote.written _ listed free _ (accts_of live)
  rw [TypedRecord.afterWrites_eq, apply_fast] at written
  simp only [Chain.acctOrEmpty] at written ⊢
  rw [written]

private theorem ofNat_of {v : UInt64} {n : Nat} (h : v.toNat = n) : v = UInt64.ofNat n := by
  rw [← h, UInt64.ofNat_toNat]

/-- A record that the program made, and who paid for it. -/
theorem created_at {c c' : Chain} {pid payer record : Pubkey} {size : UInt64} {contents : Contract.Words}
    (made : Created c c' pid payer record size contents) :
    let rent := max (c.acctOrEmpty record).lamports.toNat (rentExemptMinBalance c.rent size.toNat)
    c'.acctOrEmpty record = { c.acctOrEmpty record with
      owner := pid, lamports := UInt64.ofNat rent
      data := applyFast (zeroData size) contents } ∧
    c'.acctOrEmpty payer = { c.acctOrEmpty payer with
      lamports :=
        UInt64.ofNat ((c.acctOrEmpty record).lamports.toNat + (c.acctOrEmpty payer).lamports.toNat - rent) } := by
  intro rent
  have paid := made.paid
  rw [made.rent] at paid
  constructor
  · have there := made.there
    rw [ofNat_of made.rent, apply_fast] at there
    conv =>
      lhs
      unfold Chain.acctOrEmpty
      rw [there]
  · have kept := made.payerKept
    have left : (c'.acctOrEmpty payer).lamports.toNat =
        (c.acctOrEmpty record).lamports.toNat + (c.acctOrEmpty payer).lamports.toNat - rent := by omega
    rwa [ofNat_of left] at kept

/-! ### Token accounts -/

private theorem bit_mod (x : BitVec 64) (i : Nat) (h : i < 64) :
    (x % 4294967296#64)[i] = (decide (i < 32) && x[i]) := by
  rw [← BitVec.getLsbD_eq_getElem h, ← BitVec.getLsbD_eq_getElem h]
  simp only [BitVec.getLsbD, BitVec.toNat_umod]
  exact Nat.testBit_mod_two_pow x.toNat 32 i

/-- The bytes of a word are what the word holds. -/
private theorem byte_of_word (d : ByteArray) (o : Nat) {k : Nat} (lt : k < 8) :
    byteArrayRead d (o + k) = (byteArrayReadU64 d o >>> UInt64.ofNat (8 * k)).toUInt8 := by
  unfold byteArrayReadU64 byteArrayReadU32
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [Nat.add_zero, Nat.add_assoc, Nat.reduceAdd]
    apply UInt8.toBitVec_inj.mp
    ext i hi
    have bits : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases bits with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [BitVec.getElem_or, bit_mod]

/-- An account of a transfer holds what it held, but for the balance. -/
private theorem balance_at {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} {d : Attempt entry op n} (ok : d.ok)
    {k : Pubkey} {a : ChainAcct} (kept : OnlyBalance (d.c.acctOrEmpty k) (d.committed.acctOrEmpty k))
    (key : a.key = k) (same : OnlyBalance (d.c.acctOrEmpty k) a) (plain : (d.c.acctOrEmpty k).splIsNative = 0)
    (executable : a.executable = (d.c.acctOrEmpty k).executable)
    (balance : (d.committed.acctOrEmpty k).splAmount = a.splAmount) : d.committed.acctOrEmpty k = a := by
  have flag : (d.committed.acctOrEmpty k).executable = (d.c.acctOrEmpty k).executable := by
    obtain ⟨post, is⟩ := committed_eq ok
    rw [is]
    cases passed : metaIsWritable d.metas k with
    | true =>
      obtain ⟨_, _, -, -, written⟩ := commitIx_writable_slot d.c d.metas d.sg post passed
      simp only [Chain.acctOrEmpty, written]
      rfl
    | false =>
      unfold Chain.acctOrEmpty
      rw [Handler.commitIx_untouched post k passed]
  have data : (d.committed.acctOrEmpty k).data = a.data := by
    refine byteArray_ext_of_read_eq (kept.2.1.trans same.2.1.symm) fun i _ => ?_
    by_cases inside : 64 ≤ i ∧ i < 72
    · obtain ⟨j, rfl⟩ : ∃ j, i = 64 + j := ⟨i - 64, by omega⟩
      rw [byte_of_word _ 64 (by omega), byte_of_word _ 64 (by omega)]
      exact congrArg (fun v : UInt64 => (v >>> UInt64.ofNat (8 * j)).toUInt8) balance
    · exact (kept.2.2.2 i (by omega)).trans (same.2.2.2 i (by omega)).symm
  have name : (d.committed.acctOrEmpty k).key = a.key := (HandlerCpiWriteback.acctOrEmpty_key _ k).trans key.symm
  have owner := kept.1.trans same.1.symm
  have lamports := (kept.2.2.1 plain).trans (same.2.2.1 plain).symm
  have flags := flag.trans executable.symm
  generalize d.committed.acctOrEmpty k = b at *
  cases a
  cases b
  simp only at *
  subst_vars
  rfl

/-- Outside of the data every byte reads as 0, so only the bytes inside are compared. -/
instance decidableOnlyBytes (lo hi : Nat) (a b : ChainAcct) : Decidable (OnlyBytes lo hi a b) :=
  decidable_of_iff (b.owner = a.owner ∧ b.data.size = a.data.size ∧ (a.splIsNative = 0 → b.lamports = a.lamports) ∧
      ∀ i < a.data.size, i < lo ∨ hi ≤ i → byteArrayRead b.data i = byteArrayRead a.data i) <| by
    unfold OnlyBytes
    refine and_congr_right fun _ => and_congr_right fun size => and_congr_right fun _ =>
      ⟨fun small i out => ?_, fun all i _ => all i⟩
    by_cases lt : i < a.data.size
    · exact small i lt out
    · unfold byteArrayRead
      rw [dite_eq_right (by omega), dite_eq_right (by omega)]

/-- `a` is the token account `b` with `amount` tokens. -/
abbrev IsWith (b a : ChainAcct) (amount : Nat) : Prop :=
  a.splAmount.toNat = amount ∧ OnlyBytes 64 72 b a ∧ b.splIsNative = 0 ∧ a.executable = b.executable

section Transfer
variable {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} {d : Attempt entry op n}
  {mint src dst auth : Pubkey} {amount : UInt64} {a : ChainAcct}

/-- The token account that a transfer took from, if it had no delegate. -/
theorem spent_at (ok : d.ok) (sent : Transferred d.c d.committed mint src dst auth amount) (key : a.key = src)
    (is : (d.c.acctOrEmpty src).splDelegateOpt = 0 ∧
      IsWith (d.c.acctOrEmpty src) a ((d.c.acctOrEmpty src).splAmount.toNat - amount.toNat)) :
    d.committed.acctOrEmpty a.key = a := by
  obtain ⟨own, holds, same, plain, flag⟩ := is
  subst key
  have left := sent.left
  exact balance_at ok (sent.sourceByOwner own) rfl same plain flag (UInt64.toNat_inj.mp (by omega))

/-- The token account that a transfer paid into. -/
theorem received_at (ok : d.ok) (sent : Transferred d.c d.committed mint src dst auth amount) (key : a.key = dst)
    (is : IsWith (d.c.acctOrEmpty dst) a ((d.c.acctOrEmpty dst).splAmount.toNat + amount.toNat)) :
    d.committed.acctOrEmpty a.key = a := by
  obtain ⟨holds, same, plain, flag⟩ := is
  subst key
  exact balance_at ok sent.destinationBytes rfl same plain flag (UInt64.toNat_inj.mp (sent.arrived.trans holds.symm))

end Transfer

end LeanSVM.Verify.ExampleHistory

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.ExampleHistory."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.HistoryPath.append"
