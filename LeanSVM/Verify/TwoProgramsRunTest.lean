import LeanSVM.Verify.ExampleHistory
import LeanSVM.Verify.TwoProgramsTest

/-!
The shop of `TwoProgramsTest` pays, and the courier sends the parcel, on concrete accounts: one joint step with an
instruction of each program, and then 50 slots. The kernel runs both programs. Both see the same start and end: the
shop sees its own instruction, the courier sees a stranger that writes the order and then its own instruction. So the
premises of `SentWasPaid` hold in a history where a parcel is sent.

The call is answered by `answers`, which writes what the courier's own run here writes. That it is `Deployed` is not
shown, and `SentWasPaid` does not ask for it.

The run of the shop, with a signed call, takes the kernel most of the time and memory of this file.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.TwoProgramsRunTest
open LeanSVM LeanSVM.Verify LeanSVM.Verify.TwoProgramsTest

/-! ### How the courier answers the call -/

/-- The courier, as the shop's call sees it: it writes the first byte of the parcel. `courier_ran` is the run of the
program that does the same. Everything else is answered as usual. -/
def answers : VerifyCpiHandler := fun mem inv =>
  match inv.infos with
  | [] => defaultCpiHandler mem inv
  | info :: _ =>
    if memReadPubkey mem inv.progKeyPtr = courierId ∧ cpiMetaAllowsWrite mem inv info = true ∧
        memReadU64 mem info.ownerPtr ≠ 1 then (0, fun x => if x = info.dataPtr then 1 else mem x)
    else defaultCpiHandler mem inv

theorem policy : CpiPolicyNested shopId answers := by
  have usual := defaultCpiHandler_satisfies_cpiPolicyNested shopId
  refine ⟨fun mem inv known => ?_, fun mem mem' inv other self run => ?_⟩
  · unfold answers
    split
    · rfl
    refine ite_eq_right fun accepted => ?_
    have w0 : memReadU64 mem inv.progKeyPtr = 2 := congrArg Pubkey.w0 accepted.1
    have w1 : memReadU64 mem (inv.progKeyPtr + 8) = 0 := congrArg Pubkey.w1 accepted.1
    have w2 : memReadU64 mem (inv.progKeyPtr + 16) = 0 := congrArg Pubkey.w2 accepted.1
    have w3 : memReadU64 mem (inv.progKeyPtr + 24) = 0 := congrArg Pubkey.w3 accepted.1
    rcases known with ⟨system, -⟩ | ⟨token, -⟩
    · have zero : memIsZero32 mem inv.progKeyPtr = true := system
      simp only [memIsZero32, w0, w1, w2, w3] at zero
      exact absurd zero (by decide)
    · exact absurd (w0.symm.trans token.1) (by decide)
  unfold answers at run
  split at run
  · exact usual.2 mem mem' inv other self run
  next info rest infos =>
  split at run
  rotate_left
  · exact usual.2 mem mem' inv other self run
  next accepted =>
  obtain ⟨-, allows, owner⟩ := accepted
  cases run
  have listed : info ∈ inv.infos := infos ▸ List.mem_cons_self
  have foreign : ¬ OwnedByProg shopId mem info := fun owned => owner owned.1
  have inside : inSpanNat info.dataPtr (info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat) info.dataPtr :=
    ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_left _ _))⟩
  have same : ∀ x, x ≠ info.dataPtr → (fun x => if x = info.dataPtr then 1 else mem x) x = mem x :=
    fun x ne => ite_eq_right ne
  refine ⟨fun x keep => same x fun is => ?_, fun y _ _ _ apart _ _ => Nat.le_of_eq ?_,
    fun high x low _ => same x fun is => ?_, fun y _ _ free owned apart => absurd ?_ free⟩
  · exact (keep info listed allows).2 foreign (.inl (is ▸ inside))
  · refine congrArg UInt64.toNat (CpiCommitted.word_eq fun k small => (same _ fun is => ?_).symm)
    exact apart info listed allows foreign k small (.inl (is ▸ inside))
  · have := (high info listed).2.1
    rw [is] at low
    omega
  · refine ownedByProg_of_owner_kept (fun k small => same _ fun is => apart info listed allows k small ?_) owned
    rw [is]
    exact inside

/-! ### The two runs -/

def account (key owner : Pubkey) (data : List UInt8) (executable : Bool := false) : ChainAcct :=
  { key, owner, lamports := 1, data := ⟨data.toArray⟩, executable }

def orderWith (paid : UInt64) : ChainAcct :=
  account order shopId (u64ToLeBytes paid ++ u64ToLeBytes 0 ++ u64ToLeBytes 255)
def parcelWith (sent : UInt64) : ChainAcct := account parcel courierId (u64ToLeBytes sent)

def start : Chain :=
  { slot := 100
    accts := fun k => [orderWith 0, parcelWith 0, account courierId ⟨3, 0, 0, 0⟩ [] true].find? (·.key == k)
    keysConsistent := fun _ _ found => beq_iff_eq.mp (List.find?_some found :) }

def shopMetas : List TxAccMeta := [⟨order, true⟩, ⟨parcel, true⟩, ⟨courierId, false⟩]
def courierMetas : List TxAccMeta := [⟨parcel, true⟩]

/-- The chain at the call, as the courier sees it: a stranger has written the order. -/
def called : Chain := ExampleHistory.update start [orderWith 1]

/-- The run succeeds, Solana accepts its end, and it leaves the accounts `new` after calls that pass `passed`. -/
def leaves (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (pid : Pubkey) (new : List ChainAcct)
    (passed : List (List (List UInt8 × Bool × Bool))) : SvmStep Unit → Bool
  | .ok _ post => decide (EndAccepted c ms sg pid post) && decide (post.cpiCalls.map (·.accounts) = passed) &&
      decide (∀ m ∈ ms, m.isWritable = true →
        (commitIx c ms sg post).accts m.key = (ExampleHistory.update c new).accts m.key)
  | .err _ _ => false

/-- A run that the kernel has checked is a step of a history. -/
theorem stepped {d : Deployment} {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {cpi : VerifyCpiHandler} {linked : List (List UInt8)} {new : List ChainAcct}
    {passed : List (List (List UInt8 × Bool × Bool))} (policy : CpiPolicyNested d.progId cpi)
    (signed : ExtendedSignerOk d.isOffCurve d.userSigns d.pdaSigns sg) (bounds : AgaveTxBounds c ms sg ix)
    (unlinked : PinnedUnlinked linked) (listed : ∀ a ∈ new, metaIsWritable ms a.key = true)
    (ran : leaves c ms sg d.progId new passed (d.entrypoint ACC_MEM_LO { serializeTxWithCpi c ms sg ix d.progId cpi with
      linkedCalleeProgs := linked, cpiReturnDataHandler := fun _ _ => none }) = true) :
    ∃ calls, calls.map (·.accounts) = passed ∧
      EntryStep d c (.ours ms sg ix calls) (ExampleHistory.update c new) := by
  generalize run : d.entrypoint ACC_MEM_LO _ = result at ran
  cases result with
  | err => cases ran
  | ok _ post =>
    simp only [leaves, Bool.and_eq_true, decide_eq_true_eq] at ran
    obtain ⟨⟨accepted, accounts⟩, same⟩ := ran
    refine ⟨post.cpiCalls, accounts, ?_⟩
    have accts : (commitIx c ms sg post).accts = (ExampleHistory.update c new).accts := by
      funext k
      by_cases writable : metaIsWritable ms k = true
      · obtain ⟨m, member, is⟩ := List.any_eq_true.mp writable
        obtain ⟨key, flag⟩ := Bool.and_eq_true_iff.mp is
        exact beq_iff_eq.mp key ▸ same m member flag
      · rw [Handler.commitIx_untouched post k (by simpa using writable)]
        have out : new.find? (fun a => a.key == k) = none :=
          List.find?_eq_none.mpr fun a member is => writable (beq_iff_eq.mp is ▸ listed a member)
        simp only [ExampleHistory.update, out, Option.none_or]
    have whole : commitIx c ms sg post = ExampleHistory.update c new := by
      obtain ⟨⟩ := c
      simp only [commitIx, ExampleHistory.update, Chain.mk.injEq] at accts ⊢
      exact ⟨accts, by simp⟩
    exact whole ▸ .ours policy signed bounds unlinked run rfl accepted

theorem shop_ran : leaves start shopMetas [] shopId [orderWith 1, parcelWith 1]
    [[(pubkeyToBytes parcel, true, true)]]
    (shopEntry ACC_MEM_LO { serializeTxWithCpi start shopMetas [] ⟨#[0]⟩ shopId answers with
      linkedCalleeProgs := [pubkeyToBytes courierId], cpiReturnDataHandler := fun _ _ => none }) = true := by
  decide +kernel

theorem courier_ran : leaves called courierMetas [parcel] courierId [parcelWith 1] []
    (courierEntry ACC_MEM_LO { serializeTxWithCpi called courierMetas [parcel] ⟨(u64ToLeBytes 0).toArray⟩ courierId
      defaultCpiHandler with linkedCalleeProgs := [], cpiReturnDataHandler := fun _ _ => none }) = true := by
  decide +kernel

/-! ### The joint history -/

def sent : Chain := ExampleHistory.update called [parcelWith 1]
def later : Chain := { sent with slot := 150 }

private theorem same_end : ExampleHistory.update start [orderWith 1, parcelWith 1] = sent := by
  unfold sent called ExampleHistory.update
  congr 1
  funext k
  by_cases first : order = k
  · subst first
    rfl
  by_cases second : parcel = k
  · subst second
    rfl
  have no₁ : ((orderWith 1).key == k) = false := beq_eq_false_iff_ne.mpr first
  have no₂ : ((parcelWith 1).key == k) = false := beq_eq_false_iff_ne.mpr second
  simp only [List.find?_cons, no₁, no₂, List.find?_nil, Option.none_or]

/-- One joint step: the shop pays and calls, and the courier sends the parcel inside that call. -/
theorem paid_and_sent : ∃ one inside, JointStep shopSide courierSide start one.entry [one] inside sent ∧
    inside.length = 1 := by
  obtain ⟨calls, passed, shopRun⟩ := stepped (d := shopSide.dep) policy
    (fun _ no => absurd no List.not_mem_nil)
    (by
      unfold AgaveTxBounds
      decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) shop_ran
  obtain ⟨_, silent, courierRun⟩ := stepped (d := courierSide.dep) (defaultCpiHandler_satisfies_cpiPolicyNested _)
    (fun k member => .inr ⟨trivial, List.mem_singleton.mp member⟩)
    (by
      unfold AgaveTxBounds
      decide +kernel) unlinked_nil (by decide +kernel) courier_ran
  rw [same_end] at shopRun
  obtain rfl := List.map_eq_nil_iff.mp silent
  have wrote : EntryStep courierSide.dep start (.other shopId) called :=
    ExampleHistory.other (by decide) (by decide) (old := orderWith 0) (by decide +kernel) rfl (fun no => absurd rfl no)
  let pays : ProgramRun := ⟨start, sent, shopMetas, [], ⟨#[0]⟩, calls⟩
  let sends : ProgramRun := ⟨called, sent, courierMetas, [parcel], ⟨(u64ToLeBytes 0).toArray⟩, []⟩
  have seen : SeenBy courierSide.dep start [sends] sent := .other wrote (.ours (r := sends) courierRun (.nil _))
  refine ⟨pays, [sends], .first (one := pays) ⟨entryStepWhere_true.mpr shopRun, seen, ?_,
    fun _ no => absurd no List.not_mem_nil, False.elim⟩, rfl⟩
  intro r member k signer isParcel
  obtain rfl : k = parcel := isParcel
  obtain ⟨call, rest, rfl, is, -⟩ := List.map_eq_cons_iff.mp passed
  exact ⟨call, List.mem_cons_self, true, by
    rw [CpiCall.hasAccount, is]
    exact List.mem_singleton.mpr rfl⟩

/-- The premises of `SentWasPaid` hold in a history in which the parcel is sent, and 50 slots pass. -/
theorem works : ∃ history, Order (fun _ => True) start ∧ Unsent start ∧
    JointHistory shopSide courierSide AnyRuns start history later ∧ word later parcel ≠ 0 := by
  obtain ⟨one, inside, step, -⟩ := paid_and_sent
  exact ⟨[one.entry], ⟨orderWith 0, by decide +kernel, rfl, by decide +kernel, by decide, trivial⟩,
    ⟨parcelWith 0, by decide +kernel, rfl, by decide +kernel, by decide, by decide +kernel⟩,
    .entry ⟨_, _, step, trivial⟩ (.time (c' := later) (by decide) rfl (.nil _)), by decide +kernel⟩

/-- So the order is paid there. -/
theorem order_is_paid : word later order ≠ 0 :=
  have ⟨history, there, unsent, joint, sent⟩ := works
  sentWasPaid start later history there unsent joint sent

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.TwoProgramsRunTest."

end LeanSVM.Verify.TwoProgramsRunTest
