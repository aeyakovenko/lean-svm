import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.TransactionHandlerSigned
import LeanSVM.Verify.TwoPrograms
import LeanSVM.Verify.TypedRecordLemmas

/-!
Two small programs and one promise about both, over every joint history (`lean-svm#248`): a parcel that was sent was
paid for. The shop's record says whether it is paid, the courier's record whether the parcel was sent.

* `SentWasPaid`: the shop calls the courier, and the courier sends only a parcel whose own address signs. That address
  is one of the shop. The signer rule carries the proof. `TwoProgramsRunTest` has a history where this happens.
* `FetchedWasPaid`: the two do not call each other. The courier reads the shop's record instead.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.TwoProgramsTest
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslBoundCpiExt
open LeanSVM.Verify.CheckedDispatch LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslPdaExt

def shopId : Pubkey := ⟨1, 0, 0, 0⟩
def courierId : Pubkey := ⟨2, 0, 0, 0⟩
/-- The shop's record. -/
def order : Pubkey := ⟨11, 0, 0, 0⟩
/-- The courier's record. It is at the address of the shop for the seed "shop", so only the shop signs for it. -/
def parcel : Pubkey := ⟨15983754336653595591, 5872770789710108421, 17429204486092228094, 8519725679700867000⟩

/-! ### The shop calls the courier -/

def parcelAddress : PdaCheck (Fin 3) where
  tag     := 0x706f6873
  account := 1

/-- The parcel, which the shop signs for. -/
def send : BoundCpiSpecExt (Fin 3) Unit Unit :=
  .unsigned (.const courierId) 2 112 8 (fun _ _ _ => IxBytes.nil)
    (fun _ _ _ => BoundEntries.cons 1 true true BoundEntries.nil)

/-- The order (0) is paid, and the courier sends the parcel (1), which is an account of the courier. The order has the
word that says so at 0, the slot of the last note at 8 and the bump of the parcel's address at 16. -/
@[inline] def pay (_ : UInt64) : VerifiedHandlerN 1 (Fin 3) 1 Unit Unit where
  targets := fun _ => 0
  specs   := [(0, { writable := true, owner := .program, minSize := 24 }), (1, { owner := .account 2 })]
  read    := do
    let which ← DslPubkeyQuery.readKey 0
    Query.check (which == order) 1
  compute := fun _ _ => Pure.pure ()
  fields  := fun _ _ _ _ => Writes.put 0 1 Writes.nil
  event   := fun _ slot _ => ⟨0, slot, 0, 0, 0⟩

/-- Writes the slot into the order. It calls nobody. -/
@[inline] def note (now : UInt64) : Handler 1 (Fin 1) 1 Unit Unit where
  targets := fun _ => 0
  specs   := [(0, { writable := true, owner := .program, minSize := 24 })]
  read    := Query.pure ()
  compute := fun _ _ => Pure.pure ()
  fields  := fun _ _ _ _ => Writes.put 8 now Writes.nil
  event   := fun _ slot _ => ⟨1, slot, 0, 0, 0⟩

/-- Marks the parcel (0) as sent, if its own address signs. -/
@[inline] def deliver (_ : UInt64) : Handler 1 (Fin 1) 0 Unit Unit where
  targets := fun _ => 0
  specs   := [(0, { writable := true, signer := true, owner := .program, minSize := 8 })]
  read    := Query.pure ()
  compute := fun _ _ => Pure.pure ()
  fields  := fun _ _ _ _ => Writes.put 0 1 Writes.nil
  event   := fun _ slot _ => ⟨2, slot, 0, 0, 0⟩

def payEntry (input : Ptr) : SolanaM Unit :=
  unroll_entry (Handler.signedEntry (parcelAddress.storedBump 0 16) pay send (input := input))
def noteEntry (input : Ptr) : SolanaM Unit := dsl_entry note getClockSlot Err.invalidAccountData input

def shopRows : OpcodeRows := [(0, payEntry), (1, noteEntry)]
def shopEntry (input : Ptr) : SolanaM Unit := unroll_entry (dispatchRows shopRows Err.invalidInstructionData input)
def courierEntry (input : Ptr) : SolanaM Unit := dsl_entry deliver getClockSlot Err.invalidAccountData input

/-- Nobody else signs for the parcel's address: it has no private key. -/
def shopSide : Partner where
  dep  := { progId := shopId, entrypoint := shopEntry, isOffCurve := (· = parcel), isProgPda := (· = parcel),
            userSigns := fun _ => True, pdaSigns := fun _ => False }
  keys := (· = parcel)

def courierSide : Partner where
  dep := { progId := courierId, entrypoint := courierEntry, isOffCurve := (· = parcel), isProgPda := fun _ => False,
           userSigns := fun _ => True, pdaSigns := fun _ => True }

/-! ### The promise -/

/-- The first word of the account `k`. -/
def word (c : Chain) (k : Pubkey) : UInt64 := byteArrayReadU64 (c.acctOrEmpty k).data 0

/-- The shop's record is there, and its first word is as `is` says. -/
abbrev Order (is : UInt64 → Prop) : Chain → Prop := Record shopId order 24 fun _ d => is (byteArrayReadU64 d 0)
/-- The parcel is there and not sent. -/
abbrev Unsent : Chain → Prop := Record courierId parcel 8 fun _ d => byteArrayReadU64 d 0 = 0

/-- What is true of the two records after any joint history of the partners `a` and `b`. -/
def PaidIfSent (a b : Partner) (allowed : List ProgramRun → List ProgramRun → Prop) : Prop :=
  ∀ (c c' : Chain) (history : List TxEntry), Order (fun _ => True) c → Unsent c →
    JointHistory a b allowed c history c' → word c' parcel ≠ 0 → word c' order ≠ 0

/-- A parcel that was sent was paid for, whatever both programs and any others do, in any order. -/
def SentWasPaid : Prop := PaidIfSent shopSide courierSide AnyRuns

/-! ### What the instructions do -/

variable {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {calls : List CpiCall}

private theorem payEntry_eq : payEntry = fun input =>
    Handler.signedEntry (parcelAddress.storedBump 0 16) pay send (input := input) :=
  funext fun _ => DslEvent.verifiedBody_eq _ _
private theorem noteEntry_eq : noteEntry = Handler.entry note getClockSlot Err.invalidAccountData :=
  funext fun _ => DslEvent.verifiedBody_eq _ _
private theorem shopEntry_eq : shopEntry = dispatchRows shopRows Err.invalidInstructionData :=
  funext fun _ => DslEvent.verifiedBody_eq _ _
private theorem courierEntry_eq : courierEntry = Handler.entry deliver getClockSlot Err.invalidAccountData :=
  funext fun _ => DslEvent.verifiedBody_eq _ _

private theorem pay_safe (now : UInt64) : (pay now).toUpdateN.Safe := by dsl_safe pay now
private theorem pay_bounded (now : UInt64) : (pay now).toUpdateN.Bounded := by dsl_bounded pay now
private theorem note_safe (now : UInt64) : (note now).toUpdateN.Safe := by dsl_safe note now
private theorem note_bounded (now : UInt64) : (note now).toUpdateN.Bounded := by dsl_bounded note now
private theorem deliver_safe (now : UInt64) : (deliver now).toUpdateN.Safe := by dsl_safe deliver now
private theorem deliver_bounded (now : UInt64) : (deliver now).toUpdateN.Bounded := by dsl_bounded deliver now
private theorem send_sized : Handler.WellSized send := by
  refine ⟨by decide, fun _ _ _ => ?_, by decide, fun _ _ _ => ?_, fun _ _ _ => ?_, fun _ h => nomatch h⟩
  · exact Nat.zero_le _
  all_goals
    simp only [send, BoundCpiSpecExt.unsigned]
    decide

/-- An instruction that writes `words` into one record of its program, seen from the record at `key`. -/
private theorem written {pid key at_ : Pubkey} {size : Nat} {is is' : UInt64 → Prop}
    {words : HandlerContract.Contract.Words} {passed : List Pubkey}
    (wrote : WroteBut c c' pid [(at_, words)] passed) (free : key ∉ passed)
    (record : Record pid key size (fun _ d => is (byteArrayReadU64 d 0)) c)
    (other : key ≠ at_ → ∀ n, is n → is' n)
    (this_ : key = at_ → ∀ d : ByteArray, d.size = size → is (byteArrayReadU64 d 0) →
      is' (byteArrayReadU64 (DslLifecycle.applyWordsBytes d words) 0)) :
    Record pid key size (fun _ d => is' (byteArrayReadU64 d 0)) c' := by
  obtain ⟨a, get, own, sized, lamports, holds⟩ := record
  by_cases here : key = at_
  · subst here
    refine ⟨_, wrote.written _ List.mem_cons_self free a get, own, ?_, lamports, ?_⟩
    all_goals simp only [TypedRecord.afterWrites_eq]
    · exact (DslLifecycle.applyWordsBytes_size ..).trans sized
    · exact this_ rfl _ sized holds
  · exact ⟨a, wrote.kept key a get (by simpa using here) free, own, sized, lamports, other here _ holds⟩

private theorem one_after {d : ByteArray} {size : Nat} (sized : d.size = size) (fits : 8 ≤ size) :
    byteArrayReadU64 (DslLifecycle.applyWordsBytes d [(0, 1)]) 0 = 1 :=
  TypedRecord.read64_in d 0 1 (by omega)

/-- `pay` leaves a paid order. `note` keeps the order and calls nobody. -/
private theorem shop_did {is : UInt64 → Prop} (step : EntryStep shopSide.dep c (.ours ms sg ix calls) c')
    (paid : Order is c) : Order (· ≠ 0) c' ∨ Order is c' ∧ calls = [] := by
  obtain ⟨bounds, ran⟩ := step.ranCalling
  rw [show shopSide.dep.entrypoint = shopEntry from rfl, shopEntry_eq] at ran
  obtain ⟨_, handler, member, done⟩ := ran.row bounds
  simp only [shopRows, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at member
  rcases member with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · rw [payEntry_eq] at done
    obtain ⟨_, _, _, saw, -, sat, read, -, -, -, -, wrote, program, -⟩ :=
      Handler.ran_signed pay (pay_safe _) (pay_bounded _) send_sized bounds done
    dsl_unpack pay at read
    generalize trailingInputs c ms sg ix _ _ 3 = x at saw sat read wrote program
    have same : x.key 0 = order := read
    have to_ : x.key 2 = courierId := program rfl _ rfl
    have own : (x.acct 1).owner = x.key 2 := (sat (1, { owner := .account 2 }) (by simp [pay])).owner
    have apart : order ≠ x.key 1 := fun is => by
      rw [saw.acct, to_, ← is] at own
      obtain ⟨a, get, mine, -⟩ := paid
      simp only [Chain.acctOrEmpty, get, mine] at own
      exact absurd own (by decide)
    refine .inl (written (pid := shopId) (at_ := x.key 0) (words := [(0, 1)]) (is := is) (is' := (· ≠ 0))
      wrote ?_ paid (fun no => absurd same.symm no) fun _ d sized _ => ?_)
    · simpa [Handler.passedTo, send, BoundCpiSpecExt.unsigned, BoundEntries.cons, BoundEntries.nil] using apart
    · rw [one_after sized (by decide)]
      decide
  · rw [noteEntry_eq] at done
    obtain ⟨st, post, same, stack, now, -, none, -, -, -, -, -, -, run, rfl, rfl⟩ := done
    obtain ⟨_, _, _, -, _, _, -, -, silent, wrote⟩ :=
      Handler.ran_no_call note (note_safe _) (note_bounded _) (fun _ _ _ => rfl) bounds same stack now none run
    refine .inr ⟨written (WroteBut.of_agree wrote (passed := []) (fun _ _ => rfl) rfl) List.not_mem_nil paid
      (fun _ _ holds => holds) fun _ d _ holds => ?_, silent⟩
    exact (TypedRecord.read64_out d 8 0 _ (by decide)).symm ▸ holds

/-- The courier sends no parcel whose address did not sign. -/
private theorem courier_did (step : EntryStep courierSide.dep c (.ours ms sg ix calls) c') (unsent : Unsent c)
    (unsigned : parcel ∉ sg) : Unsent c' := by
  obtain ⟨bounds, st, post, same, stack, now, -, none, -, -, -, -, -, -, run, rfl, rfl⟩ := step.ranCalling
  rw [show courierSide.dep.entrypoint = courierEntry from rfl, courierEntry_eq] at run
  obtain ⟨_, _, _, -, saw, sat, -, -, -, wrote⟩ :=
    Handler.ran_no_call deliver (deliver_safe _) (deliver_bounded _) (fun _ _ _ => rfl) bounds same stack now none run
  have held := saw.signed (sat (0, _) List.mem_cons_self) rfl
  exact written (pid := courierId) (is := (· = 0)) (is' := (· = 0))
    (WroteBut.of_agree wrote (passed := []) (fun _ _ => rfl) rfl) List.not_mem_nil unsent (fun _ _ zero => zero)
    fun is => absurd held (is ▸ unsigned)

/-- Every instruction of the shop keeps the order, and a paid one stays paid. -/
private theorem shop_keeps {is : UInt64 → Prop} (more : ∀ n, n ≠ 0 → is n)
    (step : EntryStep shopSide.dep c (.ours ms sg ix calls) c') (held : Order is c) : Order is c' :=
  (shop_did step held).elim (fun ⟨a, get, own, size, lamports, paid⟩ => ⟨a, get, own, size, lamports, more _ paid⟩)
    And.left

/-! ### The proof -/

/-- What the instructions `runs` of a program keep of its record, no stranger breaks. -/
private theorem seen_keeps {d : Deployment} {key : Pubkey} {size : Nat} {P : ByteArray → Prop} {runs : List ProgramRun}
    (seen : SeenBy d c runs c') (record : Record d.progId key size (fun _ => P) c)
    (ours : ∀ r ∈ runs, EntryStep d r.before r.entry r.after →
      Record d.progId key size (fun _ => P) r.before → Record d.progId key size (fun _ => P) r.after) :
    Record d.progId key size (fun _ => P) c' :=
  have kept : Kept d (fun _ _ _ => False) (Record d.progId key size fun _ => P) :=
    Kept.record (fun _ _ _ _ holds => holds) fun _ _ _ _ _ _ _ no => no.elim
  seen.carry record ours (fun c p c' step before => kept.entry c (.other p) c' True.intro before step)
    kept.removeEmpty kept.time

/-- The joint invariant: the order is there, and it is paid or the parcel is not sent. -/
private def Inv (c : Chain) : Prop := Order (fun _ => True) c ∧ (Order (· ≠ 0) c ∨ Unsent c)

/-- The part that is the same for all pairs of programs at these two addresses: strangers, empty accounts, time. -/
private theorem paid_if_sent {a b : Partner} {allowed : List ProgramRun → List ProgramRun → Prop}
    (ofShop : a.dep.progId = shopId) (ofCourier : b.dep.progId = courierId)
    (first : ∀ one inside, CallStep a b one inside → allowed [one] inside → Inv one.before → Inv one.after)
    (second : ∀ one inside, CallStep b a one inside → allowed inside [one] → Inv one.before → Inv one.after) :
    PaidIfSent a b allowed := by
  intro c c' history order unsent joint sent
  have kept {pid key : Pubkey} {size : Nat} {P : ByteArray → Prop} : Kept { a.dep with progId := pid }
      (fun _ _ _ => False) (Record pid key size fun _ => P) :=
    Kept.record (fun _ _ _ _ holds => holds) fun _ _ _ _ _ _ _ no => no.elim
  obtain ⟨-, ⟨account, get, -, -, -, paid⟩ | ⟨account, get, -, -, -, zero⟩⟩ : Inv c' := by
    refine joint.induct (Inv := Inv) ⟨order, .inr unsent⟩ first second ?_
      (fun c both => ⟨kept.removeEmpty c both.1, both.2.imp (kept.removeEmpty c) (kept.removeEmpty c)⟩)
      (fun c c' slot accts both => ⟨kept.time c c' slot accts both.1,
        both.2.imp (kept.time c c' slot accts) (kept.time c c' slot accts)⟩)
    intro c c' forShop forCourier _ both
    unfold Inv Order Unsent at both ⊢
    rw [← ofShop, ← ofCourier] at both ⊢
    exact ⟨seen_keeps forShop both.1 fun _ no => (nomatch no), both.2.imp
      (fun paid => seen_keeps (P := fun d => byteArrayReadU64 d 0 ≠ 0) forShop paid fun _ no => (nomatch no))
      (fun unsent => seen_keeps (P := fun d => byteArrayReadU64 d 0 = 0) forCourier unsent fun _ no => (nomatch no))⟩
  · unfold word Chain.acctOrEmpty
    rw [get]
    exact paid
  · unfold word Chain.acctOrEmpty at sent
    rw [get] at sent
    exact absurd zero sent

theorem sentWasPaid : SentWasPaid := by
  refine paid_if_sent rfl rfl (fun one inside step _ both => ?_) fun one inside step _ both => ?_
  · -- The shop runs. If it does not pay, it signs nothing, so the courier cannot have sent the parcel.
    refine ⟨shop_keeps (fun _ _ => trivial) step.run.step both.1, ?_⟩
    rcases both.2 with paid | unsent
    · exact .inl (shop_keeps (fun _ paid => paid) step.run.step paid)
    · rcases shop_did step.run.step both.1 with paid | ⟨-, silent⟩
      · exact .inl paid
      · refine .inr (seen_keeps (d := courierSide.dep) step.seen unsent fun r member run before =>
          courier_did run before fun signed => ?_)
        obtain ⟨_, called, _⟩ := step.signed r member parcel signed rfl
        rw [silent] at called
        exact nomatch called
  · -- The courier runs by itself, without a signature of the parcel. What its calls ran of the shop keeps the order.
    exact ⟨seen_keeps (d := shopSide.dep) step.seen both.1 fun _ _ => shop_keeps fun _ _ => trivial, both.2.imp
      (fun paid => seen_keeps (d := shopSide.dep) (P := fun d => byteArrayReadU64 d 0 ≠ 0) step.seen paid
        fun _ _ => shop_keeps (is := (· ≠ 0)) fun _ paid => paid)
      fun unsent => courier_did step.run.step unsent fun signed => step.unsigned parcel signed rfl⟩

/-! ### Two programs that do not call each other -/

/-- The order is paid. -/
@[inline] def settle (_ : UInt64) : Handler 1 (Fin 1) 0 Unit Unit where
  targets := fun _ => 0
  specs   := [(0, { writable := true, owner := .program, minSize := 24 })]
  read    := Query.pure ()
  compute := fun _ _ => Pure.pure ()
  fields  := fun _ _ _ _ => Writes.put 0 1 Writes.nil
  event   := fun _ slot _ => ⟨3, slot, 0, 0, 0⟩

/-- Marks the parcel (0) as sent, if the shop's record (1) says that it is paid. -/
@[inline] def fetch (_ : UInt64) : Handler 1 (Fin 2) 0 Unit Unit where
  targets := fun _ => 0
  specs   := [(0, { writable := true, owner := .program, minSize := 8 }), (1, { minSize := 8 })]
  read    := do
    let which ← DslPubkeyQuery.readKey 1
    Query.check (which == order) 1
    let paid ← Query.word 1 0
    Query.check (paid != 0) 2
  compute := fun _ _ => Pure.pure ()
  fields  := fun _ _ _ _ => Writes.put 0 1 Writes.nil
  event   := fun _ slot _ => ⟨4, slot, 0, 0, 0⟩

def settleEntry (input : Ptr) : SolanaM Unit := dsl_entry settle getClockSlot Err.invalidAccountData input
def fetchEntry (input : Ptr) : SolanaM Unit := dsl_entry fetch getClockSlot Err.invalidAccountData input

/-- Nothing is assumed of these two but that they do not call each other. -/
def quietShop : Partner where dep := { shopSide.dep with entrypoint := settleEntry }
def quietCourier : Partner where dep := { courierSide.dep with entrypoint := fetchEntry }

def FetchedWasPaid : Prop := PaidIfSent quietShop quietCourier NoCalls

private theorem settleEntry_eq : settleEntry = Handler.entry settle getClockSlot Err.invalidAccountData :=
  funext fun _ => DslEvent.verifiedBody_eq _ _
private theorem fetchEntry_eq : fetchEntry = Handler.entry fetch getClockSlot Err.invalidAccountData :=
  funext fun _ => DslEvent.verifiedBody_eq _ _
private theorem settle_safe (now : UInt64) : (settle now).toUpdateN.Safe := by dsl_safe settle now
private theorem settle_bounded (now : UInt64) : (settle now).toUpdateN.Bounded := by dsl_bounded settle now
private theorem fetch_safe (now : UInt64) : (fetch now).toUpdateN.Safe := by dsl_safe fetch now
private theorem fetch_bounded (now : UInt64) : (fetch now).toUpdateN.Bounded := by dsl_bounded fetch now

private theorem settle_did {is : UInt64 → Prop} (one : is 1)
    (step : EntryStep quietShop.dep c (.ours ms sg ix calls) c') (order : Order is c) : Order is c' := by
  obtain ⟨bounds, st, post, same, stack, now, -, none, -, -, -, -, -, -, run, rfl, rfl⟩ := step.ranCalling
  rw [show quietShop.dep.entrypoint = settleEntry from rfl, settleEntry_eq] at run
  obtain ⟨_, _, _, -, _, _, -, -, -, wrote⟩ :=
    Handler.ran_no_call settle (settle_safe _) (settle_bounded _) (fun _ _ _ => rfl) bounds same stack now none run
  refine written (WroteBut.of_agree wrote (passed := []) (fun _ _ => rfl) rfl) List.not_mem_nil order
    (fun _ _ holds => holds) fun _ d sized _ => ?_
  exact (one_after sized (by decide)).symm ▸ one

private theorem fetch_did (step : EntryStep quietCourier.dep c (.ours ms sg ix calls) c') : word c order ≠ 0 := by
  obtain ⟨bounds, st, post, same, stack, now, -, none, -, -, -, -, -, -, run, rfl, rfl⟩ := step.ranCalling
  rw [show quietCourier.dep.entrypoint = fetchEntry from rfl, fetchEntry_eq] at run
  obtain ⟨_, _, _, -, saw, _, read, -⟩ :=
    Handler.ran_no_call fetch (fetch_safe _) (fetch_bounded _) (fun _ _ _ => rfl) bounds same stack now none run
  have held := saw.acct 1
  dsl_unpack fetch at read
  obtain ⟨which, paid⟩ := read
  rw [held, which] at paid
  exact paid

theorem fetchedWasPaid : FetchedWasPaid := by
  refine paid_if_sent rfl rfl (fun one inside step apart both => ?_) fun one inside step apart both => ?_
  · obtain rfl : inside = [] := apart.resolve_left (List.cons_ne_nil _ _)
    exact ⟨settle_did trivial step.run.step both.1, both.2.imp (settle_did (by decide) step.run.step)
      fun unsent => seen_keeps (d := quietCourier.dep) step.seen unsent fun _ no => (nomatch no)⟩
  · obtain rfl : inside = [] := apart.resolve_right (List.cons_ne_nil _ _)
    have seen := fetch_did step.run.step
    obtain ⟨a, get, own, size, lamports, -⟩ := both.1
    unfold word Chain.acctOrEmpty at seen
    rw [get] at seen
    have paid : Order (· ≠ 0) one.after := seen_keeps (d := quietShop.dep) (P := fun d => byteArrayReadU64 d 0 ≠ 0)
      step.seen ⟨a, get, own, size, lamports, seen⟩ fun _ no => (nomatch no)
    refine ⟨?_, .inl paid⟩
    obtain ⟨a, get, own, size, lamports, -⟩ := paid
    exact ⟨a, get, own, size, lamports, trivial⟩

#eval show Lean.Elab.Command.CommandElabM Unit from do
  for name in [``shopEntry, ``courierEntry, ``settleEntry, ``fetchEntry] do
    match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← Lean.getEnv) name with
    | .ok res => if !res.lowerValid || res.heapBytes != 0 then throwError "{name}: {res.lowerValid} {res.heapBytes}"
    | .error err => throwError "{name} does not certify: {err}"

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.TwoProgramsTest."

end LeanSVM.Verify.TwoProgramsTest
