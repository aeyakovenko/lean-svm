import LeanSVM.Svm.CheckerCreateFixtures.Proofs
import LeanSVM.Svm.CheckerPromiseFixtures.Proofs
import LeanSVM.Verify.ExampleHistory
import LeanSVM.Verify.WitnessAuto

/-!
# Two examples for `ExampleHistory`, on the programs of the checker's fixtures

* The guest book: the System program pays lamports to a guest, the guest signs the book, time passes. That the guest
  can sign comes from the promise `Sign.Works`, and the chain afterwards from what a successful call writes. The
  kernel never runs the program.
* `Pay`: a transfer out of a vault. The program has no promise that says when it works, so the kernel runs it once for
  the success. What the three accounts hold afterwards follows from the transfer.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.ExampleHistoryTest
open LeanSVM LeanSVM.Verify.HandlerContract LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.ExampleHistory
open LeanSVM.Svm.WitnessKit (mkZeroBytes)

def programId : Pubkey := ⟨1, 0, 0, 0⟩

/-! ## The guest book -/

namespace GuestBook
open LeanSVM.Svm.CheckerCreateFixtures LeanSVM.Svm.CheckerCreateFixtures.Impl
open LeanSVM.Svm.CheckerCreateFixtures.Audit (seeds)

abbrev Call := Audit.Sign

theorem sign_safe (now : UInt64) : (sign now).toUpdateN.Safe :=
  (sign now).safe (tSpecs := fun _ => Book.account { writable := true })
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => List.Mem.head _)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => Book.set_fits _ _ (by decide))

theorem sign_bounded (now : UInt64) : (sign now).toUpdateN.Bounded := by
  refine (sign now).bounded (fun p listed => ?_)
    (fun x _ sat _ => Book.fits_q.guests (Book.account_sat (sat _ (List.Mem.head _))).2.1)
  obtain rfl := List.mem_singleton.mp listed
  exact Book.account_wellFormed _

/-- What any successful call did, in terms of what the handler saw. -/
theorem signed (d : Call) (ok : d.ok) : ∃ x v new, Saw x d.c d.metas d.sg d.ix d.pid ∧
    (sign d.c.slot).read.eval x = .ok v ∧ ((sign d.c.slot).compute v d.c.slot).eval = .ok new ∧
    Created d.c d.committed d.pid (x.key Sign.guest) (x.key Sign.entry) GuestEntry.size
      (guestEntry.contents v d.c.slot new (guestEntry.address.bump x)).words ∧
    WroteBut d.c d.committed d.pid [(x.key Sign.book, (Book.set [.guests new]).words)]
      [x.key Sign.guest, x.key Sign.entry] := by
  obtain ⟨_, v, new, _, saw, _, _, _, _, _, read, computed, _, made, _, wrote⟩ :=
    Handler.ran_create sign (create := guestEntry) (sign_safe _) (sign_bounded _) d.fits (Proofs.signRan d ok)
      (fun _ => ⟨show (0 : Fin 4) ≠ 2 by decide, show (0 : Fin 4) ≠ 1 by decide⟩)
      (show Sign.count < 2 ^ 64 by decide)
  exact ⟨_, v, new, saw, read, computed, made, wrote⟩

/-! ### The chain -/

def book : Pubkey := ⟨13, 0, 0, 0⟩
def guest : Pubkey := ⟨3, 0, 0, 0⟩
/-- The one address of an entry for this book and this guest. -/
def entry : Pubkey :=
  ⟨6312196876768080766, 5797988176553145926, 15899305078125203734, 8611930836768900398⟩

def bookWith (guests : UInt8) : ChainAcct :=
  ⟨book, programId, 1, ⟨#[0x42, 0x4F, 0x4F, 0x4B, 0, 0, 0, 0, guests, 0, 0, 0, 0, 0, 0, 0]⟩, false⟩
def guestWith (lamports : UInt64) : ChainAcct := ⟨guest, systemProgId, lamports, ByteArray.empty, false⟩

/-- A book with 4 guests, and somebody without lamports for the rent of an entry. The rent is stated, so that no
amount here rests on the default (lean-svm#194). -/
def start : Chain := WitnessAuto.mkChain 100 [bookWith 4, guestWith 1000]
  (rent := { lamportsPerByteYear := 3480, exemptionThresholdBits := 0x4000000000000000 })
/-- The System program has paid lamports to them. -/
def funded : Chain := update start [guestWith 10000000]
def metas : List TxAccMeta := [⟨book, true⟩, ⟨entry, true⟩, ⟨guest, true⟩, ⟨systemProgId, false⟩]
def signs : Call := call Program.entry programId 0 4 funded metas [guest] ⟨#[0]⟩ (by decide)
  ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide)

/-- The new entry: bump 254, guest number 5, slot 100. -/
def entered : ChainAcct :=
  ⟨entry, programId, 1057920,
    ⟨⟨u32ToLeBytes GuestEntry.marker ++ [254, 0, 0, 0] ++ u64ToLeBytes 5 ++ u64ToLeBytes 100⟩⟩, false⟩

theorem ready : Audit.Ready signs := by facts! [Audit.Ready, Audit.Open]

theorem succeeds : signs.ok := Proofs.works signs ready (canonical (by decide +kernel))

def keys : Fin 4 → Pubkey := fun i => [book, entry, guest, systemProgId].get i
def seen : Query.Inputs (Fin 4) := seenBy funded metas [guest] ⟨#[0]⟩ programId keys

theorem reads (rest : List Query.TrailEntry) : (sign 100).read.eval { seen with rest } = .ok 4 :=
  (rfl : (sign 100).read.eval seen = .ok 4)
theorem bump (rest : List Query.TrailEntry) : guestEntry.address.bump { seen with rest } = 254 :=
  (show guestEntry.address.bump { seen with rest } = guestEntry.address.bump seen by
    unfold DslPdaExt.PdaCheck.bump DslPdaExt.PdaSeeds.canonical
    rfl).trans (by decide +kernel)

/-- The chain after the call, account by account. -/
theorem leaves : signs.committed = update funded [bookWith 5, entered, guestWith (10000000 - 1057920)] := by
  obtain ⟨x, v, new, saw, read, computed, made, wrote⟩ := signed signs succeeds
  have same : x = { seen with rest := x.rest } := sees saw rfl
  generalize x.rest = rest at same
  subst same
  obtain rfl : 4 = v := Except.ok.inj ((reads rest).symm.trans read)
  obtain rfl : 5 = new := Except.ok.inj ((rfl : ((sign 100).compute 4 100).eval = .ok 5).symm.trans computed)
  rw [bump rest] at made
  have both := created_at (show Created funded signs.committed programId guest entry GuestEntry.size
    (guestEntry.contents 4 100 5 254).words from made)
  have written : WroteBut funded signs.committed programId [(book, (Impl.Book.set [.guests 5]).words)]
    [guest, entry] := wrote
  refine committed_update succeeds (fun a listed => ?_) (Proofs.signs signs succeeds).2.2.2.2.1
    ⟨by decide +kernel, by decide +kernel⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  obtain rfl | rfl | rfl := listed
  · exact (wrote_at written (List.Mem.head _) (by decide +kernel) (by decide +kernel)).trans (by decide +kernel)
  · exact both.1.trans (by decide +kernel)
  · exact both.2.trans (by decide +kernel)

/-! ### The history -/

/-- The program is deployed, and the guest signs with a key of their own. -/
def deployment : Deployment where
  progId := programId
  entrypoint := Program.entry
  isOffCurve := fun k => ed25519IsOffCurve k = true
  isProgPda := fun _ => False
  userSigns := (· = guest)
  pdaSigns := fun _ => False

theorem step : Stepped deployment signs := stepped signs rfl succeeds rfl fun k listed => by
  obtain rfl := List.mem_singleton.mp listed
  exact .inl ⟨rfl, (by decide +kernel : ¬ ed25519IsOffCurve guest = true)⟩

theorem pays : EntryStep deployment start (.other systemProgId) funded :=
  other (old := guestWith 1000) (by decide) (by decide) (by decide +kernel) rfl (fun no => absurd rfl no)
    fun _ => rfl

/-- **The history.** The guest gets lamports and signs, and 50 slots later the book has 5 guests. -/
theorem history : ∃ entries, HistoryPath (EntryStep deployment) start entries
    { update funded [bookWith 5, entered, guestWith (10000000 - 1057920)] with slot := 150 } := by
  have second : HistoryPath (EntryStep deployment) signs.committed []
      { signs.committed with slot := 150 } := by
    rw [leaves]
    exact waited _ (by decide +kernel) (.nil _)
  have first : HistoryPath (EntryStep deployment) start [.other systemProgId, .ours metas [guest] ⟨#[0]⟩ signs.calls]
      signs.committed := .entry pays (.entry step.2 (.nil _))
  rw [← leaves]
  exact ⟨_, first.append second⟩

end GuestBook

/-! ## Two token accounts after a transfer -/

namespace TokenTransfer
open LeanSVM.Svm.CheckerPromiseFixtures LeanSVM.Svm.CheckerPromiseFixtures.Impl
open LeanSVM.Svm.CheckerPromiseFixtures.Program (pay payOut)

abbrev Call := Audit.Pay

/-- What any successful call with an amount did, in terms of what the handler saw. -/
theorem moved (d : Call) (ok : d.ok) (some : byteArrayReadU64 d.ix 1 ≠ 0) : ∃ x, Saw x d.c d.metas d.sg d.ix d.pid ∧
    Transferred d.c d.committed (x.key Impl.Pay.mint) (x.key Impl.Pay.vault) (x.key Impl.Pay.receiver)
      (x.key Impl.Pay.authority) (byteArrayReadU64 d.ix 1) := by
  obtain ⟨_, v, _, saw, _, read, _, _, done⟩ := Handler.ran_transfer pay (Proofs.pay_safe _) (Proofs.pay_bounded _)
    (spl := payOut) (when_ := fun a _ _ => a != 0) (fun _ _ _ _ => rfl) d.fits (Proofs.payRan d ok)
    (show (1 : Fin 7) ≠ 0 by decide)
    (fun _ => ⟨show (6 : Fin 7) ≠ 1 by decide, show (6 : Fin 7) ≠ 0 by decide⟩)
    (show Impl.Pay.count < 2 ^ 64 by decide)
  have amount : v = byteArrayReadU64 d.ix 1 :=
    (Except.ok.inj read).symm.trans (congrArg (fun ix => byteArrayReadU64 ix 1) saw.data)
  subst amount
  dsimp only at done
  rw [ite_eq_left (bne_iff_ne.mpr some)] at done
  exact ⟨_, saw, (done.2.2 (eq_of_beq done.1)).2.1⟩

/-! ### The chain -/

def signer : Pubkey := ⟨3, 0, 0, 0⟩
def mint : Pubkey := ⟨4, 0, 0, 0⟩
def receiver : Pubkey := ⟨10, 0, 0, 0⟩
def vault : Pubkey := ⟨11, 0, 0, 0⟩
def record : Pubkey := ⟨13, 0, 0, 0⟩
/-- The address that the program signs for: the seeds are "vult" and the mint, the bump is 254. -/
def authority : Pubkey :=
  ⟨16242679921708619763, 6457702222603756747, 17684989156512526887, 12027092332299844430⟩

/-- An account of SPL Token with `amount` coins of the mint. -/
def tokens (key owner : Pubkey) (amount : UInt64) : ChainAcct :=
  { key, owner := splTokenProgId, lamports := 1, executable := false
    data := ⟨(pubkeyToBytes mint ++ pubkeyToBytes owner ++ u64ToLeBytes amount ++ List.replicate 36 0 ++ [1] ++
      List.replicate 56 0).toArray⟩ }

def start : Chain := WitnessAuto.mkChain 100
  [tokens receiver ⟨21, 0, 0, 0⟩ 0, tokens vault authority 100,
   ⟨mint, splTokenProgId, 1, ⟨((List.replicate 44 0 : List UInt8) ++ [6, 1] ++ List.replicate 36 0).toArray⟩, false⟩,
   ⟨splTokenProgId, ⟨0, 0, 0, 0⟩, 1, ByteArray.empty, true⟩, ⟨signer, ⟨0, 0, 0, 0⟩, 1, ByteArray.empty, false⟩,
   ⟨record, programId, 1, mkZeroBytes 8, false⟩]
def metas : List TxAccMeta :=
  [⟨receiver, true⟩, ⟨vault, true⟩, ⟨authority, false⟩, ⟨mint, false⟩, ⟨splTokenProgId, false⟩, ⟨signer, false⟩,
    ⟨record, true⟩]
def data : ByteArray := ⟨#[1, 40, 0, 0, 0, 0, 0, 0, 0]⟩
def pays : Call := call Program.entry programId 1 7 start metas [signer] data (by decide)
  ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide)

/-- The kernel runs the program, with the model of SPL Token for its call. -/
theorem succeeds : pays.ok := by
  have good : (match Program.entry ACC_MEM_LO pays.start with | .ok _ _ => true | .err _ _ => false) = true := by
    decide +kernel
  split at good
  · next post run => exact ⟨post, run⟩
  · cases good

def keys : Fin 7 → Pubkey :=
  fun i => [receiver, vault, authority, mint, splTokenProgId, signer, record].get i

/-- 40 of the 100 coins are with the receiver, and nothing else in the two accounts has changed. -/
theorem balances : pays.committed.acctOrEmpty vault = tokens vault authority 60 ∧
    pays.committed.acctOrEmpty receiver = tokens receiver ⟨21, 0, 0, 0⟩ 40 := by
  obtain ⟨x, saw, sent⟩ := moved pays succeeds (by decide +kernel)
  have same : x = { seenBy start metas [signer] data programId keys with rest := x.rest } := sees saw rfl
  rw [same] at sent
  have sent : Transferred start pays.committed mint vault receiver authority 40 := sent
  exact ⟨spent_at (a := tokens vault authority 60) succeeds sent rfl (by decide +kernel),
    received_at (a := tokens receiver ⟨21, 0, 0, 0⟩ 40) succeeds sent rfl (by decide +kernel)⟩

end TokenTransfer

end LeanSVM.Verify.ExampleHistoryTest

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.ExampleHistoryTest."
