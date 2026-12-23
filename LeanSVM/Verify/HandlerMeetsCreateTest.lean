import LeanSVM.Svm.CheckerCreateFixtures.Impl
import LeanSVM.Verify.DispatchRows
import LeanSVM.Verify.HandlerMeetsCreate
import LeanSVM.Verify.PromiseSyntax
import LeanSVM.Verify.TypedRecord

/-!
`Attempt.met_create` and `Attempt.meets_create` on the guest book of `CheckerCreateFixtures`, here with exactly four
accounts. `allowed_of_ok` and `ok_of_allowed` are the two directions in the words of a promise.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.HandlerMeetsCreateTest
open LeanSVM LeanSVM.Verify LeanSVM.Verify.CheckedDispatch LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslMultiWrite LeanSVM.Svm.CheckerCreateFixtures.Impl

svm_record_theorems Book
svm_record_theorems GuestEntry

def rows : OpcodeRows :=
  [(0, exactly Sign.count (Handler.createEntry guestEntry sign Err.invalidAccountData) 77)]

def program (input : Ptr) : SolanaM Unit := dispatchRows rows Err.invalidInstructionData input

svm_call Call accounts Sign entry program opcode 0 records book : Book, entry : GuestEntry

/-- What the address of an entry is made of: "uest", the book and the guest. -/
def seeds (book guest : Pubkey) : List UInt8 := u32ToLeBytes 0x74736575 ++ pubkeyToBytes book ++ pubkeyToBytes guest

/-- What the instruction asks of the accounts and the book. -/
def Allowed (d : Call) : Prop :=
  d.metas.length = 4 ∧ d.Distinct ∧ d.book.writable ∧ IsRecord d.book.old d.pid Book.size Book.marker ∧
  d.book.before.guests.toNat + 1 < 2 ^ 64

private theorem safe (now : UInt64) : (sign now).toUpdateN.Safe := by
  refine (sign now).safe (tSpecs := fun _ => Book.account { writable := true })
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => List.Mem.head _)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => ?_)
  exact Book.set_fits _ _ (by decide)

private theorem bounded (now : UInt64) : (sign now).toUpdateN.Bounded := by
  refine (sign now).bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [sign, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    exact Book.account_wellFormed _
  exact Book.fits_q.guests (Book.account_sat (sat _ (List.Mem.head _))).2.1

private theorem apart (now : UInt64) (i : Fin 1) :
    (sign now).targets i ≠ guestEntry.payer ∧ (sign now).targets i ≠ guestEntry.address.account :=
  ⟨show (0 : Fin 4) ≠ 2 by decide, show (0 : Fin 4) ≠ 1 by decide⟩

/-- The seeds in the program are the seeds of the promise. -/
private theorem seeds_eq (d : Call) : guestEntry.address.flatBytes d.inputs = seeds d.book.key d.guest.key :=
  List.append_nil _

private theorem read_eq (d : Call) : (sign d.c.slot).read.eval d.inputs = .ok d.book.before.guests :=
  Book.eval_q.guests ..

private theorem computed_iff (guests slot new : UInt64) : ((sign slot).compute guests slot).eval = .ok new ↔
    guests.toNat + 1 < 2 ^ 64 ∧ guests + 1 = new := by
  change (if guests.toNat + 1 < 2 ^ 64 then Except.ok (guests + 1) else Except.error Err.arithmeticOverflow) = _ ↔ _
  split
  · next room => exact ⟨fun same => ⟨room, Except.ok.inj same⟩, fun both => congrArg _ both.2⟩
  · next full => exact ⟨nofun, fun both => absurd both.1 full⟩

theorem meets_iff (d : Call) :
    d.Meets { sign d.c.slot with after := fun _ _ _ _ => Pure.pure () } ↔ Allowed d := by
  have spec : (∀ p ∈ (sign d.c.slot).specs, p.2.Sat d.inputs p.1) ↔
      d.book.writable ∧ IsRecord d.book.old d.pid Book.size Book.marker := by
    refine Iff.trans ⟨fun all => all _ (List.Mem.head _), fun one p member => ?_⟩
      ((d.sat_record Sign.book (Book.account { writable := true }) (size := Book.size) (marker := Book.marker)
        rfl rfl rfl rfl (by decide)).trans ⟨fun s => ⟨s.1 rfl, s.2.2⟩, fun s => ⟨fun _ => s.1, nofun, s.2⟩⟩)
    cases List.mem_singleton.mp member
    exact one
  constructor
  · rintro ⟨count, distinct, sat, v, new, read, computed⟩
    cases (read_eq d).symm.trans read
    have facts := spec.mp sat
    exact ⟨count, distinct, facts.1, facts.2, ((computed_iff _ _ _).mp computed).1⟩
  · rintro ⟨count, distinct, writable, record, room⟩
    exact ⟨count, distinct, spec.mpr ⟨writable, record⟩, _, _, read_eq d, (computed_iff _ _ _).mpr ⟨room, rfl⟩⟩

/-- A success was allowed. The guest signed, the entry is new at its one address, and the guest paid for it. -/
theorem allowed_of_ok (d : Call) (ok : d.ok) :
    Allowed d ∧ d.guest.signed ∧ d.sys.key = systemProgId ∧
      (∃ bump, CanonicalBump (seeds d.book.key d.guest.key) d.pid d.entry.key bump ∧
        d.entry.after = { bump, none1 := 0, none2 := 0, number := d.book.before.guests + 1, slot := d.c.slot }) ∧
      New d.c.rent d.pid GuestEntry.size d.entry ∧ d.entry.Survives ∧
      Paid d.guest (missing d.c.rent d.entry GuestEntry.size) := by
  obtain ⟨met, made⟩ := d.met_create sign (create := guestEntry) (rows := rows) rfl (List.Mem.head _) (safe _)
    (bounded _) (apart _) ok
  have allowed := (meets_iff d).mp met
  have it := made _ _ (read_eq d) ((computed_iff _ _ _).mpr ⟨allowed.2.2.2.2, rfl⟩)
  have bump := d.address_bump guestEntry.owned it.address
  rw [seeds_eq] at bump
  obtain ⟨fresh, paid, stays, bytes⟩ := d.created ok it.created id GuestEntry.readBytes
  refine ⟨allowed, it.signed, it.system, ⟨_, bump, ?_⟩, fresh, stays, paid⟩
  exact (congrArg GuestEntry.readBytes bytes).trans (GuestEntry.readBytes_init _ _ (by decide))

/-- An allowed call succeeds, if the entry can be made. -/
theorem ok_of_allowed (d : Call) (allowed : Allowed d)
    (address : AtCanonical (seeds d.book.key d.guest.key) d.pid d.entry.key) (system : d.sys.key = systemProgId)
    (unused : Unused d.entry) (writable : d.entry.writable)
    (pays : CanPay d.guest (missing d.c.rent d.entry GuestEntry.size)) (plain : d.entry.old.executable = false)
    (plainGuest : d.guest.old.executable = false) (rent : UsualRent d.c.rent) : d.ok := by
  refine d.meets_create sign (create := guestEntry) (rows := rows) rfl (List.Mem.head _) (safe _) (bounded _)
    (fun p member => (List.not_mem_nil member).elim) d.opcode.1 ((meets_iff d).mpr allowed) ?_
  refine d.can_create ?_ ⟨trivial, trivial, trivial, trivial⟩ system ?_ unused writable pays plain plainGuest rent
  · rw [seeds_eq]
    exact address
  · exact d.apart_of_distinct allowed.1 allowed.2.1 (by decide)

end LeanSVM.Verify.HandlerMeetsCreateTest

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.HandlerMeetsCreateTest."
