import LeanSVM.Svm.CheckerCreateFixtures.Program
import LeanSVM.Verify.PromiseSyntax

/-!
# LeanSVM.Svm.CheckerCreateFixtures.Audit

Promises about an instruction that creates an account, with the words of `PromiseWords` (`lean-svm#140`).
-/

set_option autoImplicit false

namespace LeanSVM.Svm.CheckerCreateFixtures.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Svm.CheckerCreateFixtures.Impl

svm_call Sign accounts Impl.Sign entry Program.entry opcode 0 records book : Book, entry : GuestEntry

/-- What the address of an entry is made of: "uest", the book and the guest. -/
def seeds (book guest : Pubkey) : List UInt8 := u32ToLeBytes 0x74736575 ++ pubkeyToBytes book ++ pubkeyToBytes guest

/-- A guest signs for themselves, and has one entry for each book: it is at the one address of the two. -/
def Sign.OneEntryForEachGuest : Prop := ∀ d : Sign, d.ok →
  d.guest.signed ∧ AtCanonical (seeds d.book.key d.guest.key) d.pid d.entry.key

/-- The entry is new. It holds the bump of its address, the next number and the slot, and is still there when the
transaction ends. -/
def Sign.WritesTheEntry : Prop := ∀ d : Sign, d.ok →
  New d.c.rent d.pid GuestEntry.size d.entry ∧ d.entry.Survives ∧
  d.book.before.guests.toNat + 1 < 2 ^ 64 ∧
  ∃ bump, CanonicalBump (seeds d.book.key d.guest.key) d.pid d.entry.key bump ∧
    d.entry.after = { bump, none1 := 0, none2 := 0, number := d.book.before.guests + 1, slot := d.c.slot }

/-- The book counts the guest. -/
def Sign.Counts : Prop := ∀ d : Sign, d.ok → d.book.after = { d.book.before with guests := d.book.before.guests + 1 }

/-- The guest pays what the entry needs for its rent, less what was already at its address. -/
def Sign.GuestPays : Prop := ∀ d : Sign, d.ok → Paid d.guest (missing d.c.rent d.entry GuestEntry.size)

/-- Nothing else changes. -/
def Sign.NothingElse : Prop := ∀ d : Sign, d.ok →
  d.OnlyChanges [d.book.key, d.entry.key, d.guest.key] ∧ d.book.OnlyDataChanges

/-- A book of the program that can still count. -/
def Open (d : Sign) : Prop :=
  IsRecord d.book.old d.pid Book.size Book.marker ∧ d.book.writable ∧ d.book.before.guests.toNat + 1 < 2 ^ 64

/-- A guest who signed and can pay, and an address where nothing is but perhaps lamports. -/
def Ready (d : Sign) : Prop :=
  Open d ∧ ((d.metas.take Impl.Sign.count).map (·.key)).Nodup ∧
  Unused d.entry ∧ d.entry.old.executable = false ∧ d.entry.writable ∧
  CanPay d.guest (missing d.c.rent d.entry GuestEntry.size) ∧ d.guest.old.executable = false ∧
  d.sys.key = systemProgId ∧ UsualRent d.c.rent

/-- Who can sign. -/
def Sign.Works : Prop := ∀ d : Sign, Ready d → AtCanonical (seeds d.book.key d.guest.key) d.pid d.entry.key → d.ok

/-! For each promise a call that succeeds. -/

def Sign.AtLeastThisManyAccountsNV : Prop := ∃ d : Sign, d.ok
def Sign.OneEntryForEachGuestNV : Prop := ∃ d : Sign, d.ok ∧ d.book.key ≠ d.guest.key
/-- Also when somebody sent lamports to the address first. -/
def Sign.WritesTheEntryNV : Prop := ∃ d : Sign, d.ok ∧ d.entry.old.lamports ≠ 0
def Sign.CountsNV : Prop := ∃ d : Sign, d.ok ∧ d.book.before.guests = 4
def Sign.GuestPaysNV : Prop := ∃ d : Sign, d.ok ∧ missing d.c.rent d.entry GuestEntry.size ≠ 0
def Sign.NothingElseNV : Prop := ∃ d : Sign, d.ok ∧ d.sys.key ≠ d.guest.key
/-- The conditions of `Works` can hold, and the one about the address matters: a call that is ready, but where the new
account is at another address, is refused. -/
def Sign.WorksNV : Prop :=
  (∃ d : Sign, Ready d ∧ AtCanonical (seeds d.book.key d.guest.key) d.pid d.entry.key) ∧ ∃ d : Sign, Ready d ∧ ¬ d.ok

def AllPromises : Prop :=
  Sign.AtLeastThisManyAccounts ∧ Sign.AtLeastThisManyAccountsNV ∧
  Sign.OneEntryForEachGuest ∧ Sign.OneEntryForEachGuestNV ∧ Sign.WritesTheEntry ∧ Sign.WritesTheEntryNV ∧
  Sign.Counts ∧ Sign.CountsNV ∧ Sign.GuestPays ∧ Sign.GuestPaysNV ∧ Sign.NothingElse ∧ Sign.NothingElseNV ∧
  Sign.Works ∧ Sign.WorksNV

end LeanSVM.Svm.CheckerCreateFixtures.Audit
