import LeanSVM.Svm.CheckerCreateFixtures.Audit
import LeanSVM.Verify.CpiPolicyNested
import LeanSVM.Verify.PassedWalkAttempt
import LeanSVM.Verify.PromiseCreate
import LeanSVM.Verify.TypedRecord

/-!
# LeanSVM.Svm.CheckerCreateFixtures.Proofs

Proof half of the fixture. The sentences about a success come from `Handler.ran_create`, `Sign.Works` from
`Attempt.create_ok`, and the call that succeeds from `Sign.Works`.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.CheckerCreateFixtures.Proofs

open LeanSVM LeanSVM.Verify ConstructiveChainAuto HandlerContract
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslPdaExt
open LeanSVM.Svm.CheckerCreateFixtures.Impl LeanSVM.Svm.CheckerCreateFixtures.Audit
open LeanSVM.Svm.CheckerCreateFixtures.Program

svm_record_theorems Book
svm_record_theorems GuestEntry

theorem signEntry_eq : signEntry = Handler.createEntry guestEntry sign Err.invalidAccountData := rfl

theorem entry_eq : entry = CheckedDispatch.dispatchRows rows Err.invalidInstructionData := rfl

theorem signRan {n : Nat} (d : Attempt entry 0 n) (h : d.ok) :
    RanCalling (Handler.createEntry guestEntry sign Err.invalidAccountData) d.c d.metas d.sg d.ix d.pid d.committed
      d.calls := by
  have ran := d.row entry_eq (List.Mem.head _ : ((0 : UInt8), signEntry) ∈ rows) h
  rwa [signEntry_eq] at ran

private theorem sign_safe (now : UInt64) : (sign now).toUpdateN.Safe := by
  refine (sign now).safe (tSpecs := fun _ => Book.account { writable := true })
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => List.Mem.head _)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => ?_)
  exact Book.set_fits _ _ (by decide)

private theorem sign_bounded (now : UInt64) : (sign now).toUpdateN.Bounded := by
  refine (sign now).bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [sign, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    exact Book.account_wellFormed _
  exact Book.fits_q.guests (Book.account_sat (sat _ (List.Mem.head _))).2.1

private theorem seeds_of (x : Query.Inputs (Fin Impl.Sign.count)) :
    guestEntry.address.flatBytes x = seeds (x.key Impl.Sign.book) (x.key Impl.Sign.guest) := List.append_nil _

/-- An address that the check accepts is the one of the seeds, with the bump that the check gives. -/
theorem accepted {x : Query.Inputs (Fin Impl.Sign.count)} (ok : guestEntry.address.matchesPda x = true) :
    CanonicalBump (seeds (x.key Impl.Sign.book) (x.key Impl.Sign.guest)) x.pid (x.key Impl.Sign.entry)
      (guestEntry.address.bump x) := by
  have bytes := seeds_of x
  rw [PdaCheck.matchesPda_iff] at ok
  unfold PdaSeeds.canonical at ok
  rw [bytes] at ok
  exact ok

/-- The addresses that the check accepts are the ones that the promise names. -/
theorem accepted_iff {x : Query.Inputs (Fin Impl.Sign.count)} : guestEntry.address.matchesPda x = true ↔
    AtCanonical (seeds (x.key Impl.Sign.book) (x.key Impl.Sign.guest)) x.pid (x.key Impl.Sign.entry) := by
  refine ⟨fun ok => ⟨_, accepted ok⟩, fun ⟨bump, found⟩ => ?_⟩
  have bytes := seeds_of x
  rw [PdaCheck.matchesPda_iff]
  unfold PdaSeeds.canonical
  rw [bytes]
  have same : guestEntry.address.bump x = bump := by
    unfold PdaCheck.bump PdaSeeds.canonical
    rw [bytes]
    exact congrArg (fun r : Option (List UInt8 × UInt8) => (r.map Prod.snd).getD 0) found
  rw [same]
  exact found

/-- All that the promises about a success need. -/
theorem signs (d : Sign) (h : d.ok) :
    (d.guest.signed ∧ AtCanonical (seeds d.book.key d.guest.key) d.pid d.entry.key) ∧
    (New d.c.rent d.pid GuestEntry.size d.entry ∧ d.entry.Survives ∧ d.book.before.guests.toNat + 1 < 2 ^ 64 ∧
      ∃ bump, CanonicalBump (seeds d.book.key d.guest.key) d.pid d.entry.key bump ∧
        d.entry.after = { bump, none1 := 0, none2 := 0, number := d.book.before.guests + 1, slot := d.c.slot }) ∧
    d.book.after = { d.book.before with guests := d.book.before.guests + 1 } ∧
    Paid d.guest (missing d.c.rent d.entry GuestEntry.size) ∧
    d.OnlyChanges [d.book.key, d.entry.key, d.guest.key] ∧ d.book.OnlyDataChanges := by
  obtain ⟨many, v, new, _, saw, differ, address, signed, _, sat, read, computed, _, made, _, wrote⟩ :=
    Handler.ran_create sign (create := guestEntry) (sign_safe _) (sign_bounded _) d.fits (signRan d h)
      (fun _ => ⟨show (0 : Fin 4) ≠ 2 by decide, show (0 : Fin 4) ≠ 1 by decide⟩)
      (show Impl.Sign.count < 2 ^ 64 by decide)
  have key := d.key_eq saw
  have pid := saw.program
  have book := sat _ (List.Mem.head _)
  have size := (Book.account_sat book).2.1
  obtain ⟨a, get, held, _, lamports⟩ := saw.account book rfl
  have old : d.book.old = (trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex Impl.Sign.count many)
      Impl.Sign.count).acct Impl.Sign.book := by
    change d.c.acctOrEmpty (d.key Impl.Sign.book) = _
    rw [key]
    exact (saw.acct _).symm
  have count : v = d.book.before.guests := by
    change v = (Book.readBytes d.book.old.data).guests
    rw [old]
    exact (Except.ok.inj ((Book.eval_q.guests ..).symm.trans read)).symm
  have next : v.toNat + 1 < 2 ^ 64 ∧ new = v + 1 := by
    change (if v.toNat + 1 < 2 ^ 64 then Except.ok (v + 1) else Except.error Err.arithmeticOverflow) = .ok new
      at computed
    split at computed
    · next room => exact ⟨room, (Except.ok.inj computed).symm⟩
    · cases computed
  have there : (d.c.acctOrEmpty (d.key Impl.Sign.book)).lamports ≠ 0 := by
    rw [key, ← saw.acct]
    exact held ▸ lamports
  let words := (Book.set [.guests new]).words
  have listed : (d.key Impl.Sign.book, words) ∈ List.ofFn (n := 1) fun _ => (d.key Impl.Sign.book, words) :=
    List.mem_ofFn.mpr ⟨0, rfl⟩
  have writes : WroteBut d.c d.committed d.pid (List.ofFn (n := 1) fun _ => (d.key Impl.Sign.book, words))
      [d.key Impl.Sign.guest, d.key Impl.Sign.entry] := by
    rw [key, key, key]
    exact wrote
  have free : d.key Impl.Sign.book ∉ [d.key Impl.Sign.guest, d.key Impl.Sign.entry] := by
    rw [key, key, key]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨differ _ _ (by decide), differ _ _ (by decide)⟩
  have data := d.newData h writes listed free there Book.readBytes
  let bump := guestEntry.address.bump (trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex Impl.Sign.count many)
    Impl.Sign.count)
  have made' : Created d.c d.committed d.pid (d.key Impl.Sign.guest) (d.key Impl.Sign.entry) GuestEntry.size
      (GuestEntry.init { bump, none1 := 0, none2 := 0, number := new, slot := d.c.slot }).words := by
    rw [key, key]
    exact made
  obtain ⟨fresh, paid, stays, bytes⟩ := d.created h made' id GuestEntry.readBytes
  refine ⟨⟨?_, ?_⟩, ⟨fresh, stays, count ▸ next.1, bump, ?_, ?_⟩, ?_, paid, ?_, d.onlyData h writes listed free there _⟩
  · change d.key Impl.Sign.guest ∈ d.sg
    rw [key]
    exact signed
  · change AtCanonical (seeds (d.key Impl.Sign.book) (d.key Impl.Sign.guest)) d.pid (d.key Impl.Sign.entry)
    rw [key, key, key]
    exact pid ▸ accepted_iff.mp address
  · change CanonicalBump (seeds (d.key Impl.Sign.book) (d.key Impl.Sign.guest)) _ (d.key Impl.Sign.entry) _
    rw [key, key, key]
    exact pid ▸ accepted address
  · change GuestEntry.readBytes (d.account Impl.Sign.entry GuestEntry.readBytes).new.data = _
    rw [bytes, GuestEntry.readBytes_init _ _ (by decide), next.2, count]
  · change Book.readBytes (d.account Impl.Sign.book Book.readBytes).new.data = _
    rw [data]
    change Book.readBytes (afterWrites d.book.old words) = _
    rw [TypedRecord.afterWrites_eq, Book.readBytes_set _ _ (by
      rw [old]
      have := congrArg UInt64.toNat size
      rw [UInt64.toNat_ofNat'] at this
      exact Nat.le_trans (Nat.le_of_eq this.symm) (Nat.mod_le _ _)), next.2, count]
    rfl
  · refine d.onlyChanges writes (fun p member => ?_) (fun k member => ?_)
    · obtain ⟨_, rfl⟩ := List.mem_ofFn.mp member
      exact List.Mem.head _
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at member ⊢
      exact .inr member.symm

/-- Who can sign. -/
theorem works : Sign.Works := by
  intro d ⟨⟨⟨funded, owned, size, marker⟩, bookWritable, room⟩, distinct, unused, plain, writable, pays, plainGuest,
    system, usual⟩ address
  let x := trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex Impl.Sign.count d.enough) Impl.Sign.count
  have length : UInt64.ofNat d.book.old.data.size = Book.size := by rw [size, UInt64.ofNat_toNat]
  have book : AccountSpec.Sat x Impl.Sign.book (Book.account { writable := true }) := {
    writable := fun _ => bookWritable
    signer := nofun
    owner := owned
    minSize := fun _ => UInt64.le_of_eq length.symm
    magic := nofun
    tag := fun _ _ same => by
      cases same
      exact marker
    lamports := fun _ => funded
    exactSize := fun _ same => by
      cases same
      exact length }
  have different : d.guest.key ≠ d.entry.key := by
    have few : (d.metas.take Impl.Sign.count).length = 4 := List.length_take_of_le d.enough
    intro same
    have long : ((d.metas.take Impl.Sign.count).map (·.key)).length = 4 := (List.length_map _).trans few
    refine absurd ?_ (List.pairwise_iff_getElem.mp distinct 1 2 (long ▸ by decide) (long ▸ by decide) (by decide))
    simp only [List.getElem_map, List.getElem_take]
    exact same.symm
  have computed : ((sign d.c.slot).compute d.book.before.guests d.c.slot).eval =
      .ok (d.book.before.guests + 1) := by
    change (if d.book.before.guests.toNat + 1 < 2 ^ 64 then Except.ok (d.book.before.guests + 1)
      else Except.error Err.arithmeticOverflow) = _
    rw [ite_eq_left room]
  refine d.create_ok sign (create := guestEntry) (dupErr := Err.invalidAccountData) (sign_safe _) (sign_bounded _)
    ((d.row_start entry_eq (List.Mem.head _)).trans (by rw [signEntry_eq])) distinct d.opcode.1 (fun p member => ?_)
    (fun p member => (List.not_mem_nil member).elim) (v := d.book.before.guests) ?_ computed ?_
  · simp only [sign, List.mem_cons, List.not_mem_nil, or_false] at member
    subst member
    exact book
  · exact Book.eval_q.guests ..
  · exact {
      atItsAddress := accepted_iff.mpr address
      seedsInside := ⟨trivial, trivial, trivial, trivial⟩
      system := system
      signs := pays.1
      different := different
      writable := ⟨pays.2.1, writable⟩
      unused := ⟨unused.1, unused.2, plain⟩
      pays := fun less => by
        have need := pays.2.2 (Nat.sub_pos_of_lt less)
        exact ⟨need.1.1, need.1.2, plainGuest, Nat.sub_le_iff_le_add'.mp need.2⟩
      rent := usual }

/-! ### A call that succeeds -/

private def programId : Pubkey := ⟨1, 0, 0, 0⟩
private def bookKey : Pubkey := ⟨13, 0, 0, 0⟩
private def guestKey : Pubkey := ⟨3, 0, 0, 0⟩

/-- The address that the search finds, as four words. -/
@[irreducible] private def entryKey : Pubkey :=
  match tryFindPda (seeds bookKey guestKey) (pubkeyToBytes programId) with
  | some (address, _) => memReadPubkey (fun a => address.getD a.toNat 0) 0
  | none => ⟨0, 0, 0, 0⟩

private theorem entry_found : (tryFindPda (seeds bookKey guestKey) (pubkeyToBytes programId)).any
    (fun found => found.1 == pubkeyToBytes entryKey) = true := by decide +kernel

private theorem entry_canonical : AtCanonical (seeds bookKey guestKey) programId entryKey := by
  have found := entry_found
  unfold AtCanonical CanonicalBump
  cases search : tryFindPda (seeds bookKey guestKey) (pubkeyToBytes programId) with
  | none =>
    rw [search] at found
    cases found
  | some r =>
    rw [search] at found
    exact ⟨r.2, congrArg some (Prod.ext (eq_of_beq found) rfl)⟩

/-- A book with 4 guests. Somebody sent 5 lamports to the address of the entry. -/
private def holdings : List ChainAcct :=
  [{ key := bookKey, owner := programId, lamports := 1,
     data := ⟨#[0x42, 0x4F, 0x4F, 0x4B, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0]⟩ },
   { key := entryKey, owner := systemProgId, lamports := 5, data := ByteArray.empty },
   { key := guestKey, owner := systemProgId, lamports := 10000000, data := ByteArray.empty }]

private def chain : Chain :=
  { slot := 100
    accts := fun k => holdings.find? (·.key == k)
    keysConsistent := fun k a found => by
      have := List.find?_some found
      exact beq_iff_eq.mp this }

private def metas (entry : Pubkey) : List TxAccMeta :=
  [⟨bookKey, true⟩, ⟨entry, true⟩, ⟨guestKey, true⟩, ⟨systemProgId, false⟩]

private def call : Sign :=
  { c := chain, pid := programId, sg := [guestKey], ix := ⟨#[0]⟩, metas := metas entryKey, cpi := defaultCpiHandler
    linked := [], returns := fun _ _ => none, enough := by decide
    fits := ⟨by decide, by decide +kernel, by decide +kernel⟩, opcode := by decide
    policy := defaultCpiHandler_satisfies_cpiPolicyNested programId, unlinked := unlinked_nil }

private def elsewhere : Pubkey := ⟨12, 0, 0, 0⟩

/-- The same call with another account to create. -/
private def misplaced : Sign :=
  { call with metas := metas elsewhere, enough := by decide, fits := ⟨by decide, by decide +kernel, by decide +kernel⟩ }

local macro "is_ready " entry:term : tactic => `(tactic| (
  refine ⟨⟨⟨?lamports, ?owner, ?size, ?marker⟩, ?book, ?room⟩, ?distinct, ⟨?free, ?empty⟩, ?plain, ?writable,
    ⟨?signed, ?pays, fun _ => ⟨⟨?wallet, ?bare⟩, ?enough⟩⟩, ?plainGuest, ?system, ⟨?rate, ?small, ?threshold⟩⟩
  case book => exact (by decide +kernel : metaIsWritable (metas $entry) bookKey = true)
  case writable => exact (by decide +kernel : metaIsWritable (metas $entry) $entry = true)
  case signed => exact List.Mem.head _
  case pays => exact (by decide +kernel : metaIsWritable (metas $entry) guestKey = true)
  all_goals decide +kernel))

private theorem call_ready : Ready call := by is_ready entryKey
private theorem misplaced_ready : Ready misplaced := by is_ready elsewhere

private theorem call_ok : call.ok := works call call_ready entry_canonical

private theorem misplaced_fails : ¬ misplaced.ok := by
  intro h
  obtain ⟨_, there⟩ := (signs misplaced h).1.2
  obtain ⟨_, here⟩ := entry_canonical
  have same : pubkeyToBytes entryKey = pubkeyToBytes elsewhere :=
    congrArg Prod.fst (Option.some.inj (here.symm.trans there))
  exact absurd same (by decide +kernel)

private theorem handler_at_least : Sign.AtLeastThisManyAccounts := by
  intro d h
  exact (Handler.ran_create sign (create := guestEntry) (sign_safe _) (sign_bounded _) d.fits (signRan d h)
    (fun _ => ⟨show (0 : Fin 4) ≠ 2 by decide, show (0 : Fin 4) ≠ 1 by decide⟩)
    (show Impl.Sign.count < 2 ^ 64 by decide)).1

theorem audit_complete : AllPromises := by
  refine ⟨?_, ⟨call, call_ok⟩, fun d h => (signs d h).1, ⟨call, call_ok, ?_⟩, fun d h => (signs d h).2.1,
    ⟨call, call_ok, ?_⟩, fun d h => (signs d h).2.2.1, ⟨call, call_ok, ?_⟩, fun d h => (signs d h).2.2.2.1,
    ⟨call, call_ok, ?_⟩, fun d h => (signs d h).2.2.2.2, ⟨call, call_ok, ?_⟩, works,
    ⟨⟨call, call_ready, entry_canonical⟩, misplaced, misplaced_ready, misplaced_fails⟩⟩
  · exact handler_at_least
  all_goals decide +kernel

end LeanSVM.Svm.CheckerCreateFixtures.Proofs
