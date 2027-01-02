import LeanSVM.Verify.DslPdaGate
import LeanSVM.Verify.PromiseWords
import LeanSVM.Verify.Transaction

/-!
# Who signs for an address that a program derived

A `Deployment` says who can sign with four predicates that the reader of a promise picks. `DerivedIsTheProgramsOwn` is
what a promise assumes about them for one seed list and bump that it names; `onlyItSigns_of_derived` gives the rest for
the address that the program derived from these.

It is asked seed list by seed list, never of all at once: over all seed lists SHA-256 reaches practically every address
off the curve, so it would say that no other program's address ever signs a call into this one.
-/
set_option autoImplicit false

namespace LeanSVM.Verify

open LeanSVM.Verify.DslPdaExt (IsProgramAddress)

/-- Only the program signs for `k`: it has no private key, only this program derives it, no outside program passes it
on as a signer, and it is not one of the two addresses whose token accounts anybody can burn. -/
def OnlyItSigns (dep : Deployment) (k : Pubkey) : Prop :=
  dep.isOffCurve k ∧ dep.isProgPda k ∧ ¬ dep.pdaSigns k ∧ k ≠ systemProgId ∧ k ≠ incineratorId

/-- ASSUMED, for the address that the program derives from `seeds` and `bump`: nobody but that program signs for it,
and it is not the incinerator's address. Solana derives such an address with SHA-256 and keeps it off the curve. So it
has no private key, and another program could get the same address only through a hash collision. -/
def DerivedIsTheProgramsOwn (dep : Deployment) (seeds : List UInt8) (bump : UInt8) : Prop :=
  ∀ k, IsProgramAddress seeds bump dep.progId k →
    dep.isOffCurve k ∧ dep.isProgPda k ∧ ¬ dep.pdaSigns k ∧ k ≠ incineratorId

/-- The System program's address is on the curve, so that it is no derived address needs no assumption. -/
theorem onlyItSigns_of_derived {dep : Deployment} {seeds : List UInt8} {bump : UInt8} {k : Pubkey}
    (assumed : DerivedIsTheProgramsOwn dep seeds bump) (derived : IsProgramAddress seeds bump dep.progId k) :
    OnlyItSigns dep k := by
  obtain ⟨offCurve, progPda, notInbound, notBurned⟩ := assumed k derived
  refine ⟨offCurve, progPda, notInbound, ?_, notBurned⟩
  rintro rfl
  exact absurd derived.2 (by decide)

/-- The converse, so that a promise which assumed `OnlyItSigns` of the address keeps its strength: an address is the
only one of its seeds and bump. -/
theorem DerivedIsTheProgramsOwn.of_onlyItSigns {dep : Deployment} {seeds : List UInt8} {bump : UInt8} {k : Pubkey}
    (only : OnlyItSigns dep k) (derived : IsProgramAddress seeds bump dep.progId k) :
    DerivedIsTheProgramsOwn dep seeds bump := by
  intro other also
  have same : other = k := pubkeyToBytes_injective (also.1.symm.trans derived.1)
  subst same
  exact ⟨only.1, only.2.1, only.2.2.1, only.2.2.2.2⟩

/-- The address with the canonical bump is one that the program derived. -/
theorem CanonicalBump.isProgramAddress {seeds : List UInt8} {pid addr : Pubkey} {bump : UInt8}
    (canonical : CanonicalBump seeds pid addr bump) : IsProgramAddress seeds bump pid addr := by
  obtain ⟨-, -, digest, -, offCurve, -⟩ := tryFindPda_some_spec _ _ canonical
  exact ⟨digest.symm, digest ▸ digest ▸ offCurve⟩

/-- For a record's address, found with whatever bump is canonical. -/
theorem onlyItSigns_of_canonical {dep : Deployment} {seeds : List UInt8} {k : Pubkey}
    (assumed : ∀ bump, CanonicalBump seeds dep.progId k bump → DerivedIsTheProgramsOwn dep seeds bump)
    (canonical : AtCanonical seeds dep.progId k) : OnlyItSigns dep k := by
  obtain ⟨bump, at_⟩ := canonical
  exact onlyItSigns_of_derived (assumed bump at_) at_.isProgramAddress

end LeanSVM.Verify

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.onlyItSigns"
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CanonicalBump.isProgramAddress"
