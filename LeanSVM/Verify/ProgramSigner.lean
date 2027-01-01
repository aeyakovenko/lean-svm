import LeanSVM.Verify.PromiseHistory
import LeanSVM.Verify.PromiseSigner
import LeanSVM.Verify.Hygiene

/-!
# An address that only the program signs for (`lean-svm#227`)

How to prove a promise about an account whose authority is an address of the program, such as a vault:

1. Show that the address in the record is the one of its seeds (`AtCanonical`). For the instruction that creates it,
   that is the check of the address (`Attempt.address_iff`). Over a history it is an invariant of the record
   (`everyOwned_of_reached`).
2. `AtCanonical.onlyProgramSigns` then gives `Deployment.OnlyProgramSigns`, from `Deployment.AgreesWithSeeds` for the
   seeds of that record.
3. Use `notSigner` for an instruction of the program and `keeps_tokens` for one of another program.

`signedBySeeds_atSeeds` says that the runtime lets a program sign with seeds only for such an address. Example:
`ProgramSignerTest`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify
open LeanSVM

/-! ### Addresses -/

/-- The address that the search finds is one that the program can sign for with the bump it finds. -/
theorem CanonicalBump.atSeeds {seeds : List UInt8} {pid addr : Pubkey} {bump : UInt8}
    (at_ : CanonicalBump seeds pid addr bump) : AtSeeds (seeds ++ [bump]) pid addr := by
  obtain ⟨-, -, digest, -, off, -⟩ := tryFindPda_some_spec _ _ at_
  exact ⟨digest.symm, off⟩

private theorem loop_atSeeds {mem : UInt64 → UInt8} {pid addr : Pubkey} {key : UInt64}
    (is : memReadBytes mem key 32 = pubkeyToBytes addr) (groups : UInt64) (n : Nat)
    (signed : cpiSignedBySeedsLoop mem (pubkeyToBytes pid) key groups n = true) : ∃ seeds, AtSeeds seeds pid addr := by
  induction n generalizing groups with
  | zero => cases signed
  | succ n ih =>
    unfold cpiSignedBySeedsLoop at signed
    rcases (Bool.or_eq_true ..).mp signed with here | rest
    · split at here
      · cases here
      · split at here
        · cases here
        · next seeds _ =>
          obtain ⟨same, off⟩ := (Bool.and_eq_true ..).mp here
          have same := (eq_of_beq same).trans is
          exact ⟨seeds, same, same ▸ off⟩
    · exact ih _ rest

/-- **The runtime lets the program sign with seeds only for an address of its own.** `cpiSignedBySeeds` is the check
that a call makes for a signer that did not sign the instruction. -/
theorem signedBySeeds_atSeeds {mem : UInt64 → UInt8} {pid addr : Pubkey} {key groups count : UInt64}
    (is : memReadBytes mem key 32 = pubkeyToBytes addr)
    (signed : cpiSignedBySeeds mem (pubkeyToBytes pid) key groups count = true) : ∃ seeds, AtSeeds seeds pid addr := by
  unfold cpiSignedBySeeds at signed
  split at signed
  · cases signed
  · exact loop_atSeeds is _ _ signed

/-! ### Who signs -/

variable {d : Deployment} {addr : Pubkey}

/-- **Only the program signs for the address of its seeds.** -/
theorem AtCanonical.onlyProgramSigns {seeds : List UInt8} (at_ : AtCanonical seeds d.progId addr)
    (agrees : d.AgreesWithSeeds seeds) : d.OnlyProgramSigns addr :=
  at_.elim fun bump found => agrees bump addr found.atSeeds

namespace Deployment

/-- The address signs no instruction of the program. This needs nothing about `userSigns`: a wallet key is on the
curve. -/
theorem OnlyProgramSigns.notSigner (only : d.OnlyProgramSigns addr) {signers : List Pubkey}
    (signed : ExtendedSignerOk d.isOffCurve d.userSigns d.pdaSigns signers) : addr ∉ signers := fun member =>
  (signed addr member).elim (fun user => user.2 only.1) (fun pda => only.2.2 pda.1)

/-- It signs no instruction of another program. -/
theorem OnlyProgramSigns.notOutside (only : d.OnlyProgramSigns addr) :
    ExternalCannotSign d.isOffCurve d.isProgPda d.userSigns addr := .inl ⟨only.1, only.2.1⟩

/-- **An instruction of another program takes no tokens from an account whose authority only this program signs for**,
and gives it no other authority (`TokenKept`). The account has no delegate and no close authority. The address of its
authority is no multisig, and not one of the two whose tokens anyone can burn. -/
theorem OnlyProgramSigns.keeps_tokens (only : d.OnlyProgramSigns addr) {p : Pubkey} {c c' : Chain}
    (rules : AgaveExternalIxStep p d.isOffCurve d.isProgPda d.userSigns c c') {k : Pubkey} {a : ChainAcct}
    (had : c.accts k = some a) (token : IsLiveSplAccount a) (authority : a.splOwner = addr)
    (noDelegate : a.splDelegateOpt = 0) (noClose : a.splCloseAuthOpt = 0)
    (single : ¬ MultisigShaped (c.acctOrEmpty addr)) (notSystem : addr ≠ systemProgId)
    (notBurned : addr ≠ incineratorId) :
    ∃ b signers, c'.accts k = some b ∧
      TokenKept c.acctOrEmpty (rentExemptMinBalance c.rent 165) signers a b := by
  subst authority
  by_cases spl : p = splTokenProgId
  · obtain ⟨signers, valid, rule⟩ := rules.splTokenRule spl
    have get : c.acctOrEmpty k = a := by
      unfold Chain.acctOrEmpty
      rw [had]
    have kept := (rule k).account (by rwa [get])
    rw [get] at kept
    rcases kept with ⟨b, after, kept⟩ | owner | delegate | close | system | burned
    · exact ⟨b, signers, after, kept⟩
    · exact absurd owner (not_or.mpr ⟨fun member => valid _ member only.notOutside, single⟩)
    · exact absurd noDelegate delegate.1
    · exact absurd noClose close.1
    · exact absurd system notSystem
    · exact absurd burned notBurned
  · obtain ⟨lamports, more, after⟩ := rules.ownerRule k a had (fun same => spl (same.symm.trans token.1))
    exact ⟨_, [], after, .same_data token rfl more rfl⟩

/-! ### The assumption can hold, and what it excludes -/

/-- `Deployment.ofSeeds` agrees with its seeds. -/
theorem ofSeeds_agrees {progId : Pubkey} {entrypoint : Ptr → SolanaM Unit} {rows : List (List UInt8)}
    {seeds : List UInt8} (member : seeds ∈ rows) :
    (ofSeeds progId entrypoint rows).AgreesWithSeeds seeds :=
  fun bump _ at_ => ⟨at_.2, ⟨seeds, member, bump, at_⟩, fun free => free ⟨seeds, member, bump, at_⟩⟩

/-- For `Deployment.anyone` with the real curve the assumption says one thing: `isProgPda` holds of the addresses of the
seeds. So it is false, and not silently true, if `isProgPda` leaves them out. -/
theorem anyone_agrees_iff {progId : Pubkey} {entrypoint : Ptr → SolanaM Unit} {isProgPda : Pubkey → Prop}
    {seeds : List UInt8} :
    (anyone progId entrypoint (fun a => Ed25519.isOffCurveBytes (pubkeyToBytes a) = true) isProgPda).AgreesWithSeeds
        seeds ↔ ∀ bump a, AtSeeds (seeds ++ [bump]) progId a → isProgPda a :=
  ⟨fun agrees bump a at_ => (agrees bump a at_).2.1,
    fun all bump a at_ => ⟨at_.2, all bump a at_, fun free => free (all bump a at_)⟩⟩

private theorem bytes : ∀ bump : UInt8, bump ∈ (List.range 256).map UInt8.ofNat := fun bump =>
  List.mem_map.mpr ⟨bump.toNat, List.mem_range.mpr bump.toNat_lt, UInt8.ofNat_toNat⟩

/-- `Deployment.ofSeeds` keeps others from signing for at most 256 addresses a row of seeds. They are in `few`. A wallet
key on the curve signs, and so does the address of another program that is not in `few`. -/
theorem ofSeeds_few (progId : Pubkey) (entrypoint : Ptr → SolanaM Unit) (rows : List (List UInt8)) :
    ∃ few : List (List UInt8), few.length = 256 * rows.length ∧ ∀ signers : List Pubkey,
      (∀ k ∈ signers, pubkeyToBytes k ∉ few) →
      ExtendedSignerOk (ofSeeds progId entrypoint rows).isOffCurve (ofSeeds progId entrypoint rows).userSigns
          (ofSeeds progId entrypoint rows).pdaSigns signers ∧
        ExternalSignersValid (ofSeeds progId entrypoint rows).isOffCurve (ofSeeds progId entrypoint rows).isProgPda
          (ofSeeds progId entrypoint rows).userSigns signers := by
  refine ⟨rows.flatMap fun seeds => ((List.range 256).map UInt8.ofNat).map fun bump =>
    Sha256.hash (seeds ++ [bump] ++ pubkeyToBytes progId ++ pdaMarkerBytes), ?_, fun signers free => ?_⟩
  · induction rows with
    | nil => rfl
    | cons _ rows ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_map, List.length_map, List.length_range,
        List.length_cons]
      omega
  · have other : ∀ k ∈ signers, ¬ ∃ seeds ∈ rows, ∃ bump, AtSeeds (seeds ++ [bump]) progId k := by
      rintro k member ⟨seeds, row, bump, same, -⟩
      exact free k member (List.mem_flatMap.mpr ⟨seeds, row, List.mem_map.mpr ⟨bump, bytes bump, same⟩⟩)
    refine ⟨fun k member => ?_, fun k member => ?_⟩
    · by_cases off : Ed25519.isOffCurveBytes (pubkeyToBytes k) = true
      · exact .inr ⟨other k member, off⟩
      · exact .inl ⟨trivial, off⟩
    · rintro (⟨-, mine⟩ | ⟨-, no⟩)
      · exact other k member mine
      · exact no trivial

end Deployment

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.Deployment."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.AtCanonical."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CanonicalBump."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.signedBySeeds_atSeeds"

end LeanSVM.Verify
