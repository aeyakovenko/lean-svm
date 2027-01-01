import LeanSVM.Verify.Transaction

/-!
# Words for promises about an address that only the program signs for (`lean-svm#227`)

Definitions only: this module is part of the statement surface. `LeanSVM.Verify.ProgramSigner` has the theorems.

A program signs for an address with seeds. Nobody else can sign for it, for two reasons. It is off the curve, so there is
no private key. And another program would need seeds of its own that give the same SHA-256 digest. The first is
computed (`AtSeeds`). The second is an assumption about SHA-256 and is named here: `Deployment.AgreesWithSeeds`.

It is always said of given seeds, never of "all seeds". There are more rows of seeds than addresses, so nearly every
address off the curve is, on paper, one of this program for some seeds that nobody can find. An assumption about all of
them would stop every other program from signing for anything, and a promise under it would say nothing about Solana.
-/
set_option autoImplicit false

namespace LeanSVM.Verify
open LeanSVM

/-- `addr` is the address that `create_program_address` gives the program `pid` for `seeds`: all seeds in one row of
bytes, with the bump. It is what the runtime compares when `pid` signs a call with these seeds. -/
def AtSeeds (seeds : List UInt8) (pid addr : Pubkey) : Prop :=
  Sha256.hash (seeds ++ pubkeyToBytes pid ++ pdaMarkerBytes) = pubkeyToBytes addr ∧
    Ed25519.isOffCurveBytes (pubkeyToBytes addr) = true

/-- Nobody but the program can sign for `addr`: it has no private key, no other program signs for it, and it never
signs an instruction of the program. -/
def Deployment.OnlyProgramSigns (d : Deployment) (addr : Pubkey) : Prop :=
  d.isOffCurve addr ∧ d.isProgPda addr ∧ ¬ d.pdaSigns addr

/-- Who can sign agrees with the addresses of `seeds` (without the bump, so at most 256 addresses): only the program
signs for them.

ASSUMED where a promise has it as a premise. On Solana it holds unless another program has signed with seeds that give
the same SHA-256 digest. Give it the seeds of the records that the promise is about. `Deployment.ofSeeds` satisfies it
by construction. -/
def Deployment.AgreesWithSeeds (d : Deployment) (seeds : List UInt8) : Prop :=
  ∀ bump addr, AtSeeds (seeds ++ [bump]) d.progId addr → d.OnlyProgramSigns addr

/-- Anyone may sign, except for the addresses of these rows of seeds (each without its bump). Every wallet can sign, and
every other program for all but at most 256 addresses a row (`Deployment.ofSeeds_few`). -/
def Deployment.ofSeeds (progId : Pubkey) (entrypoint : Ptr → SolanaM Unit) (rows : List (List UInt8)) : Deployment :=
  .anyone progId entrypoint (fun addr => Ed25519.isOffCurveBytes (pubkeyToBytes addr) = true)
    (fun addr => ∃ seeds ∈ rows, ∃ bump, AtSeeds (seeds ++ [bump]) progId addr)

end LeanSVM.Verify
