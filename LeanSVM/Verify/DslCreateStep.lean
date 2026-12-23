import LeanSVM.Verify.DslCreateRecordCore
import LeanSVM.Verify.DslPdaCanonical
import LeanSVM.Verify.DslPdaSigner
import LeanSVM.Verify.HandlerForm

/-!
# LeanSVM.Verify.DslCreateStep

`CreateCall`: a step of a `Handler` that creates one account of the program (`aeyakovenko/lean-svm#140`). It is made
for `Handler.after`. The author declares the address, who pays, the size and the first contents. What a successful
run did is proved in `TransactionHandlerCreate`, and when a run succeeds in `TransactionHandlerCreateWorks`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify

open LeanSVM LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslCreateRecord LeanSVM.Verify.VerifiedHandler

theorem CreateCall.inside_of_all {words : HandlerContract.Contract.Words} {size : UInt64}
    (all : (words.all fun w => decide (w.1.toNat + 8 ≤ size.toNat)) = true) :
    ∀ w ∈ words, w.1.toNat + 8 ≤ size.toNat := fun w listed =>
  of_decide_eq_true (List.all_eq_true.mp all w listed)

/-- One account that an instruction creates, at the one canonical address of its seeds.

    The payer pays what the address lacks to be rent-exempt, so lamports that somebody sent there first do not block
    the creation. The amount comes from the Rent sysvar. The new account always gets the full minimum of today.

    The payer must be among the signers of the instruction, also when the address already holds enough lamports. A
    signature of another program for one of its own addresses counts too.

    An address that holds an account with data, or one of another program, is refused, also if that account has
    0 lamports. After the account was closed and the transaction ended, the address is free again. So "it is created
    only once" is not a fact about this step. If a program needs that, it must never close the account, and prove so
    over all its transactions. -/
structure CreateCall (ι α β : Type) where
  /-- Which account, and the seeds of the one address where it must be. -/
  address : PdaCheck ι
  payer : ι
  /-- The System program. -/
  system : ι
  size : UInt64
  /-- The first contents, from the values read, the slot, the values computed and the bump of the address. A record
  that must sign later stores that bump. A byte that is not named is 0. -/
  contents : α → UInt64 → β → UInt8 → Writes
  /-- One `Allocate` can give no more. -/
  small : size ≤ 10240 := by decide
  /-- Every stored word lies in the account. Found by evaluation, since the offsets are constants. -/
  inside : ∀ v slot new bump, ∀ w ∈ (contents v slot new bump).words, w.1.toNat + 8 ≤ size.toNat := by
    exact fun _ _ _ _ => CreateCall.inside_of_all rfl
  owned : address.prog = .program := by rfl

namespace CreateCall
variable {ι α β : Type}

/-- The three calls of the System program. It is not unrolled, so that the entry of a program does not name
`allocateRentExempt`: `#audit_check` refuses a program that names that. This name is private, so a program cannot call
it instead. -/
@[inline] private def allocate (system payer account : AccountView) (pid : Ptr) (size : UInt64) (small : size ≤ 10240)
    (group : Ptr) : SolanaM Unit :=
  allocateRentExempt system payer account pid size small group

/-- The step. `signer` comes from the entry point, which checked `address` before the handler ran. A program does not
call this itself, since a signer of another check would not say where the new account is: `#audit_check` refuses it. -/
@[inline, dsl_unroll] def run (create : CreateCall ι α β) (signer : PdaSigner ι) (v : α) (slot : UInt64) (new : β)
    (p : Query.Cursor ι) : SolanaM Unit := do
  let signs ← AccountView.isSigner (p.slot create.payer)
  SolanaM.require signs Err.missingRequiredSignature
  let group ← signer.write p
  allocate (p.slot create.system) (p.slot create.payer) (p.slot create.address.account) p.pid create.size
    create.small group
  (create.contents v slot new signer.bump).emit (AccountView.dataPtr (p.slot create.address.account)) (pure ())

end CreateCall

/-- A new token account of the classic SPL Token program, at the one canonical address of its seeds. It holds tokens of
`mint`, and `authority` can move them. It holds 0 tokens, has no delegate and no close authority, and is not frozen.

The payer pays as for a `CreateCall`. The mint of wrapped SOL is refused: an account of it counts the lamports that
were at the address before as tokens. -/
structure CreateTokenCall (ι : Type) where
  /-- Which account, and the seeds of the one address where it must be. -/
  address : PdaCheck ι
  payer : ι
  /-- The System program. -/
  system : ι
  /-- The classic SPL Token program. -/
  tokenProgram : ι
  mint : ι
  /-- Any declared account. It can be the new account itself. -/
  authority : ι
  owned : address.prog = .program := by rfl

namespace CreateTokenCall
variable {ι : Type}

/-- Refuse the mint of wrapped SOL. -/
@[noinline] def requireNotWrappedSol (mint : AccountView) : SolanaM Unit := do
  let k := AccountView.keyPtr mint
  let w0 ← loadU64 k 0
  let w1 ← loadU64 k 8
  let w2 ← loadU64 k 16
  let w3 ← loadU64 k 24
  SolanaM.require (!(w0 == SPL_NATIVE_MINT_W0 && w1 == SPL_NATIVE_MINT_W1 &&
    w2 == SPL_NATIVE_MINT_W2 && w3 == SPL_NATIVE_MINT_W3)) Err.invalidArgument

/-- As in `CreateCall`: not unrolled, so that the entry of a program does not name `allocateRentExempt`. -/
@[inline] private def allocate (system payer account : AccountView) (owner : Ptr) (group : Ptr) : SolanaM Unit :=
  allocateRentExempt system payer account owner 165 (by decide) group

/-- The step. A program does not call this itself: see `CreateCall.run`. -/
@[inline, dsl_unroll] def run (create : CreateTokenCall ι) (signer : PdaSigner ι) (p : Query.Cursor ι) :
    SolanaM Unit := do
  let signs ← AccountView.isSigner (p.slot create.payer)
  SolanaM.require signs Err.missingRequiredSignature
  CPI.checkTokenProg (p.slot create.tokenProgram)
  requireNotWrappedSol (p.slot create.mint)
  let group ← signer.write p
  allocate (p.slot create.system) (p.slot create.payer) (p.slot create.address.account)
    (AccountView.keyPtr (p.slot create.tokenProgram)) group
  CPI.tokenInitializeAccount3 (p.slot create.tokenProgram) (p.slot create.address.account) (p.slot create.mint)
    (AccountView.keyPtr (p.slot create.authority))

end CreateTokenCall

/-- What an instruction can create: an account of this program with its first contents, or a token account. -/
inductive NewAccount (ι α β : Type) where
  | record (create : CreateCall ι α β)
  | token (create : CreateTokenCall ι)

namespace NewAccount
variable {ι α β : Type}

@[inline, dsl_unroll] def address : NewAccount ι α β → PdaCheck ι
  | .record create => create.address
  | .token create => create.address

theorem owned (new : NewAccount ι α β) : new.address.prog = .program := by
  cases new with
  | record create => exact create.owned
  | token create => exact create.owned

@[inline, dsl_unroll] def run (new : NewAccount ι α β) (signer : PdaSigner ι) (v : α) (slot : UInt64) (computed : β)
    (p : Query.Cursor ι) : SolanaM Unit :=
  match new with
  | .record create => create.run signer v slot computed p
  | .token create => create.run signer p

end NewAccount

end LeanSVM.Verify
