import LeanSVM.Verify.StepBody
import LeanSVM.Verify.CpiPolicyNested
import LeanSVM.Verify.Transaction

/-!
# A call inside a declared body: the statement, NOT PROVED (lean-svm#191)
-/
set_option autoImplicit false

namespace LeanSVM.Verify.StepSpike

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.VerifiedHandler

variable {ι : Type} [DecidableEq ι]

@[inline] def Body.call {S : List (ι × AccountSpec ι)} (target : TargetKey ι) (prog : ι) (ix : IxBytes)
    (entries : BoundEntries ι) (signer : Signer ι := .none) : Body S Unit :=
  ⟨Step.call target prog ix entries signer⟩

/-- The call names account `i` as writable. -/
def passedWritable (entries : BoundEntries ι) (i : ι) : Bool :=
  entries.list.any fun e => decide (e.1 = i) && e.2.1

/-- What a call can have changed. -/
structure AfterCall (entries : BoundEntries ι) (x y : Inputs ι) : Prop where
  fixed : y.key = x.key ∧ y.writable = x.writable ∧ y.signer = x.signer ∧ y.ix = x.ix ∧ y.pid = x.pid ∧
    y.rest = x.rest
  /-- An account the call was not given as writable is as before. -/
  untouched : ∀ i, passedWritable entries i = false → y.acct i = x.acct i
  /-- An account of this program keeps owner and data (so its length), and loses no lamports. -/
  ours : ∀ i, (x.acct i).owner = x.pid → (y.acct i).owner = x.pid ∧ (y.acct i).data = (x.acct i).data ∧
    (x.acct i).lamports.toNat ≤ (y.acct i).lamports.toNat

/-- A successful `Step.call`: the accounts afterwards satisfy `AfterCall`, nothing else is known about them,
and the record of calls has exactly one more entry, with the declared program, accounts, flags and data.
`target ≠ pid` is a check the library step will make itself. `sc` is the library's scratch buffer. -/
def CallSound : Prop :=
  ∀ (l : Nat) (target : TargetKey ι) (prog : ι) (ix : IxBytes) (entries : BoundEntries ι) (signer : Signer ι)
    (p : Cursor ι) (sc : Ptr) (x : Inputs ι) (s t : SvmState),
    Rel l p x s → s.stackSp.toNat ≤ sc.toNat → target.fits x →
    CpiPolicyNested x.pid s.cpiHandler → target.eval x ≠ x.pid →
    (Step.call target prog ix entries signer).run p sc s = .ok () t →
    ∃ y made, Rel l p y t ∧ AfterCall entries x y ∧ t.cpiHandler = s.cpiHandler ∧
      t.cpiCalls = s.cpiCalls ++ [made] ∧
      made.Is (target.eval x) (entries.list.map fun e => (x.key e.1, e.2.1, e.2.2)) ix.toBytes

/-! ### An author's handler

Accounts: 0 the ledger of this program, 1 the vault's token account, 2 the user's token account, 3 the user,
4 the token program. -/

abbrev depositAccounts : List (Fin 5 × AccountSpec (Fin 5)) :=
  [(0, { writable := true, owner := .program, minSize := 8 }),
   (1, { writable := true, minSize := 72 }),
   (2, { writable := true, minSize := 72 }),
   (3, { signer := true })]

def tokenTransfer (amount : UInt64) : IxBytes := .u8 3 (.u64 amount .nil)

def userToVault : BoundEntries (Fin 5) := .cons 2 true false (.cons 1 true false (.cons 3 false true .nil))

open Body in
/-- Credit the ledger with what the vault really received. -/
def depositBody : Body depositAccounts Unit := do
  let amount ← arg0
  let before ← word 1 64
  Body.call (.const splTokenProgId) 4 (tokenTransfer amount) userToVault
  let after ← word 1 64
  let total ← word 0 0
  write 0 0 (total + (after - before))

end LeanSVM.Verify.StepSpike
