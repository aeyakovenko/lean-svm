import LeanSVM.Verify.StepBody
import LeanSVM.Verify.CpiPolicyNested
import LeanSVM.Verify.TransactionStepCpi
import LeanSVM.Verify.TransactionStepFacts

/-!
# A call inside a declared body: the statement, NOT PROVED (lean-svm#191)
-/
set_option autoImplicit false

namespace LeanSVM.Verify.StepSpike

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.VerifiedHandler
  LeanSVM.Verify.DslGenericEntry

variable {ι : Type} [DecidableEq ι]

@[inline] def Body.call {S : List (ι × AccountSpec ι)} (target : TargetKey ι) (prog : ι) (ix : IxBytes)
    (entries : BoundEntries ι) (signer : Signer ι := .none) : Body S Unit :=
  ⟨Step.call target prog ix entries signer⟩

/-- The call names account `i` as writable. -/
def passedWritable (entries : BoundEntries ι) (i : ι) : Bool :=
  entries.list.any fun e => decide (e.1 = i) && e.2.1

/-- What a call can have changed. Stated by slot: no two declared slots hold the same account (the entry
refuses repeated accounts, and `CallSound` asks for distinct keys). -/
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
A call to the own program is refused by the step, so no premise excludes it. `sc` is the library's scratch
buffer. -/
def CallSound : Prop :=
  ∀ (l : Nat) (target : TargetKey ι) (prog : ι) (ix : IxBytes) (entries : BoundEntries ι) (signer : Signer ι)
    (p : Cursor ι) (sc : Ptr) (x : Inputs ι) (s t : SvmState),
    Rel l p x s → Function.Injective x.key → s.stackSp.toNat ≤ sc.toNat → target.fits x →
    CpiPolicyNested x.pid s.cpiHandler →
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

/-! ### Two calls: Percolator's vault takeover (Op 4), cut down

Left out: the matcher and market checks, the price guard, the leg reading, and the trailing accounts that the
takeover call forwards. Accounts: 0 vault, 1 matcher context, 2 dex, 3 market, 4 victim portfolio,
5 vault fee token account, 6 mint, 7 dex vault, 8 token program, 9 vault portfolio, 10 vault authority,
11 Percolator. -/

abbrev takeoverAccounts : List (Fin 12 × AccountSpec (Fin 12)) :=
  [(0, { writable := true, owner := .program, minSize := 296 }),
   (5, { writable := true, minSize := 165 }),
   (9, { writable := true, minSize := 96 })]

def VAULT_TAG : UInt32 := 0x74756176  -- "vaut"

/-- Percolator's address is the one stored in the vault. -/
def corePid : TargetKey (Fin 12) := .field 0 16

def takeMetas : BoundEntries (Fin 12) :=
  .cons 2 true false (.cons 3 true false (.cons 4 true false (.cons 5 true false (.cons 6 false false
    (.cons 7 true false (.cons 8 false false (.cons 9 true false (.cons 10 false true .nil))))))))

def depMetas : BoundEntries (Fin 12) :=
  .cons 2 true false (.cons 9 true false (.cons 10 false true (.cons 5 true false (.cons 6 false false
    (.cons 7 true false (.cons 8 false false .nil))))))

@[inline] def takeSigner : Signer (Fin 12) := .keyNum VAULT_TAG (.account 0) 0 255

open Body in
def takeoverBody : Body takeoverAccounts Unit := do
  let requested ← arg0
  let before ← word 5 64
  Body.call corePid 11 (.u8 12 (.u64 requested .nil)) takeMetas takeSigner
  let after ← word 5 64
  guard (after ≥ before) Err.insufficientFunds
  let fee := after - before
  Body.onlyIf (fee > 0) (Body.call corePid 11 (.u8 2 (.u64 fee .nil)) depMetas takeSigner) ()
  let count ← word 0 288
  write 0 288 (count + 1)
  let total ← word 0 280
  write 0 280 (total + fee)

def takeoverEntry (input : Ptr) : SolanaM Unit :=
  unroll_entry
    (step_flat [takeoverBody, takeoverAccounts, corePid, takeMetas, depMetas, takeSigner, VAULT_TAG, Body.call,
        Body.run, Body.arg0, Body.word, Body.write, Body.guard, Body.onlyIf, checkSpecs, AccountSpec.check]
      (withPrefixFlat 12 input Err.invalidAccountData fun p => do
        SolanaM.require (p.ix.len >= 8) Err.invalidInstructionData
        let sc ← stackAlloc scratchSize
        takeoverBody.run.run p sc))

/-- What a successful takeover did. NOT PROVED. -/
def TakeoverRan : Prop :=
  ∀ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey) (calls : List CpiCall),
    AgaveTxBounds c ms sg ix → RanCalling takeoverEntry c ms sg ix pid c' calls →
    ∃ (x : Inputs (Fin 12)) (after : UInt64) (takeover : CpiCall) (rest : List CpiCall),
      Saw x c ms sg ix pid ∧ (∀ e ∈ takeoverAccounts, e.2.Sat x e.1) ∧
      let before := byteArrayReadU64 (x.acct 5).data 64
      let fee := after - before
      let percolator := byteArrayReadPubkey (x.acct 0).data 16
      before ≤ after ∧ calls = takeover :: rest ∧
      takeover.Is percolator (takeMetas.list.map fun e => (x.key e.1, e.2.1, e.2.2))
        (IxBytes.toBytes (.u8 12 (.u64 (byteArrayReadU64 ix 0) .nil))) ∧
      -- the second call is made exactly when there is a fee, and pays all of it
      (if fee > 0 then ∃ deposit, rest = [deposit] ∧
          deposit.Is percolator (depMetas.list.map fun e => (x.key e.1, e.2.1, e.2.2))
            (IxBytes.toBytes (.u8 2 (.u64 fee .nil)))
        else rest = []) ∧
      -- the vault was passed to no call: its two counters are its old ones plus this takeover
      byteArrayReadU64 (c'.acctOrEmpty (x.key 0)).data 288 = byteArrayReadU64 (x.acct 0).data 288 + 1 ∧
      byteArrayReadU64 (c'.acctOrEmpty (x.key 0)).data 280 = byteArrayReadU64 (x.acct 0).data 280 + fee ∧
      -- an account that was passed to no call, and is not the vault, is as before
      (∀ k, k ≠ x.key 0 → (∀ call ∈ calls, ∀ a ∈ call.accounts, a.1 ≠ pubkeyToBytes k) →
        c'.acctOrEmpty k = c.acctOrEmpty k)

#eval show Lean.Elab.Command.CommandElabM Unit from do
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← Lean.getEnv) ``takeoverEntry with
  | .ok res => Lean.logInfo m!"[STRICT] takeoverEntry: insns={res.insnCount}"
  | .error err => Lean.logInfo m!"takeoverEntry does not certify: {err}"

end LeanSVM.Verify.StepSpike
