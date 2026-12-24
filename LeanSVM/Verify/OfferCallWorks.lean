import LeanSVM.Verify.OfferCall
import LeanSVM.Verify.TransactionHandlerAccepted
import LeanSVM.Verify.TransactionHandlerWorks

/-!
# What an `OfferCall` promises (`lean-svm#188`)

`Ran` and `Works`, and for a handler with no quoter `RanDirect` and `WorksDirect`. A program needs only `OfferCall`
and `OfferCallRun`, so these are apart: a change to the theorems about calls then does not reach the compiled program
(`lean-svm#228`).
-/
set_option autoImplicit false
namespace LeanSVM.Verify.OfferCall
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.DslLifecycle
open LeanSVM.Verify.PassedWalk (View Table)

namespace OfferCall
variable {n : Nat} {len : UInt64} {la lr lm ll : Nat} {α M P L A γ σ o ρ τ φ π μ κ : Type}
  (h : OfferCall n len la lr lm ll α M P L A γ σ o ρ τ φ π μ κ)

/-! ## What a successful instruction did -/

/-- The writes after the call, on the chain `c₂` as the call left it (`c` is the chain before the instruction):
each listed account has the listed data. -/
structure Replied (c c₂ c' : Chain) (pid : Pubkey) (out : List (Pubkey × ByteArray)) : Prop where
  owned : ∀ p ∈ out, (c₂.acctOrEmpty p.1).owner = pid
  written : ∀ p ∈ out, ∀ a, c₂.accts p.1 = some a → c'.accts p.1 = some { a with data := p.2 }
  /-- Every other account is as the call left it, unless the call made it longer than the runtime allows. -/
  others : ∀ key, key ∉ out.map Prod.fst →
    (c₂.acctOrEmpty key).data.size ≤ (c.acctOrEmpty key).data.size + 10240 → c'.acctOrEmpty key = c₂.acctOrEmpty key
  slot : c'.slot = c.slot

/-- What a successful instruction did. `entry` is the compiled form of `h`. Nothing is assumed about the quoter beyond
the runtime's rules on calls. `x` is what the handler reads before the call, `y` what it reads after it. Nothing is
written before the call, so the quoter sees the chain `c` as it was. `c₂` is the chain as the quoter left it. -/
def Ran (entry : Ptr → SolanaM Unit) : Prop :=
  ∀ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey) (calls : List CpiCall)
    (cpi : VerifyCpiHandler), AgaveTxBounds c ms sg ix → n < 2 ^ 64 → RanWith cpi entry c ms sg ix pid c' calls →
    ∃ count : n ≤ ms.length,
      let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
      ∃ (b : Asked α σ) (c₂ : Chain) (g : γ) (out : List (Pubkey × ByteArray)),
        let y := trailingInputs c₂ ms sg ix pid (prefixIndex n count) n
        let program := x.key h.asks.program
        let data := (h.callData b c.slot).data.toList
        let passed := (h.asks.accounts.filter (·.2)).map fun a => x.key a.1
        -- the offers, and the one call with them
        h.before x c.slot = .ok b ∧ program ≠ pid ∧
        (∃ made, calls = [made] ∧ made.Is program (h.callAccounts x) data) ∧
        -- the quoter was shown this data and the accounts as in `c`, and accepted. An account that is not passed
        -- writable is the same afterwards, if an absent one is read as empty. One that exists stays exactly as it was
        AfterCall cpi program data (h.callAccounts x) c c₂ ∧
        (∀ key a, key ∉ passed → c.accts key = some a → c₂.accts key = some a) ∧
        -- the quoter made no account of its own longer than the runtime allows
        (∀ key, (c.acctOrEmpty key).owner = program →
          (c₂.acctOrEmpty key).data.size ≤ (c.acctOrEmpty key).data.size + 10240) ∧
        -- the answer, and what was done with it
        (∀ p ∈ h.asks.answerSpecs, p.2.Sat y p.1) ∧ (h.asks.answer b.read).eval y = .ok g ∧
        h.after x y b g = .ok out ∧ Replied c c₂ c' pid out

/-- If the checks before the call pass, the quoter accepts the call, and the rest succeeds for every answer that the
quoter can leave, then the instruction succeeds. What it did is then `Ran`. `d` is how the program is deployed. -/
def Works (entry : Ptr → SolanaM Unit) : Prop :=
  ∀ (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (d : Deployment) (cpi : VerifyCpiHandler)
    (linked : List (List UInt8)) (returns : Handler.ReturnData),
    CpiPolicyNested d.progId cpi → PinnedUnlinked linked →
    d.entrypoint ACC_MEM_LO (Handler.start c ms sg ix d.progId cpi linked returns) =
      entry ACC_MEM_LO (Handler.start c ms sg ix d.progId cpi linked returns) →
    ExtendedSignerOk d.isOffCurve d.userSigns d.pdaSigns sg → AgaveTxBounds c ms sg ix →
    ∀ count : n ≤ ms.length, ((ms.take n).map TxAccMeta.key).Nodup → len.toNat ≤ ix.size →
    let x := trailingInputs c ms sg ix d.progId (prefixIndex n count) n
    ∀ b : Asked α σ, h.before x c.slot = .ok b →
      let program := x.key h.asks.program
      let data := (h.callData b c.slot).data.toList
      program ≠ d.progId →
      (∀ a ∈ h.asks.accounts, a.2 = true → x.writable a.1 = true ∧ (x.acct a.1).executable = false) →
      Accepts cpi program data (h.callAccounts x) c →
      (∀ c₂, AfterCall cpi program data (h.callAccounts x) c c₂ →
        let y := trailingInputs c₂ ms sg ix d.progId (prefixIndex n count) n
        (∀ p ∈ h.asks.answerSpecs, p.2.Sat y p.1) ∧
          ∃ g out, (h.asks.answer b.read).eval y = .ok g ∧ h.after x y b g = .ok out) →
      ∃ c' calls, EntryStep d c (.ours ms sg ix calls) c' ∧ RanWith cpi entry c ms sg ix d.progId c' calls

/-! ## With no quoter

The handler calls nobody: what is read after the offers is what was read before them. `g` is the header of an answer,
of which there is none, so the theorems ask that `γ` have only this value. -/

/-- What a successful instruction with no quoter did. -/
def RanDirect (entry : Ptr → SolanaM Unit) (g : γ) : Prop :=
  ∀ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey) (calls : List CpiCall)
    (cpi : VerifyCpiHandler), AgaveTxBounds c ms sg ix → n < 2 ^ 64 → RanWith cpi entry c ms sg ix pid c' calls →
    ∃ count : n ≤ ms.length,
      let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
      ∃ (b : Asked α σ) (out : List (Pubkey × ByteArray)),
        h.before x c.slot = .ok b ∧ calls = [] ∧ h.after x x b g = .ok out ∧ Replied c c c' pid out

/-- If the checks and the calculation succeed, the instruction succeeds. What it did is then `RanDirect`. -/
def WorksDirect (entry : Ptr → SolanaM Unit) (g : γ) : Prop :=
  ∀ (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (d : Deployment) (cpi : VerifyCpiHandler)
    (linked : List (List UInt8)) (returns : Handler.ReturnData),
    CpiPolicyNested d.progId cpi → PinnedUnlinked linked →
    d.entrypoint ACC_MEM_LO (Handler.start c ms sg ix d.progId cpi linked returns) =
      entry ACC_MEM_LO (Handler.start c ms sg ix d.progId cpi linked returns) →
    ExtendedSignerOk d.isOffCurve d.userSigns d.pdaSigns sg → AgaveTxBounds c ms sg ix →
    ∀ count : n ≤ ms.length, ((ms.take n).map TxAccMeta.key).Nodup → len.toNat ≤ ix.size →
    let x := trailingInputs c ms sg ix d.progId (prefixIndex n count) n
    ∀ b : Asked α σ, h.before x c.slot = .ok b → (∃ out, h.after x x b g = .ok out) →
      ∃ c' calls, EntryStep d c (.ours ms sg ix calls) c' ∧ RanWith cpi entry c ms sg ix d.progId c' calls

end OfferCall
end LeanSVM.Verify.OfferCall
