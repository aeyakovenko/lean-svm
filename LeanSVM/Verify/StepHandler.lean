import LeanSVM.Verify.StepLoop
import LeanSVM.Verify.TransactionHandlerWorks

/-!
# A handler whose `after` is a loop of steps (lean-svm#188)

STATEMENTS ONLY: `Ran` and `Works` are not proved yet.

The handler checks its accounts and reads as any handler does, stores its header words, and then runs `body` for
`count` steps, all in one account, `table`. What the program promises is `step`: from the instruction data and the
table's bytes, as the steps before left them, to the new bytes, or an error.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.StepHandler
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.VerifiedHandler

/-- What an author writes. `body` is the compiled form of `step`. -/
structure Loop (n : Nat) (α : Type) where
  table : Fin n
  count : α → UInt64
  step : α → ByteArray → Nat → ByteArray → Except UInt64 ByteArray
  body : α → Query.Cursor (Fin n) → UInt64 → SolanaM Unit

variable {n : Nat} {α : Type}

/-- The `after` of the handler. -/
@[inline] def Loop.after (l : Loop n α) (a : α) (p : Query.Cursor (Fin n)) : SolanaM Unit :=
  StepLoop.steps (l.body a p) 0 (l.count a)

/-- Memory `s` shows the instruction data of `x` and, at the table account of `p`, the bytes `table`. -/
structure Ready (x : Inputs (Fin n)) (t : Fin n) (p : Query.Cursor (Fin n)) (table : ByteArray) (s : SvmState) :
    Prop where
  size : table.size = (x.acct t).data.size
  holds : table = readByteArray s (AccountView.dataPtr (p.slot t)) table.size
  room : (AccountView.dataPtr (p.slot t)).toNat + table.size ≤ 2 ^ 64
  ix : x.ix = readByteArray s p.ix.ptr x.ix.size
  ixRoom : p.ix.ptr.toNat + x.ix.size ≤ 2 ^ 64
  len : p.ix.len = UInt64.ofNat x.ix.size

/-- The one thing to prove about `body`: in such a memory, step `j` does what `step` says. -/
def Loop.Refines (l : Loop n α) : Prop :=
  ∀ (a : α) (x : Inputs (Fin n)) (p : Query.Cursor (Fin n)) (j : UInt64), j < l.count a →
    ∀ (table : ByteArray) (s : SvmState), Ready x l.table p table s →
      StepLoop.Runs (Ready x l.table p) (l.body a p j) s ((l.step a x.ix j.toNat table).map (((), ·)))

/-- The table after all the steps. -/
def Loop.result (l : Loop n α) (a : α) (ix table : ByteArray) : Except UInt64 ByteArray :=
  (List.range (l.count a).toNat).foldlM (fun t j => l.step a ix j t) table

/-! ## The two statements

`h` is the handler without its loop: specs, read, the header words (`fields`, all in the table account) and the log
line. `withLoop h l` adds the loop. -/

variable {len : UInt64} {β : Type}

def withLoop (h : UInt64 → Handler 1 (Fin n) len α β) (l : Loop n α) : UInt64 → Handler 1 (Fin n) len α β :=
  fun slot => { h slot with after := fun a _ _ p => l.after a p }

/-- What the loop starts from: the table with the header words stored. -/
def startTable (h : UInt64 → Handler 1 (Fin n) len α β) (l : Loop n α) (x : Inputs (Fin n)) (a : α) (slot : UInt64)
    (new : β) : ByteArray :=
  DslLifecycle.applyWordsBytes (x.acct l.table).data ((h slot).fields 0 a slot new).words

/-- Only the table account changes, and only its data. -/
def Changes (c c' : Chain) (key : Pubkey) (data : ByteArray) : Prop :=
  c'.acctOrEmpty key = { c.acctOrEmpty key with data := data } ∧
    (∀ q, q ≠ key → c'.acctOrEmpty q = c.acctOrEmpty q) ∧ c'.slot = c.slot

/-- Success gives the fold: the checks passed, every step succeeded, and the account holds the last table. -/
def Ran (h : UInt64 → Handler 1 (Fin n) len α β) (l : Loop n α) : Prop :=
  ∀ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey) (dupErr : UInt64)
    (calls : List CpiCall), AgaveTxBounds c ms sg ix →
    RanCalling (Handler.entry (withLoop h l) getClockSlot dupErr) c ms sg ix pid c' calls →
    ∃ count : n ≤ ms.length,
      let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
      ∃ (a : α) (new : β) (table : ByteArray),
        (∀ p ∈ (h c.slot).specs, p.2.Sat x p.1) ∧ (h c.slot).read.eval x = .ok a ∧
        ((h c.slot).compute a c.slot).eval = .ok new ∧
        l.result a ix (startTable h l x a c.slot new) = .ok table ∧ calls = [] ∧
        Changes c c' (x.key l.table) table

/-- The fold succeeds, so the call does. `d` is how the program is deployed and run. -/
def Works (h : UInt64 → Handler 1 (Fin n) len α β) (l : Loop n α) : Prop :=
  ∀ (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (dupErr : UInt64) (d : Deployment)
    (cpi : VerifyCpiHandler) (linked : List (List UInt8)) (returns : Handler.ReturnData),
    CpiPolicyNested d.progId cpi → PinnedUnlinked linked →
    d.entrypoint ACC_MEM_LO (Handler.start c ms sg ix d.progId cpi linked returns) =
      Handler.entry (withLoop h l) getClockSlot dupErr ACC_MEM_LO
        (Handler.start c ms sg ix d.progId cpi linked returns) →
    ExtendedSignerOk d.isOffCurve d.userSigns d.pdaSigns sg → AgaveTxBounds c ms sg ix →
    ∀ count : n ≤ ms.length, ((ms.take n).map TxAccMeta.key).Nodup → len.toNat ≤ ix.size →
    let x := trailingInputs c ms sg ix d.progId (prefixIndex n count) n
    ∀ (a : α) (new : β) (table : ByteArray),
      (∀ p ∈ (h c.slot).specs, p.2.Sat x p.1) →
      (∀ p ∈ (h c.slot).distinct, x.key p.1 ≠ x.key p.2) →
      (h c.slot).read.eval x = .ok a → ((h c.slot).compute a c.slot).eval = .ok new →
      l.result a ix (startTable h l x a c.slot new) = .ok table →
      ∃ c', EntryStep d c (.ours ms sg ix []) c' ∧ Changes c c' (x.key l.table) table

end LeanSVM.Verify.StepHandler
