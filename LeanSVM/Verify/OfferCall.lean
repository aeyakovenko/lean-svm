import LeanSVM.Verify.PassedWalk
import LeanSVM.Verify.PassedWalkModel
import LeanSVM.Verify.TransactionHandlerAccepted
import LeanSVM.Verify.TransactionHandlerWorks

/-!
# One offer per passed account, one call, one step per answer (`lean-svm#188`)

The meaning. `OfferCallRun` compiles it. `OfferCallProof` proves that the compiled form does this (`Ran`), and when it
succeeds (`Works`).

A program trades in up to 8 *markets* at once against another program, the *quoter*. The accounts are the declared
ones, then the markets, in strictly rising order of an id that each market holds. Two declared accounts hold a *table*
of positions, the taker's and the maker's: one record per market, found by the market's id and checked against its key.

1. READ. The declared checks and `read`. Every market is checked and `look`ed at. For a market whose leg of the
   instruction data has a size that is not 0 (a *traded* market), an offer is computed. Nothing is written.
2. ASK. One call. Its data is a head, then the offers, at most 8.
3. PER ANSWER. For each traded market, in order, with answer record `j` for the `j`-th traded one: `step` computes the
   new market and both positions. A position that does not exist yet takes the first free record.
   With `takerAll` / `makerAll`, every used record of that table must belong to a passed market.
4. AT THE END. `settle`, then `topUp` for both positions of every traded market, then `check`, and the two table
   headers are written. A record that `topUp` calls empty becomes all zeros.

Every position is read with the same view, also one that does not exist: then the view reads zeros.

**An old answer.** The quoter's account may still hold the answer of an earlier call. `answer` must reject that: let
`read` take a number from the account, send the number plus 1 in `head`, and require in `answer` that the quoter has
written that number back.

**The answer account** must belong to the quoter, and `read` has to check that.
-/
set_option autoImplicit false
namespace LeanSVM.Verify.OfferCall
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.DslLifecycle
open LeanSVM.Verify.PassedWalk (View Table)

/-- What is read. `lr`, `lm` and `ll` are the sizes of a position record, a market and a leg. -/
structure Reads (n : Nat) (len : UInt64) (lr lm ll : Nat) (α M P L : Type) where
  specs : List (Fin n × AccountSpec (Fin n))
  distinct : List (Fin n × Fin n)          -- must list the two table accounts
  read : Query (Fin n) len.toNat α
  market : AccountSpec (Option (Fin n))    -- every passed market
  backRefs : List (UInt64 × Fin n)         -- the 32 bytes at this offset of a market are that key
  taker : Table n                          -- `accId` of this table is where a market holds its id
  maker : Table n
  row : View lm M                          -- of a market
  position : View lr P                     -- of a record of either table
  legFirst : Nat                           -- leg `i`, for the `i`-th market, starts at `legFirst + i * ll` in the data
  leg : View ll L
  size : L → UInt64                        -- 0: the market is only looked at
  /-- How many markets may be passed, traded or only looked at, at most 16. With `takerAll` and `makerAll` all markets
  in which either side holds a position must be passed, so two full tables of 8 need 16. -/
  max : Nat
  takerAll : Bool                          -- every used record of the table must be of a passed market
  makerAll : Bool
  err : UInt64 := Err.invalidArgument      -- wrong count, order or key, or no free record

/-- What is asked. `σ` is what is carried from market to market (in the compiled form, at most 12 words). -/
structure Asks (n : Nat) (len : UInt64) (la : Nat) (α M P L A γ σ o : Type) where
  start : α → UInt64 → σ                    -- the second argument is the clock slot
  look : σ → α → L → M → P → P → Scalar σ  -- every market: leg, market, taker's and maker's position
  offer : σ → α → L → M → P → P → Scalar o -- every traded market. `σ` is what `look` has just returned
  offerWords : o → LeanSVM.Writes           -- offsets in the offer place
  headSize : Nat
  offerSize : Nat
  head : α → UInt64 → UInt64 → LeanSVM.Writes  -- from the slot and the number of offers
  program : Fin n                           -- the quoter. The call is not signed by this program
  accounts : List (Fin n × Bool)            -- passed to it, with `writable`
  answerSpecs : List (Fin n × AccountSpec (Fin n))  -- checked again after the call
  answer : α → Query (Fin n) len.toNat γ    -- reads the header of the answer. See "An old answer" above
  answers : Fin n                           -- the account that holds the answer records
  answerFirst : Nat                         -- answer record `j` starts at `answerFirst + j * la`
  record : View la A

/-- Nothing is asked and no one is called. -/
@[reducible] def Asks.nobody {n : Nat} [NeZero n] {len : UInt64} {α M P L σ : Type} (start : α → UInt64 → σ)
    (look : σ → α → L → M → P → P → Scalar σ) : Asks n len 0 α M P L Unit Unit σ Unit where
  start := start
  look := look
  offer _ _ _ _ _ _ := Scalar.pure ()
  offerWords _ := .nil
  headSize := 0
  offerSize := 0
  head _ _ _ := .nil
  program := 0
  accounts := []
  answerSpecs := []
  answer _ := return ()
  answers := 0
  answerFirst := 0
  record := pure ()

/-- What is done with each answer. It reads the market and the two positions with its own views: a pass must not load
words it does not use. -/
structure PerAnswer (lr lm : Nat) (μ κ L A γ σ ρ : Type) where
  row : View lm μ                            -- of a market
  position : View lr κ                       -- of a record of either table
  step : σ → γ → L → A → μ → κ → κ → Scalar ρ   -- what it needs of `read` is put into `σ` by `start`
  next : ρ → σ
  marketWords : ρ → LeanSVM.Writes
  takerWords : ρ → LeanSVM.Writes
  makerWords : ρ → LeanSVM.Writes

/-- A second look at each traded position after the last answer, for example to fill up a lock. -/
structure TopUp (lr : Nat) (σ π τ : Type) where
  view : View lr π                          -- what it reads of the record. A pass must not load words it does not use
  compute : Bool → σ → π → Scalar τ        -- `true` for the maker's position
  next : τ → σ
  words : τ → LeanSVM.Writes                -- offsets in the record
  empty : τ → Bool := fun _ => false        -- the record becomes all zeros

/-- What is checked and written at the end. Only `check` and the header writes are needed. -/
structure AtEnd (lr : Nat) (α π γ σ τ φ : Type) where
  settle : σ → α → γ → Scalar σ := fun s _ _ => Scalar.pure s
  topUp : Option (TopUp lr σ π τ) := none
  takerSums : List Nat := []               -- record offsets to add up over all records
  makerSums : List Nat := []
  check : σ → α → γ → List UInt64 → List UInt64 → Scalar φ   -- the last argument lists are the sums
  takerHead : φ → LeanSVM.Writes            -- offsets in the taker's table account
  makerHead : φ → LeanSVM.Writes

structure OfferCall (n : Nat) (len : UInt64) (la lr lm ll : Nat) (α M P L A γ σ o ρ τ φ π μ κ : Type) where
  reads : Reads n len lr lm ll α M P L
  asks : Asks n len la α M P L A γ σ o
  perAnswer : PerAnswer lr lm μ κ L A γ σ ρ
  atEnd : AtEnd lr α π γ σ τ φ

/-- At most this many markets are traded in one call. -/
def maxOffers : Nat := 8

namespace OfferCall
variable {n : Nat} {len : UInt64} {la lr lm ll : Nat} {α M P L A γ σ o ρ τ φ π μ κ : Type}
  (h : OfferCall n len la lr lm ll α M P L A γ σ o ρ τ φ π μ κ)

/-! ## The meaning: two folds over the markets, without pointers -/

def zeros (k : Nat) : ByteArray := ⟨Array.replicate k 0⟩

def recAt (t : Table n) (j : Nat) : Nat := t.first.toNat + j * t.size.toNat
def record (t : Table n) (d : ByteArray) (j : Nat) : ByteArray := d.extract (recAt t j) (recAt t j + t.size.toNat)
def inUse (t : Table n) (d : ByteArray) (j : Nat) : Bool := byteArrayRead d (recAt t j + t.used.toNat) != 0

/-- The first used record with this id. It must hold this key. -/
def find (t : Table n) (d : ByteArray) (id : UInt64) (key : Pubkey) : Except UInt64 (Option Nat) :=
  match (List.range t.count.toNat).find? fun j =>
      inUse t d j && byteArrayReadU64 d (recAt t j + t.id.toNat) == id with
  | none => .ok none
  | some j =>
    if byteArrayReadPubkey d (recAt t j + t.key.toNat) == key then .ok (some j) else .error h.reads.err

/-- The position as it is read: zeros if there is none. -/
def positionAt (t : Table n) (d : ByteArray) (j : Option Nat) : P :=
  h.reads.position.eval (match j with | some j => record t d j | none => zeros t.size.toNat)

def put (d : ByteArray) (at_ : Nat) (ws : LeanSVM.Writes) : ByteArray :=
  applyWordsBytes d (ws.words.map fun p => (p.1 + UInt64.ofNat at_, p.2))

def idOf (e : TrailEntry) : UInt64 := byteArrayReadU64 e.acct.data h.reads.taker.accId.toNat

def legOf (x : Query.Inputs (Fin n)) (i : Nat) : L :=
  h.reads.leg.eval (x.ix.extract (h.reads.legFirst + i * ll) (h.reads.legFirst + i * ll + ll))

def traded (x : Query.Inputs (Fin n)) (i : Nat) : Bool := h.reads.size (h.legOf x i) != 0

/-- The checks on one passed market. -/
def admit (x : Query.Inputs (Fin n)) (e : TrailEntry) : Except UInt64 Unit := do
  if e.dup then .error h.reads.market.errWritable
  (h.reads.market.check (l := len.toNat) none).eval (x.extend e)
  for r in h.reads.backRefs do
    if byteArrayReadPubkey e.acct.data r.1.toNat != x.key r.2 then .error Err.invalidAccountData

/-- What the first pass gives. `offers` is exactly what the quoter is asked, in order. -/
structure Asked (α σ : Type) where
  read : α
  offers : List LeanSVM.Writes
  state : σ

def askOne (x : Query.Inputs (Fin n)) (b : Asked α σ) (p : TrailEntry × Nat) : Except UInt64 (Asked α σ) := do
  let (e, i) := p
  let t := (x.acct h.reads.taker.acc).data
  let m := (x.acct h.reads.maker.acc).data
  let a := h.positionAt h.reads.taker t (← h.find h.reads.taker t (h.idOf e) e.key)
  let c := h.positionAt h.reads.maker m (← h.find h.reads.maker m (h.idOf e) e.key)
  let row := h.reads.row.eval e.acct.data
  let s ← (h.asks.look b.state b.read (h.legOf x i) row a c).eval
  if h.traded x i then
    let offer ← (h.asks.offer s b.read (h.legOf x i) row a c).eval
    return { b with offers := b.offers ++ [h.asks.offerWords offer], state := s }
  else return { b with state := s }

/-- Every used record of the table belongs to one of the passed markets. -/
def covered (x : Query.Inputs (Fin n)) (t : Table n) : Except UInt64 Unit := do
  let d := (x.acct t.acc).data
  let found ← x.rest.mapM fun e => h.find t d (h.idOf e) e.key
  if found.countP Option.isSome != (List.range t.count.toNat).countP (inUse t d) then .error h.reads.err

/-- Everything before the call. -/
def before (x : Query.Inputs (Fin n)) (slot : UInt64) : Except UInt64 (Asked α σ) := do
  if h.reads.max < x.rest.length then .error h.reads.err
  if x.ix.size < h.reads.legFirst + x.rest.length * ll then .error Err.invalidInstructionData
  let a ← (guardedRead h.reads.specs Err.invalidAccountData h.reads.distinct h.reads.read).eval x
  x.rest.forM (h.admit x)
  let ids := x.rest.map h.idOf
  if !(ids.all (· != 0) && Decidable.decide (ids.Pairwise fun a b : UInt64 => a.toNat < b.toNat)) then
    .error h.reads.err
  if h.reads.takerAll then h.covered x h.reads.taker
  if h.reads.makerAll then h.covered x h.reads.maker
  let b ← x.rest.zipIdx.foldlM (h.askOne x) ⟨a, [], h.asks.start a slot⟩
  if maxOffers < b.offers.length then .error h.reads.err
  return b

/-- The data of the call: the head, then one place per offer. -/
def callData (b : Asked α σ) (slot : UInt64) : ByteArray :=
  let empty := zeros (h.asks.headSize + b.offers.length * h.asks.offerSize)
  let headed := put empty 0 (h.asks.head b.read slot (UInt64.ofNat b.offers.length))
  b.offers.zipIdx.foldl (fun d p => put d (h.asks.headSize + p.2 * h.asks.offerSize) p.1) headed

/-- The accounts of the call, as `(key, writable, signer)`. -/
def callAccounts (x : Query.Inputs (Fin n)) : List (Pubkey × Bool × Bool) :=
  h.asks.accounts.map fun a => (x.key a.1, a.2, false)

/-- The tables and the markets written so far, how many answers are used, and the state. -/
structure Done (σ : Type) where
  taker : ByteArray
  maker : ByteArray
  markets : List (Pubkey × ByteArray)
  used : Nat
  state : σ

/-- The record of a position, taking the first free one if there is none. -/
def place (t : Table n) (d : ByteArray) (id : UInt64) (key : Pubkey) : Except UInt64 (Nat × ByteArray) := do
  match ← h.find t d id key with
  | some j => return (j, d)
  | none =>
    match (List.range t.count.toNat).find? fun j => !inUse t d j with
    | none => .error h.reads.err
    | some j =>
      let new := (List.range 4).foldl (fun d k => put d (recAt t j + t.key.toNat)
          (.put (UInt64.ofNat (8 * k)) (byteArrayReadU64 ⟨(pubkeyToBytes key).toArray⟩ (8 * k)) .nil)) d
      let new := put new (recAt t j + t.id.toNat) (.put 0 id .nil)
      return (j, new.set! (recAt t j + t.used.toNat) 1)

def stepOne (x y : Query.Inputs (Fin n)) (g : γ) (d : Done σ) (p : TrailEntry × Nat) :
    Except UInt64 (Done σ) := do
  let (e, i) := p
  if !h.traded x i then return d
  let ans := (y.acct h.asks.answers).data
  let at_ := h.asks.answerFirst + d.used * la
  let answer := h.asks.record.eval (ans.extract at_ (at_ + la))
  let (j, t) ← h.place h.reads.taker d.taker (h.idOf e) e.key
  let (k, m) ← h.place h.reads.maker d.maker (h.idOf e) e.key
  let v ← (h.perAnswer.step d.state g (h.legOf x i) answer (h.perAnswer.row.eval e.acct.data)
    (h.perAnswer.position.eval (record h.reads.taker t j)) (h.perAnswer.position.eval (record h.reads.maker m k))).eval
  return { taker := put t (recAt h.reads.taker j) (h.perAnswer.takerWords v)
           maker := put m (recAt h.reads.maker k) (h.perAnswer.makerWords v)
           markets := d.markets ++ [(e.key, put e.acct.data 0 (h.perAnswer.marketWords v))]
           used := d.used + 1, state := h.perAnswer.next v }

/-- Top up one position and clear it if it is empty. -/
def topOne (u : TopUp lr σ π τ) (maker : Bool) (t : Table n) (d : ByteArray) (s : σ) (id : UInt64) (key : Pubkey) :
    Except UInt64 (ByteArray × σ) := do
  match ← h.find t d id key with
  | none => return (d, s)
  | some j =>
    let v ← (u.compute maker s (u.view.eval (record t d j))).eval
    let d := put d (recAt t j) (u.words v)
    let d := if u.empty v then (List.range t.size.toNat).foldl (fun d k => d.set! (recAt t j + k) 0) d else d
    return (d, u.next v)

def topBoth (u : TopUp lr σ π τ) (x : Query.Inputs (Fin n)) (d : Done σ) (p : TrailEntry × Nat) :
    Except UInt64 (Done σ) := do
  let (e, i) := p
  if !h.traded x i then return d
  let (t, s) ← h.topOne u false h.reads.taker d.taker d.state (h.idOf e) e.key
  let (m, s) ← h.topOne u true h.reads.maker d.maker s (h.idOf e) e.key
  return { d with taker := t, maker := m, state := s }

def sumOf (t : Table n) (d : ByteArray) (off : Nat) : Except UInt64 UInt64 :=
  let v := ((List.range t.count.toNat).map fun j => (byteArrayReadU64 d (recAt t j + off)).toNat).sum
  if v < 2 ^ 64 then .ok (UInt64.ofNat v) else .error Err.arithmeticOverflow

/-- Everything after the call: the new data of every account that is written. `x` is what was read before the call,
`y` what the accounts hold after it. -/
def after (x y : Query.Inputs (Fin n)) (b : Asked α σ) (g : γ) : Except UInt64 (List (Pubkey × ByteArray)) := do
  let tables : Done σ := ⟨(x.acct h.reads.taker.acc).data, (x.acct h.reads.maker.acc).data, [], 0, b.state⟩
  let d ← x.rest.zipIdx.foldlM (h.stepOne x y g) tables
  let d := { d with state := ← (h.atEnd.settle d.state b.read g).eval }
  let d ← match h.atEnd.topUp with
    | none => pure d
    | some u => x.rest.zipIdx.foldlM (h.topBoth u x) d
  let takerSums ← h.atEnd.takerSums.mapM (sumOf h.reads.taker d.taker)
  let makerSums ← h.atEnd.makerSums.mapM (sumOf h.reads.maker d.maker)
  let v ← (h.atEnd.check d.state b.read g takerSums makerSums).eval
  return d.markets ++ [(x.key h.reads.taker.acc, put d.taker 0 (h.atEnd.takerHead v)),
    (x.key h.reads.maker.acc, put d.maker 0 (h.atEnd.makerHead v))]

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
