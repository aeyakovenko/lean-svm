import LeanSVM.Verify.TransactionHandlerWorks
import LeanSVM.Verify.OfferCallRun
import LeanSVM.Verify.OfferCallTable
import LeanSVM.Verify.PassedWalkMem

/-!
# What it means that the machine represents the model (for the parts of the proof about `OfferCall`)

The parts compare a compiled piece with a model piece. `Matches`: they succeed together, with results that are
related, or fail together. Error codes are not compared. `Rep` and `AskRep`: the memory holds the model state.
`Fits`: what an instance must satisfy, all of it about constants.
-/
set_option autoImplicit false
namespace LeanSVM.Verify.OfferCall.Rep
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.PassedWalk (Window Table)
open LeanSVM.Verify.OfferCall.OfferCall
open LeanSVM.Verify.Handler (wordStores_run)

/-! ## Succeeding and failing together -/

/-- The compiled result `r` and the model `m`: both succeed and `R` relates them, or both fail. -/
def Matches {α β : Type} (r : SvmStep α) (m : Except UInt64 β) (R : β → α → SvmState → Prop) : Prop :=
  match m with
  | .ok b => ∃ v s, r = .ok v s ∧ R b v s
  | .error _ => ∃ code s, r = .err code s

/-- A weaker statement about the success. -/
theorem Matches.weaken {α β : Type} {r : SvmStep α} {m : Except UInt64 β} {R R' : β → α → SvmState → Prop}
    (matched : Matches r m R) (weaker : ∀ b v s, R b v s → R' b v s) : Matches r m R' := by
  cases m with
  | error => exact matched
  | ok b =>
    obtain ⟨v, s, ran, holds⟩ := matched
    exact ⟨v, s, ran, weaker _ _ _ holds⟩

/-- Two pieces after each other. -/
theorem Matches.bind {α α' β β' : Type} {x : SolanaM α} {f : α → SolanaM α'} {m : Except UInt64 β}
    {g : β → Except UInt64 β'} {R : β → α → SvmState → Prop} {R' : β' → α' → SvmState → Prop} {s : SvmState}
    (first : Matches (x s) m R) (next : ∀ b v s', m = .ok b → R b v s' → Matches (f v s') (g b) R') :
    Matches ((x >>= f) s) (m >>= g) R' := by
  cases m with
  | error e =>
    obtain ⟨code, s', hx⟩ := first
    exact ⟨code, s', by simp only [Bind.bind, SolanaM.bind, hx]⟩
  | ok b =>
    obtain ⟨v, s', hx, hr⟩ := first
    have h := next b v s' rfl hr
    have e : (x >>= f) s = f v s' := by simp only [Bind.bind, SolanaM.bind, hx]
    rw [e]
    exact h

variable {n : Nat} {len : UInt64} {la lr lm ll : Nat} {α M P L A γ σ o ρ τ φ π μ κ : Type}
  [InMemory α] [InMemory σ] [InMemory γ]
  (h : OfferCall n len la lr lm ll α M P L A γ σ o ρ τ φ π μ κ)

/-! ## What an instance must satisfy -/

/-- All writes lie in the first `size` bytes. -/
def Inside (ws : LeanSVM.Writes) (size : Nat) : Prop := ∀ p ∈ ws.words, p.1.toNat + 8 ≤ size

/-- No write touches the 8 bytes at `at_`. -/
def Spares (ws : LeanSVM.Writes) (at_ : Nat) : Prop := ∀ p ∈ ws.words, p.1.toNat + 8 ≤ at_ ∨ at_ + 8 ≤ p.1.toNat

structure TableFits (t : Table n) : Prop where
  shape : Shape t
  size : lr = t.size.toNat ∧ t.size.toNat % 8 = 0
  account : ∃ s, (t.acc, s) ∈ h.reads.specs ∧ s.writable = true ∧ s.owner = .program ∧
    t.first.toNat + t.count.toNat * t.size.toNat ≤ s.minSize.toNat

/-- About constants only, so an instance proves it once. `room` is what `work` of `stepBody` may write. -/
structure Fits (room : Nat) : Prop where
  read : InMemory.bytes α ≤ 96
  state : InMemory.bytes σ ≤ 96
  answer : InMemory.bytes γ ≤ 96
  backRefs : h.reads.backRefs.length ≤ 4
  most : h.reads.max ≤ 16
  -- the length check on the legs does not wrap
  legs : h.reads.legFirst + 16 * ll < 2 ^ 64
  -- what the ask loop can check of a passed market
  signer : h.reads.market.signer = false
  magic : h.reads.market.magic = none
  tag : ∀ off v, h.reads.market.tag = some (off, v) → off.toNat + 4 ≤ h.reads.market.minSize.toNat
  refsIn : ∀ r ∈ h.reads.backRefs, r.1.toNat + 32 ≤ h.reads.market.minSize.toNat
  stack : stackSize h + room ≤ 4096
  -- `work` of `askBody` may write one offer past the last place, before the count is checked
  spare : h.asks.offerSize ≤ lr + room
  taker : TableFits h h.reads.taker
  maker : TableFits h h.reads.maker
  -- without an answer record (`la = 0`) the answer account is not used
  tables : h.reads.taker.acc ≠ h.reads.maker.acc ∧
    (0 < la → h.reads.taker.acc ≠ h.asks.answers ∧ h.reads.maker.acc ≠ h.asks.answers)
  -- the quoter cannot write a table
  notPassed : ∀ a ∈ h.asks.accounts, a.2 = true → a.1 ≠ h.reads.taker.acc ∧ a.1 ≠ h.reads.maker.acc
  market : h.reads.market.writable = true ∧ h.reads.market.owner = .program ∧ lm ≤ h.reads.market.minSize.toNat ∧
    h.reads.taker.accId.toNat + 8 ≤ h.reads.market.minSize.toNat
  listed : (h.asks.accounts.map Prod.fst).Nodup
  answerBounded : ∀ a (y : Query.Inputs (Fin n)), len.toNat ≤ y.ix.size →
    (guardedRead h.asks.answerSpecs Err.invalidAccountData [] (h.asks.answer a)).bounded y
  offer : ∀ v, Inside (h.asks.offerWords v) h.asks.offerSize
  head : ∀ a slot count, Inside (h.asks.head a slot count) h.asks.headSize
  -- the step writes inside the records, and in the market never the id
  marketWords : ∀ v, Inside (h.perAnswer.marketWords v) h.reads.market.minSize.toNat ∧
    Spares (h.perAnswer.marketWords v) h.reads.taker.accId.toNat
  takerWords : ∀ v, Inside (h.perAnswer.takerWords v) h.reads.taker.size.toNat
  makerWords : ∀ v, Inside (h.perAnswer.makerWords v) h.reads.maker.size.toNat
  topWords : ∀ u, h.atEnd.topUp = some u →
    ∀ v, Inside (u.words v) h.reads.taker.size.toNat ∧ Inside (u.words v) h.reads.maker.size.toNat
  takerSums : ∀ off ∈ h.atEnd.takerSums, off + 8 ≤ h.reads.taker.size.toNat
  makerSums : ∀ off ∈ h.atEnd.makerSums, off + 8 ≤ h.reads.maker.size.toNat
  takerHead : ∀ v, Inside (h.atEnd.takerHead v) h.reads.taker.first.toNat
  makerHead : ∀ v, Inside (h.atEnd.makerHead v) h.reads.maker.first.toNat

/-! ## Where things are -/

section
variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- What stays put during one run: the slots, what was read before the call, and the pointers `main` computes.
The declared accounts are the first `n` of the transaction, the passed ones follow. -/
structure Ctx (n : Nat) (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey) where
  b : TxSlotBundle c ms sg ix pid ms.length
  x : Query.Inputs (Fin n)
  run : Ptr
  pidPtr : Ptr
  ixPtr : Ptr
  enough : n + x.rest.length = ms.length

/-- The context of a run whose frame is at `run`. The declared accounts are the first `n` of the transaction. -/
abbrev ctx (bounds : AgaveTxBounds c ms sg ix) (pid : Pubkey) (count : n ≤ ms.length) (run : Ptr) :
    Ctx n c ms sg ix pid where
  b := canonical bounds pid
  x := trailingInputs c ms sg ix pid (prefixIndex n count) n
  run := run
  pidPtr := (trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count) n).pid
  ixPtr := (trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count) n).ix.ptr
  enough := by
    simp only [trailingInputs, trailingEntries, List.length_map, List.length_drop, List.length_finRange]
    omega

variable (C : Ctx n c ms sg ix pid)

/-- Declared account `a`. -/
def Ctx.decl (a : Fin n) : Fin ms.length := ⟨a.val, by
    have := C.enough
    have := a.isLt
    omega⟩

/-- Passed account number `p`. -/
def Ctx.passed (p : Nat) (lt : p < C.x.rest.length) : Fin ms.length := ⟨n + p, by
    have := C.enough
    omega⟩

def Ctx.table (t : Table n) : Ptr := C.b.dataPtr (C.decl t.acc) + t.first

/-- The account at `j` is there, not a duplicate, and holds `d`. -/
def Holds (s : SvmState) (j : Fin ms.length) (d : ByteArray) : Prop :=
  C.b.nonDup j = true ∧ Window s (C.b.dataPtr j) d

/-- What the checks before the loops establish and no memory is needed for. -/
structure Static : Prop where
  -- the slots are those of the transaction, and the passed accounts are all after the first `n`
  canonical : ∃ bounds : AgaveTxBounds c ms sg ix, C.b = HandlerContract.canonical bounds pid
  rest : C.x.rest = trailingEntries c ms sg n
  declFull : ∀ a : Fin n, C.b.nonDup (C.decl a) = true
  declAcct : ∀ a : Fin n, C.x.acct a = C.b.acct (C.decl a)
  takerRoom : OfferCall.Inside h.reads.taker (C.x.acct h.reads.taker.acc).data
  makerRoom : OfferCall.Inside h.reads.maker (C.x.acct h.reads.maker.acc).data
  -- the instruction data and the program id lie above the stack, outside all account data
  ixClear : ∀ x, inSpanNat C.ixPtr C.x.ix.size x → STACK_MEM_HI.toNat ≤ x.toNat ∧ ¬ PassedWalk.DataRegion C.b x
  pidClear : ∀ x, inSpanNat C.pidPtr 32 x → STACK_MEM_HI.toNat ≤ x.toNat ∧ ¬ PassedWalk.DataRegion C.b x
  pidFit : C.pidPtr.toNat + 32 < 2 ^ 64
  ixFit : C.ixPtr.toNat + C.x.ix.size < 2 ^ 64
  ixHigh : STACK_MEM_HI.toNat ≤ C.ixPtr.toNat
  pidHigh : STACK_MEM_HI.toNat ≤ C.pidPtr.toNat
  -- both are input addresses, and the input goes on past them
  ixLow : 0x400000000 ≤ C.ixPtr.toNat
  ixEnd : C.ixPtr.toNat + C.x.ix.size + 32 < 2 ^ 64
  pidLow : 0x400000000 ≤ C.pidPtr.toNat

/-! ## The address checks pass -/

theorem inputAddr_cases (p room : UInt64) (s : SvmState) :
    inputAddr p room s = .ok p s ∨ ∃ code, inputAddr p room s = .err code s := by
  unfold inputAddr SolanaM.require
  by_cases h1 : p >= 0x400000000
  · by_cases h2 : p < 0 - room
    · rw [ite_eq_left (decide_eq_true h1), ite_eq_left (decide_eq_true h2)]
      exact .inl rfl
    · rw [ite_eq_left (decide_eq_true h1), ite_eq_right (by simpa using h2)]
      exact .inr ⟨_, rfl⟩
  · rw [ite_eq_right (by simpa using h1)]
    exact .inr ⟨_, rfl⟩

/-- A record of an account and the data it holds end far below `2 ^ 64`. -/
theorem slot_room {j : Fin ms.length} (full : C.b.nonDup j = true) :
    0x400000000 ≤ (C.b.slotPtr j).toNat ∧
      (C.b.slotPtr j).toNat + 88 + (C.b.acct j).data.size + 10240 + 32 < 2 ^ 64 := by
  refine ⟨(C.b.slot_info full).1, ?_⟩
  have apart := C.b.disj_progId full
  have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  omega

/-- The address of an account's key. -/
theorem key_in {j : Fin ms.length} (full : C.b.nonDup j = true) :
    0x400000000 ≤ (AccountView.keyPtr (C.b.slotPtr j)).toNat ∧
      (AccountView.keyPtr (C.b.slotPtr j)).toNat + 32 < 2 ^ 64 := by
  obtain ⟨low, high⟩ := slot_room C full
  have at_ : (AccountView.keyPtr (C.b.slotPtr j)).toNat = (C.b.slotPtr j).toNat + 8 :=
    u64_add_toNat_noWrap (show (C.b.slotPtr j.val).toNat + 8 < 2 ^ 64 by omega)
  omega

theorem slot_check {j : Fin ms.length} (full : C.b.nonDup j = true) (m : UInt64)
    (le : m.toNat ≤ (C.b.acct j).data.size) (s : SvmState) :
    inputAddr (C.b.slotPtr j) (88 + m) s = .ok (C.b.slotPtr j) s := by
  obtain ⟨low, high⟩ := slot_room C full
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have room : (88 + m).toNat = 88 + m.toNat := by
    rw [UInt64.toNat_add, h88]
    exact Nat.mod_eq_of_lt (by omega)
  exact inputAddr_ok low (by omega) (by omega) s

theorem data_check {j : Fin ms.length} (full : C.b.nonDup j = true) (m : UInt64) (some_ : 0 < m.toNat)
    (le : m.toNat ≤ (C.b.acct j).data.size) (s : SvmState) :
    inputAddr (AccountView.dataPtr (C.b.slotPtr j)) m s = .ok (AccountView.dataPtr (C.b.slotPtr j)) s := by
  obtain ⟨low, high⟩ := slot_room C full
  have at_ : (AccountView.dataPtr (C.b.slotPtr j)).toNat = (C.b.slotPtr j).toNat + 88 :=
    u64_add_toNat_noWrap (show (C.b.slotPtr j.val).toNat + 88 < 2 ^ 64 by omega)
  exact inputAddr_ok (by omega) some_ (by omega) s

/-- A part of an account's data, also of one that grew. -/
theorem part_check {j : Fin ms.length} (full : C.b.nonDup j = true) (off k : Nat)
    (le : off + k ≤ (C.b.acct j).data.size + ABI.maxPermittedDataIncrease.toNat) (s : SvmState) :
    inputAddr (C.b.dataPtr j + UInt64.ofNat off) (UInt64.ofNat k + 1) s =
      .ok (C.b.dataPtr j + UInt64.ofNat off) s := by
  obtain ⟨low, high⟩ := slot_room C full
  have ten : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have data : (C.b.dataPtr j).toNat = (C.b.slotPtr j).toNat + 88 :=
    u64_add_toNat_noWrap (show (C.b.slotPtr j.val).toNat + 88 < 2 ^ 64 by omega)
  have at_ : (C.b.dataPtr j + UInt64.ofNat off).toNat = (C.b.dataPtr j).toNat + off :=
    u64_add_ofNat_toNat_noWrap (by omega)
  have room : (UInt64.ofNat k + 1).toNat = k + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (show k < 2 ^ 64 by omega)]
    exact Nat.mod_eq_of_lt (show k + 1 < 2 ^ 64 by omega)
  exact inputAddr_ok (by omega) (by omega) (by omega) s

/-- A part of the instruction data. -/
theorem ix_check (static : Static h C) (off k : Nat) (le : off + k ≤ C.x.ix.size) (s : SvmState) :
    inputAddr (C.ixPtr + UInt64.ofNat off) (UInt64.ofNat k + 1) s = .ok (C.ixPtr + UInt64.ofNat off) s := by
  have low := static.ixLow
  have high := static.ixEnd
  have at_ : (C.ixPtr + UInt64.ofNat off).toNat = C.ixPtr.toNat + off := u64_add_ofNat_toNat_noWrap (by omega)
  have room : (UInt64.ofNat k + 1).toNat = k + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (show k < 2 ^ 64 by omega)]
    exact Nat.mod_eq_of_lt (show k + 1 < 2 ^ 64 by omega)
  exact inputAddr_ok (by omega) (by omega) (by omega) s

theorem pid_check (static : Static h C) (s : SvmState) : inputAddr C.pidPtr 32 s = .ok C.pidPtr s :=
  inputAddr_ok (p := C.pidPtr) (room := 32) static.pidLow (by decide) static.pidFit s

/-- Facts that no piece between the set-up and the end changes. -/
structure Fixed (room : Nat) (s : SvmState) : Prop where
  onStack : C.run.toNat + stackSize h + room ≤ STACK_MEM_HI.toNat
  -- the passed accounts, as `x` says
  passed : ∀ p (lt : p < C.x.rest.length), C.x.rest[p].key = C.b.key (C.passed p lt) ∧
    (C.x.rest[p].dup = false → C.b.nonDup (C.passed p lt) = true ∧
      C.x.rest[p].acct = C.b.acct (C.passed p lt))
  keys : ∀ p (lt : p < C.x.rest.length), C.x.rest[p].dup = false →
    readPubkey s (AccountView.keyPtr (C.b.slotPtr (n + p))) = C.x.rest[p].key
  -- what a turn of a loop reads of an account's record
  mark : ∀ p (lt : p < C.x.rest.length) err, AccountView.requireNonDup (C.b.slotPtr (n + p)) err s =
    if C.x.rest[p].dup then .err err s else .ok () s
  next : ∀ p, p < C.x.rest.length → AccountView.nextCursor (C.b.slotPtr (n + p)) s = .ok (C.b.slotPtr (n + p + 1)) s
  -- the frame words that the set-up writes
  pidWord : s.readU64 (C.run + 0) = C.pidPtr
  answers : s.readU64 (C.run + 8) = C.b.dataPtr (C.decl h.asks.answers)
  count : s.readU64 (C.run + 16) = UInt64.ofNat C.x.rest.length
  ixWord : s.readU64 (C.run + 40) = C.ixPtr
  pointers : ∀ j (lt : j < h.reads.backRefs.length),
    s.readU64 (C.run + UInt64.ofNat (64 + 8 * j)) = AccountView.keyPtr (C.b.slotPtr (C.decl h.reads.backRefs[j].2))
  declKeys : ∀ a : Fin n, readPubkey s (AccountView.keyPtr (C.b.slotPtr (C.decl a))) = C.x.key a
  zero : readByteArray s (C.run + UInt64.ofNat (zeroAt h)) lr = zeros lr
  static : Static h C
  -- outside the accounts' data
  ix : Window s C.ixPtr C.x.ix
  pid : readPubkey s C.pidPtr = C.x.pid
  ixRoom : h.reads.legFirst + C.x.rest.length * ll ≤ C.x.ix.size

omit [InMemory α] [InMemory σ] [InMemory γ] in
/-- The keys that `pointers` point at. -/
theorem Fixed.refs {room : Nat} {s : SvmState} (f : Fixed h C room s) (j : Nat) (lt : j < h.reads.backRefs.length) :
    readPubkey s (s.readU64 (C.run + UInt64.ofNat (64 + 8 * j))) = C.x.key h.reads.backRefs[j].2 := by
  rw [f.pointers j lt]
  exact f.declKeys _

/-- The places of the offers: those written hold their words, the others are still zero. -/
def Offers (s : SvmState) (offers : List LeanSVM.Writes) : Prop :=
  ∀ j, j < maxOffers →
    readByteArray s (C.run + UInt64.ofNat (384 + h.asks.headSize + j * h.asks.offerSize)) h.asks.offerSize =
      match offers[j]? with
      | some w => put (zeros h.asks.offerSize) 0 w
      | none => zeros h.asks.offerSize

/-- `s` differs from `base` in memory only, and there only on the stack and in the data of the two tables and the
passed markets. -/
structure Only (base s : SvmState) : Prop where
  same : s = { base with mem := s.mem }
  mem : ∀ y : Ptr, STACK_MEM_HI.toNat ≤ y.toNat →
    (∀ j : Fin ms.length, (j = C.decl h.reads.taker.acc ∨ j = C.decl h.reads.maker.acc ∨ n ≤ j.val) →
      y.toNat < (C.b.dataPtr j).toNat ∨ (C.b.dataPtr j).toNat + (C.b.acct j).data.size ≤ y.toNat) →
    s.mem y = base.mem y

/-! ## The first pass (parts A and B): nothing in the accounts is written -/

/-- The model of the first pass, market by market: the state so far, the last id, and how many records were found.
`before` does the same checks in another order. They succeed together. -/
structure Ask (α σ : Type) where
  asked : Asked α σ
  lastId : UInt64
  foundT : Nat
  foundM : Nat

structure AskRep (room : Nat) (base s : SvmState) (a : Ask α σ) : Prop where
  fixed : Fixed h C room s
  lastId : s.readU64 (C.run + 24) = a.lastId
  used : s.readU64 (C.run + 32) = UInt64.ofNat a.asked.offers.length
  few : a.asked.offers.length ≤ maxOffers
  placed : ∀ w ∈ a.asked.offers, Inside w h.asks.offerSize
  foundT : s.readU64 (C.run + 48) = UInt64.ofNat a.foundT
  foundM : s.readU64 (C.run + 56) = UInt64.ofNat a.foundM
  read : InMemory.read s (C.run + 96) = a.asked.read
  state : InMemory.read s (C.run + 192) = a.asked.state
  offers : Offers h C s a.asked.offers
  head : readByteArray s (C.run + 384) h.asks.headSize = zeros h.asks.headSize
  markets : ∀ p (lt : p < C.x.rest.length), C.x.rest[p].dup = false →
    Holds C s (C.passed p lt) C.x.rest[p].acct.data
  records : ∀ p (lt : p < C.x.rest.length), C.x.rest[p].dup = false →
    ReadsAs s (C.b.slotPtr (n + p)) C.x.rest[p]
  taker : Holds C s (C.decl h.reads.taker.acc) (C.x.acct h.reads.taker.acc).data
  maker : Holds C s (C.decl h.reads.maker.acc) (C.x.acct h.reads.maker.acc).data
  only : Only h C base s

/-! ## After the call (parts D, E, F)

`base` is the state as the call left it, `y` what the accounts hold then. -/

/-- A market holds what the steps so far wrote for it, else what it held before. -/
def marketNow (d : Done σ) (e : TrailEntry) : ByteArray := (d.markets.lookup e.key).getD e.acct.data

structure Rep (room : Nat) (y : Query.Inputs (Fin n)) (base s : SvmState) (a : α) (g : γ) (d : Done σ) :
    Prop where
  fixed : Fixed h C room s
  -- what the ask loop has checked: no passed account is a repeat or listed twice, all are large enough
  full : ∀ p (lt : p < C.x.rest.length), C.x.rest[p].dup = false
  nodup : (C.x.rest.map (·.key)).Nodup
  sized : ∀ e ∈ C.x.rest, h.reads.market.minSize.toNat ≤ e.acct.data.size
  -- the quoter grew the answer account no further than the runtime allows
  answerGrown : (y.acct h.asks.answers).data.size ≤
    (C.b.acct (C.decl h.asks.answers)).data.size + ABI.maxPermittedDataIncrease.toNat
  used : s.readU64 (C.run + 32) = UInt64.ofNat d.used
  few : d.used ≤ maxOffers
  read : InMemory.read s (C.run + 96) = a
  state : InMemory.read s (C.run + 192) = d.state
  answer : InMemory.read s (C.run + 288) = g
  taker : Holds C s (C.decl h.reads.taker.acc) d.taker
  maker : Holds C s (C.decl h.reads.maker.acc) d.maker
  sizes : d.taker.size = (C.x.acct h.reads.taker.acc).data.size ∧
    d.maker.size = (C.x.acct h.reads.maker.acc).data.size
  markets : ∀ p (lt : p < C.x.rest.length), C.x.rest[p].dup = false →
    Holds C s (C.passed p lt) (marketNow d C.x.rest[p])
  -- what a market holds now keeps its size and its id
  kept : ∀ e ∈ C.x.rest, (marketNow d e).size = e.acct.data.size ∧
    byteArrayReadU64 (marketNow d e) h.reads.taker.accId.toNat = h.idOf e
  records : 0 < la → Window s (C.b.dataPtr (C.decl h.asks.answers)) (y.acct h.asks.answers).data
  only : Only h C base s

end

/-- A loop of `main`: `body` once per passed account, from number `i`, as long as `i < count` (at `run + 16`). -/
def Loop (body loop : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → SolanaM Unit) : Prop :=
  ∀ acc firstT firstM run i, loop acc firstT firstM run i =
    if i ≥ 16 then Pure.pure () else do
      if i ≥ (← loadU64 run 16) then return ()
      body acc firstT firstM run i
      loop (← AccountView.nextCursor acc) firstT firstM run (i + 1)

theorem emit_run (ws : LeanSVM.Writes) (p : Ptr) (s : SvmState) :
    ws.emit p (pure ()) s = .ok () (Contract.writeWords p s ws.words) := by
  rw [ws.valid, wordStores_run]
  rfl

/-- What a step with the result `v` leaves in memory. -/
def written (v : ρ) (data rt rm run : Ptr) : SolanaM Unit := do
  (h.perAnswer.marketWords v).emit data (pure ())
  (h.perAnswer.takerWords v).emit rt (pure ())
  (h.perAnswer.makerWords v).emit rm (pure ())
  InMemory.store (run + 192) (h.perAnswer.next v)

/-- `l` bytes at `p` lie above the stack. -/
def Above (p : Ptr) (l : Nat) : Prop := STACK_MEM_HI.toNat ≤ p.toNat ∧ p.toNat + l < 2 ^ 64

/-- `work` of `stepBody` succeeds exactly if `perAnswer.step` does on what the views read, and then it has written what
the step says, after changing at most its `room` bytes behind the frame. All that it reads besides the frame lies above
the stack, so writing the room leaves it. -/
def Works (room : Nat) (work : Ptr → Ptr → Ptr → Ptr → Ptr → Ptr → Ptr → SolanaM Unit) : Prop :=
  ∀ (run legPtr answerPtr data rt rm : Ptr) (s : SvmState) (st : σ) (g : γ) (leg : L) (answer : A) (row : μ)
    (p q : κ),
    run.toNat + stackSize h + room ≤ STACK_MEM_HI.toNat →
    Above legPtr ll → Above answerPtr la → Above data h.reads.market.minSize.toNat → Above rt lr → Above rm lr →
    h.reads.leg.run legPtr s = .ok leg s → h.asks.record.run answerPtr s = .ok answer s →
    h.perAnswer.row.run data s = .ok row s →
    h.perAnswer.position.run rt s = .ok p s → h.perAnswer.position.run rm s = .ok q s →
    InMemory.load (α := γ) (run + 288) s = .ok g s → InMemory.load (α := σ) (run + 192) s = .ok st s →
    let buf := run + UInt64.ofNat (stackSize h)
    Matches (work buf run legPtr answerPtr data rt rm s) (h.perAnswer.step st g leg answer row p q).eval
      fun v _ s' => ∃ s0, s0 = { s with mem := s0.mem } ∧
        (∀ x : Ptr, x.toNat < buf.toNat ∨ buf.toNat + room ≤ x.toNat → s0.mem x = s.mem x) ∧
        written h v data rt rm run s0 = .ok () s'

omit [InMemory α] in
/-- A step that works in `room` bytes works with more. -/
theorem Works.mono {room room' : Nat} {work : Ptr → Ptr → Ptr → Ptr → Ptr → Ptr → Ptr → SolanaM Unit}
    (small : room ≤ room') (works : Works h room work) : Works h room' work := by
  intro run legPtr answerPtr data rt rm s st g leg answer row p q fits h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 buf
  have inner := works run legPtr answerPtr data rt rm s st g leg answer row p q (by omega) h1 h2 h3 h4 h5 h6 h7 h8
    h9 h10 h11 h12
  refine Matches.weaken inner ?_
  rintro _ _ _ ⟨s0, same, frame, written⟩
  exact ⟨s0, same, fun x out => frame x (out.imp id (Nat.le_trans (Nat.add_le_add_left small _))), written⟩

omit [InMemory α] in
/-- A step that is computed in the loop body itself needs nothing more. -/
theorem inPlace_works : Works h 0 (inPlace h) := by
  intro run legPtr answerPtr data rt rm s st g leg answer row p q _ _ _ _ _ _ hleg hanswer hrow hp hq hg hst buf
  have done : ∀ {β : Type} {m : SolanaM β} {b : β} {f : β → SolanaM Unit}, m s = .ok b s → (m >>= f) s = f b s :=
    fun first => CheckedDispatch.bind_ok first
  unfold inPlace
  rw [done hleg, done hanswer, done hrow, done hp, done hq, done hg, done hst]
  cases step : (h.perAnswer.step st g leg answer row p q).eval with
  | error code =>
    have fails : (h.perAnswer.step st g leg answer row p q).run s = .err code s := (Scalar.run_err_iff ..).mpr step
    exact ⟨code, s, by simp only [Bind.bind, SolanaM.bind, fails]⟩
  | ok v =>
    have runs : (h.perAnswer.step st g leg answer row p q).run s = .ok v s := (Scalar.run_ok_iff ..).mpr step
    rw [done runs]
    have after : written h v data rt rm run s = .ok () (InMemory.write
        (Contract.writeWords rm (Contract.writeWords rt (Contract.writeWords data s
          (h.perAnswer.marketWords v).words) (h.perAnswer.takerWords v).words) (h.perAnswer.makerWords v).words)
        (run + 192) (h.perAnswer.next v)) := by
      unfold written
      rw [CheckedDispatch.bind_ok (emit_run _ _ _), CheckedDispatch.bind_ok (emit_run _ _ _),
        CheckedDispatch.bind_ok (emit_run _ _ _), InMemory.store_eq]
    exact ⟨(), _, after, s, rfl, fun _ _ => rfl, after⟩

section
variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  (C : Ctx n c ms sg ix pid)

/-- One market: the checks on it, its id, then `askOne`. -/
def askStep (a : Ask α σ) (p : TrailEntry × Nat) : Except UInt64 (Ask α σ) := do
  h.admit C.x p.1
  if !(Decidable.decide (a.lastId.toNat < (h.idOf p.1).toNat)) then .error h.reads.err
  let asked ← h.askOne C.x a.asked p
  if maxOffers < asked.offers.length then .error h.reads.err
  let found (t : Table n) : Nat :=
    match h.find t (C.x.acct t.acc).data (h.idOf p.1) p.1.key with
    | .ok (some _) => 1
    | _ => 0
  return ⟨asked, h.idOf p.1, a.foundT + found h.reads.taker, a.foundM + found h.reads.maker⟩

/-- The end of `after`: what it does with the tables after the top-ups. -/
def finishModel (a : α) (g : γ) (d : Done σ) : Except UInt64 (ByteArray × ByteArray) := do
  let takerSums ← h.atEnd.takerSums.mapM (sumOf h.reads.taker d.taker)
  let makerSums ← h.atEnd.makerSums.mapM (sumOf h.reads.maker d.maker)
  let v ← (h.atEnd.check d.state a g takerSums makerSums).eval
  return (put d.taker 0 (h.atEnd.takerHead v), put d.maker 0 (h.atEnd.makerHead v))

end
end LeanSVM.Verify.OfferCall.Rep
