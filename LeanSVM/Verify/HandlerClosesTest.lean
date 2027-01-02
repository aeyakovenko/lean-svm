import LeanSVM.Verify.Arguments
import LeanSVM.Verify.HandlerCloses
import LeanSVM.Verify.TransactionHandlerTransfer
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Compiler.CertifyDriver

/-!
`Handler.closes` on a handler that takes an amount out of a vault and then closes two records of the program, paying
their lamports to the owner who signs. It compiles and certifies, also in its timed form. As one instruction of a
dispatcher, on concrete accounts it moves the tokens and closes both records. `Handler.ran_closes`, used twice, takes a
successful instruction back to the handler without the closes. The dispatcher itself is not certified here.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.HandlerClosesTest

open LeanSVM LeanSVM.Input LeanSVM.Verify ConstructiveChainAuto TxForward
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.CallRecord
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslGenericEntry

/-- Accounts: the receiver, the vault, its authority, the mint, the token program, the owner and two records. -/
def payOut : SplTransferCall (Fin 8) UInt64 Unit :=
  { tokProg := 4, src := 1, mint := 3, dst := 0, auth := .pda 2 0x746c7576 3 (fun _ => 254), amount := fun a _ => a,
    decimals := fun _ => 6, programs := .classic }

arguments AmountArgs where
  amount : u64

@[inline] def take (now : UInt64) : Handler 2 (Fin 8) 9 UInt64 Unit where
  targets := fun i => if i = 0 then 6 else 7
  specs := [(5, { signer := true, writable := true }), (6, { writable := true, owner := .program, minSize := 8 }),
    (7, { writable := true, owner := .program, minSize := 8 })]
  distinct := [(6, 7)]
  errAlias := Err.invalidAccountData
  read := AmountArgs.arg.amount
  compute := fun _ _ => Pure.pure ()
  fields := fun _ _ _ _ => Writes.put 0 now Writes.nil
  event := fun a slot _ => ⟨7, a, slot, 0, 0⟩
  after := fun a slot b p => if a != 0 then payOut.run a b p else Pure.pure ()

/-- `take`, then both records are closed and their lamports go to the owner. -/
@[inline] def redeem (now : UInt64) : Handler 2 (Fin 8) 9 UInt64 Unit :=
  ((take now).closes 0 5).closes 1 5

def redeemEntry (input : Ptr) : SolanaM Unit := do
  dsl_entry redeem getClockSlot 1 input

def takeEntry (input : Ptr) : SolanaM Unit := do
  dsl_entry take getClockSlot 1 input

def timedEntry (input : Ptr) : SolanaM Unit := do
  dsl_entry (fun now : Handler.ClockNow => redeem now.slot) Handler.getClockNow 1 input

/-- Byte 0 is `redeem`, byte 1 is `take`. -/
def rows : CheckedDispatch.OpcodeRows := [(0, redeemEntry), (1, takeEntry)]

def dispatch : Ptr → SolanaM Unit := CheckedDispatch.dispatchRows rows Err.invalidInstructionData

#eval show Lean.Elab.Command.CommandElabM Unit from do
  for name in [``redeemEntry, ``timedEntry] do
    match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← Lean.getEnv) name with
    | .ok res =>
      if !res.lowerValid || res.heapBytes != 0 then throwError "{name}: {res.lowerValid} {res.heapBytes}"
      IO.println s!"[STRICT-CERT OK] {name}: insns={res.insnCount}"
    | .error err => throwError "{name} does not certify: {err}"

theorem take_safe (now : UInt64) : (take now).toUpdateN.Safe := by
  refine (take now).toVerifiedHandlerN.safe
    (tSpecs := fun _ => { writable := true, owner := .program, minSize := 8 })
    (fun i j ne => ?_) (fun i => ?_) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => ?_)
  · have two : ∀ i j : Fin 2, i ≠ j →
        ((take now).targets i, (take now).targets j) ∈ [((6 : Fin 8), (7 : Fin 8))] ∨
          ((take now).targets j, (take now).targets i) ∈ [((6 : Fin 8), (7 : Fin 8))] := by
      change ∀ i j : Fin 2, i ≠ j →
        ((if i = 0 then (6 : Fin 8) else 7), (if j = 0 then (6 : Fin 8) else 7)) ∈ [((6 : Fin 8), (7 : Fin 8))] ∨
          ((if j = 0 then (6 : Fin 8) else 7), (if i = 0 then (6 : Fin 8) else 7)) ∈ [((6 : Fin 8), (7 : Fin 8))]
      decide
    exact two i j ne
  · have each : ∀ i : Fin 2, (take now).targets i = 6 ∨ (take now).targets i = 7 := by
      change ∀ i : Fin 2, (if i = 0 then (6 : Fin 8) else 7) = 6 ∨ (if i = 0 then (6 : Fin 8) else 7) = 7
      decide
    rcases each i with h | h
    all_goals rw [h]
    · exact List.Mem.tail _ (List.Mem.head _)
    · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  · intro f hf
    simp only [take, Writes.put, Writes.nil, List.mem_singleton] at hf
    subst hf
    change 0 + 8 ≤ 8
    decide

theorem take_bounded (now : UInt64) : (take now).toUpdateN.Bounded := by
  refine (take now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ _ _ => ?_)
  · simp only [take, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    all_goals exact ⟨trivial, trivial⟩
  exact trivial

/-- A successful `redeem` is a successful `take`, with the same calls, then the close of the first record, then the
    close of the second. -/
theorem redeem_is_take {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {calls : List CpiCall} (bounds : AgaveTxBounds c ms sg ix)
    (success : RanCalling (Handler.entry redeem getClockSlot 1) c ms sg ix pid c' calls) :
    ∃ (c₀ c₁ : Chain) (count : 8 ≤ ms.length),
      let x := trailingInputs c ms sg ix pid (VerifiedHandler.prefixIndex 8 count) 8
      RanCalling (Handler.entry take getClockSlot 1) c ms sg ix pid c₀ calls ∧
      Handler.ClosedInto c c₀ c₁ (x.key 6) (x.key 5) ∧ Handler.ClosedInto c c₁ c' (x.key 7) (x.key 5) := by
  obtain ⟨c₁, count, first, second⟩ := Handler.ran_closes (fun now => (take now).closes 0 5) 1 5 (take_safe _)
    (take_bounded _) ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), rfl, rfl⟩
    ⟨_, List.Mem.head _, rfl, rfl⟩ (by change (7 : Fin 8) ≠ 5
                                       decide) bounds success (by decide)
  obtain ⟨c₀, _, start, firstClose⟩ := Handler.ran_closes take 0 5 (take_safe _) (take_bounded _)
    ⟨_, List.Mem.tail _ (List.Mem.head _), rfl, rfl⟩ ⟨_, List.Mem.head _, rfl, rfl⟩
    (by change (6 : Fin 8) ≠ 5
        decide) bounds first (by decide)
  exact ⟨c₀, c₁, count, start, firstClose, second⟩

/-! ### The call succeeds: `Handler.works`, then `Handler.works_closes` -/

/-- The owner who signs writes the slot into a record. -/
@[inline] def stamp (now : UInt64) : Handler 1 (Fin 2) 1 Unit Unit where
  targets := fun _ => 0
  specs := [(1, { signer := true, writable := true }), (0, { writable := true, owner := .program, minSize := 8 })]
  errAlias := Err.invalidAccountData
  read := Pure.pure ()
  compute := fun _ _ => Pure.pure ()
  fields := fun _ _ _ _ => Writes.put 0 now Writes.nil
  event := fun _ slot _ => ⟨8, slot, 0, 0, 0⟩

/-- `stamp`, after which the record is closed and its lamports go to the owner. -/
def wipeEntry (input : Ptr) : SolanaM Unit := dsl_entry (fun now => (stamp now).closes 0 1) getClockSlot 1 input

theorem stamp_safe (now : UInt64) : (stamp now).toUpdateN.Safe := by
  refine (stamp now).toVerifiedHandlerN.safe
    (tSpecs := fun _ => { writable := true, owner := .program, minSize := 8 })
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => List.Mem.tail _ (List.Mem.head _))
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => ?_)
  intro f hf
  simp only [stamp, Writes.put, Writes.nil, List.mem_singleton] at hf
  subst hf
  change 0 + 8 ≤ 8
  decide

theorem stamp_bounded (now : UInt64) : (stamp now).toUpdateN.Bounded := by
  refine (stamp now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ _ _ => ?_)
  · simp only [stamp, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    all_goals exact ⟨trivial, trivial⟩
  exact trivial

/-- What `wipeEntry` asks of a call: two different accounts, as the specs say, whose lamports fit together. -/
structure Allowed {op : UInt8} (d : Attempt wipeEntry op 2) : Prop where
  unique : ((d.metas.take 2).map TxAccMeta.key).Nodup
  sat : ∀ p ∈ (stamp d.c.slot).specs,
    p.2.Sat (trailingInputs d.c d.metas d.sg d.ix d.pid (VerifiedHandler.prefixIndex 2 d.enough) 2) p.1
  room : (d.c.acctOrEmpty (d.key 1)).lamports.toNat + (d.c.acctOrEmpty (d.key 0)).lamports.toNat < 2 ^ 64

/-- An allowed call succeeds, whatever the called programs do. -/
theorem allowed_ok {op : UInt8} (d : Attempt wipeEntry op 2) (allowed : Allowed d) : d.ok := by
  obtain ⟨before, done, _, post, at_, stepped, -, run, rfl, -, agree, -, calls, accepted⟩ :=
    Handler.works (c := d.c) (ms := d.metas) (sg := d.sg) (ix := d.ix) stamp (stamp_safe _) (stamp_bounded _)
    (dupErr := 1) (returns := d.returns)
    ⟨d.pid, Handler.entry stamp getClockSlot 1, fun _ => False, fun _ => False, fun _ => True, fun _ => True⟩
    d.policy d.unlinked rfl (fun _ _ => Or.inl ⟨trivial, not_false⟩) d.fits d.enough allowed.unique d.opcode.1
    (v := ()) (new := ()) allowed.sat (fun _ member => nomatch member) rfl rfl
    (fun s at_ => ⟨s, rfl, at_.synced.1.endAccepted⟩)
  cases stepped
  have funded : ∀ p ∈ [(d.key 0, ((stamp d.c.slot).fields 0 () d.c.slot ()).words)],
      (d.c.acctOrEmpty p.1).lamports ≠ 0 := fun p member => by
    obtain rfl := List.mem_singleton.mp member
    exact (allowed.sat _ (List.Mem.tail _ (List.Mem.head _))).lamports rfl
  have same : ∀ k, ((commitIx d.c d.metas d.sg post).acctOrEmpty k).lamports = (d.c.acctOrEmpty k).lamports :=
    fun k => by
      unfold Chain.acctOrEmpty
      rw [agree]
      exact Handler.Wrote.lamports at_.wrote funded k
  obtain ⟨post', ran', -, accepted', -⟩ := Handler.works_closes stamp 0 1 (stamp_safe _) (stamp_bounded _)
    ⟨_, List.Mem.tail _ (List.Mem.head _), rfl, rfl⟩ ⟨_, List.Mem.head _, rfl, rfl⟩
    (by change (0 : Fin 2) ≠ 1
        decide) d.fits d.policy d.unlinked run d.enough (.inl ⟨calls.trans at_.calls, accepted⟩) (by
      change ((commitIx d.c d.metas d.sg post).acctOrEmpty (d.key 1)).lamports.toNat +
        ((commitIx d.c d.metas d.sg post).acctOrEmpty (d.key 0)).lamports.toNat < 2 ^ 64
      rw [same, same]
      exact allowed.room)
  exact ⟨post', ran', accepted'⟩

/-! ### A concrete run -/

private def programId : Pubkey := ⟨1, 0, 0, 0⟩
private def holder : Pubkey := ⟨21, 0, 0, 0⟩
private def signer : Pubkey := ⟨3, 0, 0, 0⟩
private def mintKey : Pubkey := ⟨4, 0, 0, 0⟩

/-- The address that the program signs for: seeds "vult" and the mint under `programId`, with bump 254. -/
private def authority : Pubkey :=
  ⟨16242679921708619763, 6457702222603756747, 17684989156512526887, 12027092332299844430⟩

private def receiver : Pubkey := ⟨10, 0, 0, 0⟩
private def vault : Pubkey := ⟨11, 0, 0, 0⟩
private def first : Pubkey := ⟨13, 0, 0, 0⟩
private def second : Pubkey := ⟨14, 0, 0, 0⟩

private def account (key owner : Pubkey) (data : List UInt8) (executable : Bool := false) : ChainAcct :=
  { key, owner, lamports := 1, data := ByteArray.mk data.toArray, executable }

private def tokens (owner : Pubkey) (amount : UInt64) : List UInt8 :=
  pubkeyToBytes mintKey ++ pubkeyToBytes owner ++ u64ToLeBytes amount ++ List.replicate 36 0 ++ [1] ++
    List.replicate 56 0

private def mintData : List UInt8 := List.replicate 44 0 ++ [6, 1] ++ List.replicate 36 0

private def holdings : List ChainAcct :=
  [account receiver splTokenProgId (tokens holder 0), account vault splTokenProgId (tokens authority 100),
   account mintKey splTokenProgId mintData, account splTokenProgId ⟨0, 0, 0, 0⟩ [] true,
   account signer ⟨0, 0, 0, 0⟩ [], account first programId (List.replicate 8 0),
   account second programId (List.replicate 8 0)]

private def start : Chain :=
  { slot := 100
    accts := fun k => holdings.find? (·.key == k)
    keysConsistent := fun k a found => by
      have := List.find?_some found
      exact beq_iff_eq.mp this }

private def metas : List TxAccMeta :=
  [⟨receiver, true⟩, ⟨vault, true⟩, ⟨authority, false⟩, ⟨mintKey, false⟩, ⟨splTokenProgId, false⟩, ⟨signer, true⟩,
    ⟨first, true⟩, ⟨second, true⟩]

/-- What a successful run left: the two balances, the owner's lamports, lamports, length and owner of each record,
    and the number of calls. -/
private structure Left where
  vault : UInt64
  receiver : UInt64
  signer : UInt64
  records : List (UInt64 × Nat × Pubkey)
  calls : Nat
  deriving DecidableEq

private def ran (op : UInt8) (amount : UInt64) : Option Left :=
  let data := ByteArray.mk (op :: u64ToLeBytes amount).toArray
  let before : SvmState :=
    { serializeTxWithCpi start metas [signer] data programId defaultCpiHandler with
      linkedCalleeProgs := [], cpiReturnDataHandler := fun _ _ => none }
  match dispatch ACC_MEM_LO before with
  | .ok _ post =>
    let c := commitIx start metas [signer] post
    let record := fun k => let a := c.acctOrEmpty k
      (a.lamports, a.data.size, a.owner)
    some ⟨byteArrayReadU64 (c.acctOrEmpty vault).data 64, byteArrayReadU64 (c.acctOrEmpty receiver).data 64,
      (c.acctOrEmpty signer).lamports, [record first, record second], post.cpiCalls.length⟩
  | .err _ _ => none

/-- `redeem` of 40: the tokens move by one call, both records are empty and belong to the System program, and the
    owner has their lamports. -/
private theorem redeems : ran 0 40 = some ⟨60, 40, 3, [(0, 0, ⟨0, 0, 0, 0⟩), (0, 0, ⟨0, 0, 0, 0⟩)], 1⟩ := by
  decide +kernel

/-- `take` of 40 moves the tokens and leaves the records. -/
private theorem takes : ran 1 40 = some ⟨60, 40, 1, [(1, 8, programId), (1, 8, programId)], 1⟩ := by
  decide +kernel

/-- More than the vault holds: the instruction fails, so nothing is closed. -/
private theorem overdraw_fails : ran 0 101 = none := by
  decide +kernel

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.HandlerClosesTest."

end LeanSVM.Verify.HandlerClosesTest
