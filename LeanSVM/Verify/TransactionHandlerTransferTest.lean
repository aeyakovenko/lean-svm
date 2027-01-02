import LeanSVM.Verify.Arguments
import LeanSVM.Verify.TransactionHandlerWorks
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Compiler.CertifyDriver

/-!
`Handler.ran_transfer` on a handler that writes the slot into a record and takes an amount out of a vault, signed by the
vault's address. With the amount zero it only writes. The entry compiles and certifies, and on concrete accounts it
succeeds and moves the tokens: by running it, and by `Handler.works_transfer`, which needs no run.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.TransactionHandlerTransferTest

open LeanSVM LeanSVM.Verify ConstructiveChainAuto TxForward
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.CallRecord
open LeanSVM.Verify.VerifiedHandler (prefixIndex)
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslGenericEntry

/-- Accounts: the receiver, the vault, its authority, the mint, the token program, the owner and the record. -/
def payOut : SplTransferCall (Fin 7) UInt64 Unit :=
  { tokProg := 4, src := 1, mint := 3, dst := 0, auth := .pda 2 0x746c7576 3 (fun _ => 254), amount := fun a _ => a,
    decimals := fun _ => 6, programs := .classic }

arguments AmountArgs where
  amount : u64

@[inline] def take (now : UInt64) : Handler 1 (Fin 7) 9 UInt64 Unit where
  targets := fun _ => 6
  specs := [(5, { signer := true }), (6, { writable := true, owner := .program, minSize := 8 })]
  errAlias := Err.invalidAccountData
  read := AmountArgs.arg.amount
  compute := fun _ _ => Pure.pure ()
  fields := fun _ _ _ _ => Writes.put 0 now Writes.nil
  event := fun a slot _ => ⟨7, a, slot, 0, 0⟩
  after := fun a slot b p => if a != 0 then payOut.run a b p else Pure.pure ()

def takeEntry (input : Ptr) : SolanaM Unit := do
  dsl_entry take getClockSlot 1 input

#eval show Lean.Elab.Command.CommandElabM Unit from do
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← Lean.getEnv) ``takeEntry with
  | .ok res =>
    if !res.lowerValid || res.heapBytes != 0 then throwError "takeEntry: {res.lowerValid} {res.heapBytes}"
    IO.println s!"[STRICT-CERT OK] takeEntry: insns={res.insnCount}"
  | .error err => throwError "takeEntry does not certify: {err}"

theorem takeEntry_eq : takeEntry = Handler.entry take getClockSlot 1 := rfl

theorem take_safe (now : UInt64) : (take now).toUpdateN.Safe := by
  refine (take now).toVerifiedHandlerN.safe
    (tSpecs := fun _ => { writable := true, owner := .program, minSize := 8 })
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => List.Mem.tail _ (List.Mem.head _))
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => ?_)
  simp only [take, Writes.put, Writes.nil, HandlerContract.Contract.Fits, List.mem_singleton]
  intro f hf
  subst hf
  change 0 + 8 ≤ 8
  decide

theorem take_bounded (now : UInt64) : (take now).toUpdateN.Bounded := by
  refine (take now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ _ _ => ?_)
  · simp only [take, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    all_goals exact ⟨trivial, trivial⟩
  exact trivial

/-- One successful withdraw: either nothing was called and only the record changed, or one `TransferChecked` out of the
    vault was called, it moved exactly the amount, and apart from vault and receiver only the record changed. -/
theorem take_sound {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {calls : List CpiCall} (bounds : AgaveTxBounds c ms sg ix)
    (success : RanCalling (Handler.entry take getClockSlot 1) c ms sg ix pid c' calls) :
    ∃ count : 7 ≤ ms.length,
      let x := trailingInputs c ms sg ix pid (prefixIndex 7 count) 7
      ∃ amount : UInt64, (take c.slot).read.eval x = .ok amount ∧
        if amount != 0 then
          x.key 4 = splTokenProgId ∧ (∃ made, calls = [made] ∧ made.Is (x.key 4)
            [(x.key 1, true, false), (x.key 3, false, false), (x.key 0, true, false), (x.key 2, false, true)]
            (transferCheckedData amount 6)) ∧
          Transferred c c' (x.key 3) (x.key 1) (x.key 0) (x.key 2) amount ∧
          WroteBut c c' pid [(x.key 6, [(0, c.slot)])] [x.key 1, x.key 0]
        else calls = [] ∧ WroteBut c c' pid [(x.key 6, [(0, c.slot)])] [] := by
  obtain ⟨count, v, new, _, _, read, _, _, done⟩ := Handler.ran_transfer take (take_safe _) (take_bounded _)
    (spl := payOut) (when_ := fun a _ _ => a != 0) (fun _ _ _ _ => rfl) bounds success (by decide)
    (fun _ => ⟨by
      change (6 : Fin 7) ≠ 1
      decide, by
      change (6 : Fin 7) ≠ 0
      decide⟩)
  refine ⟨count, v, read, ?_⟩
  dsimp only at done ⊢
  split
  · next yes =>
    rw [ite_eq_left yes] at done
    obtain ⟨allows, call, token⟩ := done
    have classic := eq_of_beq allows
    exact ⟨classic, call, (token classic).2⟩
  · next no =>
    rw [ite_eq_right no] at done
    exact done

/-! ### A concrete run -/

private def programId : Pubkey := ⟨1, 0, 0, 0⟩
private def holder : Pubkey := ⟨21, 0, 0, 0⟩
private def signer : Pubkey := ⟨3, 0, 0, 0⟩
private def mintKey : Pubkey := ⟨4, 0, 0, 0⟩

/-- The address that the program signs for: seeds "vult" and the mint under `programId`, with bump 254, the canonical
    one. -/
private def authority : Pubkey :=
  ⟨16242679921708619763, 6457702222603756747, 17684989156512526887, 12027092332299844430⟩

private def receiver : Pubkey := ⟨10, 0, 0, 0⟩
private def vault : Pubkey := ⟨11, 0, 0, 0⟩
private def record : Pubkey := ⟨13, 0, 0, 0⟩

private def account (key owner : Pubkey) (data : List UInt8) (executable : Bool := false) : ChainAcct :=
  { key, owner, lamports := 1, data := ByteArray.mk data.toArray, executable }

/-- An initialized SPL Token account of `mintKey`. -/
private def tokens (owner : Pubkey) (amount : UInt64) : List UInt8 :=
  pubkeyToBytes mintKey ++ pubkeyToBytes owner ++ u64ToLeBytes amount ++ List.replicate 36 0 ++ [1] ++
    List.replicate 56 0

/-- An initialized mint with 6 decimals. -/
private def mintData : List UInt8 := List.replicate 44 0 ++ [6, 1] ++ List.replicate 36 0

private def holdings : List ChainAcct :=
  [account receiver splTokenProgId (tokens holder 0), account vault splTokenProgId (tokens authority 100),
   account mintKey splTokenProgId mintData, account splTokenProgId ⟨0, 0, 0, 0⟩ [] true,
   account signer ⟨0, 0, 0, 0⟩ [], account record programId (List.replicate 8 0)]

private def start : Chain :=
  { slot := 100
    accts := fun k => holdings.find? (·.key == k)
    keysConsistent := fun k a found => by
      have := List.find?_some found
      exact beq_iff_eq.mp this }

private def metas : List TxAccMeta :=
  [⟨receiver, true⟩, ⟨vault, true⟩, ⟨authority, false⟩, ⟨mintKey, false⟩, ⟨splTokenProgId, false⟩, ⟨signer, false⟩,
    ⟨record, true⟩]

/-- What a successful run left: the two balances, the record, and the accounts and flags of its calls. -/
private structure Left where
  vault : UInt64
  receiver : UInt64
  record : UInt64
  calls : List (List (List UInt8 × Bool × Bool))
  deriving DecidableEq

private def ran (amount : UInt64) : Option Left :=
  let data := ByteArray.mk (0 :: u64ToLeBytes amount).toArray
  let before : SvmState :=
    { serializeTxWithCpi start metas [signer] data programId defaultCpiHandler with
      linkedCalleeProgs := [], cpiReturnDataHandler := fun _ _ => none }
  match takeEntry ACC_MEM_LO before with
  | .ok _ post =>
    let c := commitIx start metas [signer] post
    some ⟨byteArrayReadU64 (c.acctOrEmpty vault).data 64, byteArrayReadU64 (c.acctOrEmpty receiver).data 64,
      byteArrayReadU64 (c.acctOrEmpty record).data 0, post.cpiCalls.map (·.accounts)⟩
  | .err _ _ => none

/-- A withdraw of 40 succeeds: 60 stay in the vault, the receiver has 40, the record has the slot, and there was one
    call, signed in the name of the vault's address. -/
private theorem withdraws : ran 40 = some ⟨60, 40, 100,
    [[(pubkeyToBytes vault, true, false), (pubkeyToBytes mintKey, false, false), (pubkeyToBytes receiver, true, false),
      (pubkeyToBytes authority, false, true)]]⟩ := by
  decide +kernel

/-- With the amount zero there is no call, and only the record changes. -/
private theorem writes_only : ran 0 = some ⟨100, 0, 100, []⟩ := by
  decide +kernel

/-- More than the vault holds: the instruction fails. -/
private theorem overdraw_fails : ran 101 = none := by
  decide +kernel

/-! ### The same from `Handler.works_transfer`, through a dispatcher, without running it

The program has two instructions: byte 0 is `take`, byte 1 is `note`, which writes the record and calls nobody. -/

/-- `take` without the transfer. -/
def note (now : UInt64) : Handler 1 (Fin 7) 9 UInt64 Unit :=
  { take now with after := fun _ _ _ _ => pure () }

private def rows : CheckedDispatch.OpcodeRows :=
  [(0, Handler.entry take getClockSlot 1), (1, Handler.entry note getClockSlot 1)]

private def deployment : Deployment :=
  { progId := programId, entrypoint := CheckedDispatch.dispatchRows rows 9, isOffCurve := fun k => k = authority,
    isProgPda := fun k => k = authority, userSigns := fun k => k ≠ authority, pdaSigns := fun k => k ≠ authority }

private def packet (op : UInt8) : ByteArray := ByteArray.mk (op :: u64ToLeBytes 40).toArray

private theorem count : 7 ≤ metas.length := by decide

private def given (op : UInt8) : Inputs (Fin 7) :=
  trailingInputs start metas [signer] (packet op) programId (prefixIndex 7 count) 7

private theorem bounds (op : UInt8) (small : (packet op).size = 9) :
    AgaveTxBounds start metas [signer] (packet op) := by
  unfold AgaveTxBounds
  rw [small]
  decide +kernel

private theorem signed : ExtendedSignerOk deployment.isOffCurve deployment.userSigns deployment.pdaSigns [signer] := by
  intro k member
  obtain rfl := List.mem_singleton.mp member
  have ne : signer ≠ authority := by decide +kernel
  exact Or.inl ⟨ne, ne⟩

private theorem sat (op : UInt8) : ∀ p ∈ (take start.slot).specs, p.2.Sat (given op) p.1 := by
  have data : ∀ p ∈ (take start.slot).specs, p.2.Sat (given 0) p.1 := by
    intro p member
    simp only [take, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact { writable := fun no => (nomatch no), signer := fun _ => by decide +kernel, owner := trivial,
              minSize := fun no => absurd no (by decide), magic := fun _ _ no => (nomatch no),
              tag := fun _ _ no => (nomatch no), lamports := fun no => (nomatch no) }
    · exact { writable := fun _ => by decide +kernel, signer := fun no => (nomatch no),
              owner := show ((given 0).acct 6).owner = (given 0).pid by decide +kernel,
              minSize := fun _ => by decide +kernel, magic := fun _ _ no => (nomatch no),
              tag := fun _ _ no => (nomatch no), lamports := fun _ => by decide +kernel }
  intro p member
  have at0 := data p member
  refine ⟨at0.writable, at0.signer, ?_, at0.minSize, at0.magic, at0.tag, at0.lamports, at0.exactSize⟩
  exact at0.owner

private theorem routed (op : UInt8) (handler : Ptr → SolanaM Unit) (small : (packet op).size = 9)
    (member : (byteArrayRead (packet op) 0, handler) ∈ rows) :
    deployment.entrypoint ACC_MEM_LO
        (Handler.start start metas [signer] (packet op) deployment.progId defaultCpiHandler []
        (fun _ _ => none)) =
      handler ACC_MEM_LO (Handler.start start metas [signer] (packet op) deployment.progId defaultCpiHandler []
        (fun _ _ => none)) :=
  Handler.dispatchRows_run (bounds op small) (by omega) member (by
    change [(0 : UInt8), 1].Nodup
    decide)

/-- Byte 0 on these accounts is a step of the transaction model, and it moves the 40 tokens. -/
theorem works : ∃ calls c', EntryStep deployment start (.ours metas [signer] (packet 0) calls) c' ∧
    Transferred start c' mintKey vault receiver authority 40 := by
  have facts : ConstructiveChainAuto.SplTransferFacts ((given 0).acct 1) ((given 0).acct 3) ((given 0).acct 0)
      ((given 0).key 3) ((given 0).key 2) 40 6 := by
    constructor
    all_goals decide +kernel
  have can : Handler.CanSend payOut (given 0) [signer] 40 () := by
    refine ⟨by decide +kernel, facts, ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
    change pdaDerive (pda3SeedsBytes 0x746c7576 ((given 0).key 3) 254) (pubkeyToBytes (given 0).pid) =
      pubkeyToBytes ((given 0).key 2) ∧ ConcreteIsOffCurvePda ((given 0).key 2)
    unfold ConcreteIsOffCurvePda
    decide +kernel
  have done := Handler.works_transfer (c := start) (ms := metas) (sg := [signer]) (ix := packet 0) take
    (take_safe _) (take_bounded _) (spl := payOut) (when_ := fun a _ _ => a != 0) (fun _ _ _ _ => rfl) (dupErr := 1)
    deployment (cpi := defaultCpiHandler) (linked := []) (returns := fun _ _ => none)
    (defaultCpiHandler_satisfies_cpiPolicyNested _) unlinked_nil (routed 0 _ (by decide) (List.mem_cons_self ..)) signed
    (bounds 0 (by decide)) count
    (by decide +kernel) (by decide) (v := 40) (new := ()) (sat 0) (fun _ member => nomatch member) (by rfl) rfl
    (by decide)
    (fun _ => ⟨by
      change (6 : Fin 7) ≠ 1
      decide, by
      change (6 : Fin 7) ≠ 3
      decide, by
      change (6 : Fin 7) ≠ 0
      decide⟩)
    (fun _ => can)
  obtain ⟨calls, c', step, did, -⟩ := done
  rw [ite_eq_left (show ((40 : UInt64) != 0) = true by decide)] at did
  exact ⟨calls, c', step, did.2.1⟩

/-- Byte 1 is a step too, and it makes no call. -/
theorem notes : ∃ c', EntryStep deployment start (.ours metas [signer] (packet 1) []) c' := by
  obtain ⟨c', step, -⟩ := Handler.works_no_call (c := start) (ms := metas) (sg := [signer]) (ix := packet 1) note
    (take_safe _) (take_bounded _) (dupErr := 1) deployment
    (cpi := defaultCpiHandler) (linked := []) (returns := fun _ _ => none)
    (defaultCpiHandler_satisfies_cpiPolicyNested _) unlinked_nil
    (routed 1 _ (by decide) (List.mem_cons_of_mem _ (List.mem_cons_self ..))) signed (bounds 1 (by decide)) count
    (by decide +kernel) (by decide) (v := 40) (new := ()) (sat 1) (fun _ member => nomatch member) (by rfl) rfl
    (fun _ => rfl)
  exact ⟨c', step⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.TransactionHandlerTransferTest."

end LeanSVM.Verify.TransactionHandlerTransferTest
