import LeanSVM.Verify.TransactionBurn
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Compiler.CertifyDriver

/-!
`Handler.ran_burn_signed` on a handler that writes the slot into a record and burns an amount from a token account,
signed by a program address. With the amount zero it only writes. The entry compiles and certifies, and on concrete
accounts it succeeds and burns the tokens, both when the address owns the account and when it is only the delegate.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.TransactionBurnTest

open LeanSVM LeanSVM.Verify ConstructiveChainAuto TxForward
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.CallRecord
open LeanSVM.Verify.VerifiedHandler (prefixIndex)
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslGenericEntry LeanSVM.Verify.DslCpiMintBurn

/-- Accounts: the token account, its authority, the mint, the token program, the owner and the record. -/
def burnOut : SplBurnSignedCall (Fin 6) UInt64 :=
  { tokProg := 3, account := 0, mint := 2, auth := 1, tag := 0x746c7576, seedAcct := 2, bump := fun _ => 254,
    amount := fun a => a }

@[inline] def take (now : UInt64) : Handler 1 (Fin 6) 9 UInt64 Unit where
  targets := fun _ => 5
  specs := [(4, { signer := true }), (5, { writable := true, owner := .program, minSize := 8 })]
  errAlias := Err.invalidAccountData
  read := Query.arg 1
  compute := fun _ _ => Pure.pure ()
  fields := fun _ _ _ _ => Writes.put 0 now Writes.nil
  event := fun a slot _ => ⟨8, a, slot, 0, 0⟩
  after := fun a _ _ p => if a != 0 then burnOut.run a p else Pure.pure ()

def burnEntry (input : Ptr) : SolanaM Unit := do
  dsl_entry take getClockSlot 1 input

#eval show Lean.Elab.Command.CommandElabM Unit from do
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← Lean.getEnv) ``burnEntry with
  | .ok res =>
    if !res.lowerValid || res.heapBytes != 0 then throwError "burnEntry: {res.lowerValid} {res.heapBytes}"
    IO.println s!"[STRICT-CERT OK] burnEntry: insns={res.insnCount}"
  | .error err => throwError "burnEntry does not certify: {err}"

theorem burnEntry_eq : burnEntry = Handler.entry take getClockSlot 1 := rfl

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

/-- One successful burn instruction: either nothing was called and only the record changed, or one `Burn` was called,
    it burned exactly the amount, and apart from the token account and the mint only the record changed. -/
theorem take_sound {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {calls : List CpiCall} (bounds : AgaveTxBounds c ms sg ix)
    (success : RanCalling (Handler.entry take getClockSlot 1) c ms sg ix pid c' calls) :
    ∃ count : 6 ≤ ms.length,
      let x := trailingInputs c ms sg ix pid (prefixIndex 6 count) 6
      ∃ amount : UInt64, (take c.slot).read.eval x = .ok amount ∧
        if amount != 0 then
          (∃ made, calls = [made] ∧ made.Is splTokenProgId [(x.key 0, true, false), (x.key 2, true, false),
            (x.key 1, false, true)] (burnData amount)) ∧
          Burned c c' (x.key 2) (x.key 0) (x.key 1) amount ∧
          WroteBut c c' pid [(x.key 5, [(0, c.slot)])] [x.key 0, x.key 2]
        else calls = [] ∧ WroteBut c c' pid [(x.key 5, [(0, c.slot)])] [] := by
  obtain ⟨count, v, new, _, _, read, _, _, done⟩ := Handler.ran_burn_signed take (take_safe _) (take_bounded _)
    (burn := burnOut) (when_ := fun a _ _ => a != 0) (fun _ _ _ _ => rfl) bounds success
    (by
      change (0 : Fin 6) ≠ 2
      decide) (by
      change (0 : Fin 6) ≠ 1
      decide) (by
      change (2 : Fin 6) ≠ 1
      decide)
    (fun _ => ⟨by
      change (5 : Fin 6) ≠ 0
      decide, by
      change (5 : Fin 6) ≠ 2
      decide⟩)
  refine ⟨count, v, read, ?_⟩
  dsimp only at done ⊢
  split
  · next yes =>
    rw [ite_eq_left yes] at done
    exact ⟨done.2.1, done.2.2.2⟩
  · next no =>
    rw [ite_eq_right no] at done
    exact done

/-! ### Concrete runs -/

private def programId : Pubkey := ⟨1, 0, 0, 0⟩
private def holder : Pubkey := ⟨21, 0, 0, 0⟩
private def signer : Pubkey := ⟨3, 0, 0, 0⟩
private def mintKey : Pubkey := ⟨4, 0, 0, 0⟩

/-- The address that the program signs for: seeds "vult" and the mint under `programId`, with bump 254, the canonical
    one. -/
private def authority : Pubkey :=
  ⟨16242679921708619763, 6457702222603756747, 17684989156512526887, 12027092332299844430⟩

private def account_ : Pubkey := ⟨11, 0, 0, 0⟩
private def record : Pubkey := ⟨13, 0, 0, 0⟩

private def account (key owner : Pubkey) (data : List UInt8) (executable : Bool := false) : ChainAcct :=
  { key, owner, lamports := 1, data := ByteArray.mk data.toArray, executable }

/-- An initialized SPL Token account of `mintKey`, with no delegate or one with an allowance. -/
private def tokens (owner : Pubkey) (amount : UInt64) (delegate : Option (Pubkey × UInt64)) : List UInt8 :=
  let option : List UInt8 := if delegate.isSome then [1, 0, 0, 0] else [0, 0, 0, 0]
  let who : List UInt8 := pubkeyToBytes (delegate.map Prod.fst |>.getD ⟨0, 0, 0, 0⟩)
  let allowance : List UInt8 := u64ToLeBytes (delegate.map Prod.snd |>.getD 0)
  let initialized : List UInt8 := [1]
  let native : List UInt8 := List.replicate 12 0
  let rest : List UInt8 := List.replicate 36 0
  pubkeyToBytes mintKey ++ pubkeyToBytes owner ++ u64ToLeBytes amount ++ option ++ who ++ initialized ++ native ++
    allowance ++ rest

/-- An initialized mint with a supply of 500 and 6 decimals. -/
private def mintData : List UInt8 := List.replicate 36 0 ++ u64ToLeBytes 500 ++ [6, 1] ++ List.replicate 36 0

private def holdings (tokenData : List UInt8) : List ChainAcct :=
  [account account_ splTokenProgId tokenData, account mintKey splTokenProgId mintData,
   account splTokenProgId ⟨0, 0, 0, 0⟩ [] true, account signer ⟨0, 0, 0, 0⟩ [],
   account record programId (List.replicate 8 0)]

private def start (tokenData : List UInt8) : Chain :=
  { slot := 100
    accts := fun k => (holdings tokenData).find? (·.key == k)
    keysConsistent := fun k a found => by
      have := List.find?_some found
      exact beq_iff_eq.mp this }

private def metas : List TxAccMeta :=
  [⟨account_, true⟩, ⟨authority, false⟩, ⟨mintKey, true⟩, ⟨splTokenProgId, false⟩, ⟨signer, false⟩, ⟨record, true⟩]

/-- What a successful run left: the balance, the supply, the allowance, the record, and the accounts and flags of its
    calls. -/
private structure Left where
  balance : UInt64
  supply : UInt64
  allowance : UInt64
  record : UInt64
  calls : List (List (List UInt8 × Bool × Bool))
  deriving DecidableEq

private def ran (tokenData : List UInt8) (amount : UInt64) : Option Left :=
  let data := ByteArray.mk (0 :: u64ToLeBytes amount).toArray
  let before : SvmState :=
    { serializeTxWithCpi (start tokenData) metas [signer] data programId defaultCpiHandler with
      linkedCalleeProgs := [], cpiReturnDataHandler := fun _ _ => none }
  match burnEntry ACC_MEM_LO before with
  | .ok _ post =>
    let c := commitIx (start tokenData) metas [signer] post
    some ⟨(c.acctOrEmpty account_).splAmount, (c.acctOrEmpty mintKey).splSupply,
      (c.acctOrEmpty account_).splAllowance, byteArrayReadU64 (c.acctOrEmpty record).data 0,
      post.cpiCalls.map (·.accounts)⟩
  | .err _ _ => none

private def called : List (List (List UInt8 × Bool × Bool)) :=
  [[(pubkeyToBytes account_, true, false), (pubkeyToBytes mintKey, true, false),
    (pubkeyToBytes authority, false, true)]]

/-- A burn of 40 from an account that the program address owns. -/
private theorem burns : ran (tokens authority 100 none) 40 = some ⟨60, 460, 0, 100, called⟩ := by
  decide +kernel

/-- The address is only the delegate, with an allowance of 50: the burn uses 40 of it. -/
private theorem burns_as_delegate :
    ran (tokens holder 100 (some (authority, 50))) 40 = some ⟨60, 460, 10, 100, called⟩ := by
  decide +kernel

/-- More than the allowance: the instruction fails. -/
private theorem over_allowance_fails : ran (tokens holder 100 (some (authority, 50))) 60 = none := by
  decide +kernel

/-- With the amount zero there is no call, and only the record changes. -/
private theorem writes_only : ran (tokens authority 100 none) 0 = some ⟨100, 500, 0, 100, []⟩ := by
  decide +kernel

/-- More than the account holds: the instruction fails. -/
private theorem overburn_fails : ran (tokens authority 100 none) 101 = none := by
  decide +kernel

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.TransactionBurnTest."

end LeanSVM.Verify.TransactionBurnTest
