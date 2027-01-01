import LeanSVM.Verify.Token2022PlainModel
import LeanSVM.Verify.TransactionHandlerTransferTest
import LeanSVM.Verify.TransactionStepWhere

/-!
`Token2022PlainTransfer` on the handler of `TransactionHandlerTransferTest`, here for both token programs. `take_step`
is what a step of it says with the assumption. On concrete Token-2022 accounts without extensions a withdraw of 40
runs, the assumption holds, and the theorem says what moved. With a transfer fee on the mint the same withdraw delivers
38: those accounts are not plain, the assumption says nothing of them, and its conclusion would be false.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.Token2022PlainTest

open LeanSVM LeanSVM.Verify ConstructiveChainAuto TxForward
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.CallRecord
open LeanSVM.Verify.VerifiedHandler (prefixIndex)
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.TransactionHandlerTransferTest

def payOut : SplTransferCall (Fin 7) UInt64 Unit :=
  { TransactionHandlerTransferTest.payOut with programs := .tokenOr2022 }

@[inline] def take (now : UInt64) : Handler 1 (Fin 7) 9 UInt64 Unit :=
  { TransactionHandlerTransferTest.take now with
    after := fun a _ b p => if a != 0 then payOut.run a b p else Pure.pure () }

abbrev takeEntry : Ptr → SolanaM Unit := Handler.entry take getClockSlot 1

/-- A withdraw from a plain Token-2022 vault, when Token-2022 does as `Token2022PlainTransfer` says. -/
theorem take_ran {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {calls : List CpiCall} {cpi : VerifyCpiHandler} (rule : Token2022PlainTransfer cpi)
    (bounds : AgaveTxBounds c ms sg ix) (success : RanWith cpi takeEntry c ms sg ix pid c' calls) :
    ∃ count : 7 ≤ ms.length,
      let x := trailingInputs c ms sg ix pid (prefixIndex 7 count) 7
      ∃ amount : UInt64, (take c.slot).read.eval x = .ok amount ∧
        (amount ≠ 0 → x.key 4 = splToken2022ProgId → PlainToken2022Transfer c (x.key 3) (x.key 1) (x.key 0) →
          Transferred c c' (x.key 3) (x.key 1) (x.key 0) (x.key 2) amount IsPlainToken2022Account) := by
  obtain ⟨count, v, _, -, -, read, -, -, did⟩ := Handler.ran_transfer_token2022 take (take_safe _) (take_bounded _)
    (spl := payOut) (when_ := fun a _ _ => a != 0) (fun _ _ _ _ => rfl) rule bounds success (by decide)
    (fun _ => ⟨by
      change (6 : Fin 7) ≠ 1
      decide, by
      change (6 : Fin 7) ≠ 0
      decide⟩)
  refine ⟨count, v, read, fun some_ program plain => ?_⟩
  dsimp only at did
  rw [ite_eq_left (bne_iff_ne.mpr some_)] at did
  exact (did.2.2.2 program plain).1

/-- The same for a step of a history that carries the assumption. -/
theorem take_step {d : Deployment} (entry : d.entrypoint = takeEntry) {c c' : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {calls : List CpiCall}
    (step : EntryStepWhere d (fun cpi _ => Token2022PlainTransfer cpi) c (.ours ms sg ix calls) c') :
    ∃ count : 7 ≤ ms.length,
      let x := trailingInputs c ms sg ix d.progId (prefixIndex 7 count) 7
      ∃ amount : UInt64, (take c.slot).read.eval x = .ok amount ∧
        (amount ≠ 0 → x.key 4 = splToken2022ProgId → PlainToken2022Transfer c (x.key 3) (x.key 1) (x.key 0) →
          Transferred c c' (x.key 3) (x.key 1) (x.key 0) (x.key 2) amount IsPlainToken2022Account) := by
  obtain ⟨_, _, rule, bounds, run⟩ := step.ranLinked
  rw [entry] at run
  exact take_ran rule bounds run.ranWith

/-! ### Concrete runs -/

private def programId : Pubkey := ⟨1, 0, 0, 0⟩
private def holder : Pubkey := ⟨21, 0, 0, 0⟩
private def signer : Pubkey := ⟨3, 0, 0, 0⟩
private def mintKey : Pubkey := ⟨4, 0, 0, 0⟩

/-- The address that the program signs for, as in `TransactionHandlerTransferTest`. -/
private def authority : Pubkey :=
  ⟨16242679921708619763, 6457702222603756747, 17684989156512526887, 12027092332299844430⟩

private def receiver : Pubkey := ⟨10, 0, 0, 0⟩
private def vault : Pubkey := ⟨11, 0, 0, 0⟩
private def record : Pubkey := ⟨13, 0, 0, 0⟩

private def account (key owner : Pubkey) (data : List UInt8) (executable : Bool := false) : ChainAcct :=
  { key, owner, lamports := 1, data := ByteArray.mk data.toArray, executable }

/-- An initialized token account of `mintKey`, with `extensions` after its 165 bytes. -/
private def tokens (owner : Pubkey) (amount : UInt64) (extensions : List UInt8 := []) : List UInt8 :=
  pubkeyToBytes mintKey ++ pubkeyToBytes owner ++ u64ToLeBytes amount ++ List.replicate 36 0 ++ [1] ++
    List.replicate 56 0 ++ extensions

/-- An initialized mint with 6 decimals. -/
private def mintData : List UInt8 := List.replicate 44 0 ++ [6, 1] ++ List.replicate 36 0

/-- `ImmutableOwner`, as in every account that the associated token program makes. -/
private def immutableOwner : List UInt8 := [2, 7, 0, 0, 0]

/-- `TransferFeeConfig` of 5 %, at most 1000, and the field where the receiver keeps what was withheld. -/
private def feeConfig : List UInt8 :=
  List.replicate 83 0 ++ [1] ++ [1, 0, 108, 0] ++ List.replicate 90 0 ++ List.replicate 8 0 ++ u64ToLeBytes 1000 ++
    [244, 1]
private def withheld : List UInt8 := [2, 2, 0, 8, 0] ++ List.replicate 8 0

private def holdings (mint : List UInt8) (extensions : List UInt8) : List ChainAcct :=
  [account receiver splToken2022ProgId (tokens holder 0 extensions),
   account vault splToken2022ProgId (tokens authority 100), account mintKey splToken2022ProgId mint,
   account splToken2022ProgId ⟨0, 0, 0, 0⟩ [] true, account signer ⟨0, 0, 0, 0⟩ [],
   account record programId (List.replicate 8 0)]

private def start (mint extensions : List UInt8) : Chain :=
  { slot := 100
    accts := fun k => (holdings mint extensions).find? (·.key == k)
    keysConsistent := fun k a found => by
      have := List.find?_some found
      exact beq_iff_eq.mp this }

/-- No extension on the mint and the vault, `ImmutableOwner` on the receiver. -/
private abbrev plain : Chain := start mintData immutableOwner
private abbrev withFee : Chain := start (mintData ++ feeConfig) withheld

private def metas : List TxAccMeta :=
  [⟨receiver, true⟩, ⟨vault, true⟩, ⟨authority, false⟩, ⟨mintKey, false⟩, ⟨splToken2022ProgId, false⟩,
    ⟨signer, false⟩, ⟨record, true⟩]

private def packet : ByteArray := ByteArray.mk (0 :: u64ToLeBytes 40).toArray

private def before (c : Chain) : SvmState := serializeTxWithCpi c metas [signer] packet programId token2022CpiHandler

/-- The chain after a withdraw of 40, and the calls. -/
private def after (c : Chain) : Option (Chain × List CpiCall) :=
  match takeEntry ACC_MEM_LO (before c) with
  | .ok _ post => some (commitIx c metas [signer] post, post.cpiCalls)
  | .err _ _ => none

private theorem ran {c : Chain} {r : Chain × List CpiCall} (ok : after c = some r) :
    RanWith token2022CpiHandler takeEntry c metas [signer] packet programId r.1 r.2 := by
  unfold after at ok
  split at ok
  next post run =>
    cases ok
    exact ⟨before c, post, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      token2022CpiHandler_satisfies_cpiPolicyNested _, unlinked_nil, run, rfl, rfl⟩
  next => cases ok

/-- The two balances after the withdraw. -/
private def balances (c : Chain) : Option (UInt64 × UInt64) :=
  (after c).map fun r => ((r.1.acctOrEmpty vault).splAmount, (r.1.acctOrEmpty receiver).splAmount)

private theorem plain_balances : balances plain = some (60, 40) := by
  decide +kernel

private theorem fee_balances : balances withFee = some (60, 38) := by
  decide +kernel

private theorem plain_accounts : PlainToken2022Transfer plain mintKey vault receiver := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, Or.inl ?_⟩, ⟨?_, Or.inr ⟨?_, ?_, ?_, ?_⟩⟩, ?_⟩
  all_goals decide +kernel

/-- Not vacuous: the withdraw runs, the model of Token-2022 satisfies the assumption, the accounts are plain, and so
the 40 tokens moved. -/
theorem moves : ∃ calls c', RanWith token2022CpiHandler takeEntry plain metas [signer] packet programId c' calls ∧
    Transferred plain c' mintKey vault receiver authority 40 IsPlainToken2022Account := by
  have ok := plain_balances
  unfold balances at ok
  obtain ⟨r, run, -⟩ := Option.map_eq_some_iff.mp ok
  have bounds : AgaveTxBounds plain metas [signer] packet := by
    unfold AgaveTxBounds
    decide +kernel
  obtain ⟨_, amount, read, moved⟩ := take_ran token2022CpiHandler_plainTransfer bounds (ran run)
  have value : (take plain.slot).read.eval (trailingInputs plain metas [signer] packet programId (prefixIndex 7 (by
      decide)) 7) = .ok 40 := by
    rfl
  obtain rfl : (40 : UInt64) = amount := Except.ok.inj (value.symm.trans read)
  exact ⟨r.2, r.1, ran run, moved (by decide) rfl plain_accounts⟩

/-- With a fee on the mint the accounts are not plain, so the assumption says nothing. It could not: the same handler
succeeds there, and less arrives than was sent. -/
theorem fee_outside : ¬ PlainToken2022Transfer withFee mintKey vault receiver ∧
    ∃ calls c', RanWith token2022CpiHandler takeEntry withFee metas [signer] packet programId c' calls ∧
      ∀ Holds, ¬ Transferred withFee c' mintKey vault receiver authority 40 Holds := by
  refine ⟨fun plain => absurd plain.mintPlain.2 (by decide +kernel), ?_⟩
  have ok := fee_balances
  unfold balances at ok
  obtain ⟨r, run, left⟩ := Option.map_eq_some_iff.mp ok
  refine ⟨r.2, r.1, ran run, fun _ moved => ?_⟩
  have arrived := moved.arrived
  rw [(Prod.mk.inj left).2] at arrived
  exact absurd arrived (by decide +kernel)

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.Token2022PlainTest."

end LeanSVM.Verify.Token2022PlainTest
