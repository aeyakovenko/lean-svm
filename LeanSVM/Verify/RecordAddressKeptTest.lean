import LeanSVM.Verify.RecordAddressKept
import LeanSVM.Verify.PromiseHandler

/-! From a successful `Handler.createEntry` or `Handler.closes` to `RecordKind.KeepsAddresses` (`lean-svm#137`). -/
set_option autoImplicit false

namespace LeanSVM.Verify.RecordAddressKeptTest
open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslLifecycle LeanSVM.Verify.DslCreateRecord
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.Handler LeanSVM.Verify.DslMultiWrite

variable {c c' : Chain} {pid : Pubkey}

/-- What is left for the author: the first contents name the seeds of the address, and the writes keep the names. -/
theorem keeps_of_create {k n : Nat} {len : UInt64} {α β : Type} (kind : RecordKind)
    (h : UInt64 → Handler k (Fin n) len α β)
    {create : CreateCall (Fin n) α β} {dupErr : UInt64} (safe : (h c.slot).toUpdateN.Safe)
    (bound : (h c.slot).toUpdateN.Bounded) {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {calls : List CpiCall} (bounds : AgaveTxBounds c ms sg ix)
    (success : RanCalling (createEntry create h dupErr) c ms sg ix pid c' calls) (notSystem : pid ≠ systemProgId)
    (apart : ∀ i, (h c.slot).targets i ≠ create.payer ∧ (h c.slot).targets i ≠ create.address.account)
    (fits : n < 2 ^ 64) (nothing : (h c.slot).after = fun _ _ _ _ => Pure.pure ())
    (new : ∀ (x : Query.Inputs (Fin n)) v b bump, (h c.slot).read.eval x = .ok v →
      kind.seeds (applyWordsBytes (zeroData create.size) (create.contents v c.slot b bump).words) =
        create.address.flatBytes x)
    (names : ∀ i v b a, kind.SameNames a.data (afterWrites a ((h c.slot).fields i v c.slot b).words)) :
    kind.KeepsAddresses pid c c' := by
  obtain ⟨count, v, b, _, saw, _, address, _, _, _, read, _, _, created, _, wrote⟩ :=
    ran_create h safe bound bounds success apart fits nothing
  refine created.keepsAddresses wrote notSystem ?_ (fun _ => new _ v b _ read) fun p listed a _ => ?_
  · have at_ := create.address.atCanonical address create.owned
    rwa [saw.program] at at_
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp listed
    exact names i v b a

/-- A handler without a call that closes a record: only that its writes keep the names is left. -/
theorem keeps_of_close {k n : Nat} {len : UInt64} {α β : Type} (kind : RecordKind)
    (h : UInt64 → Handler k (Fin n) len α β) (target : Fin k) (dest : Fin n) (safe : (h c.slot).toUpdateN.Safe)
    (bound : (h c.slot).toUpdateN.Bounded) (writableTarget : (h c.slot).Writable ((h c.slot).targets target))
    (writableDest : (h c.slot).Writable dest) (separate : (h c.slot).targets target ≠ dest)
    (quiet : ∀ a slot new p, (h c.slot).after a slot new p = Pure.pure ()) {dupErr : UInt64} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {calls : List CpiCall} (bounds : AgaveTxBounds c ms sg ix)
    (success : RanCalling (entry (fun now => (h now).closes target dest) getClockSlot dupErr) c ms sg ix pid c' calls)
    (notSystem : pid ≠ systemProgId) (fits : n < 2 ^ 64)
    (names : ∀ i v b a, kind.SameNames a.data (afterWrites a ((h c.slot).fields i v c.slot b).words)) :
    kind.KeepsAddresses pid c c' := by
  obtain ⟨c₁, _, ran, closed⟩ :=
    ran_closes h target dest safe bound writableTarget writableDest separate bounds success fits
  obtain ⟨_, v, b, _, _, _, _, _, _, wrote⟩ := ran_quiet h safe bound quiet bounds ran fits
  refine closed.keepsAddresses (wrote.keepsAddresses notSystem (fun p listed a _ => ?_) fun _ none => nomatch none)
    notSystem (wrote.inLimit notSystem fun _ none => nomatch none)
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp listed
  exact names i v b a

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.RecordAddressKeptTest."

end LeanSVM.Verify.RecordAddressKeptTest
