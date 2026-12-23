import LeanSVM.Verify.Simd0460Bridge
import LeanSVM.Verify.HandlerForm
set_option autoImplicit false
namespace W140
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.Simd0460
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.VerifiedHandler

/-- Reads at any offset, whatever the size of the account, and drops the value. -/
def peek {ι : Type} {l : Nat} (i : ι) (o : UInt64) : Query ι l Unit :=
  ⟨fun p => LeanSVM.loadU64 (AccountView.dataPtr (p.slot i)) o >>= fun _ => Pure.pure (),
   fun _ => .ok (), fun _ => True, fun _ _ => rfl⟩

theorem peek_bounded {ι : Type} {l : Nat} (i : ι) (o : UInt64) (x : Query.Inputs ι) :
    (peek (l := l) i o).bounded x := trivial

/-- The strict form of the checks and reads of `h`; `read` is the strict form of `h.read`. -/
def _root_.LeanSVM.Verify.Handler.strictReads {k : Nat} {ι α β : Type} {len : UInt64} (h : Handler k ι len α β)
    (read : StrictQuery ι len.toNat α) (p : Query.Cursor ι) : StrictM α :=
  StrictQuery.runGuarded (len := len) h.specs h.errAlias h.distinct read p

theorem _root_.LeanSVM.Verify.Handler.strictDataReadSafe {k : Nat} {ι α β : Type} {len : UInt64}
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (h : Handler k ι len α β) (read : StrictQuery ι len.toNat α) (same : read.toQuery = h.read)
    (bounded : h.toUpdateN.Bounded)
    (b : TxSlotBundle c ms sg ix pid ms.length) (index : ι → Fin ms.length)
    (full : ∀ j, b.nonDup (index j) = true) (delta : Int := 0) :
    StrictDataReadSafe (h.strictReads read (Query.slotCursor b index))
      (StrictState.ofSerializeTx c ms sg ix pid delta) := by
  sorry
end W140
