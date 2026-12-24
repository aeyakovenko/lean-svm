import LeanSVM.Verify.HandlerForm

/-!
# Closing a record as the last step of a `Handler` (`lean-svm#199`)

`h.closes target dest` is `h`, then: all lamports of the written account `target` move to `dest`, and `target` gets data
length 0 and the System program as its owner. It runs after `h.after`, so a call of `h` still sees the record.
`closes` takes a `Handler`, so it can be used twice, to close two records.

The closed address holds nothing right after the instruction. The runtime removes it at the end of the transaction, and
anybody may send lamports there again, which gives a plain empty account. A `dest` that did not exist before must end up
rent exempt, or the runtime refuses the whole transaction.

This module holds only what such a program runs. The theorem, `Handler.ran_closes`, is in `HandlerCloses`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.Handler
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query

/-- Move all lamports of `target` to `dest` and give `target` back to the System program, without data. If any step of
    the instruction fails, the runtime drops all of its changes, so no half closed account can remain. -/
@[inline, dsl_unroll] def closeTo (target dest : AccountView) : SolanaM Unit := do
  let lam ← AccountView.lamports target
  let held ← AccountView.lamports dest
  let total ← checkedAdd64 held lam
  AccountView.setLamports dest total
  AccountView.setLamports target 0
  storeU64 target ABI.accDataLenOffset 0
  storePubkeyAt target ABI.accOwnerOffset Pubkey.zero

/-- `h`, and after its `after` step the close of the written account `target`, whose lamports go to `dest`. -/
@[inline, dsl_unroll] def closes {k : Nat} {ι α β : Type} {len : UInt64} (h : Handler k ι len α β) (target : Fin k)
    (dest : ι) : Handler k ι len α β :=
  { h with after := fun a slot new p =>
      h.after a slot new p >>= fun _ => closeTo (p.slot (h.targets target)) (p.slot dest) }

end LeanSVM.Verify.Handler
