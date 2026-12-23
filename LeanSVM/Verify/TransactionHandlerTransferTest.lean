import LeanSVM.Verify.TransactionHandlerTransfer
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Compiler.CertifyDriver

/-!
`Handler.ran_transfer` on a handler that writes the slot into a record and takes an amount out of a vault, signed by the
vault's address. With the amount zero it only writes. The entry compiles and certifies.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.TransactionHandlerTransferTest

open LeanSVM LeanSVM.Verify ConstructiveChainAuto TxForward
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.CallRecord
open LeanSVM.Verify.VerifiedHandler (prefixIndex)
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslGenericEntry

/-- Accounts: the receiver, the vault, its authority, the mint, the token program, the owner and the record. -/
def payOut : SplTransferCall (Fin 7) UInt64 Unit :=
  { tokProg := 4, src := 1, mint := 3, dst := 0, auth := .pda 2 0x746c7576 3 (fun _ => 255), amount := fun a _ => a,
    decimals := fun _ => 6, programs := .classic }

@[inline] def take (now : UInt64) : Handler 1 (Fin 7) 9 UInt64 Unit where
  targets := fun _ => 6
  specs := [(5, { signer := true }), (6, { writable := true, owner := .program, minSize := 8 })]
  errAlias := Err.invalidAccountData
  read := Query.arg 1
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

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.TransactionHandlerTransferTest."

end LeanSVM.Verify.TransactionHandlerTransferTest
