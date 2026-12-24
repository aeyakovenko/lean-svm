import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.DslBranch
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.QueryTrailingTest
import LeanSVM.Verify.TransactionHandler

/-!
A `Handler` with two written accounts that reads one after the declared ones: the price of the market named in the
first account is written into it, and the slot into the second. No other account changes.
-/

namespace LeanSVM.Verify.TransactionTrailingTest
open LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.QueryTrailingTest TxForward HandlerContract
open ConstructiveChainAuto TxCommitFrame DslGenericEntry DslBranch
open LeanSVM.Verify.VerifiedHandler (AccountSpec prefixIndex)

@[inline] def both (now : UInt64) : Handler 2 (Fin 2) 0 UInt64 Unit where
  targets := vec2 0 1
  distinct := [(0, 1)]
  specs := [(0, { writable := true, owner := .program, minSize := 80 }),
    (1, { writable := true, owner := .program, minSize := 16 })]
  read := priceQ
  compute _ _ := pure ()
  fields := vec2 (fun price _ _ => Writes.put 72 price Writes.nil)
    (fun _ slot _ => Writes.put (if now = slot then 8 else 0) slot Writes.nil)
  event _ _ _ := ⟨0, 0, 0, 0, 0⟩

def bothEntry (input : Ptr) : SolanaM Unit := dsl_entry both getClockSlot 1 input

#eval show Lean.Elab.Command.CommandElabM Unit from do
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← Lean.getEnv) ``bothEntry with
  | .ok res =>
    if !res.lowerValid || res.heapBytes != 0 then throwError "bothEntry: {res.lowerValid} {res.heapBytes}"
    IO.println s!"[STRICT-CERT OK] bothEntry: insns={res.insnCount}"
  | .error err => throwError "bothEntry does not certify: {err}"

theorem bothEntry_eq : bothEntry = Handler.entry both getClockSlot 1 :=
  funext fun _ => DslEvent.verifiedBody_eq _ _

theorem both_safe (slot : UInt64) : (both slot).toUpdateN.Safe := by
  refine (both slot).safe (tSpecs := vec2 { writable := true, owner := .program, minSize := 80 }
    { writable := true, owner := .program, minSize := 16 }) (fun i j ne => ?_) (fun i => ?_) (fun i => ?_)
    (fun i => ?_) fun x price now _ _ _ _ _ _ i f hf => ?_
  · match i, j with
    | 0, 0 => exact absurd rfl ne
    | 0, 1 => exact .inl (.head _)
    | 1, 0 => exact .inr (.head _)
    | 1, 1 => exact absurd rfl ne
  · match i with
    | 0 => exact .head _
    | 1 => exact .tail _ (.head _)
  · match i with
    | 0 => rfl
    | 1 => rfl
  · match i with
    | 0 => rfl
    | 1 => rfl
  · match i with
    | 0 =>
      cases List.mem_singleton.mp (show f ∈ [(72, price)] from hf)
      change 72 + 8 ≤ 80
      decide
    | 1 =>
      cases List.mem_singleton.mp (show f ∈ [(if slot = now then 8 else 0, now)] from hf)
      change (if slot = now then (8 : UInt64) else 0).toNat + 8 ≤ 16
      split
      all_goals decide

theorem both_bounded (slot : UInt64) : (both slot).toUpdateN.Bounded := by
  refine (both slot).bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [both, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    all_goals exact ⟨trivial, trivial⟩
  have table := sat _ (.head _)
  refine ⟨table.fits (by decide) (by decide), fun e _ => ?_⟩
  refine ⟨AccountSpec.check_bounded none marketSpec ⟨trivial, trivial⟩ _, fun _ ok => ?_⟩
  have market := (AccountSpec.check_eval_ok_iff none marketSpec _).mp ok
  exact ⟨market.fits (by decide) (by decide), fun _ _ =>
    ⟨table.fits (off := 64) (w := 8) (by decide) (by decide), fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩⟩

/-- After a successful run, the accounts other than the two declared ones are as before. -/
theorem bothEntry_sound {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {calls : List CpiCall} (bounds : AgaveTxBounds c ms sg ix)
    (ran : RanCalling bothEntry c ms sg ix pid c' calls) :
    ∃ count : 2 ≤ ms.length, ∀ k, k ≠ ms[0].key → k ≠ ms[1].key → c'.acctOrEmpty k = c.acctOrEmpty k := by
  rw [bothEntry_eq] at ran
  obtain ⟨st, post, same, stack, now, -, none, -, -, -, -, -, -, run, rfl, -⟩ := ran
  obtain ⟨count, _, _, -, -, -, -, -, -, wrote⟩ :=
    Handler.ran_no_call both (both_safe _) (both_bounded _) (fun _ _ _ => rfl) bounds same stack now none run
  refine ⟨count, fun k ne₀ ne₁ => wrote.others k fun member => ?_⟩
  obtain ⟨p, listed, is⟩ := List.mem_map.mp member
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp listed
  match i with
  | 0 => exact ne₀ is.symm
  | 1 => exact ne₁ is.symm

/-! A concrete run: `kA` is written with the price, `kB` with the slot. -/

private def kA : Pubkey := ⟨1, 0, 0, 0⟩
private def kB : Pubkey := ⟨2, 0, 0, 0⟩
private def kC : Pubkey := ⟨3, 0, 0, 0⟩
private def kP : Pubkey := ⟨9, 0, 0, 0⟩

private def bytes (size : Nat) (words : List (Nat × UInt64)) : ByteArray :=
  words.foldl (fun b p => (List.range 8).foldl (fun b i => b.set! (p.1 + i) (p.2 >>> (8 * i).toUInt64).toUInt8) b)
    ⟨Array.replicate size 0⟩

private def chain : Chain :=
  { slot := 100
    accts := fun k =>
      if k = kA then some { key := k, lamports := 1, owner := kP, data := bytes 80 [(0, 3), (64, 3)] }
      else if k = kB then some { key := k, lamports := 1, owner := kP, data := bytes 16 [] }
      else if k = kC then some { key := k, lamports := 1, owner := kP, data := bytes 16 [(8, 5)] }
      else none
    keysConsistent := fun k a found => by
      split at found
      · cases found
        rfl
      · split at found
        · cases found
          rfl
        · split at found
          · cases found
            rfl
          · cases found }

private def after : Chain :=
  executeChainTxn chain kP (fun p s => bothEntry p s) [⟨kA, true⟩, ⟨kB, true⟩, ⟨kC, false⟩] [] ⟨#[]⟩

theorem both_runs :
    byteArrayReadU64 (after.acctOrEmpty kA).data 72 = 5 ∧ byteArrayReadU64 (after.acctOrEmpty kB).data 8 = 100 := by
  decide +kernel

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.TransactionTrailingTest."

end LeanSVM.Verify.TransactionTrailingTest
