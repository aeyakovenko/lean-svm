import LeanSVM.Verify.QueryTrailingTest
import LeanSVM.Verify.TransactionTrailing

/-!
`ran_trailing_at` on a handler with two written accounts: the price of the market named in the first one, which
is looked up after them, is written into both, and the slot into the second.
-/

namespace LeanSVM.Verify.TransactionTrailingTest
open LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.QueryTrailingTest TxForward HandlerContract
open ConstructiveChainAuto TxCommitFrame
open LeanSVM.Verify.VerifiedHandler (VerifiedHandler2 AccountSpec prefixIndex guardedRead)

@[inline] def both (now : UInt64) : VerifiedHandler2 (Fin 2) 0 UInt64 Unit where
  first := 0
  second := 1
  distinct := [(0, 1)]
  specs := [(0, { writable := true, owner := .program, minSize := 80 }),
    (1, { writable := true, owner := .program, minSize := 16 })]
  read := priceQ
  compute _ _ := pure ()
  fields₁ price _ _ := Writes.put 72 price Writes.nil
  fields₂ _ slot _ := Writes.put (if now = slot then 8 else 0) slot Writes.nil
  event _ _ _ := ⟨0, 0, 0, 0, 0⟩

def bothEntry (input : Ptr) : SolanaM Unit := do
  unroll_entry_flat [both, priceQ, marketSpec]
    (VerifiedHandler2.entryTrailingAt both getClockSlot 1 input)

#eval show Lean.Elab.Command.CommandElabM Unit from do
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← Lean.getEnv) ``bothEntry with
  | .ok res =>
    if !res.lowerValid || res.heapBytes != 0 then throwError "bothEntry: {res.lowerValid} {res.heapBytes}"
    IO.println s!"[STRICT-CERT OK] bothEntry: insns={res.insnCount}"
  | .error err => throwError "bothEntry does not certify: {err}"

theorem both_safe (slot : UInt64) : (both slot).toUpdate2.Safe := by
  refine (both slot).safe (.inl (.head _)) (.head _) rfl rfl (.tail _ (.head _)) rfl rfl
    fun x price now _ _ _ _ _ _ => ⟨fun f hf => ?_, fun f hf => ?_⟩
  · simp only [both, Writes.put, Writes.nil, List.mem_singleton] at hf
    subst hf
    change 72 + 8 ≤ 80
    decide
  · simp only [both, Writes.put, Writes.nil, List.mem_singleton] at hf
    subst hf
    dsimp only
    split <;> decide

theorem both_bounded (slot : UInt64) : (both slot).toUpdate2.Bounded := by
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

/-- `Update2.verifyTrailing` on this handler, from a state on the serialized input. -/
theorem bothEntry_verified {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c ms sg ix pid ms.length) (hn : 2 ≤ ms.length)
    (full : ∀ j : Fin 2, b.nonDup (prefixIndex 2 hn j) = true) (sp slot : UInt64) :
    let u := (both slot).toUpdate2
    let x := trailingInputs c ms sg ix pid (prefixIndex 2 hn) 2
    Verified (u.model x slot) (fun _ _ => False) ⟨pid, ms, sg⟩ c { b.sPre with stackSp := sp }
      (u.run (Pure.pure slot) (trailingCursor b (prefixIndex 2 hn) 2))
      (dirtyData b [prefixIndex 2 hn 0, prefixIndex 2 hn 1])
      (u.Written x slot (b.dataPtr (prefixIndex 2 hn 0)) (b.dataPtr (prefixIndex 2 hn 1)) b.sPre) :=
  (both slot).toUpdate2.verifyTrailing (both_safe slot) (both_bounded slot) b (prefixIndex 2 hn) full 2 hn sp
    slot (TxForward.fwd_of_eq rfl) rfl

/-- After a successful run, the accounts other than the two declared ones are as before. -/
theorem bothEntry_sound {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (bounds : AgaveTxBounds c ms sg ix) {st post : SvmState} (same : st.mem = (serializeTx c ms sg ix pid).mem)
    (stack : st.stackSp = STACK_MEM_HI) (now : st.slot = c.slot) (run : bothEntry ACC_MEM_LO st = .ok () post) :
    ∃ count : 2 ≤ ms.length, ∀ k, k ≠ ms[0].key → k ≠ ms[1].key →
      (commitIx c ms sg post).acctOrEmpty k = c.acctOrEmpty k := by
  have same' : bothEntry ACC_MEM_LO st = VerifiedHandler2.entryTrailingAt both getClockSlot 1 ACC_MEM_LO st := rfl
  obtain ⟨count, _, _, _, _, _, _, _, _, _, _, _, kept⟩ := VerifiedHandler2.ran_trailing_at both
    (both_safe c.slot) (both_bounded c.slot) 1 bounds same stack now (same' ▸ run)
  exact ⟨count, fun k ne₀ ne₁ => kept k ne₀ ne₁⟩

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
      · cases found; rfl
      · split at found
        · cases found; rfl
        · split at found
          · cases found; rfl
          · cases found }

private def after : Chain :=
  executeChainTxn chain kP (fun p s => bothEntry p s) [⟨kA, true⟩, ⟨kB, true⟩, ⟨kC, false⟩] [] ⟨#[]⟩

theorem both_runs :
    byteArrayReadU64 (after.acctOrEmpty kA).data 72 = 5 ∧ byteArrayReadU64 (after.acctOrEmpty kB).data 8 = 100 := by
  decide +kernel

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.TransactionTrailingTest."

end LeanSVM.Verify.TransactionTrailingTest
