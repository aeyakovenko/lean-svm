import LeanSVM.Verify.TransactionHandlerSignedTest

/-!
The set-up of the pool of `TransactionHandlerSignedTest` (`lean-svm#137`): it checks the address of the pool and stores
the bump that the check found, where `storedBumpEntry` reads it later. So `storedBumpEntry` accepts only the one address
of the pool, although it does not search.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.TransactionHandlerPdaTest
open LeanSVM LeanSVM.Verify ConstructiveChainAuto TxForward
open LeanSVM.Verify.Query LeanSVM.Verify.DslPdaExt LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.DslGenericEntry LeanSVM.Verify.TransactionHandlerSignedTest

/-- Write the slot at 16 and the bump at 24. The pool's admin, its own key, signs. -/
@[inline] def setUp (signer : PdaSigner (Fin 5)) (now : UInt64) : Handler 1 (Fin 5) 1 Unit Unit where
  targets := fun _ => 0
  specs := [(0, { signer := true, writable := true, owner := .program, minSize := 32 })]
  errAlias := Err.invalidAccountData
  read := Pure.pure ()
  compute := fun _ _ => Pure.pure ()
  fields := fun _ _ _ _ => Writes.put 16 now (Writes.put 24 signer.bump.toUInt64 Writes.nil)
  event := fun _ slot _ => ⟨8, slot, 0, 0, 0⟩

def setUpEntry (input : Ptr) : SolanaM Unit :=
  unroll_entry (Handler.entryPda authority setUp (input := input))

#eval show Lean.Elab.Command.CommandElabM Unit from do
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← Lean.getEnv) ``setUpEntry with
  | .ok res =>
    if !res.lowerValid || res.heapBytes != 0 then throwError "{res.lowerValid} {res.heapBytes}"
    IO.println s!"[STRICT-CERT OK] setUpEntry: insns={res.insnCount}"
  | .error err => throwError "setUpEntry does not certify: {err}"

theorem setUp_safe (signer : PdaSigner (Fin 5)) (now : UInt64) : (setUp signer now).toUpdateN.Safe := by
  refine (setUp signer now).toVerifiedHandlerN.safe
    (tSpecs := fun _ => { signer := true, writable := true, owner := .program, minSize := 32 })
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => List.Mem.head _) (fun _ => rfl)
    (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => ?_)
  simp only [setUp, Writes.put, Writes.nil, HandlerContract.Contract.Fits, List.mem_cons, List.not_mem_nil, or_false]
  rintro f (rfl | rfl)
  · change 16 + 8 ≤ 32
    decide
  · change 24 + 8 ≤ 32
    decide

theorem setUp_bounded (signer : PdaSigner (Fin 5)) (now : UInt64) : (setUp signer now).toUpdateN.Bounded := by
  refine (setUp signer now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ _ _ => trivial)
  simp only [setUp, List.mem_singleton] at hp
  subst hp
  exact ⟨trivial, trivial⟩

variable {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {calls : List CpiCall}

private theorem setUpEntry_eq : setUpEntry = fun input =>
    Handler.entryPda authority setUp (input := input) :=
  funext fun _ => DslEvent.verifiedBody_eq _ _

/-- After the set-up account 1 was the pool's one address, and the pool holds the slot and the bump of that address. The
instruction made no call. -/
theorem setUp_did (bounds : AgaveTxBounds c ms sg ix) (ran : RanCalling setUpEntry c ms sg ix pid c' calls) :
    ∃ x : Query.Inputs (Fin 5), Saw x c ms sg ix pid ∧ authority.matchesPda x = true ∧ calls = [] ∧
      Wrote c c' pid [(x.key 0, [(16, c.slot), (24, (authority.bump x).toUInt64)])] := by
  rw [setUpEntry_eq] at ran
  obtain ⟨_, _, _, saw, checked, -, -, -, -, none, wrote⟩ :=
    Handler.ran_pda_no_call setUp (fun _ => setUp_safe _ _) (fun _ => setUp_bounded _ _) (fun _ _ _ _ => rfl) bounds ran
  exact ⟨_, saw, checked, none, wrote⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.TransactionHandlerPdaTest."

end LeanSVM.Verify.TransactionHandlerPdaTest
