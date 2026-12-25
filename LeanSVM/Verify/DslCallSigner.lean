import LeanSVM.Verify.DslBoundCpiCore
import LeanSVM.Verify.DslPdaSigner
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslCallSigner

What a declared call can sign with (`lean-svm#137`): seeds that the handler names (`PdaSpecN`), or the signer of a
passed address check (`PdaSigner`). `invokeBoundExt` takes either.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslBoundCpiExt

open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslPdaExt

inductive CallSigner (ι : Type) where
  | seeds (pda : PdaSpecN ι)
  | checked (signer : PdaSigner ι)

namespace CallSigner
variable {ι : Type}

/-- Stack bytes used by `write`. -/
@[inline] def reserve : CallSigner ι → UInt64
  | .seeds pda => pda.reserve
  | .checked signer => signer.reserve

@[inline, dsl_unroll] def write (signer : CallSigner ι) (p : Query.Cursor ι) : SolanaM Ptr :=
  match signer with
  | .seeds pda => pda.write p
  | .checked signer => signer.write p

def optReserve : Option (CallSigner ι) → UInt64
  | none => 0
  | some signer => signer.reserve

/-- Continue with the signer group and count, or with `0 0` for a call without a signer. -/
@[inline, dsl_unroll] def withOpt (signer : Option (CallSigner ι)) (p : Query.Cursor ι)
    (next : Ptr → Ptr → SolanaM Unit) : SolanaM Unit :=
  match signer with
  | none => next 0 0
  | some signer => signer.write p >>= fun group => next group 1

/-- The signer of a call that names its seeds, or none. -/
@[inline, dsl_unroll] def ofSeeds : Option (PdaSpecN ι) → Option (CallSigner ι)
  | none => none
  | some pda => some (.seeds pda)

theorem optReserve_ofSeeds (pda : Option (PdaSpecN ι)) : optReserve (ofSeeds pda) = PdaSpecN.optReserve pda := by
  cases pda with
  | none => rfl
  | some pda => rfl

theorem ofSeeds_none {pda : Option (PdaSpecN ι)} (h : pda = none) : ofSeeds pda = none := by
  rw [h]
  rfl

theorem ofSeeds_isSome {pda : Option (PdaSpecN ι)} (h : pda.isSome = true) : (ofSeeds pda).isSome = true := by
  cases pda with
  | none => cases h
  | some pda => rfl

/-- `write` succeeds, takes `reserve` bytes of stack and changes nothing above the old stack pointer. -/
theorem write_spec (signer : CallSigner ι) (p : Query.Cursor ι) (s : SvmState)
    (hRoom : STACK_MEM_LO.toNat + signer.reserve.toNat ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    ∃ grp t, signer.write p s = .ok grp t ∧ t.stackSp = s.stackSp - signer.reserve ∧
      (∀ x, s.stackSp.toNat ≤ x.toNat → t.mem x = s.mem x) ∧
      t.cpiHandler = s.cpiHandler ∧ t.callerProgramId = s.callerProgramId ∧
      t.cpiTrace = s.cpiTrace ∧ t.callerSlotPrivileges = s.callerSlotPrivileges ∧
      t.linkedCalleeProgs = s.linkedCalleeProgs := by
  cases signer with
  | seeds pda => exact pdaWrite_spec pda p s hRoom
  | checked signer =>
    obtain ⟨t, run, same, above⟩ := signer.write_frame p s hRoom
    generalize mem : t.mem = m at same
    refine ⟨_, t, run, ?_, above, ?_, ?_, ?_, ?_, ?_⟩
    · rw [same]
      rfl
    all_goals rw [same]

/-- `write` leaves the data lengths that the runtime holds for the accounts. -/
theorem write_dataLens (signer : CallSigner ι) (p : Query.Cursor ι) (s t : SvmState) (group : Ptr)
    (hRoom : STACK_MEM_LO.toNat + signer.reserve.toNat ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : signer.write p s = .ok group t) : t.callerSlotOrigDataLens = s.callerSlotOrigDataLens := by
  cases signer with
  | seeds pda =>
    change pda.write p s = .ok group t at run
    unfold PdaSpecN.write at run
    cases h1 : pda.seed1 <;> cases h2 : pda.seed2 <;> simp only [h1, h2] at run <;>
      (obtain ⟨buf, mid, alloc, rest⟩ := (bind_ok_iff ..).mp run
       cases alloc
       cases rest
       rfl)
  | checked signer =>
    obtain ⟨u, ran, same, -⟩ := signer.write_frame p s hRoom
    obtain ⟨-, rfl⟩ := SvmStep.ok.inj (run.symm.trans ran)
    generalize mem : t.mem = m at same
    rw [same]

/-- `write` leaves the sysvars. -/
theorem write_sysvars (signer : CallSigner ι) (p : Query.Cursor ι) (s t : SvmState) (group : Ptr)
    (hRoom : STACK_MEM_LO.toNat + signer.reserve.toNat ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : signer.write p s = .ok group t) : t.sysvars = s.sysvars := by
  cases signer with
  | seeds pda =>
    change pda.write p s = .ok group t at run
    unfold PdaSpecN.write at run
    cases h1 : pda.seed1 <;> cases h2 : pda.seed2 <;> simp only [h1, h2] at run <;>
      (obtain ⟨buf, mid, alloc, rest⟩ := (bind_ok_iff ..).mp run
       cases alloc
       cases rest
       rfl)
  | checked signer =>
    obtain ⟨u, ran, same, -⟩ := signer.write_frame p s hRoom
    obtain ⟨-, rfl⟩ := SvmStep.ok.inj (run.symm.trans ran)
    generalize mem : t.mem = m at same
    rw [same]
    rfl

end CallSigner

end LeanSVM.Verify.DslBoundCpiExt

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslBoundCpiExt.CallSigner."
