import LeanSVM.Verify.ProgramSigns

/-! `DerivedIsTheProgramsOwn` can hold: a model needs no cryptography. -/
set_option autoImplicit false

namespace LeanSVM.Verify.ProgramSignsTest
open LeanSVM.Verify.DslPdaExt (IsProgramAddress)

/-- For any program and seed list, unless they derive the incinerator's address, which nobody knows how to find. -/
example (progId : Pubkey) (entrypoint : Ptr → SolanaM Unit) (seeds : List UInt8) (bump : UInt8)
    (noBurn : ¬ IsProgramAddress seeds bump progId incineratorId) :
    ∃ dep : Deployment, dep.progId = progId ∧ DerivedIsTheProgramsOwn dep seeds bump :=
  ⟨{ progId, entrypoint, isOffCurve := IsProgramAddress seeds bump progId,
     isProgPda := IsProgramAddress seeds bump progId, userSigns := fun _ => True, pdaSigns := fun _ => False },
    rfl, fun _ derived => ⟨derived, derived, id, fun same => noBurn (same ▸ derived)⟩⟩

/-- Two seed lists of one program at once, while addresses of others sign calls into it. -/
example (progId : Pubkey) (entrypoint : Ptr → SolanaM Unit) (one two : List UInt8) (b₁ b₂ : UInt8)
    (noBurn : ¬ IsProgramAddress one b₁ progId incineratorId ∧ ¬ IsProgramAddress two b₂ progId incineratorId) :
    ∃ dep : Deployment, dep.progId = progId ∧
      (∀ k, ¬ IsProgramAddress one b₁ progId k → ¬ IsProgramAddress two b₂ progId k → dep.pdaSigns k) ∧
      DerivedIsTheProgramsOwn dep one b₁ ∧ DerivedIsTheProgramsOwn dep two b₂ := by
  let mine : Pubkey → Prop := fun k => IsProgramAddress one b₁ progId k ∨ IsProgramAddress two b₂ progId k
  let dep : Deployment :=
    { progId := progId
      entrypoint := entrypoint
      isOffCurve := fun _ => True
      isProgPda := mine
      userSigns := fun _ => True
      pdaSigns := fun k => ¬ mine k }
  have own : ∀ k, mine k → k ≠ incineratorId → dep.isOffCurve k ∧ dep.isProgPda k ∧ ¬ dep.pdaSigns k ∧
      k ≠ incineratorId := fun _ is other => ⟨trivial, is, fun not_ => not_ is, other⟩
  exact ⟨dep, rfl, fun _ a b is => is.elim a b,
    fun k derived => own k (.inl derived) fun same => noBurn.1 (same ▸ derived),
    fun k derived => own k (.inr derived) fun same => noBurn.2 (same ▸ derived)⟩

end LeanSVM.Verify.ProgramSignsTest
