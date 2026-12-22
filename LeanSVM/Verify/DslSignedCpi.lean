import LeanSVM.Verify.DslPdaSigner
import LeanSVM.Verify.DslBoundCpiExt
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslSignedCpi

`SignedCpiHandler`: update two accounts, then send one CPI that the program signs for `authority` (`lean-svm#137`).

```
def pay : SignedCpiHandler (Fin 4) 8 UInt64 Unit where
  authority := vaultAuthority          -- a `PdaCheck`: seeds and account
  ...
  target    := .field 0 32             -- the program to call: the key stored in account 0
  data      := fun amount _ _ => .u8 3 (.u64 amount .nil)
  entries   := fun _ _ _ => .cons 1 true false (.cons 2 false true .nil)
```

The author does not write a bump, a signer or a program id. The entry point finds the canonical address of `authority`,
rejects any other account, and signs with the seeds and the bump of that check. `DslPdaSignerRun` proves for a
successful run that the CPI signs for the key of this account and for no other key.

A handler that writes over a seed of `authority`, or whose reserves are too small, does not type-check.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslPdaExt

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslBoundCpiExt

/-- Check that `authority` is at the canonical address of its seeds, write `fields₁` and `fields₂` to the accounts
    `first` and `second`, and send one CPI signed for `authority`. -/
structure SignedCpiHandler (ι : Type) [DecidableEq ι] (len : UInt64) (α β : Type) where
  /-- The account that the program signs for. -/
  authority : PdaCheck ι
  first     : ι
  second    : ι
  specs     : List (ι × AccountSpec ι)
  distinct  : List (ι × ι) := []
  errAlias  : UInt64 := Err.invalidAccountData
  read      : Query ι len.toNat α
  compute   : α → UInt64 → Scalar β
  fields₁   : α → UInt64 → β → LeanSVM.Writes
  fields₂   : α → UInt64 → β → LeanSVM.Writes
  /-- The key of the program to call. `progSlot` must have this key. -/
  target    : TargetKey ι
  progSlot  : ι
  errTarget : UInt64 := Err.incorrectProgramId
  /-- The instruction data and the accounts `(slot, writable, signer)` of the CPI. -/
  data      : α → UInt64 → β → IxBytes
  entries   : α → UInt64 → β → BoundEntries ι
  /-- Stack bytes for the call tables (40 and 72 for each account) and for the instruction data, multiples of 8. -/
  reserve   : UInt64
  ixReserve : UInt64
  /-- The runtime signs with the id of the running program. -/
  owned     : authority.prog = .program := by rfl
  /-- The written fields do not overlap the seeds of `authority`, which are read again to sign. -/
  apart₁    : ∀ a slot b, authority.apartFrom first ((fields₁ a slot b).words.map Prod.fst) = true := by
    exact fun _ _ _ => rfl
  apart₂    : ∀ a slot b, authority.apartFrom second ((fields₂ a slot b).words.map Prod.fst) = true := by
    exact fun _ _ _ => rfl
  aligned   : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve := by decide
  ixAligned : ((ixReserve + 7) &&& 0xfffffffffffffff8) = ixReserve := by decide
  fits      : ∀ a slot b, 40 + 72 * (entries a slot b).list.length ≤ reserve.toNat := by
    exact fun _ _ _ => Nat.le_of_ble_eq_true rfl
  ixFits    : ∀ a slot b, (data a slot b).byteLen ≤ ixReserve.toNat := by
    exact fun _ _ _ => Nat.le_of_ble_eq_true rfl
  /-- The stack has room for the check (144), the clock (40), the signer (160) and the call. -/
  stack     : STACK_MEM_LO.toNat + ixReserve.toNat + reserve.toNat + 344 ≤ STACK_MEM_HI.toNat := by decide

namespace SignedCpiHandler
variable {ι α β : Type} [DecidableEq ι] {len : UInt64}

/-- INTERNAL. The CPI, signed with `signer`. -/
@[inline] def cpi (h : SignedCpiHandler ι len α β) (signer : PdaSigner ι) : BoundCpiSpecExt ι α β where
  target := h.target
  progSlot := h.progSlot
  reserve := h.reserve
  ixReserve := h.ixReserve
  data := h.data
  entries := h.entries
  signer := fun _ _ _ => some signer
  err := h.errTarget

/-- INTERNAL. The handler after the check, which gives `signer`. -/
@[inline] def handler (h : SignedCpiHandler ι len α β) (signer : PdaSigner ι) : VerifiedCpiHandler2 ι len α β where
  first := h.first
  second := h.second
  specs := h.specs
  distinct := h.distinct
  errAlias := h.errAlias
  read := h.read
  compute := h.compute
  fields₁ := h.fields₁
  fields₂ := h.fields₂
  after := (h.cpi signer).toAfter

/-- Check `authority`, then update the accounts and send the CPI. -/
@[inline] def run (h : SignedCpiHandler ι len α β) (clock : SolanaM UInt64) (p : Query.Cursor ι) : SolanaM Unit :=
  runWithSigner h.authority (fun signer => (h.handler signer).run clock) p h.owned

/-- The whole entry point. Compile it with `unroll_entry`. -/
@[inline] def entry {n : Nat} (h : SignedCpiHandler (Fin n) len α β) (clock : SolanaM UInt64) (input : Ptr)
    (dupErr : UInt64 := Err.invalidAccountData) : SolanaM Unit :=
  entryWithSigner n h.authority (fun signer => (h.handler signer).run clock) input dupErr h.owned

theorem bounded (h : SignedCpiHandler ι len α β) (hWf : ∀ p ∈ h.specs, p.2.WellFormed)
    (hRead : ∀ x, len.toNat ≤ x.ix.size →
      (∀ p ∈ h.specs, p.2.Sat x p.1) → (∀ p ∈ h.distinct, x.key p.1 ≠ x.key p.2) → h.read.bounded x)
    (signer : PdaSigner ι) : (h.handler signer).toCpiUpdate2.Bounded :=
  (h.handler signer).bounded hWf hRead

theorem safe (h : SignedCpiHandler ι len α β) {spec₁ spec₂ : AccountSpec ι}
    (hDist : (h.first, h.second) ∈ h.distinct ∨ (h.second, h.first) ∈ h.distinct)
    (hMem₁ : (h.first, spec₁) ∈ h.specs) (hWr₁ : spec₁.writable = true) (hOwn₁ : spec₁.owner = .program)
    (hMem₂ : (h.second, spec₂) ∈ h.specs) (hWr₂ : spec₂.writable = true) (hOwn₂ : spec₂.owner = .program)
    (hFields : ∀ x a slot b, len.toNat ≤ x.ix.size → (∀ p ∈ h.specs, p.2.Sat x p.1) →
      (∀ p ∈ h.distinct, x.key p.1 ≠ x.key p.2) → h.read.eval x = .ok a → (h.compute a slot).eval = .ok b →
      Contract.Fits spec₁.minSize.toNat (h.fields₁ a slot b).words ∧
      Contract.Fits spec₂.minSize.toNat (h.fields₂ a slot b).words)
    (signer : PdaSigner ι) : (h.handler signer).toCpiUpdate2.Safe :=
  (h.handler signer).safe hDist hMem₁ hWr₁ hOwn₁ hMem₂ hWr₂ hOwn₂ hFields

end SignedCpiHandler

end LeanSVM.Verify.DslPdaExt

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslPdaExt."
