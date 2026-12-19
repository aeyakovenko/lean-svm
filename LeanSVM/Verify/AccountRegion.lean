import LeanSVM.Verify.World
import LeanSVM.Verify.Hygiene

/-! Direct account mapping at a single instruction. A successful store can extend the mapped
buffer. The program's serialized logical length, used later by CPI and commit, is separate. -/
namespace LeanSVM.Verify

structure AccountRegion where
  mapped : Nat
  reserved : Nat
  writable : Bool
  delta : Int

namespace AccountRegion

def initial (a : ChainAcct) (program : Pubkey) (writable : Bool) (delta : Int) : AccountRegion :=
  ⟨a.data.size, a.data.size + ABI.maxPermittedDataIncrease.toNat, writable && a.owner == program, delta⟩

abbrev fits (mapped off width : Nat) := off + width ≤ mapped

/-- Loads never trigger growth. Only the current mapped bytes can be read. -/
def load (r : AccountRegion) (off width : Nat) : Bool := decide (fits r.mapped off width)

/-- Agave grows to the largest permitted length, which can exceed the end of the store.
A shrink elsewhere in the transaction can make the net resize delta negative. -/
def limit (r : AccountRegion) :=
  min r.reserved (min MAX_ACCOUNT_DATA_LEN.toNat
    (r.mapped + (Int.ofNat MAX_TX_DATA_ALLOC.toNat - r.delta).toNat))

def store (r : AccountRegion) (off width : Nat) : Option AccountRegion :=
  if r.writable then
    if fits r.mapped off width then some r
    else if fits r.limit off width then
      some {r with mapped := r.limit, delta := r.delta + Int.ofNat (r.limit - r.mapped)}
    else none
  else none

theorem load_iff (r : AccountRegion) (off width : Nat) :
    r.load off width = true ↔ off + width ≤ r.mapped := by simp [load, fits]

theorem load_oob {r : AccountRegion} {off width : Nat} (outside : r.mapped < off + width) :
    r.load off width = false := by
  simp [load, fits, Nat.not_le.mpr outside]

/-- Any load past the initial serialized length faults, even inside the 10 KiB growth reserve. -/
theorem initial_load_oob (a : ChainAcct) (program : Pubkey) (writable : Bool) (delta : Int)
    {off width : Nat} (outside : a.data.size < off + width) :
    (initial a program writable delta).load off width = false :=
  load_oob outside

/-- Explicit SIMD-0460 reserve boundary: bytes in `[a.data.size, a.data.size + 10240)` are not readable. -/
theorem initial_load_reserved_faults (a : ChainAcct) (program : Pubkey) (writable : Bool) (delta : Int)
    {off width : Nat} (outside : a.data.size < off + width)
    (_inReserve : off + width ≤ a.data.size + ABI.maxPermittedDataIncrease.toNat) :
    (initial a program writable delta).load off width = false :=
  initial_load_oob a program writable delta outside

theorem store_in_bounds {r : AccountRegion} {off width : Nat}
    (write : r.writable = true) (ok : off + width ≤ r.mapped) : r.store off width = some r := by
  simp [store, write, fits, ok]

theorem store_readOnly {r : AccountRegion} {off width : Nat} (ro : r.writable = false) :
    r.store off width = none := by
  simp [store, ro]

theorem initial_store_readOnly (a : ChainAcct) (program : Pubkey) (delta : Int) (off width : Nat) :
    (initial a program false delta).store off width = none :=
  store_readOnly (by simp [initial])

theorem initial_store_foreign (a : ChainAcct) (program : Pubkey) (writable : Bool) (delta : Int)
    (off width : Nat) (foreign : a.owner ≠ program) :
    (initial a program writable delta).store off width = none :=
  store_readOnly (by simp [initial, beq_eq_false_iff_ne.mpr foreign])

theorem growth {r : AccountRegion} {off width : Nat} (outside : r.mapped < off + width) :
    (r.store off width).isSome = true ↔ r.writable = true ∧ off + width ≤ r.reserved ∧
      off + width ≤ MAX_ACCOUNT_DATA_LEN.toNat ∧
      off + width - r.mapped ≤ (Int.ofNat MAX_TX_DATA_ALLOC.toNat - r.delta).toNat := by
  simp only [store, fits, Nat.not_le.mpr outside, ↓reduceIte, limit, Nat.le_min, Nat.sub_le_iff_le_add']
  split
  · split
    all_goals simp only [*, Option.isSome_some, Option.isSome_none, true_and, Bool.false_eq_true, iff_self]
  simp [*]

theorem readable_after_store {r t : AccountRegion} {off width : Nat} (ok : r.store off width = some t) :
    t.load off width = true ∧ r.mapped ≤ t.mapped ∧ t.reserved = r.reserved := by
  unfold store at ok
  split at ok
  · split at ok
    · cases ok
      exact ⟨(load_iff ..).mpr (by assumption), Nat.le_refl _, rfl⟩
    split at ok
    · cases ok
      exact ⟨(load_iff ..).mpr (by assumption), Nat.le_trans
        (Nat.le_of_not_ge (by assumption)) (by assumption), rfl⟩
    contradiction
  contradiction

end AccountRegion
end LeanSVM.Verify
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.AccountRegion."
