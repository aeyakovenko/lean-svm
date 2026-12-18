import LeanSVM.Verify.ExitViewAuto
import LeanSVM.Verify.MessageLayer
import LeanSVM.Verify.Hygiene

/-! Funding at transaction boundaries. An instruction may leave a zero balance until commit.
Native SPL backing is a separate condition from deletion of zero-lamport records. -/
set_option autoImplicit false
namespace LeanSVM.Verify
open LeanSVM

def NativeAccount (a : ChainAcct) : Prop :=
  a.owner = splTokenProgId ∧ a.data.size = 165 ∧ a.splIsNative ≠ 0

structure LedgerFunds (c : Chain) : Prop where
  live : ∀ k a, c.accts k = some a → a.lamports ≠ 0
  backed : ∀ k a, c.accts k = some a → NativeAccount a → a.splAmount < a.lamports

variable {c raw : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {post : SvmState}

theorem LedgerFunds.transfer (h : LedgerFunds c) (ms : List TxAccMeta) : ExitViewAuto.TransferFunds c ms :=
  ⟨fun k _ => h.live k, fun k _ a ha own size native => h.backed k a ha ⟨own, size, native⟩⟩

/-- A transfer or SOL credit maintains the excess lamports. Initialization and SyncNative
calculate the amount from the stored rent reserve. Deleted keys have no obligation. -/
def NativeAccounting (c raw : Chain) : Prop :=
  ∀ k b, raw.accts k = some b → NativeAccount b →
    (∃ a, c.accts k = some a ∧ NativeAccount a ∧
      b.splAmount.toNat + a.lamports.toNat ≤ a.splAmount.toNat + b.lamports.toNat) ∨
    (b.splNativeReserve ≠ 0 ∧ b.splAmount.toNat + b.splNativeReserve.toNat = b.lamports.toNat)

/-- No token-specific arithmetic is needed for a step that frames native records. -/
theorem NativeAccounting.of_frame (frame : ∀ k b, raw.accts k = some b → NativeAccount b → c.accts k = some b) :
    NativeAccounting c raw :=
  fun k b hb nb => .inl ⟨b, frame k b hb nb, nb, Nat.le_refl _⟩

theorem LedgerFunds.after_native (h : LedgerFunds c) (acc : NativeAccounting c raw) :
    ∀ k b, raw.accts k = some b → NativeAccount b → b.splAmount < b.lamports := by
  intro k b hb nb
  apply UInt64.lt_iff_toNat_lt.mpr
  rcases acc k b hb nb with ⟨a, ha, na, le⟩ | ⟨pos, eq⟩
  · have := UInt64.lt_iff_toNat_lt.mp (h.backed k a ha na)
    omega
  · have positive : 0 < b.splNativeReserve.toNat := UInt64.lt_iff_toNat_lt.mp (UInt64.pos_iff_ne_zero.mpr pos)
    omega

/-- A write of zero is deleted by commitTx itself, including for duplicate metas. -/
theorem LedgerFunds.commit (h : LedgerFunds c) (acc : NativeAccounting c (commitTx c ms sg post)) :
    LedgerFunds (commitTx c ms sg post) := by
  refine ⟨?_, h.after_native acc⟩
  intro k a ha
  cases wr : metaIsWritable ms k with
  | false => exact h.live k a ((commitTx_not_writable_eq c ms sg post wr).symm.trans ha)
  | true =>
    obtain ⟨_, _, _, _, write⟩ := commitTx_writable_slot c ms sg post wr
    dsimp only at write
    rw [write] at ha
    split at ha
    · cases ha
    · rename_i nz
      cases ha
      exact fun eq => nz (beq_iff_eq.mpr eq)

private def survivor (o : Option ChainAcct) : Option ChainAcct :=
  o.filter fun a => a.lamports != 0

private theorem survivor_some {o : Option ChainAcct} {a : ChainAcct} :
    survivor o = some a ↔ o = some a ∧ a.lamports ≠ 0 := by
  cases o with
  | none => simp [survivor]
  | some b =>
    simp [survivor, Option.filter]
    constructor
    · rintro ⟨nz, rfl⟩
      exact ⟨rfl, nz⟩
    · rintro ⟨rfl, nz⟩
      exact ⟨nz, rfl⟩

/-- Remove empty records only after the last instruction in the external transaction. -/
def reapLedger (raw : Chain) : Chain :=
  {raw with accts := fun k => survivor (raw.accts k)
            keysConsistent := fun k a ha => raw.keysConsistent k a (survivor_some.mp ha).1}

theorem reapLedger_some {k : Pubkey} {a : ChainAcct} :
    (reapLedger raw).accts k = some a ↔ raw.accts k = some a ∧ a.lamports ≠ 0 := survivor_some

theorem LedgerFunds.reap (h : LedgerFunds c) (acc : NativeAccounting c raw) :
    LedgerFunds (reapLedger raw) :=
  ⟨fun _ _ ha => (reapLedger_some.mp ha).2, fun k b hb => h.after_native acc k b (reapLedger_some.mp hb).1⟩

/-- Deletion is observable as absence on the next lookup. -/
theorem reapLedger_zero {k : Pubkey} {a : ChainAcct} (ha : raw.accts k = some a) (zero : a.lamports = 0) :
    (reapLedger raw).accts k = none := by
  change survivor (raw.accts k) = none
  simp [ha, zero, survivor, Option.filter]

/-- An external program other than SPL can only add lamports to a native SPL account.
A new assignment has zero data, including all four bytes of the native flag. -/
theorem AgaveExternalIxStep.native_of_ne {ext : Pubkey} {off : IsOffCurvePda} {pda allowed : Pubkey → Prop}
    (step : AgaveExternalIxStep ext off pda allowed c raw) (ne : ext ≠ splTokenProgId) :
    NativeAccounting c raw := by
  intro k b hb nb
  by_cases prior : ∃ a, c.accts k = some a ∧ a.owner = splTokenProgId
  · obtain ⟨a, ha, own⟩ := prior
    obtain ⟨lam, le, write⟩ := step.ownerRule k a ha (fun e => ne (e.symm.trans own))
    cases Option.some.inj (hb.symm.trans write)
    exact .inl ⟨a, ha, nb, Nat.add_le_add_left le _⟩
  have fresh : c.accts k = none ∨ ∃ a, c.accts k = some a ∧ a.owner ≠ splTokenProgId := by
    cases old : c.accts k with
    | none => exact .inl rfl
    | some a => exact .inr ⟨a, rfl, fun own => prior ⟨a, old, own⟩⟩
  have zero := step.assignZeroInit _ k b ne.symm fresh hb nb.1
  have size := nb.2.1
  apply False.elim
  apply nb.2.2
  unfold ChainAcct.splIsNative byteArrayReadU32
  rw [zero 109 (by omega), zero (109 + 1) (by omega), zero (109 + 2) (by omega), zero (109 + 3) (by omega)]
  rfl

/-- Reaping preserves the external frame. A protected SPL record needs a positive balance
if it remains initialized. A closed account need not survive. -/
theorem AgaveExternalIxStep.reap {ext : Pubkey} {off : IsOffCurvePda} {pda allowed : Pubkey → Prop}
    (step : AgaveExternalIxStep ext off pda allowed c raw) (h : LedgerFunds c)
    (spl : ext = splTokenProgId → ∀ k a, raw.accts k = some a → a.isInitSplTokenV1 → a.lamports ≠ 0) :
    AgaveExternalIxStep ext off pda allowed c (reapLedger raw) := by
  refine ⟨step.slotMono, ?_, ?_, ?_⟩
  · intro k a ha ne
    obtain ⟨lam, le, write⟩ := step.ownerRule k a ha ne
    refine ⟨lam, le, reapLedger_some.mpr ⟨write, ?_⟩⟩
    have := UInt64.lt_iff_toNat_lt.mp (UInt64.pos_iff_ne_zero.mpr (h.live k a ha))
    change lam ≠ 0
    apply UInt64.pos_iff_ne_zero.mp
    apply UInt64.lt_iff_toNat_lt.mpr
    omega
  · exact fun pid k a ne old ha => step.assignZeroInit pid k a ne old (reapLedger_some.mp ha).1
  · intro eq
    obtain ⟨who, signed, rule⟩ := step.splTokenRule eq
    refine ⟨who, signed, fun k a ha init => ?_⟩
    rcases rule k a ha init with ⟨b, hb, ib, keep⟩ | auth
    · exact .inl ⟨b, reapLedger_some.mpr ⟨hb, spl eq k b hb ib⟩, ib, keep⟩
    exact .inr auth

end LeanSVM.Verify
#print axioms LeanSVM.Verify.AgaveExternalIxStep.reap
#print axioms LeanSVM.Verify.AgaveExternalIxStep.native_of_ne
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.LedgerFunds."
