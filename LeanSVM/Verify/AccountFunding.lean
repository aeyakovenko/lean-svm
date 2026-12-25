import LeanSVM.Verify.SplTransferAuto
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

/-- Reaping preserves the external frame. The token program's rule keeps a protected account's lamports, so reaping
does not take it away. -/
theorem AgaveExternalIxStep.reap {ext : Pubkey} {off : IsOffCurvePda} {pda allowed : Pubkey → Prop}
    (step : AgaveExternalIxStep ext off pda allowed c raw) (h : LedgerFunds c) :
    AgaveExternalIxStep ext off pda allowed c (reapLedger raw) := by
  have stays {a b : ChainAcct} {k : Pubkey} (ha : c.accts k = some a) (more : a.lamports.toNat ≤ b.lamports.toNat) :
      b.lamports ≠ 0 := fun zero => by
    rw [zero] at more
    exact h.live k a ha (UInt64.toNat_inj.mp (Nat.le_zero.mp more))
  refine ⟨step.slotMono, ?_, ?_, ?_⟩
  · intro k a ha ne
    obtain ⟨lam, le, write⟩ := step.ownerRule k a ha ne
    exact ⟨lam, le, reapLedger_some.mpr ⟨write, stays (b := { a with lamports := lam }) ha le⟩⟩
  · exact fun pid k a ne old ha => step.assignZeroInit pid k a ne old (reapLedger_some.mp ha).1
  · intro eq
    obtain ⟨who, signed, rule⟩ := step.splTokenRule eq
    have there (k : Pubkey) (live : (c.acctOrEmpty k).owner = splTokenProgId) :
        c.accts k = some (c.acctOrEmpty k) := by
      cases get : c.accts k with
      | some a => simp [Chain.acctOrEmpty, get]
      | none =>
        rw [show c.acctOrEmpty k = ⟨k, Pubkey.zero, 0, ByteArray.empty, false⟩ by simp [Chain.acctOrEmpty, get]] at live
        exact absurd live (by decide : Pubkey.zero ≠ splTokenProgId)
    refine ⟨who, signed, fun k => ⟨fun token => ?_, fun mint => ?_, fun none_ b after live => ?_⟩⟩
    · have ha := there k token.1
      rcases (rule k).account token with ⟨b, hb, keep⟩ | auth
      · exact .inl ⟨b, reapLedger_some.mpr ⟨hb, stays ha keep.lamports⟩, keep⟩
      exact .inr auth
    · have ha := there k mint.1
      obtain ⟨b, hb, keep⟩ := (rule k).mint mint
      exact ⟨b, reapLedger_some.mpr ⟨hb, keep.live (h.live k _ ha)⟩, keep⟩
    · exact (rule k).newMint none_ b (reapLedger_some.mp after).1 live

/-- Native transfers move the same number of tokens and lamports. The equality is in
natural numbers so neither an underflow nor an overflow can preserve it accidentally. -/
def ReserveKept (s t : SvmState) (p : AccountView) : Prop :=
  t.readU32 (p.dataPtr + 109) ≠ 0 →
    s.readU32 (p.dataPtr + 109) ≠ 0 ∧
    (splBalance t p).toNat + (s.readU64 (p + ABI.accLamportsOffset)).toNat =
      (splBalance s p).toNat + (t.readU64 (p + ABI.accLamportsOffset)).toNat

theorem SplTransferAuto.SplTransferPostGen.reserves {s t : SvmState}
    {src mint dst authority : AccountView} {amt : UInt64}
    (post : SplTransferAuto.SplTransferPostGen s t src mint dst authority amt)
    (ne : accKey s src ≠ accKey s dst) :
    ReserveKept s t src ∧ ReserveKept s t dst := by
  obtain ⟨_, lo, hi, debit, credit⟩ := post.effect.2.resolve_left (fun same => ne same.1)
  obtain ⟨sub, add⟩ := post.lamports ne
  unfold ReserveKept
  rw [post.srcNative, post.dstNative, debit, credit, u64_sub_toNat_noWrap lo, u64_add_toNat_noWrap hi]
  constructor
  · intro native
    rw [ite_eq_right native] at sub
    exact ⟨native, by omega⟩
  · intro native
    have srcNative := bne_iff_ne.mp ((post.distinct ne).2.trans (bne_iff_ne.mpr native))
    rw [ite_eq_right srcNative] at add
    exact ⟨native, by omega⟩

/-- Lift a transfer receipt to the committed account. The witness for the input key and the
    equalities for the two records come from the transaction's serializer and readback. -/
theorem ReserveKept.readback {s t : SvmState} {p : AccountView} {a b : ChainAcct}
    (flow : ReserveKept s t p) (own : a.owner = splTokenProgId) (size : a.data.size = 165)
    (flag : s.readU32 (p.dataPtr + 109) = a.splIsNative)
    (amt : splBalance s p = a.splAmount) (lam : s.readU64 (p + ABI.accLamportsOffset) = a.lamports)
    (flag' : b.splIsNative = t.readU32 (p.dataPtr + 109))
    (amt' : b.splAmount = splBalance t p) (lam' : b.lamports = t.readU64 (p + ABI.accLamportsOffset))
    (native : NativeAccount b) :
    NativeAccount a ∧ b.splAmount.toNat + a.lamports.toNat = a.splAmount.toNat + b.lamports.toNat := by
  obtain ⟨old, eq⟩ := flow (fun zero => native.2.2 (flag'.trans zero))
  rw [amt', lam', ← amt, ← lam]
  exact ⟨⟨own, size, fun zero => old (flag.trans zero)⟩, eq⟩

/-- A frame can include updated accounts when their native reserve is preserved exactly. -/
theorem NativeAccounting.of_transfers
    (paid : ∀ k b, raw.accts k = some b → NativeAccount b → ∃ a, c.accts k = some a ∧
      NativeAccount a ∧ b.splAmount.toNat + a.lamports.toNat = a.splAmount.toNat + b.lamports.toNat) :
    NativeAccounting c raw := by
  intro k b hb nb
  obtain ⟨a, ha, na, flow⟩ := paid k b hb nb
  exact .inl ⟨a, ha, na, Nat.le_of_eq flow⟩

open AgaveAuto ExitViewAuto

/-- A clean account may receive lamports, for instance as the destination of a close. -/
structure CreditFrame (c post : Chain) (dirty : Pubkey → Prop) extends AccountFrame c post dirty where
  credit : ∀ k a b, ¬ dirty k → c.accts k = some a → post.accts k = some b →
    a.lamports.toNat ≤ b.lamports.toNat

variable {D : Pubkey → Prop} {n : Nat} {ix : ByteArray} {pid : Pubkey}

theorem CreditFrame.accounting (f : CreditFrame c raw D)
    (clear : ∀ k, D k → ∀ b, raw.accts k = some b → ¬ NativeAccount b) : NativeAccounting c raw := by
  intro k b hb nb
  have clean : ¬ D k := fun dirty => clear k dirty b hb nb
  cases old : c.accts k with
  | none => exact absurd ((f.absent k clean old b hb).2.symm.trans nb.2.1) (by decide)
  | some a =>
    obtain ⟨z, hz, own, data, _⟩ := f.present k a clean old
    cases Option.some.inj (hz.symm.trans hb)
    have le := f.credit _ _ _ clean old hz
    unfold NativeAccount ChainAcct.splIsNative at nb
    rw [own, data] at nb
    exact .inl ⟨a, rfl, nb, by
      unfold ChainAcct.splAmount
      rw [data]
      exact Nat.add_le_add_left le _⟩

theorem ExitViewAuto.ExistingFunded.creditFrame {b : TxSlotBundle c ms sg ix pid n}
    {W : Ptr → Prop} {slots : List Nat} (funded : ExistingFunded c ms)
    (frame : MemStackOr b.sPre post W) (avoid : SlotsAvoid c ms sg D W)
    (cover : ∀ x, W x → b.inDirtySlots slots x)
    (keys : ∀ i : Fin n, i.val ∈ slots → D (b.key i) ∨
      ∃ z, (commitTx c ms sg post).accts (b.key i) = some z ∧ (b.acct i).lamports.toNat ≤ z.lamports.toNat) :
    CreditFrame c (commitTx c ms sg post) D := by
  refine ⟨funded.frameOfWrites frame avoid cover fun i h => (keys i h).imp_right
    fun ⟨_, hz, _⟩ gone => (nomatch hz.symm.trans gone), ?_⟩
  intro k a z clean old hz
  by_cases hit : ∃ i : Fin n, b.key i = k ∧ i.val ∈ slots
  · obtain ⟨i, rfl, hi⟩ := hit
    obtain ⟨_, eq, le⟩ := (keys i hi).resolve_left clean
    cases Option.some.inj (eq.symm.trans hz)
    exact (show b.acct i = a from acctOrEmpty_eq_of_lookup old) ▸ le
  have same := b.commitTx_untouched_of_memStackOr rfl (frame.weaken cover)
    (key := k) (fun i _ eq mem => hit ⟨i, eq, mem⟩) (fun no => nomatch old.symm.trans no) (funded k)
  cases Option.some.inj (hz.symm.trans (same.trans old))
  exact Nat.le_refl _

theorem ExitViewAuto.ExistingFunded.slotCreditFrame {b : TxSlotBundle c ms sg ix pid n} {slots : List Nat}
    (funded : ExistingFunded c ms) (frame : MemStackOr b.sPre post (b.inDirtySlots slots))
    (keys : ∀ i : Fin n, i.val ∈ slots → D (b.key i)) : CreditFrame c (commitTx c ms sg post) D :=
  funded.creditFrame frame (SlotsAvoid.of_dirtySlots keys) (fun _ => id) fun i hi => .inl (keys i hi)

theorem ExitViewAuto.ExistingFunded.mixedCreditFrame {b : TxSlotBundle c ms sg ix pid n} {whole data : List Nat}
    (funded : ExistingFunded c ms)
    (frame : MemStackOr b.sPre post fun x => b.inDirtySlots whole x ∨ b.inDirtyDataSlots data x)
    (full : ∀ i : Fin n, i.val ∈ whole → D (b.key i)) (partialKeys : ∀ i : Fin n, i.val ∈ data → D (b.key i)) :
    CreditFrame c (commitTx c ms sg post) D := by
  refine funded.slotCreditFrame (b := b) (slots := whole ++ data) (frame.weaken ?_) fun i hi =>
    (List.mem_append.mp hi).elim (full i) (partialKeys i)
  rintro x (⟨i, hi, nd, hit⟩ | sub)
  · exact ⟨i, List.mem_append_left _ hi, nd, hit⟩
  obtain ⟨i, hi, nd, hit⟩ := b.inDirtyDataSlots_sub_inDirtySlots sub
  exact ⟨i, List.mem_append_right _ hi, nd, hit⟩

theorem ExitViewAuto.ExistingFunded.dataCreditFrame {b : TxSlotBundle c ms sg ix pid n}
    {slots : List Nat} (funded : ExistingFunded c ms) (frame : MemStackOr b.sPre post (b.inDirtyDataSlots slots))
    (keys : ∀ i : Fin n, i.val ∈ slots → D (b.key i)) : CreditFrame c (commitTx c ms sg post) D :=
  funded.slotCreditFrame (b := b) (frame.weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots) keys

/-- A committed account of a different size cannot be a native token account. -/
theorem NativeAccount.exclude {k : Pubkey} {z : ChainAcct} (write : raw.accts k = some z)
    (size : z.data.size ≠ 165) : ∀ b, raw.accts k = some b → ¬ NativeAccount b := by
  intro b read native
  cases Option.some.inj (write.symm.trans read)
  exact size native.2.1

end LeanSVM.Verify
#print axioms LeanSVM.Verify.NativeAccount.exclude
#print axioms LeanSVM.Verify.ExitViewAuto.ExistingFunded.creditFrame
#print axioms LeanSVM.Verify.ExitViewAuto.ExistingFunded.dataCreditFrame
#print axioms LeanSVM.Verify.ExitViewAuto.ExistingFunded.slotCreditFrame
#print axioms LeanSVM.Verify.ExitViewAuto.ExistingFunded.mixedCreditFrame
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CreditFrame."
#print axioms LeanSVM.Verify.ReserveKept.readback
#print axioms LeanSVM.Verify.NativeAccounting.of_transfers
#print axioms LeanSVM.Verify.SplTransferAuto.SplTransferPostGen.reserves
#print axioms LeanSVM.Verify.AgaveExternalIxStep.reap
#print axioms LeanSVM.Verify.AgaveExternalIxStep.native_of_ne
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.LedgerFunds."
