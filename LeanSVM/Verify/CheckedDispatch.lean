import LeanSVM.Verify.CheckedDispatchPrelude
import LeanSVM.Verify.DispatchRows
import LeanSVM.Verify.Specs
import LeanSVM.Verify.Memory
import LeanSVM.Compiler.RuntimeContractCore

/-!
Generic opcode tables (`selectOp`, `dispatchRows`), account counts and account readback. Nothing here speaks of an ELF.
-/
set_option autoImplicit false
namespace LeanSVM.Verify.CheckedDispatch
open LeanSVM LeanSVM.Input LeanSVM.Verify
open LeanSVM.Compiler.ExecutionContract
theorem runEntry_ok_iff {dispatch : Ptr → SolanaM Unit} {input : Ptr} {s post : SvmState} :
    SolanaM.runEntry (dispatch input) s = (0, post) ↔ dispatch input s = .ok () post := by
  unfold SolanaM.runEntry
  cases h : dispatch input s with
  | ok u t =>
    cases u
    simp
  | err code t =>
    by_cases hz : code = 0
    · simp [hz, Err.customBase]
    · simp [hz]
/-- A succeeding entrypoint ran the handler `h` that `dispatch` routes to (`hEq`), with the same post-state. -/
theorem handler_ok_of_entry {dispatch h : Ptr → SolanaM Unit} {input : Ptr} {s post : SvmState}
    (hEq : dispatch input s = h input s) (hEntry : SolanaM.runEntry (dispatch input) s = (0, post)) :
    h input s = .ok () post :=
  hEq.symm.trans (runEntry_ok_iff.mp hEntry)
theorem opcode_prefix_ok {op : UInt8} {input : Ptr} {s : SvmState} (hOp : OpcodeInput op input s) :
    ∃ (n : UInt64) (acc : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr),
      parseIxOnly input s = .ok (n, acc, ix, pid) s ∧
      SolanaM.require (ix.len ≥ 1) Err.invalidInstructionData s = .ok () s ∧
      loadU8 ix.ptr 0 s = .ok op s := by
  obtain ⟨n, acc, ix, pid, hParse, hLen, hByte⟩ := hOp
  refine ⟨n, acc, ix, pid, hParse,
    require_succeeds _ _ s (decide_eq_true (UInt64.le_iff_toNat_le.mpr hLen)), ?_⟩
  change SvmStep.ok (s.readU8 (ix.ptr + 0)) s = SvmStep.ok op s
  rw [u64_add_0, hByte]
theorem op_ne_of_lt_le {op k : UInt8} {n : Nat} (hGe : n ≤ op.toNat) (hLt : k.toNat < n) :
    op ≠ k := fun h => by
  subst h
  omega
theorem dispatchRows_eq (rows : OpcodeRows) (bad : UInt64) {op : UInt8} {input : Ptr} {s : SvmState}
    (hOp : OpcodeInput op input s) : dispatchRows rows bad input s = selectOp rows bad op input s := by
  obtain ⟨_, _, _, _, hP, hR, hL⟩ := opcode_prefix_ok hOp
  simp only [dispatchRows, bind_ok hP, bind_ok hR, bind_ok hL]

theorem selectOp_iff {rows : OpcodeRows} {bad : UInt64} {op : UInt8} {input : Ptr} {s post : SvmState}
    (unique : (rows.map Prod.fst).Nodup) :
    selectOp rows bad op input s = .ok () post ↔ ∃ h, (op, h) ∈ rows ∧ h input s = .ok () post := by
  induction rows with
  | nil => simp [selectOp, SolanaM.fail]
  | cons row rows ih =>
    obtain ⟨k, f⟩ := row
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp unique
    rw [selectOp]
    by_cases eq : op = k
    · subst op
      have absent (h : Ptr → SolanaM Unit) : (k, h) ∉ rows :=
        fun mem => fresh (List.mem_map.mpr ⟨_, mem, rfl⟩)
      simp [absent]
    · simpa [eq] using ih tail

theorem dispatchRows_iff {rows : OpcodeRows} {bad : UInt64} {input : Ptr} {s post : SvmState}
    (unique : (rows.map Prod.fst).Nodup) :
    dispatchRows rows bad input s = .ok () post ↔
      ∃ h, (∃ op, OpcodeInput op input s ∧ (op, h) ∈ rows) ∧ h input s = .ok () post := by
  constructor
  · intro run
    obtain ⟨⟨n, acc, ix, pid⟩, t, parse, next⟩ := (bind_ok_iff ..).mp run
    cases PureM.parseIxOnly input s _ t parse
    obtain ⟨_, _, check, _⟩ := (bind_ok_iff ..).mp next
    have parsed : OpcodeInput (s.readU8 ix.ptr) input s :=
      ⟨n, acc, ix, pid, parse, UInt64.le_iff_toNat_le.mp (of_decide_eq_true ((require_ok_iff ..).mp check).1), rfl⟩
    obtain ⟨h, mem, ok⟩ := (selectOp_iff unique).mp ((dispatchRows_eq rows bad parsed).symm.trans run)
    exact ⟨h, ⟨_, parsed, mem⟩, ok⟩
  · rintro ⟨h, ⟨op, parsed, mem⟩, ok⟩
    exact (dispatchRows_eq rows bad parsed).trans ((selectOp_iff unique).mpr ⟨h, mem, ok⟩)

theorem selectOp_past {rows : OpcodeRows} {bad : UInt64} {op : UInt8} {input : Ptr} {s : SvmState}
    {n : Nat} (ge : n ≤ op.toNat) (lt : rows.all (fun r => r.1.toNat < n)) :
    selectOp rows bad op input s = .err bad s := by
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at lt
    have ne : op ≠ r.1 := fun e => Nat.not_lt_of_le ge (e ▸ lt.1)
    simpa [selectOp, ne] using ih lt.2
theorem u64_add_mul_toNat_noWrap {base i stride : UInt64}
    (hNW : base.toNat + i.toNat * stride.toNat < 2 ^ 64) :
    (base + i * stride).toNat = base.toNat + i.toNat * stride.toNat := by
  have hm : (i * stride).toNat = i.toNat * stride.toNat := by
    rw [UInt64.toNat_mul]
    exact Nat.mod_eq_of_lt (by omega)
  rw [UInt64.toNat_add, hm]
  exact Nat.mod_eq_of_lt (by omega)
theorem fieldFits {base size off width : Nat} (bound : base + size ≤ 2 ^ 64) (fit : off + width ≤ size) :
    base + off + width ≤ 2 ^ 64 := by omega

theorem byteFits {base size off : Nat} (bound : base + size ≤ 2 ^ 64) (fit : off < size) :
    base + off < 2 ^ 64 := by omega

theorem accMemEq_readU8_off {s₁ s₂ : SvmState} (h : AccMemEq s₁ s₂) (b o : Ptr)
    (hLo : ACC_MEM_LO.toNat ≤ b.toNat) (hNW : b.toNat + o.toNat < 2 ^ 64) :
    s₁.readU8 (b + o) = s₂.readU8 (b + o) := by
  have hB := u64_add_toNat_noWrap hNW
  exact h.readU8 (by omega)
theorem accMemEq_readU32_off {s₁ s₂ : SvmState} (h : AccMemEq s₁ s₂) (b o : Ptr)
    (hLo : ACC_MEM_LO.toNat ≤ b.toNat) (hNW : b.toNat + o.toNat + 4 ≤ 2 ^ 64) :
    s₁.readU32 (b + o) = s₂.readU32 (b + o) := by
  have hB := u64_add_toNat_noWrap (a := b) (b := o) (by omega)
  exact h.readU32 (by omega) (by omega)
theorem accMemEq_readU64_off {s₁ s₂ : SvmState} (h : AccMemEq s₁ s₂) (b o : Ptr)
    (hLo : ACC_MEM_LO.toNat ≤ b.toNat) (hNW : b.toNat + o.toNat + 8 ≤ 2 ^ 64) :
    s₁.readU64 (b + o) = s₂.readU64 (b + o) := by
  have hB := u64_add_toNat_noWrap (a := b) (b := o) (by omega)
  exact h.readU64 (by omega) (by omega)
theorem accMemEq_readPubkey_off {s₁ s₂ : SvmState} (h : AccMemEq s₁ s₂) (b o : Ptr)
    (hLo : ACC_MEM_LO.toNat ≤ b.toNat) (hNW : b.toNat + o.toNat + 32 ≤ 2 ^ 64) :
    readPubkey s₁ (b + o) = readPubkey s₂ (b + o) := by
  have hB := u64_add_toNat_noWrap (a := b) (b := o) (by omega)
  exact h.readPubkey (by omega) (by omega)

/-- Chain two successful runs when the second instruction ignores the first result. -/
theorem seq_ok {α β : Type} {m : SolanaM α} {f : SolanaM β} {v : α} {r : β} {s u t : SvmState}
    (h : m s = .ok v u) (next : f u = .ok r t) : (m >>= fun _ => f) s = .ok r t :=
  (bind_ok (f := fun _ => f) h).trans next

end LeanSVM.Verify.CheckedDispatch
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CheckedDispatch."
