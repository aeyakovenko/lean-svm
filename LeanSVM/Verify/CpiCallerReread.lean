import LeanSVM.Verify.CpiCallerFrame

/-! A serialized input stays valid at any state agreeing with it on `CallerHeaderByte`, once its
owner and lamports fields are re-read from that state (`validSerializedInput_reread`).  Strides,
hence every account pointer, are unchanged by the re-read (`accPtr_rereadSpecs`). -/

namespace LeanSVM.Verify.CpiCallerFrame

open LeanSVM LeanSVM.Verify

variable {s s' : SvmState} {input : Ptr} {accs : List SerializedAccSpec} {ixLen : UInt64} {k : Nat}

/-- Strides alone fix the account offsets. -/
theorem accOffsetNat_congr : ∀ {l l' : List SerializedAccSpec}, l.length = l'.length →
    (∀ j (hj : j < l.length) (hj' : j < l'.length), (l[j]'hj).stride = (l'[j]'hj').stride) →
    ∀ k, accOffsetNat l k = accOffsetNat l' k
  | [], [], _, _, _ => rfl
  | _ :: _, _ :: _, _, _, 0 => rfl
  | a :: l, b :: l', hl, hs, k + 1 => by
    have h0 : a.stride = b.stride := hs 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    simp only [accOffsetNat]
    rw [h0, accOffsetNat_congr (Nat.succ.inj hl)
      (fun j hj hj' => hs (j + 1) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hj')) k]
  | [], _ :: _, hl, _, _ => nomatch hl
  | _ :: _, [], hl, _, _ => nomatch hl

/-- `accs` with every owner and lamports field re-read from `s`. -/
def rereadSpecs (s : SvmState) (input : Ptr) (accs : List SerializedAccSpec) : List SerializedAccSpec :=
  accs.mapIdx fun j a =>
    { a with owner := readPubkey s (AccountView.ownerPtr (accPtr input accs j))
             lamports := s.readU64 (accPtr input accs j + ABI.accLamportsOffset) }

theorem rereadSpecs_length : (rereadSpecs s input accs).length = accs.length :=
  List.length_mapIdx

theorem rereadSpecs_getElem (h : k < (rereadSpecs s input accs).length) :
    (rereadSpecs s input accs)[k]'h =
      { accs[k]'(rereadSpecs_length ▸ h) with
        owner := readPubkey s (AccountView.ownerPtr (accPtr input accs k))
        lamports := s.readU64 (accPtr input accs k + ABI.accLamportsOffset) } :=
  List.getElem_mapIdx

theorem accOffsetNat_rereadSpecs (k : Nat) :
    accOffsetNat (rereadSpecs s input accs) k = accOffsetNat accs k :=
  accOffsetNat_congr rereadSpecs_length (fun _ _ _ => by rw [rereadSpecs_getElem]
                                                         rfl) k

theorem accPtr_rereadSpecs (k : Nat) :
    accPtr input (rereadSpecs s input accs) k = accPtr input accs k := by
  rw [accPtr, accOffsetNat_rereadSpecs, accPtr]

/-- A serialized input stays valid, for the re-read owners and lamports, at any state agreeing
with it on the layout bytes. -/
theorem validSerializedInput_reread (hv : ValidSerializedInput s input accs ixLen)
    (hEq : ∀ x, CallerHeaderByte input accs x → s'.mem x = s.mem x) :
    ValidSerializedInput s' input (rereadSpecs s' input accs) ixLen := by
  have hNo := hv.noWrap
  have hA := afterAccsPtr_toNat hv
  refine ⟨hv.aboveAccLo, ?_, Nat.lt_of_le_of_lt (Nat.le_of_eq rereadSpecs_length) hv.lenLt64, ?_, fun j hj => ?_, ?_,
    fun j hj hd => by
      rw [rereadSpecs_getElem] at hd ⊢
      exact hv.dupEarlier j (rereadSpecs_length ▸ hj) hd⟩
  · rw [totalAccsBytes, rereadSpecs_length, accOffsetNat_rereadSpecs]
    exact hNo
  · rw [rereadSpecs_length]
    exact (readU64_eq_of_memEqRange (by omega) fun x hx => hEq x (.inl hx)).trans hv.numAccsEq
  · have hj' : j < accs.length := rereadSpecs_length ▸ hj
    have hs := hv.slotsValid j hj'
    rw [accPtr_rereadSpecs, rereadSpecs_getElem]
    unfold ValidAccSlot at hs ⊢
    cases hd : (accs[j]'hj').isDup
    · simp only [hd, Bool.false_eq_true, ↓reduceIte, true_and] at hs ⊢
      have hp (o : UInt64) (ho : o.toNat ≤ 88) := hdr_add_toNat hv hj' hd ho
      have hpj := hv.accPtr_toNat (Nat.le_of_lt hj')
      have hT := accOffsetNat_add_stride_le_total hj'
      have hS := nonDup_stride_ge hv hj' hd
      have lay {y : Ptr} (hy : inSpanNat (accPtr input accs j) 40 y ∨
          inSpan (accPtr input accs j + ABI.accDataLenOffset) 8 y) : s'.mem y = s.mem y :=
        hEq y (.inr (.inr ⟨j, hj', by
          simp only [hd, Bool.false_eq_true, ↓reduceIte]
          exact hy⟩))
      have span (o w : UInt64) (fit : o.toNat + w.toNat ≤ 40) :
          (accPtr input accs j + o).toNat + w.toNat ≤ 2 ^ 64 ∧
            memEqRange s'.mem s.mem (accPtr input accs j + o) w := by
        have ho := hp o (by omega)
        refine ⟨by omega, fun y hy => lay (.inl ?_)⟩
        unfold inSpan at hy
        unfold inSpanNat
        omega
      have byte (o : UInt64) (fit : o.toNat + (1 : UInt64).toNat ≤ 40) :
          s'.mem (accPtr input accs j + o) = s.mem (accPtr input accs j + o) :=
        (span o 1 fit).2 _ ⟨Nat.le_refl _, Nat.lt_add_one _⟩
      exact ⟨(lay (.inl ⟨Nat.le_refl _, by omega⟩)).trans hs.1,
        (byte 1 (by decide)).trans hs.2.1, (byte 2 (by decide)).trans hs.2.2.1,
        (byte 3 (by decide)).trans hs.2.2.2.1,
        (readPubkey_eq_of_memEqRange (span 8 32 (by decide)).1 (span 8 32 (by decide)).2).trans
          hs.2.2.2.2.1,
        (readU64_eq_of_memEqRange (by
          have h80 := hp ABI.accDataLenOffset (by decide)
          have e80 : ABI.accDataLenOffset.toNat = 80 := rfl
          omega) fun y hy => lay (.inr hy)).trans hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2⟩
    · simp only [hd, ↓reduceIte] at hs ⊢
      exact ⟨(hEq _ (.inr (.inr ⟨j, hj', by simp only [hd, ↓reduceIte]⟩))).trans hs.1, hs.2⟩
  · rw [afterAccsPtr, rereadSpecs_length, accPtr_rereadSpecs]
    exact (readU64_eq_of_memEqRange (by omega) fun x hx => hEq x (.inr (.inl hx))).trans hv.ixLenEq

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM
  (Hygiene.auditNamespace "LeanSVM.Verify.CpiCallerFrame.")

end LeanSVM.Verify.CpiCallerFrame
