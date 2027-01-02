import LeanSVM.Svm.ElfStep
import LeanSVM.Verify.Hygiene

/-!
# What an accepted readback says `elfText` and `elfRodata` are (`lean-svm#173`)

`elfText` and `elfRodata` read the file's program headers. `elfRodata` is the whole read-only segment after its
8 zero bytes, so it is the certified `.rodata` followed by the zeros that pad it to a multiple of 8.
-/

set_option autoImplicit false

namespace LeanSVM.Svm

open LeanSVM LeanSVM.Compiler

private theorem of_guard {c : Bool} {e : String} {x : Except String Unit}
    (h : (if c = true then Except.error e else x) = Except.ok ()) : c = false ∧ x = Except.ok () := by
  cases c
  · exact ⟨rfl, h⟩
  · cases h

/-- The bytes of `b` from `i`, all zero, are a block of zeros. -/
private theorem data_zeros (b : ByteArray) (h : (b.data.all fun a => a == 0) = true) :
    b.data = Array.replicate b.data.size 0 := by
  refine Array.ext (by simp) fun i hi _ => ?_
  rw [Array.getElem_replicate]
  exact eq_of_beq (Array.all_eq_true.mp h i hi)

/-- The file `so`, accepted for `t` and `r`, loads `t` and `r` padded with zeros. -/
structure ElfLoads (so t r : ByteArray) : Prop where
  text : elfText so = t
  padded : ∃ n, (elfRodata so).data = r.data ++ Array.replicate n 0
  empty : r.size = 0 → elfRodata so = ByteArray.empty
  short : (elfRodata so).size ≤ r.size + 16
  mapped : roMappedSize (elfRodata so) = roMappedSize r
  fileSize : roMappedSize r = if elfReadLE so 56 2 = 2 then elfReadLE so 96 8 else 0
  accepted : verifyCertifiedElfBytes so t (elfRodata so) = .ok ()

theorem elfLoads (so t r : ByteArray) (h : verifyCertifiedElfBytes so t r = .ok ()) : ElfLoads so t r := by
  have h0 := h
  unfold verifyCertifiedElfBytes at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  by_cases hr : r.size = 0
  · have hb : (r.size != 0) = false := by simp [hr]
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨-, h⟩ := of_guard h
    obtain ⟨hdr, h⟩ := of_guard h
    obtain ⟨seg, -⟩ := of_guard h
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hdr seg
    obtain ⟨⟨_, seg⟩, hText⟩ := seg
    simp only [Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq] at seg
    have hPh : elfReadLE so 56 2 = 1 := by simp only [hdr]
    have hRo : elfRodata so = ByteArray.empty := by
      unfold elfRodata
      simp [hPh]
    have hr0 : r = ByteArray.empty := ByteArray.ext (Array.eq_empty_of_size_eq_zero hr)
    have again : verifyCertifiedElfBytes so t (elfRodata so) = .ok () := by
      rw [hRo, ← hr0]
      exact h0
    refine ⟨?_, ⟨0, by simp [hRo, hr0]⟩, fun _ => hRo, by simp [hRo], by rw [hRo, hr0], by simp [roMappedSize, hr, hPh], again⟩
    have off : elfReadLE so (64 + 56 * elfReadLE so 56 2 - 56 + 8) 8 = 120 := by
      rw [hPh]
      exact seg.1.1.1.1.1.2
    have len : elfReadLE so (64 + 56 * elfReadLE so 56 2 - 56 + 32) 8 = t.size := by
      rw [hPh]
      exact seg.1.1.2
    unfold elfText
    simp only [off, len]
    exact ByteArray.ext hText
  · have hb : (r.size != 0) = true := by simp [hr]
    simp only [hb, ↓reduceIte] at h
    obtain ⟨-, h⟩ := of_guard h
    obtain ⟨hdr, h⟩ := of_guard h
    obtain ⟨seg, h⟩ := of_guard h
    obtain ⟨ro, rest⟩ := of_guard h
    -- The checks as written, for the second run of the readback below.
    have gHdr := hdr
    have gSeg := seg
    have gRo := ro
    have gRest := (of_guard rest).1
    simp only [Bool.or_eq_false_iff] at gRo
    replace gRo := gRo.1.1.1
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not] at hdr seg ro
    obtain ⟨⟨⟨_, fits⟩, seg⟩, hText⟩ := seg
    obtain ⟨⟨⟨roSeg, hData⟩, hPre⟩, hSuf⟩ := ro
    simp only [Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq] at seg roSeg hPre hSuf
    have hPh : elfReadLE so 56 2 = 2 := by simp only [hdr]
    have hSize : elfReadLE so 40 8 + 64 * 4 = so.size := by simp only [hdr]
    have hRoLen : elfReadLE so (64 + 32) 8 = (r.size + 15) / 8 * 8 := roSeg.1.1.2
    have hRo : elfRodata so = so.extract 184 (176 + (r.size + 15) / 8 * 8) := by
      unfold elfRodata
      simp [hPh, hRoLen]
    have inFile : 176 + (r.size + 15) / 8 * 8 ≤ so.size := by omega
    have roSize : (elfRodata so).size = (r.size + 15) / 8 * 8 - 8 := by
      rw [hRo, ByteArray.size_extract]
      omega
    have split : (elfRodata so).data =
        r.data ++ (so.extract (184 + r.size) (176 + (r.size + 15) / 8 * 8)).data := by
      have hData' : (so.extract 184 (184 + r.size)).data = r.data := hData
      rw [← hData', hRo]
      simp only [ByteArray.data_extract]
      rw [Array.extract_append_extract, show min 184 (184 + r.size) = 184 by omega,
        show max (184 + r.size) (176 + (r.size + 15) / 8 * 8) = 176 + (r.size + 15) / 8 * 8 by omega]
    have mapped : roMappedSize (elfRodata so) = roMappedSize r := by
      unfold roMappedSize
      rw [roSize]
      split <;> omega
    refine ⟨?_, ⟨_, split.trans (by rw [data_zeros _ hSuf])⟩, fun e => absurd e hr, by omega,
      mapped, by rw [ite_eq_left hPh]; exact (ite_eq_right hr).trans hRoLen.symm, ?_⟩
    · have off : elfReadLE so (64 + 56 * elfReadLE so 56 2 - 56 + 8) 8 = 176 + (r.size + 15) / 8 * 8 := by
        rw [hPh]
        exact seg.1.1.1.1.1.2
      have len : elfReadLE so (64 + 56 * elfReadLE so 56 2 - 56 + 32) 8 = t.size := by
        rw [hPh]
        exact seg.1.1.2
      unfold elfText
      simp only [off, len]
      exact ByteArray.ext hText
    · have same : ((elfRodata so).size + 15) / 8 * 8 = (r.size + 15) / 8 * 8 := by omega
      have ne : ((elfRodata so).size != 0) = true := by
        rw [bne_iff_ne, roSize]
        omega
      have data : (so.extract 184 (184 + (elfRodata so).size)).data = (elfRodata so).data := by
        have e : 184 + ((r.size + 15) / 8 * 8 - 8) = 176 + (r.size + 15) / 8 * 8 := by omega
        rw [roSize, e, hRo]
      have none : (so.extract (184 + (elfRodata so).size) (176 + (r.size + 15) / 8 * 8)).data.all
          (fun a => a == 0) = true := by
        have e : 184 + (elfRodata so).size = 176 + (r.size + 15) / 8 * 8 := by omega
        rw [e, ByteArray.data_extract, Array.extract_eq_empty_of_le (by omega)]
        simp
      unfold verifyCertifiedElfBytes
      simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, ne, same, ↓reduceIte,
        List.all_nil, Bool.not_true, Bool.false_eq_true]
      have d0 : (so.extract (64 + 56 * 2) (64 + 56 * 2 + 8)).data.all (fun a => a == 0) = true := hPre
      have data' : (so.extract (64 + 56 * 2 + 8) (64 + 56 * 2 + 8 + (elfRodata so).size)).data =
          (elfRodata so).data := data
      have none' : (so.extract (64 + 56 * 2 + 8 + (elfRodata so).size)
          (64 + 56 * 2 + (r.size + 15) / 8 * 8)).data.all (fun a => a == 0) = true := none
      simp only [gHdr, gSeg, gRo, gRest, data', none', d0, bne_self_eq_false, Bool.not_true, Bool.or_false,
        Bool.false_eq_true, ↓reduceIte]

end LeanSVM.Svm

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Svm.elfLoads"
