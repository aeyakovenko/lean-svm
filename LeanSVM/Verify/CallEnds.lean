import LeanSVM.Verify.CpiInvokeAuto
import LeanSVM.Verify.CallRecord
import LeanSVM.Verify.CallLinked

/-!
# What the accounts of a recorded call held

`CallRecord.Wired` says where the tables of a call were. `ends_of_wired` turns it into facts about the record's
`sent` and `returned`: each entry is one of the passed accounts, read before and after the call, and every account
passed writable is there.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.CallRecord

open LeanSVM LeanSVM.Verify LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.DslCpiBind

/-- The account as it lies in memory after the call: its header, its length and its data. The addresses are those
    that `mid` has for the account at `a`. -/
def accountAfter (mid t : SvmState) (a : AccountView) : CpiAccountSnapshot :=
  cpiSnapshot t.mem { expectedCpiInfo mid 0 a with dataLen := t.readU64 (a + ABI.accDataLenOffset) }

/-- What the two lists of the record of a call hold. `umem` is the memory in which the call was made, and `t` the state
    after it. -/
structure Ends (mid t : SvmState) (umem : UInt64 → UInt8) (entries : List MetaEntry) (views : List AccountView)
    (made : CpiCall) : Prop where
  /-- On the accounts, the call was made in the memory of `mid`. -/
  same : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → umem x = mid.mem x
  sent : ∀ x ∈ made.sent, ∃ a ∈ views, x = cpiSnapshot umem (expectedCpiInfo mid 0 a)
  returned : ∀ x ∈ made.returned, ∃ a ∈ views, x = accountAfter mid t a
  writable : ∀ e ∈ entries, e.2.1 ≠ 0 → e.1 ∈ views → ∃ a ∈ views,
    memReadBytes umem (AccountView.keyPtr a) 32 = memReadBytes umem (AccountView.keyPtr e.1) 32 ∧
      cpiSnapshot umem (expectedCpiInfo mid 0 a) ∈ made.sent ∧
      accountAfter mid t a ∈ made.returned

private theorem sub_lt_of_span {x p k : UInt64} (lo : p.toNat ≤ x.toNat) (hi : x.toNat < p.toNat + k.toNat) :
    x - p < k := by
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr lo)]
  omega

private theorem info_at {s : SvmState} {info : CpiAccountInfo} (p : Ptr) (views : List AccountView)
    (bound : p.toNat + 56 * views.length ≤ STACK_MEM_HI.toNat) (member : info ∈ expectedCpiInfosList s p views) :
    ∃ (k : Nat) (inside : k < views.length), info = expectedCpiInfo s info.infoPtr views[k] ∧
      info.infoPtr.toNat = p.toNat + 56 * k := by
  induction views generalizing p with
  | nil => contradiction
  | cons a rest ih =>
    simp only [List.length_cons, Nat.mul_succ] at bound ⊢
    have limit : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have h56 : (56 : UInt64).toNat = 56 := rfl
    rcases List.mem_cons.mp member with rfl | tail
    · exact ⟨0, Nat.succ_pos _, rfl, rfl⟩
    · have addr : (p + 56).toNat = p.toNat + 56 := u64_add_toNat_noWrap (by omega)
      obtain ⟨k, inside, is, at_⟩ := ih (p + 56) (by omega) tail
      exact ⟨k + 1, Nat.succ_lt_succ inside, is, by omega⟩

private theorem slot_of_decoded {mem : UInt64 → UInt8} {info : CpiAccountInfo} {p : UInt64} {n : Nat}
    (member : info ∈ decodeCpiInfos mem p n) : memReadU64 mem (info.infoPtr + 16) = info.dataLen := by
  induction n generalizing p with
  | zero => contradiction
  | succ k ih =>
    rcases List.mem_cons.mp member with rfl | tail
    · rfl
    · exact ih tail

/-- After a call, the length word of an info is the length word of its account, when no passed account reaches into
    the header of another: the headers lie apart (`headers`), and no data window holds a byte of the account's
    length word or of the stack (`clear`). -/
theorem lens_after {s u t : SvmState} {call : CpiCallArgs} (signed : SignedCpiCallSpec call u t)
    {views : List AccountView} {p : Ptr}
    (bound : p.toNat + 56 * views.length ≤ STACK_MEM_HI.toNat)
    (infos : (call.inv u).infos = expectedCpiInfosList s p views)
    (above : ∀ b ∈ views, ACC_MEM_LO.toNat ≤ b.toNat ∧ b.toNat + 88 < 2 ^ 64)
    {info : CpiAccountInfo} (active : info ∈ cpiActiveInfos u.mem (call.inv u))
    {a : AccountView} (among : a ∈ views) (is : info = expectedCpiInfo s info.infoPtr a)
    (headers : ∀ b ∈ views, a = b ∨ a.toNat + 88 ≤ b.toNat ∨ b.toNat + 88 ≤ a.toNat)
    (clear : ∀ j ∈ cpiActiveInfos u.mem (call.inv u), ∀ w : CpiWriteWindow,
      cpiWriteWindowOf u.mem (proposal call u) (call.inv u) j (cpiModeOf u (call.inv u)) = some w →
      ∀ x, x - j.dataPtr < w.maxLen →
        ACC_MEM_LO.toNat ≤ x.toNat ∧ ¬ inSpan (a + ABI.accDataLenOffset) 8 x)
    (kept : memReadU64 u.mem (a + ABI.accDataLenOffset) = s.readU64 (a + ABI.accDataLenOffset)) :
    memReadU64 t.mem (info.infoPtr + 16) = memReadU64 t.mem (a + ABI.accDataLenOffset) := by
  have low : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have limit : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have at80 : ∀ b ∈ views, (b + ABI.accDataLenOffset).toNat = b.toNat + 80 := fun b member => by
    have := above b member
    rw [u64_add_toNat_noWrap (by omega), h80]
  have at72 : ∀ b ∈ views, (b + ABI.accLamportsOffset).toNat = b.toNat + 72 := fun b member => by
    have := above b member
    rw [u64_add_toNat_noWrap (by omega), h72]
  have next : ∀ b : AccountView, b + ABI.accLamportsOffset + 8 = b + ABI.accDataLenOffset := fun b => by
    rw [u64_add_assoc]
    rfl
  have own : ∀ j ∈ (call.inv u).infos, ∃ (k : Nat) (inside : k < views.length),
      j = expectedCpiInfo s j.infoPtr views[k] ∧ j.infoPtr.toNat = p.toNat + 56 * k ∧
      (j.infoPtr + 16).toNat = j.infoPtr.toNat + 16 ∧ j.infoPtr.toNat + 56 ≤ STACK_MEM_HI.toNat := by
    intro j member
    rw [infos] at member
    obtain ⟨k, inside, is_, at_⟩ := info_at p views bound member
    have : 56 * (k + 1) ≤ 56 * views.length := Nat.mul_le_mul_left 56 inside
    exact ⟨k, inside, is_, at_, by rw [u64_add_toNat_noWrap (by omega), h16], by omega⟩
  have member := cpiActiveInfos_mem active
  have slotWord : memReadU64 u.mem (info.infoPtr + 16) = info.dataLen := slot_of_decoded member
  have lenIs : info.dataLen = s.readU64 (a + ABI.accDataLenOffset) := by
    rw [is]
    rfl
  have lpIs : info.lamportsPtr + 8 = a + ABI.accDataLenOffset := by
    rw [is]
    exact next a
  have accWord : memReadU64 u.mem (a + ABI.accDataLenOffset) = info.dataLen := by rw [kept, lenIs]
  -- the two length words of a writable info agree after the call, or neither moved
  have agree : cpiMetaAllowsWrite u.mem (call.inv u) info = true →
      cpiLensAgree u.mem (proposal call u) info = true := by
    intro allows
    have all := (Bool.and_eq_true _ _ ▸ List.all_eq_true.mp signed.dataLens info active).2
    rw [allows] at all
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at all
    split at all
    · cases all
    split at all
    · exact all
    · simp only [Bool.and_eq_true] at all
      exact all.1.1.2
  -- an info whose window covers a byte
  have covering : ∀ x, cpiAddrWritable u.mem (proposal call u) (call.inv u) x (cpiModeOf u (call.inv u)) = true →
      ∃ j ∈ cpiActiveInfos u.mem (call.inv u), cpiMetaAllowsWrite u.mem (call.inv u) j = true ∧
        (x - j.lamportsPtr < 8 ∨
          ((memEq32 u.mem j.ownerPtr (call.inv u).progKeyPtr || cpiModeOf u (call.inv u) == .committed) = true ∧
            (x - j.ownerPtr < 32 ∨
              (memReadU64 (proposal call u) (j.infoPtr + 16) ≠ j.dataLen ∧
                (x - (j.infoPtr + 16) < 8 ∨ x - (j.lamportsPtr + 8) < 8)) ∨
              x - j.dataPtr < cpiWritebackDataLen j.dataLen (memReadU64 (proposal call u) (j.infoPtr + 16))))) := by
    intro x writes
    obtain ⟨j, listed, covers⟩ := List.any_eq_true.mp writes
    unfold cpiAccountWritable cpiWriteWindowOf at covers
    cases allows : cpiMetaAllowsWrite u.mem (call.inv u) j with
    | false => simp [allows] at covers
    | true =>
      refine ⟨j, listed, allows, ?_⟩
      simp only [allows, Bool.not_true, Bool.false_eq_true, ↓reduceIte, CpiWriteWindow.contains, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at covers
      rcases covers with lamports | ⟨owned, rest⟩
      · exact Or.inl lamports
      refine Or.inr ⟨by rwa [Bool.or_eq_true], ?_⟩
      rcases rest with (owner | words) | data
      · exact Or.inl owner
      · exact Or.inr (Or.inl words)
      · refine Or.inr (Or.inr ?_)
        rwa [ite_eq_left (by rw [← Bool.or_eq_true, Bool.or_comm]; exact (Bool.or_eq_true _ _).mpr owned)] at data
  have dataClear : ∀ j ∈ cpiActiveInfos u.mem (call.inv u), cpiMetaAllowsWrite u.mem (call.inv u) j = true →
      (memEq32 u.mem j.ownerPtr (call.inv u).progKeyPtr || cpiModeOf u (call.inv u) == .committed) = true →
      ∀ x, x - j.dataPtr < cpiWritebackDataLen j.dataLen (memReadU64 (proposal call u) (j.infoPtr + 16)) →
        ACC_MEM_LO.toNat ≤ x.toNat ∧ ¬ inSpan (a + ABI.accDataLenOffset) 8 x := by
    intro j listed allows owned x within
    have flag : (cpiModeOf u (call.inv u) == .committed || memEq32 u.mem j.ownerPtr (call.inv u).progKeyPtr)
        = true := by rw [Bool.or_comm]; exact owned
    refine clear j listed _ (by
      unfold cpiWriteWindowOf
      rw [allows]
      rfl) x ?_
    change x - j.dataPtr < (if (cpiModeOf u (call.inv u) == .committed ||
      memEq32 u.mem j.ownerPtr (call.inv u).progKeyPtr) = true then _ else 0)
    rwa [ite_eq_left flag]
  -- this info's own window writes both words, when it may and the length changed
  have word : ∀ (w : UInt64), (∀ x, inSpan w 8 x →
        cpiAddrWritable u.mem (proposal call u) (call.inv u) x (cpiModeOf u (call.inv u)) = true) →
      w.toNat + 8 ≤ 2 ^ 64 → memReadU64 t.mem w = memReadU64 (proposal call u) w := fun w all fit =>
    SplTokenSpecs.memReadU64_eq_of_span fit fun x inside => by
      rw [signed.writeback x, all x inside]
      rfl
  have same : ∀ (w : UInt64), (∀ x, inSpan w 8 x →
        cpiAddrWritable u.mem (proposal call u) (call.inv u) x (cpiModeOf u (call.inv u)) = true →
        proposal call u x = u.mem x) →
      w.toNat + 8 ≤ 2 ^ 64 → memReadU64 t.mem w = memReadU64 u.mem w := fun w all fit =>
    SplTokenSpecs.memReadU64_eq_of_span fit fun x inside => by
      rw [signed.writeback x]
      cases writes : cpiAddrWritable u.mem (proposal call u) (call.inv u) x (cpiModeOf u (call.inv u)) with
      | false => rfl
      | true => exact all x inside writes
  obtain ⟨k, kIn, isK, atK, slot16, slotTop⟩ := own info member
  have aboveA := above a among
  have fitSlot : (info.infoPtr + 16).toNat + 8 ≤ 2 ^ 64 := by omega
  have fitAcc : (a + ABI.accDataLenOffset).toNat + 8 ≤ 2 ^ 64 := by
    rw [at80 a among]
    omega
  by_cases moved : cpiMetaAllowsWrite u.mem (call.inv u) info = true ∧
      (memEq32 u.mem info.ownerPtr (call.inv u).progKeyPtr || cpiModeOf u (call.inv u) == .committed) = true ∧
      memReadU64 (proposal call u) (info.infoPtr + 16) ≠ info.dataLen
  · obtain ⟨allows, owned, changed⟩ := moved
    have both : ∀ x, x - (info.infoPtr + 16) < 8 ∨ x - (info.lamportsPtr + 8) < 8 →
        cpiAddrWritable u.mem (proposal call u) (call.inv u) x (cpiModeOf u (call.inv u)) = true := by
      intro x within
      refine List.any_eq_true.mpr ⟨info, active, ?_⟩
      unfold cpiAccountWritable cpiWriteWindowOf
      have flag : (memReadU64 (proposal call u) (info.infoPtr + 16) != info.dataLen) = true := bne_iff_ne.mpr changed
      simp only [allows, Bool.not_true, Bool.false_eq_true, ↓reduceIte, CpiWriteWindow.contains, owned, flag,
        Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
      exact Or.inr (Or.inl (Or.inr within))
    have equal : memReadU64 (proposal call u) (info.infoPtr + 16) =
        memReadU64 (proposal call u) (a + ABI.accDataLenOffset) := by
      have agreed := agree allows
      simp only [cpiLensAgree, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, lpIs] at agreed
      rcases agreed with equal | ⟨unchanged, -⟩
      · exact equal
      · exact absurd unchanged changed
    rw [word _ (fun x inside => both x (Or.inl (sub_lt_of_span inside.1 (by rw [h8]; exact inside.2)))) fitSlot,
      word _ (fun x inside => both x (Or.inr (by
        rw [lpIs]
        exact sub_lt_of_span inside.1 (by rw [h8]; exact inside.2)))) fitAcc, equal]
  · have atSlot : memReadU64 t.mem (info.infoPtr + 16) = info.dataLen := by
      refine (same _ (fun x inside writes => ?_) fitSlot).trans slotWord
      exfalso
      have lo := inside.1
      have hi := inside.2
      obtain ⟨j, listed, allows, covers⟩ := covering x writes
      obtain ⟨m, mIn, isM, atM, slotM, topM⟩ := own j (cpiActiveInfos_mem listed)
      have b := above views[m] (List.getElem_mem mIn)
      have lp : j.lamportsPtr = views[m] + ABI.accLamportsOffset := by rw [isM]; rfl
      have op : j.ownerPtr.toNat = views[m].toNat + 40 := by
        rw [isM]
        exact ownerPtr_toNat_of_lt (by omega)
      have dp : j.dataPtr.toNat = views[m].toNat + 88 := by
        rw [isM]
        exact dataPtr_toNat_of_lt (by omega)
      have dl : j.dataLen = s.readU64 (views[m] + ABI.accDataLenOffset) := by rw [isM]; rfl
      have far : x.toNat < ACC_MEM_LO.toNat := by omega
      rcases covers with lamports | ⟨owned, owner | ⟨changed, slot | length⟩ | data⟩
      · rw [lp] at lamports
        have := CallRecord.span_of_sub_lt (by rw [at72 _ (List.getElem_mem mIn), h8]; omega) lamports
        rw [at72 _ (List.getElem_mem mIn)] at this
        omega
      · have := CallRecord.span_of_sub_lt (by rw [op, h32]; omega) owner
        omega
      · have := CallRecord.span_of_sub_lt (by rw [slotM, h8]; omega) slot
        rw [slotM, h8] at this
        have index : m = k := by omega
        subst index
        have equal : j = info := by
          have ptr : j.infoPtr = info.infoPtr := UInt64.toNat_inj.mp (by omega)
          rw [isM, isK, ptr]
        subst equal
        exact moved ⟨allows, owned, changed⟩
      · rw [lp, next] at length
        have := CallRecord.span_of_sub_lt (by rw [at80 _ (List.getElem_mem mIn), h8]; omega) length
        rw [at80 _ (List.getElem_mem mIn)] at this
        omega
      · have := (dataClear j listed allows owned x data).1
        omega
    have atAcc : memReadU64 t.mem (a + ABI.accDataLenOffset) = info.dataLen := by
      refine (same _ (fun x inside writes => ?_) fitAcc).trans accWord
      have lo := inside.1
      have hi := inside.2
      rw [at80 a among] at lo hi
      obtain ⟨j, listed, allows, covers⟩ := covering x writes
      obtain ⟨m, mIn, isM, atM, slotM, topM⟩ := own j (cpiActiveInfos_mem listed)
      have bIn := List.getElem_mem mIn
      have b := above views[m] bIn
      have lp : j.lamportsPtr = views[m] + ABI.accLamportsOffset := by rw [isM]; rfl
      have op : j.ownerPtr.toNat = views[m].toNat + 40 := by
        rw [isM]
        exact ownerPtr_toNat_of_lt (by omega)
      have dp : j.dataPtr.toNat = views[m].toNat + 88 := by
        rw [isM]
        exact dataPtr_toNat_of_lt (by omega)
      have dl : j.dataLen = s.readU64 (views[m] + ABI.accDataLenOffset) := by rw [isM]; rfl
      have split := headers views[m] bIn
      rcases covers with lamports | ⟨owned, owner | ⟨changed, slot | length⟩ | data⟩
      · rw [lp] at lamports
        have := CallRecord.span_of_sub_lt (by rw [at72 _ bIn, h8]; omega) lamports
        rw [at72 _ bIn, h8] at this
        rcases split with equal | left | right
        · rw [← equal] at this
          omega
        · omega
        · omega
      · have := CallRecord.span_of_sub_lt (by rw [op, h32]; omega) owner
        rw [op, h32] at this
        rcases split with equal | left | right
        · rw [← equal] at this
          omega
        · omega
        · omega
      · have := CallRecord.span_of_sub_lt (by rw [slotM, h8]; omega) slot
        rw [slotM, h8] at this
        omega
      · rw [lp, next] at length
        have := CallRecord.span_of_sub_lt (by rw [at80 _ bIn, h8]; omega) length
        rw [at80 _ bIn, h8] at this
        have equal : a = views[m] := by
          rcases split with equal | left | right
          · exact equal
          · omega
          · omega
        have twin : j = { info with infoPtr := j.infoPtr } := by
          rw [isM, ← equal, is]
          rfl
        have allowsHere : cpiMetaAllowsWrite u.mem (call.inv u) info = true := by
          rw [twin] at allows
          exact allows
        have ownedHere : (memEq32 u.mem info.ownerPtr (call.inv u).progKeyPtr ||
            cpiModeOf u (call.inv u) == .committed) = true := by
          rw [twin] at owned
          exact owned
        have unchanged : memReadU64 (proposal call u) (info.infoPtr + 16) = info.dataLen :=
          Classical.byContradiction fun changed => moved ⟨allowsHere, ownedHere, changed⟩
        have proposed : memReadU64 (proposal call u) (a + ABI.accDataLenOffset) =
            memReadU64 u.mem (a + ABI.accDataLenOffset) := by
          have agreed := agree allowsHere
          simp only [cpiLensAgree, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, lpIs] at agreed
          rcases agreed with equal | ⟨-, kept_⟩
          · rw [← equal, unchanged, accWord]
          · exact kept_
        exact ReadBytesInverse.memEqRange_of_readU64 (s := { SvmState.empty with mem := proposal call u })
          (s' := { SvmState.empty with mem := u.mem }) (a := a + ABI.accDataLenOffset) fitAcc
          (by rw [← memReadU64_eq_readU64, ← memReadU64_eq_readU64]; exact proposed) x inside
      · refine absurd ?_ (dataClear j listed allows owned x data).2
        refine ⟨?_, ?_⟩ <;> rw [at80 a among] <;> omega
    rw [atSlot, atAcc]

theorem ends_of_wired {mid t : SvmState} {program : AccountView} {entries : List MetaEntry} {views : List AccountView}
    {made : CpiCall} (wired : Wired mid t program entries views) (top : mid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (above : ∀ a ∈ views, ACC_MEM_LO.toNat ≤ a.toNat ∧
      a.toNat + 88 + (mid.readU64 (a + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64)
    (apart : ∀ a ∈ views, ∀ b ∈ views, a = b ∨
      a.toNat + 88 + (mid.readU64 (a + ABI.accDataLenOffset)).toNat + 10240 ≤ b.toNat ∨
      b.toNat + 88 + (mid.readU64 (b + ABI.accDataLenOffset)).toNat + 10240 ≤ a.toNat)
    (one : t.cpiCalls = mid.cpiCalls ++ [made])
    (windows : ∀ e ∈ entries, CpiInvokeAuto.AccWindow e.1) (records : ∀ a ∈ views, OwnRecord mid a)
    (slots : t.callerSlots = mid.callerSlots) : ∃ umem, Ends mid t umem entries views made := by
  obtain ⟨s, u, call, ix, same, -, sp, wire, step⟩ := wired
  have signed := signedCall_of_run step
  have recorded : made = cpiCallOf u.mem t.mem (call.inv u) :=
    (List.singleton_inj.mp (List.append_inj' (one.symm.trans (cpiCalls_of_step step)) rfl).2)
  have low : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have here : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = mid.mem x := fun x far =>
    (wire.above x (by
      have := sp top
      omega)).trans (same x (Nat.le_trans low far))
  have length : ∀ a ∈ views, s.readU64 (a + ABI.accDataLenOffset) = mid.readU64 (a + ABI.accDataLenOffset) := by
    intro a member
    have := above a member
    have at80 : (a + ABI.accDataLenOffset).toNat = a.toNat + 80 := by
      have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
      rw [u64_add_toNat_noWrap (by omega), h80]
    exact SplTokenSpecs.memReadU64_eq_of_span (by omega) fun x inside => same x (by
      have := inside.1
      omega)
  have shown : ∀ info ∈ (call.inv u).infos, ∃ a ∈ views, info = expectedCpiInfo s info.infoPtr a ∧
      info.keyPtr = AccountView.keyPtr a ∧ ∀ mem, cpiSnapshot mem info = cpiSnapshot mem (expectedCpiInfo mid 0 a) := by
    intro info member
    rw [wire.infos] at member
    obtain ⟨a, listed, fields, -, -⟩ := info_of_mem _ views wire.infosEnd member
    have key : info.keyPtr = AccountView.keyPtr a := by
      rw [fields]
      rfl
    refine ⟨a, listed, fields, key, fun mem => ?_⟩
    rw [fields]
    unfold cpiSnapshot expectedCpiInfo
    dsimp only
    rw [length a listed]
  have accountKept : ∀ a ∈ views, memReadU64 u.mem (a + ABI.accDataLenOffset) =
      s.readU64 (a + ABI.accDataLenOffset) := by
    intro a member
    have := above a member
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have at80 : (a + ABI.accDataLenOffset).toNat = a.toNat + 80 := by rw [u64_add_toNat_noWrap (by omega), h80]
    rw [length a member]
    exact SplTokenSpecs.memReadU64_eq_of_span (by omega) fun x inside => here x (by
      have := inside.1
      omega)
  have left : ∀ info ∈ cpiActiveInfos u.mem (call.inv u), ∀ a ∈ views,
      info = expectedCpiInfo s info.infoPtr a → cpiSnapshotLeft t.mem info = accountAfter mid t a := by
    intro info active a member is
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have at80 : ∀ b ∈ views, (b + ABI.accDataLenOffset).toNat = b.toNat + 80 := fun b listed => by
      have := above b listed
      rw [u64_add_toNat_noWrap (by omega), h80]
    have lens : memReadU64 t.mem (info.infoPtr + 16) = t.readU64 (a + ABI.accDataLenOffset) := by
      rw [← memReadU64_eq_readU64]
      refine lens_after signed wire.infosEnd wire.infos
        (fun b listed => ⟨(above b listed).1, by have := (above b listed).2; omega⟩) active member is
        (fun b listed => ?_) (fun j activeJ w window x within => ?_) (accountKept a member)
      · rcases apart a member b listed with equal | left | right
        · exact Or.inl equal
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr (by omega))
      have listedJ := cpiActiveInfos_mem activeJ
      rw [wire.infos] at listedJ
      obtain ⟨b, among_, fields, -, -⟩ := info_of_mem _ views wire.infosEnd listedJ
      have room := above b among_
      have h10240 : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
      have dp : j.dataPtr.toNat = b.toNat + 88 := by
        rw [fields]
        exact dataPtr_toNat_of_lt (by omega)
      have dl : j.dataLen.toNat = (mid.readU64 (b + ABI.accDataLenOffset)).toNat := by
        rw [fields]
        exact congrArg UInt64.toNat (length b among_)
      have most : w.maxLen.toNat ≤ j.dataLen.toNat + 10240 := by
        unfold cpiWriteWindowOf at window
        split at window
        · cases window
        injection window with window
        subst window
        dsimp only
        split
        · have sum : (j.dataLen + MAX_PERMITTED_DATA_INCREASE).toNat = j.dataLen.toNat + 10240 := by
            rw [u64_add_toNat_noWrap (by omega), h10240]
          rw [← sum]
          exact UInt64.le_iff_toNat_le.mp (cpiWritebackDataLen_le (UInt64.le_iff_toNat_le.mpr (by omega)))
        · exact Nat.zero_le _
      have span := span_of_sub_lt (by omega) within
      refine ⟨by omega, fun inside => ?_⟩
      have lo := inside.1
      have hi := inside.2
      have h8 : (8 : UInt64).toNat = 8 := rfl
      rw [at80 a member] at lo hi
      rw [h8] at hi
      rcases apart a member b among_ with equal | left | right
      · subst equal
        omega
      · omega
      · omega
    unfold cpiSnapshotLeft accountAfter cpiSnapshot
    dsimp only
    rw [lens]
    generalize t.readU64 (a + ABI.accDataLenOffset) = n
    rw [is]
    rfl
  refine ⟨u.mem, here, fun x member => ?_, fun x member => ?_, fun e listed writes passed => ?_⟩
  · rw [recorded] at member
    obtain ⟨info, active, rfl⟩ := List.mem_map.mp member
    obtain ⟨a, among, -, -, read⟩ := shown info (cpiActiveInfos_mem active)
    exact ⟨a, among, read _⟩
  · rw [recorded] at member
    obtain ⟨info, active, rfl⟩ := List.mem_map.mp member
    obtain ⟨a, among, is, -⟩ := shown info (cpiActiveInfos_mem active)
    exact ⟨a, among, left info active a among is⟩
  · have meta_ : expectedCpiMeta e.1 e.2.1 e.2.2 ∈
        decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat := by
      rw [wire.metas]
      clear passed wire signed recorded shown windows records slots
      induction entries with
      | nil => cases listed
      | cons head rest ih =>
        rcases List.mem_cons.mp listed with rfl | later
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih later)
    have written : (expectedCpiMeta e.1 e.2.1 e.2.2).isWritable = true := by
      simp only [expectedCpiMeta, bne_iff_ne]
      exact writes
    have nonempty : (call.inv u).metasLen ≠ 0 := by
      intro none
      rw [none] at meta_
      cases meta_
    have priv := signed.privileges
    have bounds : (call.inv u).metasPtr ≠ 0 ∧ (call.inv u).metasLen ≤ 255 := by
      have kept := priv
      unfold cpiPrivilegesValid at kept
      split at kept
      · cases kept
      · split at kept
        · cases kept
        · next fine =>
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq, not_or,
            not_and] at fine
          exact ⟨fine.2 nonempty, UInt64.not_lt.mp (by simpa [GT.gt] using fine.1)⟩
    have inside : expectedCpiInfo s call.infosPtr e.1 ∈ (call.inv u).infos ∨
        ∃ info ∈ (call.inv u).infos, info.keyPtr = AccountView.keyPtr e.1 := by
      right
      rw [wire.infos]
      clear meta_ wire signed recorded shown priv bounds nonempty windows records slots
      generalize call.infosPtr = q
      clear length above apart accountKept left
      induction views generalizing q with
      | nil => cases passed
      | cons head rest ih =>
        rcases List.mem_cons.mp passed with rfl | later
        · exact ⟨_, List.mem_cons_self, rfl⟩
        · obtain ⟨info, member, key⟩ := ih later (q + 56)
          exact ⟨info, List.mem_cons_of_mem _ member, key⟩
    have found : ((call.inv u).infos.findIdx?
        (fun j => memEq32 u.mem j.keyPtr (expectedCpiMeta e.1 e.2.1 e.2.2).pubkeyPtr)).isSome := by
      rw [List.findIdx?_isSome, List.any_eq_true]
      rcases inside with member | ⟨info, member, key⟩
      · exact ⟨_, member, memEq32_self _ _⟩
      · exact ⟨info, member, by
          rw [key]
          exact memEq32_self _ _⟩
    obtain ⟨idx, index⟩ := Option.isSome_iff_exists.mp found
    obtain ⟨bound, matched, -⟩ := List.findIdx?_eq_some_iff_getElem.mp index
    have unrecorded : cpiNoProgramRecord u.mem (call.inv u).callerSlots
        (expectedCpiMeta e.1 e.2.1 e.2.2).pubkeyPtr := by
      have room := above e.1 passed
      have zero : s.readU8 (e.1 + ABI.accIsExecutableOffset) = 0 :=
        (wire.plain windows e listed).resolve_left writes
      have at_ : (e.1 + ABI.accIsExecutableOffset).toNat = e.1.toNat + 3 :=
        u64_add_ofNat_toNat_noWrap (k := 3) (by omega)
      have plain : mid.readU8 (e.1 + ABI.accIsExecutableOffset) = 0 := (same _ (by omega)).symm.trans zero
      have keys : memReadBytes u.mem (AccountView.keyPtr e.1) 32 = memReadBytes mid.mem (AccountView.keyPtr e.1) 32 :=
          by
        have keyAt : (AccountView.keyPtr e.1).toNat = e.1.toNat + 8 := keyPtr_toNat_of_lt (by omega)
        exact DslBoundCpiExt.memReadBytes_congr_ext (by omega) fun i hi => here _ (by
          rw [DslBoundCpiExt.add_ofNat_toNat_ext (by omega)]
          omega)
      have table : (call.inv u).callerSlots = mid.callerSlots :=
        wire.origDataLens.trans (wire.origDataLens.symm.trans ((CallLinked.lens_of_step step).symm.trans slots))
      rw [table]
      exact (records e.1 passed).noProgramRecord plain keys
    have active := mem_cpiActiveInfos_of_findIdx u.mem (call.inv u) ⟨nonempty, bounds.1, bounds.2⟩ meta_
      (cpiIsExecutableKey_eq_false_of_noProgramRecord unrecorded) index
      (List.getElem?_eq_getElem bound)
    obtain ⟨a, among, is, keyAt, read⟩ := shown _ (List.getElem_mem bound)
    refine ⟨a, among, ?_, ?_, ?_⟩
    · rw [keyAt] at matched
      rw [memReadBytes_32_eq_pubkeyToBytes_mem, memReadBytes_32_eq_pubkeyToBytes_mem,
        (memEq32_iff_memReadPubkey ..).mp matched]
      rfl
    · rw [recorded, ← read]
      exact List.mem_map_of_mem active
    · rw [recorded, ← left _ active a among is]
      exact List.mem_map_of_mem active

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CallRecord.ends_of_wired"

end LeanSVM.Verify.CallRecord
