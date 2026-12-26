import LeanSVM.Verify.Query
import LeanSVM.Verify.QueryTrailing
import LeanSVM.Verify.Layout
import LeanSVM.Verify.MemBytesCore
import LeanSVM.Verify.World
import LeanSVM.Verify.Hygiene

/-!
# A parsed input decodes (`lean-svm#173`)

From the serialized layout of the input alone: what the entry's parse gives either fails, or is a cursor whose reads
return what an `Inputs` says (`Query.Decodes`). The `Inputs` is read off the memory.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.CpiSafeParse

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.AccountView

/-! ## The bytes of the memory as a `ByteArray` -/

def bytes (s : SvmState) (p : Ptr) (n : Nat) : ByteArray := ⟨(memReadBytes s.mem p n).toArray⟩

private theorem length_read (m : UInt64 → UInt8) : ∀ (n : Nat) (p : UInt64), (memReadBytes m p n).length = n := by
  intro n
  induction n with
  | zero => exact fun _ => rfl
  | succ k ih => exact fun p => congrArg (· + 1) (ih (p + 1))

private theorem get_read (m : UInt64 → UInt8) : ∀ (n : Nat) (p : UInt64) (i : Nat) (h : i < (memReadBytes m p n).length),
    (memReadBytes m p n)[i] = m (p + UInt64.ofNat i) := by
  intro n
  induction n with
  | zero => exact fun _ _ h => absurd h (Nat.not_lt_zero _)
  | succ k ih =>
    intro p i h
    cases i with
    | zero => simp [memReadBytes]
    | succ j =>
      have small : j < (memReadBytes m (p + 1) k).length := by
        simpa [memReadBytes, length_read] using h
      change (memReadBytes m (p + 1) k)[j] = _
      rw [ih (p + 1) j small, UInt64.add_assoc, UInt64.add_comm 1, ← UInt64.ofNat_one, ← UInt64.ofNat_add]

theorem bytes_size (s : SvmState) (p : Ptr) (n : Nat) : (bytes s p n).size = n := by
  change (memReadBytes s.mem p n).toArray.size = n
  rw [List.size_toArray, length_read]

theorem byte_at (s : SvmState) (p : Ptr) {n i : Nat} (h : i < n) :
    byteArrayRead (bytes s p n) i = s.readU8 (p + UInt64.ofNat i) := by
  unfold byteArrayRead
  rw [dite_eq_left (show i < (bytes s p n).size by rw [bytes_size]; exact h)]
  exact (List.getElem_toArray ..).trans (get_read s.mem n p i (by rw [length_read]; exact h))

private theorem shift (p : Ptr) (o k : Nat) :
    p + UInt64.ofNat o + UInt64.ofNat k = p + UInt64.ofNat (o + k) := by
  rw [UInt64.add_assoc, ← UInt64.ofNat_add]

theorem u32_at (s : SvmState) (p : Ptr) {n o : Nat} (h : o + 4 ≤ n) :
    s.readU32 (p + UInt64.ofNat o) = byteArrayReadU32 (bytes s p n) o := by
  unfold byteArrayReadU32
  rw [byte_at s p (i := o) (by omega), byte_at s p (i := o + 1) (by omega),
    byte_at s p (i := o + 2) (by omega), byte_at s p (i := o + 3) (by omega),
    ← shift p o 1, ← shift p o 2, ← shift p o 3]
  rfl

theorem u64_at (s : SvmState) (p : Ptr) {n o : Nat} (h : o + 8 ≤ n) :
    s.readU64 (p + UInt64.ofNat o) = byteArrayReadU64 (bytes s p n) o := by
  unfold byteArrayReadU64 SvmState.readU64
  rw [← u32_at s p (o := o) (by omega), ← u32_at s p (o := o + 4) (by omega), ← shift p o 4]
  rfl

theorem pubkey_at (s : SvmState) (p : Ptr) {n o : Nat} (h : o + 32 ≤ n) :
    readPubkey s (p + UInt64.ofNat o) = byteArrayReadPubkey (bytes s p n) o := by
  unfold byteArrayReadPubkey readPubkey
  rw [← u64_at s p (o := o) (by omega), ← u64_at s p (o := o + 8) (by omega),
    ← u64_at s p (o := o + 16) (by omega), ← u64_at s p (o := o + 24) (by omega),
    ← shift p o 8, ← shift p o 16, ← shift p o 24]
  rfl

/-! ## One account record, as the reads see it -/

/-- The account at `a`, read off the memory. -/
def entryAt (s : SvmState) (a : AccountView) (dup : Bool) : TrailEntry where
  key := readPubkey s (keyPtr a)
  acct :=
    { key := readPubkey s (keyPtr a), owner := readPubkey s (ownerPtr a), lamports := s.readU64 (a + ABI.accLamportsOffset),
      data := bytes s (dataPtr a) (s.readU64 (a + ABI.accDataLenOffset)).toNat }
  writable := s.readU8 (a + ABI.accIsWritableOffset) != 0
  signer := s.readU8 (a + ABI.accIsSignerOffset) != 0
  dup := dup

private theorem off_small {a : AccountView} {s : SvmState} {o : UInt64} {w : Nat}
    (fits : AccountRegion.fits (UInt64.ofNat
      (bytes s (dataPtr a) (s.readU64 (a + ABI.accDataLenOffset)).toNat).size).toNat o.toNat w) :
    o.toNat + w ≤ (s.readU64 (a + ABI.accDataLenOffset)).toNat := by
  rw [bytes_size, UInt64.ofNat_toNat] at fits
  exact fits

theorem reads (s : SvmState) (a : AccountView) (dup : Bool) : ReadsAs s a (entryAt s a dup) := by
  have size : UInt64.ofNat (entryAt s a dup).acct.data.size = s.readU64 (a + ABI.accDataLenOffset) := by
    change UInt64.ofNat (bytes _ _ _).size = _
    rw [bytes_size, UInt64.ofNat_toNat]
  refine ⟨rfl, rfl, fun o fits => ?_, rfl, rfl, rfl, ?_, fun o fits => ?_, fun o fits => ?_, fun o fits => ?_⟩
  · have h := pubkey_at s (dataPtr a) (off_small fits)
    rw [UInt64.ofNat_toNat] at h
    exact h
  · rw [size]
    rfl
  · change SvmStep.ok (s.readU8 (dataPtr a + o)) s = _
    have h := byte_at s (dataPtr a) (i := o.toNat) (n := (s.readU64 (a + ABI.accDataLenOffset)).toNat)
      (by have := off_small fits; omega)
    rw [UInt64.ofNat_toNat] at h
    exact congrArg (SvmStep.ok · s) h.symm
  · change SvmStep.ok (s.readU32 (dataPtr a + o)) s = _
    have h := u32_at s (dataPtr a) (off_small fits)
    rw [UInt64.ofNat_toNat] at h
    exact congrArg (SvmStep.ok · s) h
  · change SvmStep.ok (s.readU64 (dataPtr a + o)) s = _
    have h := u64_at s (dataPtr a) (off_small fits)
    rw [UInt64.ofNat_toNat] at h
    exact congrArg (SvmStep.ok · s) h

/-! ## The layout -/

variable {s : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}

/-- Whether account `k` is a duplicate. -/
def dupAt (specs : List SerializedAccSpec) (k : Nat) : Bool := (specs[k]?.map (·.isDup)).getD false

private theorem dup_read (valid : ValidSerializedInput s ACC_MEM_LO specs ixLen) {k : Nat} (h : k < specs.length)
    (err : UInt64) : AccountView.requireNonDup (accPtr ACC_MEM_LO specs k) err s =
      if dupAt specs k then .err err s else .ok () s := by
  have slot := valid.slotsValid k h
  unfold ValidAccSlot at slot
  have at_ : dupAt specs k = (specs[k]'h).isDup := by simp [dupAt, h]
  rw [at_]
  cases dup : (specs[k]'h).isDup with
  | false => exact valid.requireNonDup_at h dup err
  | true =>
    simp only [dup, ↓reduceIte] at slot ⊢
    obtain ⟨marker, other⟩ := slot
    change SolanaM.require (s.readU8 (accPtr ACC_MEM_LO specs k) == ABI.nonDupMarker) err s = _
    rw [marker, beq_false_of_ne other]
    rfl

theorem walks (valid : ValidSerializedInput s ACC_MEM_LO specs ixLen) :
    ∀ m j, j + m = specs.length →
      Walks s (accPtr ACC_MEM_LO specs j)
        ((List.range' j m).map fun k => entryAt s (accPtr ACC_MEM_LO specs k) (dupAt specs k)) := by
  intro m
  induction m with
  | zero => exact fun _ _ => trivial
  | succ r ih =>
    intro j len
    have h : j < specs.length := by omega
    refine ⟨fun err => dup_read valid h err, fun _ => reads s _ _, _, valid.nextCursor_at h, ih (j + 1) (by omega)⟩

/-- The arguments of the instruction and the program id follow the accounts. -/
def ixPtrOf (specs : List SerializedAccSpec) : Ptr := afterAccsPtr ACC_MEM_LO specs + 8

/-- What the parse of `n` accounts gives. -/
def parsedCursor (specs : List SerializedAccSpec) (ixLen : UInt64) (n : Nat) : Query.Cursor (Fin n) :=
  ⟨fun i => accPtr ACC_MEM_LO specs i.val, { ptr := ixPtrOf specs, len := ixLen }, ixPtrOf specs + ixLen,
    ⟨accPtr ACC_MEM_LO specs n, UInt64.ofNat specs.length - UInt64.ofNat n⟩⟩

def parsedInputs (s : SvmState) (specs : List SerializedAccSpec) (ixLen : UInt64) (n : Nat) : Inputs (Fin n) :=
  let at_ (i : Fin n) := entryAt s (accPtr ACC_MEM_LO specs i.val) false
  { key := fun i => (at_ i).key
    acct := fun i => (at_ i).acct
    writable := fun i => (at_ i).writable
    signer := fun i => (at_ i).signer
    ix := bytes s (ixPtrOf specs) ixLen.toNat
    pid := readPubkey s (ixPtrOf specs + ixLen)
    rest := (List.range' n (specs.length - n)).map fun k => entryAt s (accPtr ACC_MEM_LO specs k) (dupAt specs k) }

/-- **The cursor of a parsed input decodes**, when the instruction holds the `len` bytes that the handler asks for. -/
theorem decodes (valid : ValidSerializedInput s ACC_MEM_LO specs ixLen) {n len : Nat} (count : n ≤ specs.length)
    (long : len ≤ ixLen.toNat) :
    Query.Decodes len (parsedInputs s specs ixLen n) (parsedCursor specs ixLen n) s := by
  have account : ∀ i : Fin n, ReadsAs s ((parsedCursor specs ixLen n).slot i)
      (entryAt s (accPtr ACC_MEM_LO specs i.val) false) := fun i => reads s _ _
  have size : ((parsedInputs s specs ixLen n).ix).size = ixLen.toNat := bytes_size _ _ _
  have arg : ∀ o : UInt64, o.toNat + 8 ≤ ixLen.toNat → loadU64 (parsedCursor specs ixLen n).ix.ptr o s =
      .ok (byteArrayReadU64 (parsedInputs s specs ixLen n).ix o.toNat) s := by
    intro o h
    have eq := u64_at s (ixPtrOf specs) h
    rw [UInt64.ofNat_toNat] at eq
    exact congrArg (SvmStep.ok · s) eq
  refine ⟨?_, fun i => (account i).writable, fun i => (account i).signer, fun i => (account i).size,
    fun i => (account i).byte, fun i => (account i).tag, fun i => (account i).word, ?_, ?_, ?_, ?_,
    fun i => (account i).lamports, ?_, ?_⟩
  · intro k fits
    cases k with
    | program => rfl
    | account i => rfl
    | owner i => rfl
    | field i off => exact (account i).field off fits
  · exact fun o h => arg o (by omega)
  · change ixLen = UInt64.ofNat (bytes _ _ _).size
    rw [bytes_size, UInt64.ofNat_toNat]
  · intro o h
    rw [size] at h
    have eq := byte_at s (ixPtrOf specs) (i := o.toNat) (n := ixLen.toNat) (by omega)
    rw [UInt64.ofNat_toNat] at eq
    exact congrArg (SvmStep.ok · s) eq.symm
  · exact fun o h => arg o (by rw [size] at h; exact h)
  · have small := valid.lenLt64
    change (UInt64.ofNat specs.length - UInt64.ofNat n).toNat = (List.map _ _).length
    rw [List.length_map, List.length_range', ← UInt64.ofNat_sub count]
    exact Nat.mod_eq_of_lt (by omega)
  · exact walks valid _ _ (by omega)

/-! ## The parse -/

private theorem slots_parsed (valid : ValidSerializedInput s ACC_MEM_LO specs ixLen) (dupErr : UInt64) :
    ∀ k j, j + k ≤ specs.length →
      (∀ t : SvmState, t.mem = s.mem → ∀ (β : Type) (kont : (Fin k → AccountView) → Ptr → SolanaM β),
        DslGenericEntry.parseSlotsFlat k (accPtr ACC_MEM_LO specs j) dupErr kont t = .err dupErr t) ∨
      ((∀ i : Fin k, dupAt specs (j + i.val) = false) ∧
        ∀ t : SvmState, t.mem = s.mem → ∀ (β : Type) (kont : (Fin k → AccountView) → Ptr → SolanaM β),
          DslGenericEntry.parseSlotsFlat k (accPtr ACC_MEM_LO specs j) dupErr kont t =
            kont (fun i => accPtr ACC_MEM_LO specs (j + i.val)) (accPtr ACC_MEM_LO specs (j + k)) t) := by
  intro k
  induction k with
  | zero =>
    intro j _
    refine .inr ⟨fun i => i.elim0, fun t _ β kont => ?_⟩
    change kont Fin.elim0 _ t = kont _ _ t
    rw [show (Fin.elim0 : Fin 0 → AccountView) = fun i => accPtr ACC_MEM_LO specs (j + i.val) from
      funext fun i => i.elim0]
    rfl
  | succ r ih =>
    intro j len
    have h : j < specs.length := by omega
    have step : ∀ t : SvmState, t.mem = s.mem →
        ∀ (β : Type) (kont : (Fin (r + 1) → AccountView) → Ptr → SolanaM β),
        DslGenericEntry.parseSlotsFlat (r + 1) (accPtr ACC_MEM_LO specs j) dupErr kont t =
          if dupAt specs j then .err dupErr t else
            DslGenericEntry.parseSlotsFlat r (accPtr ACC_MEM_LO specs (j + 1)) dupErr
              (fun rest after => kont (Fin.cases (accPtr ACC_MEM_LO specs j) rest) after) t := by
      intro t same β kont
      have valid' := ValidSerializedInput.of_mem_eq same valid
      simp only [DslGenericEntry.parseSlotsFlat, Bind.bind, SolanaM.bind]
      rw [dup_read valid' h dupErr]
      cases dupAt specs j with
      | true => rfl
      | false => simp only [Bool.false_eq_true, ↓reduceIte, valid'.nextCursor_at h]
    cases dup : dupAt specs j with
    | true => exact .inl fun t same β kont => by rw [step t same, dup]; rfl
    | false =>
      rcases ih (j + 1) (by omega) with fails | ⟨others, goes⟩
      · exact .inl fun t same β kont => by rw [step t same, dup]; exact fails t same β _
      · refine .inr ⟨fun i => ?_, fun t same β kont => ?_⟩
        · cases i using Fin.cases with
          | zero => exact dup
          | succ i =>
            have := others i
            rwa [Nat.add_assoc, Nat.add_comm 1] at this
        rw [step t same, dup]
        refine (goes t same β _).trans ?_
        have slots : (Fin.cases (accPtr ACC_MEM_LO specs j)
            (fun i : Fin r => accPtr ACC_MEM_LO specs (j + 1 + i.val)) : Fin (r + 1) → AccountView) =
            fun i => accPtr ACC_MEM_LO specs (j + i.val) := by
          funext i
          cases i using Fin.cases with
          | zero => rfl
          | succ i =>
            change accPtr ACC_MEM_LO specs (j + 1 + i.val) = accPtr ACC_MEM_LO specs (j + (i.val + 1))
            rw [Nat.add_assoc, Nat.add_comm 1]
        rw [slots, Nat.add_assoc, Nat.add_comm 1]

/-- **The parse reads only**: in every state with this input it fails, or it goes on with `parsedCursor` in the same
state, and none of the first `n` accounts is a duplicate. -/
theorem parsed (valid : ValidSerializedInput s ACC_MEM_LO specs ixLen) (n : Nat) (small : n < 2 ^ 64)
    (dupErr : UInt64) :
    (∀ t : SvmState, t.mem = s.mem → ∀ (β : Type) (kont : Query.Cursor (Fin n) → SolanaM β),
      withPrefixTrailing n ACC_MEM_LO dupErr kont t =
        .err (if n ≤ specs.length then dupErr else Err.notEnoughAccountKeys) t) ∨
    (n ≤ specs.length ∧ (∀ i : Fin n, dupAt specs i.val = false) ∧
      ∀ t : SvmState, t.mem = s.mem → ∀ (β : Type) (kont : Query.Cursor (Fin n) → SolanaM β),
        withPrefixTrailing n ACC_MEM_LO dupErr kont t = kont (parsedCursor specs ixLen n) t) := by
  have count : (UInt64.ofNat specs.length).toNat = specs.length := Nat.mod_eq_of_lt valid.lenLt64
  have asked : (UInt64.ofNat n).toNat = n := Nat.mod_eq_of_lt small
  have first : Input.firstAccount ACC_MEM_LO = accPtr ACC_MEM_LO specs 0 := by
    have : accOffsetNat specs 0 = 0 := by cases specs <;> rfl
    unfold accPtr Input.firstAccount
    rw [this]
    rfl
  have start : ∀ t : SvmState, t.mem = s.mem → ∀ (β : Type) (kont : Query.Cursor (Fin n) → SolanaM β),
      withPrefixTrailing n ACC_MEM_LO dupErr kont t =
        (SolanaM.require (UInt64.ofNat specs.length >= UInt64.ofNat n) Err.notEnoughAccountKeys >>= fun _ =>
          DslGenericEntry.parseSlotsFlat n (accPtr ACC_MEM_LO specs 0) dupErr fun slots cur => do
            let after ← Input.skipAccounts cur (UInt64.ofNat specs.length - UInt64.ofNat n)
            let len ← rawLoadU64 after
            let ptr := after + 8
            kont ⟨slots, { ptr := ptr, len := len }, ptr + len, ⟨cur, UInt64.ofNat specs.length - UInt64.ofNat n⟩⟩) t := by
    intro t same β kont
    have valid' := ValidSerializedInput.of_mem_eq same valid
    have num : Input.numAccounts ACC_MEM_LO t = .ok (UInt64.ofNat specs.length) t :=
      congrArg (SvmStep.ok · t) valid'.numAccsEq
    rw [← first]
    unfold withPrefixTrailing
    change SolanaM.bind _ _ t = _
    unfold SolanaM.bind
    rw [num]
  by_cases enough : n ≤ specs.length
  · have pass : UInt64.ofNat specs.length >= UInt64.ofNat n :=
      UInt64.le_iff_toNat_le.2 (by omega)
    rcases slots_parsed valid dupErr n 0 (by omega) with fails | ⟨others, goes⟩
    · refine .inl fun t same β kont => ?_
      rw [start t same, ite_eq_left enough]
      simp only [Bind.bind, SolanaM.bind, SolanaM.require, pass, decide_true, ↓reduceIte]
      exact fails t same β _
    · refine .inr ⟨enough, fun i => by simpa using others i, fun t same β kont => ?_⟩
      have valid' := ValidSerializedInput.of_mem_eq same valid
      rw [start t same]
      simp only [Bind.bind, SolanaM.bind, SolanaM.require, pass, decide_true, ↓reduceIte]
      refine (goes t same β _).trans ?_
      have rest : UInt64.ofNat specs.length - UInt64.ofNat n = UInt64.ofNat (specs.length - n) :=
        (UInt64.ofNat_sub enough).symm
      have skip := valid'.skipAccounts_valid n enough
      rw [← rest] at skip
      have length : rawLoadU64 (afterAccsPtr ACC_MEM_LO specs) t = .ok ixLen t :=
        congrArg (SvmStep.ok · t) valid'.ixLenEq
      simp only [Nat.zero_add, SolanaM.bind, skip, length]
      rfl
  · refine .inl fun t same β kont => ?_
    have fail : ¬ UInt64.ofNat specs.length >= UInt64.ofNat n := fun h =>
      enough (by have := UInt64.le_iff_toNat_le.1 h; omega)
    rw [start t same, ite_eq_right enough]
    simp only [Bind.bind, SolanaM.bind, SolanaM.require, fail, decide_false, Bool.false_eq_true, ↓reduceIte]
    rfl

end LeanSVM.Verify.CpiSafeParse

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CpiSafeParse."
