import LeanSVM.Verify.DslUnrollAttr
import LeanSVM.Verify.DslPdaExt
import LeanSVM.Verify.DslPdaStoredBump
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslPdaSigner

Sign a CPI with the seeds of a PDA check (`lean-svm#137`). `runWithSigner chk body` and `entryWithSigner n chk body`
check `chk` and then give `body` the signer: the seeds of the check and the bump that it found. There is no other way
to write a `PdaSigner`, its constructor is private. So a handler does not choose seeds, bump or program id.

Privacy is a rule for authors, not a fact of the logic: a tactic such as `constructor` can still build a signer. A
theorem must therefore say which signer was used, as `runWithSigner_ok_elim` does. The module is on the audited
surface, and the audit refuses a program that builds a signer itself, by the constructor or by `PdaGate.signer`.

The bump is searched once, and every signer group in the same instruction reuses it. For an account that is no record
of the handler, such as a vault authority, use a `PdaCheck` on it too.

- `PdaGate.signer chk x`: the signer that the check gives for the inputs `x`, for statements.
- `runWithSigner_ok_elim`: a successful run passed the check and ran the handler with that signer.
- `PdaSigner.write`: the signer group on the stack (160 bytes, no heap).
- `PdaSigner.write_frame`: it changes nothing above the stack pointer.
- `PdaSigner.write_signs`: the runtime accepts the group for a key iff the key is the address of the seeds and bump.
- `PdaGate.signer_only`: after an accepted check, that is the key of the checked account and no other.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslPdaExt

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.TxForward
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.DslPdaQuery TxCommitFrame

/-- The signer of a CPI: the seeds of a check and the bump that it found. Get it from `entryWithSigner`. -/
structure PdaSigner (ι : Type) extends PdaSeeds ι where
  private mk ::
  bump : UInt8

/-- The signer that the check `chk` gives for the inputs `x`. This is for statements only: it is `noncomputable`, so a
    program cannot call it to get a signer without a check. -/
noncomputable def PdaGate.signer {ι : Type} (chk : PdaGate ι) (x : Query.Inputs ι) : PdaSigner ι :=
  ⟨chk.seeds, chk.bump x⟩

/-- Check `chk`, then run `body` with the signer for the checked account. The runtime signs with the id of the running
    program, so the seeds must be for that program (`owned`). -/
@[inline, dsl_unroll] def runWithSigner {ι α : Type} (chk : PdaGate ι)
    (body : PdaSigner ι → Query.Cursor ι → SolanaM α) (p : Query.Cursor ι)
    (_owned : chk.seeds.prog = .program := by rfl) : SolanaM α :=
  runWithPda chk (fun bump => body ⟨chk.seeds, bump⟩) p

/-- The entry point: parse `n` accounts, check `chk`, run `body` with the signer for the checked account. -/
@[inline, dsl_unroll] def entryWithSigner (n : Nat) (chk : PdaGate (Fin n))
    (body : PdaSigner (Fin n) → Query.Cursor (Fin n) → SolanaM Unit) (input : Ptr)
    (dupErr : UInt64 := Err.invalidAccountData) (_owned : chk.seeds.prog = .program := by rfl) : SolanaM Unit :=
  entryWithPda n chk (fun bump => body ⟨chk.seeds, bump⟩) input dupErr

/-- A successful run passed the check, and ran `body` with the signer of the check, from the state `s1` after the check.
    Only stack memory below the old stack pointer changed until then. -/
theorem runWithSigner_ok_elim {ι α : Type} {l : Nat} (chk : PdaGate ι)
    (body : PdaSigner ι → Query.Cursor ι → SolanaM α) (owned : chk.seeds.prog = .program) {x : Query.Inputs ι}
    {p : Query.Cursor ι} {s post : SvmState} {a : α} (hDec : Query.Decodes l x p s) (hBnd : chk.bounded x)
    (hRoom : STACK_MEM_LO.toNat + 144 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAlign : s.stackSp.toNat % 8 = 0) (hPtrs : chk.ptrsAbove p s.stackSp)
    (hOk : runWithSigner chk body p owned s = .ok a post) :
    chk.matchesPda x = true ∧
    ∃ s1 : SvmState, chk.run p s = .ok (chk.bump x) s1 ∧ body (chk.signer x) p s1 = .ok a post ∧
      MemStackOr s s1 (fun _ => False) ∧ SameMeta s s1 ∧ s1.stackSp = s.stackSp - 144 :=
  runWithPda_ok_elim chk _ hDec hBnd hRoom hAlign hPtrs hOk

/-- If a seed is out of bounds, the run fails with `chk.err` before `body`, and the state does not change. -/
theorem runWithSigner_oob_rejects {ι α : Type} {l : Nat} (chk : PdaGate ι)
    (body : PdaSigner ι → Query.Cursor ι → SolanaM α) (owned : chk.seeds.prog = .program) {x : Query.Inputs ι}
    {p : Query.Cursor ι} {s : SvmState} (hDec : Query.Decodes l x p s) (hOob : ¬ chk.bounded x) :
    runWithSigner chk body p owned s = .err chk.err s :=
  runWithPda_oob_rejects chk _ hDec hOob

/-- On a serialized transaction, `entryWithSigner` is `runWithSigner` on the account slots. `s` may have any CPI
    handler and any stack pointer. -/
theorem entryWithSigner_route_mem {n : Nat} {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} (chk : PdaGate (Fin n)) (body : PdaSigner (Fin n) → Query.Cursor (Fin n) → SolanaM Unit)
    (dupErr : UInt64) (owned : chk.seeds.prog = .program) (b : TxSlotBundle c ms sg ix pid ms.length)
    (hLen : n ≤ ms.length) (hNd : ∀ j : Fin n, b.nonDup (prefixIndex n hLen j) = true) {s : SvmState}
    (hMem : s.mem = b.sPre.mem) :
    entryWithSigner n chk body ACC_MEM_LO dupErr owned s =
      runWithSigner chk body (Query.slotCursor b (prefixIndex n hLen)) owned s :=
  entryWithPda_route_mem chk _ dupErr b hLen hNd hMem

namespace PdaSigner
variable {ι : Type}

/-- Stack bytes used by `write`. -/
def reserve (_ : PdaSigner ι) : UInt64 := 160

/-- Write one signer group, `(seed table, 5)`, and return it. Pass it to the CPI with a count of 1. -/
@[inline, dsl_unroll] def write (signer : PdaSigner ι) (p : Query.Cursor ι) : SolanaM Ptr := do
  let table ← signer.toPdaSeeds.writeTable p (fun buf => buf + 116) signer.bump
  let group ← stackAlloc 16
  storeU64 group 0 table
  storeU64 group 8 5
  return group

def optReserve : Option (PdaSigner ι) → UInt64
  | none => 0
  | some signer => signer.reserve

/-- Continue with the signer group and count, or with `0 0` for a CPI without a signer. -/
@[inline, dsl_unroll] def withOpt (signer : Option (PdaSigner ι)) (p : Query.Cursor ι)
    (next : Ptr → Ptr → SolanaM Unit) : SolanaM Unit :=
  match signer with
  | none => next 0 0
  | some signer => signer.write p >>= fun group => next group 1

/-- The seeds with the bump, as the given-bump check sees them. -/
def spec (signer : PdaSigner ι) : PdaSeedSpecExt ι where
  toPdaSeeds := signer.toPdaSeeds
  bump := .const signer.bump

end PdaSigner

/-- A seed table reads the same in two memories that agree from `lo` up, if the table and its seeds are above `lo`. -/
theorem decodeSignerSeedGroup_congr {m₁ m₂ : UInt64 → UInt8} {lo : Nat}
    (hEq : ∀ a : UInt64, lo ≤ a.toNat → m₁ a = m₂ a) :
    ∀ (n : Nat) (base : UInt64), lo ≤ base.toNat → base.toNat + 16 * n < 2 ^ 64 →
      (∀ i < n, SeedEntryAbove m₁ base lo i) → decodeSignerSeedGroup m₁ base n = decodeSignerSeedGroup m₂ base n
  | 0, _, _, _, _ => rfl
  | n + 1, base, hLo, hNW, hEntries => by
    have h8 : (base + 8).toNat = base.toNat + 8 := u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
    have h16 : (base + 16).toNat = base.toNat + 16 := u64_add_ofNat_toNat_noWrap (k := 16) (by omega)
    have hRead : ∀ a : UInt64, lo ≤ a.toNat → a.toNat + 8 ≤ 2 ^ 64 → memReadU64 m₁ a = memReadU64 m₂ a :=
      fun a h1 h2 => by
        apply u64ToLeBytes_injective
        rw [← memReadBytes_8_eq_u64ToLeBytes, ← memReadBytes_8_eq_u64ToLeBytes]
        refine memReadBytes_congr 8 fun i hi => hEq _ ?_
        have := u64_add_ofNat_toNat_noWrap (a := a) (k := i) (by omega)
        omega
    have hRest := decodeSignerSeedGroup_congr hEq n (base + 16) (by omega) (by omega) fun i hi => by
      have h := hEntries (i + 1) (by omega)
      have hE : base + UInt64.ofNat (16 * (i + 1)) = base + 16 + UInt64.ofNat (16 * i) := by
        rw [UInt64.add_assoc]
        congr 1
        rw [show (16 : UInt64) = UInt64.ofNat 16 from rfl, ← UInt64.ofNat_add]
        congr 1
        omega
      unfold SeedEntryAbove at h ⊢
      rwa [hE] at h
    have hBytes : memReadBytes m₁ (memReadU64 m₁ base) (memReadU64 m₁ (base + 8)).toNat =
        memReadBytes m₂ (memReadU64 m₁ base) (memReadU64 m₁ (base + 8)).toNat := by
      have h := hEntries 0 (by omega)
      unfold SeedEntryAbove at h
      simp only [Nat.mul_zero, show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at h
      rcases h with h | h
      · rw [h]
        rfl
      · refine memReadBytes_congr _ fun i hi => hEq _ ?_
        have := u64_add_ofNat_toNat_noWrap (a := memReadU64 m₁ base) (k := i) (by omega)
        omega
    simp only [decodeSignerSeedGroup]
    rw [hBytes, hRest, hRead base hLo (by omega), hRead (base + 8) (by omega) (by omega)]

namespace PdaSigner
variable {ι : Type}

private theorem sub_160 (sp : UInt64) : sp - 144 - 16 = sp - 160 := by
  apply UInt64.toBitVec_inj.mp
  simp only [UInt64.toBitVec_sub]
  rw [BitVec.sub_sub]
  rfl

/-- `write` after the seed table: the group is two words below the table. -/
private theorem write_eq (signer : PdaSigner ι) (p : Query.Cursor ι) {s t : SvmState} {table : Ptr}
    (hTab : signer.toPdaSeeds.writeTable p (fun buf => buf + 116) signer.bump s = .ok table t) :
    signer.write p s = .ok (t.stackSp - 16) ((({ t with stackSp := t.stackSp - 16 } : SvmState).writeU64
      (t.stackSp - 16) table).writeU64 (t.stackSp - 16 + 8) 5) := by
  have hAlloc : stackAlloc 16 t = .ok (t.stackSp - 16) { t with stackSp := t.stackSp - 16 } := rfl
  unfold write
  simp only [Bind.bind, SolanaM.bind, hTab, hAlloc, storeU64, rawStoreU64, u64_add_0]
  rfl

/-- `write` always succeeds and changes only memory below the old stack pointer, and the stack pointer. -/
theorem write_frame (signer : PdaSigner ι) (p : Query.Cursor ι) (s : SvmState)
    (hRoom : STACK_MEM_LO.toNat + 160 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    ∃ t : SvmState, signer.write p s = .ok (s.stackSp - 160) t ∧
      t = { s with mem := t.mem, stackSp := s.stackSp - 160 } ∧
      ∀ a : Ptr, s.stackSp.toNat ≤ a.toNat → t.mem a = s.mem a := by
  have hSpLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have h160 : (s.stackSp - 160).toNat = s.stackSp.toNat - 160 :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_trans (Nat.le_add_left _ _) hRoom.1))
  have hG8 : (s.stackSp - 160 + 8).toNat = (s.stackSp - 160).toNat + 8 :=
    u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
  obtain ⟨t, hTab, hT, hAbove⟩ := signer.toPdaSeeds.writeTable_frame p (fun buf => buf + 116) signer.bump s
    ⟨by omega, hRoom.2⟩
  have hSp : t.stackSp - 16 = s.stackSp - 160 := by
    rw [hT]
    exact sub_160 s.stackSp
  refine ⟨_, hSp ▸ write_eq signer p hTab, ?_, fun a ha => ?_⟩
  · generalize t.mem = m at hT
    rw [hT]
    rfl
  · rw [writeU64_out _ _ a _ (by omega) (by omega), writeU64_out _ _ a _ (by omega) (by omega)]
    exact hAbove a (Or.inr ha)

/-- What `write` leaves in memory: one group of five seeds that decodes to the seeds and the bump. -/
private theorem write_group {l : Nat} (signer : PdaSigner ι) {x : Query.Inputs ι} {p : Query.Cursor ι}
    {s t : SvmState} {group : Ptr} (hDec : Query.Decodes l x p s) (hFits : signer.toPdaSeeds.fits x)
    (hRoom : STACK_MEM_LO.toNat + 160 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hPtrs : signer.toPdaSeeds.ptrsAbove p s.stackSp) (hRun : signer.write p s = .ok group t)
    {m : UInt64 → UInt8} (hMem : ∀ a : UInt64, t.stackSp.toNat ≤ a.toNat → m a = t.mem a) :
    group ≠ 0 ∧ memReadU64 m (group + 8) = 5 ∧ ∃ table : UInt64, table ≠ 0 ∧ memReadU64 m group = table ∧
      decodeSignerSeedGroup m table 5 = some (signer.flatBytes x ++ [signer.bump]) := by
  have hSpLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hLoPos : 0 < STACK_MEM_LO.toNat := by decide
  have hZero : (0 : UInt64).toNat = 0 := rfl
  obtain ⟨t₀, hTab, _, hSp₀, _, hSeeds, hPtr, hLen, hBump, _, hAbove⟩ :=
    signer.toPdaSeeds.writeTable_exec (fun buf => buf + 116) signer.bump hDec hFits ⟨by omega, hRoom.2⟩ hPtrs
  obtain ⟨table, hTable⟩ : ∃ b : UInt64, b = s.stackSp - 144 := ⟨_, rfl⟩
  rw [← hTable] at hTab hSp₀ hSeeds hPtr hLen hBump hAbove
  have hTableNat : table.toNat = s.stackSp.toNat - 144 := by
    rw [hTable]
    exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_trans (Nat.le_add_left _ _)
      (Nat.le_trans (Nat.add_le_add_left (by decide) _) hRoom.1)))
  have hW := write_eq signer p hTab
  rw [hRun, hSp₀] at hW
  obtain ⟨hGroup, hT⟩ := SvmStep.ok.inj hW
  rw [← hGroup] at hT
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have hGroupNat : group.toNat = table.toNat - 16 := by
    rw [hGroup]
    exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
  have hG8 : (group + 8).toNat = group.toNat + 8 := u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
  have h116 : (table + 116).toNat = table.toNat + 116 := u64_add_ofNat_toNat_noWrap (k := 116) (by omega)
  have hSpT : t.stackSp = group := by
    rw [hT]
    rfl
  rw [hSpT] at hMem
  -- The memory of the CPI: the group, and the table above it.
  have hWord : ∀ a : UInt64, group.toNat ≤ a.toNat → a.toNat + 8 ≤ 2 ^ 64 → memReadU64 m a = t.readU64 a :=
    fun a h1 h2 => by
      rw [← memReadU64_eq_readU64]
      apply u64ToLeBytes_injective
      rw [← memReadBytes_8_eq_u64ToLeBytes, ← memReadBytes_8_eq_u64ToLeBytes]
      refine memReadBytes_congr 8 fun i hi => hMem _ ?_
      have := u64_add_ofNat_toNat_noWrap (a := a) (k := i) (by omega)
      omega
  have hNum : memReadU64 m (group + 8) = 5 := by
    rw [hWord _ (by omega) (by omega), hT, SvmState.readU64_writeU64_same]
  have hArr : memReadU64 m group = table := by
    rw [hWord _ (Nat.le_refl _) (by omega), hT, readU64_congr (by omega) fun a _ h2 =>
      writeU64_out _ (group + 8) a _ (by omega) (Or.inl (by omega)), SvmState.readU64_writeU64_same]
  have hTabMem : ∀ a : UInt64, table.toNat ≤ a.toNat → t₀.mem a = m a := fun a ha => by
    rw [hMem a (by omega), hT, writeU64_out _ _ a _ (by omega) (by omega), writeU64_out _ _ a _ (by omega) (by omega)]
  have hEntry : table + UInt64.ofNat (16 * 4) = table + 64 := rfl
  have hEntry8 : table + 64 + 8 = table + 72 := by
    rw [UInt64.add_assoc]
    rfl
  have hDecode₀ := decodeSignerSeedGroup_snoc t₀.mem 4 table _ hSeeds (by
    rw [hEntry, hEntry8, hPtr, hLen]
    have : table + 116 ≠ 0 := ne_of_toNat_ne (by omega)
    simp [MAX_PDA_SEED_LEN, this])
  rw [hEntry, hEntry8, hPtr, hLen] at hDecode₀
  have hDecode : decodeSignerSeedGroup m table 5 = some (signer.flatBytes x ++ [signer.bump]) := by
    rw [← decodeSignerSeedGroup_congr hTabMem 5 table (Nat.le_refl _) (by omega) fun i hi => ?_, hDecode₀]
    · simp only [show (1 : UInt64).toNat = 1 from rfl, memReadBytes, hBump]
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact hAbove i hi
      · unfold SeedEntryAbove
        dsimp only [hEntry]
        rw [hEntry, hEntry8, hPtr, hLen]
        have h1 : (1 : UInt64).toNat = 1 := rfl
        exact Or.inr ⟨by omega, by omega⟩
  have hGroupNe : group ≠ 0 := ne_of_toNat_ne (by omega)
  have hTableNe : table ≠ 0 := ne_of_toNat_ne (by omega)
  exact ⟨hGroupNe, hNum, table, hTableNe, hArr, hDecode⟩

/-- **The group signs for at most one address.** After `write`, in every memory `m` that keeps the group and what is
    above it (so also when the CPI runs, with its other tables below), the runtime accepts the group for the key at
    `keyPtr` iff that key is the address of the seeds and the bump. If they have no valid address (the digest is on
    the curve), the group signs for no key. `PdaGate.signer_only` says when there is an address: after an accepted
    check, it is the key of the checked account. -/
theorem write_signs {l : Nat} (signer : PdaSigner ι) {x : Query.Inputs ι} {p : Query.Cursor ι} {s t : SvmState}
    {group : Ptr} (hDec : Query.Decodes l x p s) (hFits : signer.toPdaSeeds.fits x)
    (hRoom : STACK_MEM_LO.toNat + 160 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hPtrs : signer.toPdaSeeds.ptrsAbove p s.stackSp) (hRun : signer.write p s = .ok group t)
    {m : UInt64 → UInt8} (hMem : ∀ a : UInt64, t.stackSp.toNat ≤ a.toNat → m a = t.mem a) (keyPtr : Ptr) :
    cpiSignedBySeeds m (pubkeyToBytes (signer.prog.get x)) keyPtr group 1 =
      pdaMatchesBytes (signer.spec.seedList x) (signer.prog.get x) (memReadPubkey m keyPtr) := by
  obtain ⟨hGroupNe, hNum, table, hTableNe, hArr, hDecode⟩ :=
    signer.write_group hDec hFits hRoom hPtrs hRun hMem
  have hFlat : signer.spec.flatBytes x = signer.flatBytes x ++ [signer.bump] := rfl
  unfold cpiSignedBySeeds pdaMatchesBytes
  rw [PdaSeedSpecExt.flattenSeedBytes_seedList, hFlat, ← memReadBytes_32_eq_pubkeyToBytes_mem]
  simp only [show (1 : UInt64).toNat = 1 from rfl, cpiSignedBySeedsLoop, hNum, hArr,
    show (5 : UInt64).toNat = 5 from rfl, hDecode,
    show ∀ pk, (pubkeyToBytes pk).length = 32 from fun _ => rfl, Bool.or_false]
  simp [hGroupNe, hTableNe, MAX_CPI_SIGNERS, MAX_PDA_SEEDS]

/-- **The group is valid** where its address is off the curve, so the runtime does not reject the call for it. -/
theorem write_valid {l : Nat} (signer : PdaSigner ι) {x : Query.Inputs ι} {p : Query.Cursor ι} {s t : SvmState}
    {group : Ptr} (hDec : Query.Decodes l x p s) (hFits : signer.toPdaSeeds.fits x)
    (hRoom : STACK_MEM_LO.toNat + 160 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hPtrs : signer.toPdaSeeds.ptrsAbove p s.stackSp) (hRun : signer.write p s = .ok group t)
    {m : UInt64 → UInt8} (hMem : ∀ a : UInt64, t.stackSp.toNat ≤ a.toNat → m a = t.mem a)
    (hOff : Ed25519.isOffCurveBytes (Sha256.hash
      (signer.flatBytes x ++ [signer.bump] ++ pubkeyToBytes (signer.prog.get x) ++ pdaMarkerBytes)) = true)
    (inv : CpiInvocation) (hLen : inv.seedsLen = 1) (hPtr : inv.seedsPtr = group)
    (hCaller : inv.callerProgramId = pubkeyToBytes (signer.prog.get x)) :
    cpiSignerSeedsValid m inv = true := by
  obtain ⟨hGroupNe, hNum, table, hTableNe, hArr, hDecode⟩ :=
    signer.write_group hDec hFits hRoom hPtrs hRun hMem
  unfold cpiSignerSeedsValid
  rw [hLen, hPtr, hCaller]
  simp only [show (1 : UInt64).toNat = 1 from rfl, cpiSignerSeedsValidLoop, hNum, hArr,
    show (5 : UInt64).toNat = 5 from rfl, hDecode, show ∀ pk, (pubkeyToBytes pk).length = 32 from fun _ => rfl,
    hOff, Bool.and_true]
  simp [hGroupNe, hTableNe, MAX_CPI_SIGNERS, MAX_PDA_SEEDS]

end PdaSigner

/-- One group of seeds has at most one address. -/
private theorem matches_only {seeds : List ByteArray} {pid key₀ : Pubkey} (h : pdaMatchesBytes seeds pid key₀ = true)
    (key : Pubkey) : pdaMatchesBytes seeds pid key = true ↔ key = key₀ := by
  refine ⟨fun hKey => ?_, fun hEq => hEq ▸ h⟩
  rw [pdaMatchesBytes_eq_true_iff] at h hKey
  exact pubkeyToBytes_injective (hKey.1.symm.trans h.1)

/-- The signer from an accepted check is valid for the checked key and for no other key. With `PdaCheck.storedBump` this
    key is at a valid address of the seeds, with `PdaCheck` at the one address. -/
theorem PdaGate.signer_only {ι : Type} (chk : PdaGate ι) {x : Query.Inputs ι} (h : chk.matchesPda x = true)
    (key : Pubkey) :
    pdaMatchesBytes ((chk.signer x).spec.seedList x) (chk.seeds.prog.get x) key = true ↔ key = chk.key.get x := by
  refine matches_only ?_ key
  rw [pdaMatchesBytes_eq_true_iff, PdaSeedSpecExt.flattenSeedBytes_seedList]
  exact chk.sound x h

end LeanSVM.Verify.DslPdaExt

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslPdaExt."
