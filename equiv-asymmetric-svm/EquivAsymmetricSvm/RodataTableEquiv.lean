/-
  EquivAsymmetricSvm.RodataTableEquiv
  Loader, deployment and `Svm.run` facts for programs that ship a read-only `.rodata` lookup
  table (lean-svm#47: `rodataGetU8` / `rodataGetU16` / `rodataGetU32` / `rodataGetU64`).

  1. Loader lemma. `SBPF.emitElf` writes a non-empty pool as `8 zeros ++ pool ++ pad` behind a
     `PF_R` program header at VA `0`. `rodataImage` restates that image, and
     `lutElf_loader_image` / `padElf_loader_image` prove in the kernel, on two real compiler
     outputs, that `Svm.Elf.load` maps exactly this image as `Memory.rodata`
     (`loaded.image.extract 0 loaded.rodataSz`), that the program is sBPF v3 with
     `memCfg.lowerRodata = true`, and that `Svm.verify` accepts it.
  2. Pool-generic consequences of that image (every `pool`): pool byte `k` sits at VA `8 + k`
     (`flatMemView_rodataImage`), the `ldx` emitted for `.rodataLoad` translates and reads
     exactly `rodataLoadVal` (`translate_rodataLoad_read`, `loadBytes_flatMemView_rodataLoad`,
     `svm_load_rodataLoad`), and no store into the window translates
     (`translate_lowerRodata_write_none`).
  3. Deployment predicate `DeployedTableProgram`, separate from `DeployedCounterTxn` (whose
     `rodataSz = 0` conjunct it contradicts: `DeployedTableProgram.rodataSz_ne_zero`), with the
     `rodataBase = 8` machine state `mkTableMachStateFromSvm` and its `MachRefinesSvm` witness.
  4. Concrete agreement: `lutElf_svm_run_agrees` runs the loaded ELF with `Svm.run` from the
     runtime start state (`Program.initState`, `rodata := image.extract 0 rodataSz`) and gets
     the value of the pure Lean source program on every input of a boundary grid.
-/
import Examples.Issue47Regression
import EquivAsymmetricSvm.ConcreteMultiTx

namespace EquivAsymmetricSvm

open LeanSVM
open LeanSVM.SBPF
open LeanSVM.Compiler
open LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.ProgramRefinement

/-! ### 1. The mapped `.rodata` image -/

/-- Zero bytes `emitElf` appends so the `PF_R` segment size is a multiple of 8. -/
def rodataImagePad (pool : ByteArray) : Nat := (8 - pool.size % 8) % 8

/-- The `PF_R` segment `emitElf` writes for a non-empty pool: 8 zero bytes (so that no table
    address is `0`), the pool, then zero padding up to a multiple of 8. Pool byte `k` is image
    byte `8 + k`, which the strict loader maps at VA `8 + k`. -/
def rodataImage (pool : ByteArray) : ByteArray :=
  ⟨Array.replicate 8 0 ++ pool.data ++ Array.replicate (rodataImagePad pool) 0⟩

/-! ### 2. Real compiler output: two table programs -/

/-- Certified instruction stream of `Examples.Issue47Regression.mixedEntry`: five lookups into
    four tables of widths 1, 2, 4 and 8 at pool offsets 0, 6, 16 and 32. -/
def lutInsns : Array Insn := #[
  .label "entrypoint",
  .ldx .b8 .r2 .r1 0, .ldx .b8 .r1 .r1 8,
  .jccImm .lt .r2 5 "bb1",
  .label "bb2", .alu64Imm .mov .r3 0, .ja "bb3",
  .label "bb1", .alu64Reg .mov .r3 .r2, .lddwRodata .r0 0, .alu64Reg .add .r3 .r0,
  .ldx .b1 .r3 .r3 0,
  .label "bb3", .jccImm .lt .r1 5 "bb4",
  .label "bb5", .alu64Imm .mov .r4 0, .ja "bb6",
  .label "bb4", .alu64Reg .mov .r4 .r1, .alu64Imm .lsh .r4 1, .lddwRodata .r0 6,
  .alu64Reg .add .r4 .r0, .ldx .b2 .r4 .r4 0,
  .label "bb6", .alu64Reg .mov .r5 .r2, .alu64Reg .add .r5 .r1, .jccImm .lt .r5 4 "bb7",
  .label "bb8", .alu64Imm .mov .r5 0, .ja "bb9",
  .label "bb7", .alu64Imm .lsh .r5 2, .lddwRodata .r0 16, .alu64Reg .add .r5 .r0,
  .ldx .b4 .r5 .r5 0,
  .label "bb9", .jccImm .lt .r1 3 "bb10",
  .label "bb11", .alu64Imm .mov .r1 0, .ja "bb12",
  .label "bb10", .alu64Imm .lsh .r1 3, .lddwRodata .r0 32, .alu64Reg .add .r1 .r0,
  .ldx .b8 .r1 .r1 0,
  .label "bb12", .jccImm .lt .r2 3 "bb13",
  .label "bb14", .alu64Imm .mov .r2 0, .ja "bb15",
  .label "bb13", .alu64Imm .lsh .r2 3, .lddwRodata .r0 32, .alu64Reg .add .r2 .r0,
  .ldx .b8 .r2 .r2 0,
  .label "bb15", .alu64Imm .lsh .r4 8, .alu64Reg .add .r3 .r4, .alu64Imm .lsh .r5 24,
  .alu64Reg .add .r3 .r5, .alu64Reg .xor .r1 .r2, .alu64Reg .add .r3 .r1,
  .lddw .r5 6510615555426900570, .alu64Reg .mov .r1 .r3, .alu64Reg .xor .r1 .r5,
  .jccImm .eq .r1 0 "bb17",
  .label "bb16", .ja "bb18",
  .label "bb17", .lddw .r1 4294967296,
  .label "bb18", .alu64Reg .mov .r0 .r1, .exit
]

/-- `.rodata` pool of `mixedEntry` (56 bytes, so the mapped image needs no tail padding):
    `tblU8` at 0, one alignment byte, `tblU16` at 6, `tblU32` at 16, `tblU64` at 32. -/
def lutPool : ByteArray := ⟨#[
  7, 0, 255, 13, 99, 0,
  52, 18, 255, 255, 0, 0, 239, 190, 1, 0,
  239, 190, 173, 222, 1, 0, 0, 0, 255, 255, 255, 255, 0, 0, 0, 128,
  17, 17, 17, 17, 17, 17, 17, 17, 255, 255, 255, 255, 255, 255, 255, 255,
  239, 205, 171, 137, 103, 69, 35, 1]⟩

/-- Certified instruction stream of `Examples.Issue47Regression.getU8Entry`. -/
def padInsns : Array Insn := #[
  .label "entrypoint",
  .ldx .b8 .r1 .r1 0, .jccImm .lt .r1 5 "bb1",
  .label "bb2", .alu64Imm .mov .r1 0, .ja "bb3",
  .label "bb1", .lddwRodata .r0 0, .alu64Reg .add .r1 .r0, .ldx .b1 .r1 .r1 0,
  .label "bb3", .lddw .r5 6510615555426900570, .alu64Reg .xor .r1 .r5,
  .jccImm .eq .r1 0 "bb5",
  .label "bb4", .ja "bb6",
  .label "bb5", .lddw .r1 4294967296,
  .label "bb6", .alu64Reg .mov .r0 .r1, .exit
]

/-- `.rodata` pool of `getU8Entry` (5 bytes, so the mapped image carries 3 bytes of padding). -/
def padPool : ByteArray := ⟨#[7, 0, 255, 13, 99]⟩

-- Build-time link to the compiler: the literals above are, bit for bit, what
-- `compileEntrypointCertified` produces today for the two source entrypoints.
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for (nm, insns, pool) in [(``Examples.Issue47Regression.mixedEntry, lutInsns, lutPool),
      (``Examples.Issue47Regression.getU8Entry, padInsns, padPool)] do
    match compileEntrypointCertified env nm with
    | .error e => throwError s!"lean-svm#47: `{nm}` must certify, got: {e}"
    | .ok res =>
      unless res.insns == insns && res.prePeepholeInsns == insns do
        throwError s!"lean-svm#47: instruction literal for `{nm}` is stale"
      unless res.optProg.rodata.data == pool.data do
        throwError s!"lean-svm#47: `.rodata` literal for `{nm}` is stale"
      match emitElf insns pool with
      | .error e => throwError s!"lean-svm#47: `emitElf` failed for `{nm}`: {e}"
      | .ok (bytes, _) =>
        unless res.elfBytes.data == bytes.data do
          throwError s!"lean-svm#47: `emitElf` literal for `{nm}` differs from the shipped ELF"

/-- `emitElf` then the pinned strict loader, as `Svm.loadProgram` runs it. -/
def tableLoadRes (insns : Array Insn) (pool : ByteArray) : Option Svm.Elf.Loaded :=
  match emitElf insns pool with
  | .error _ => none
  | .ok (bytes, _) => (Svm.Elf.load (Svm.Elf.configFor sbpfV3Features false) bytes).toOption

/-- Kernel-evaluated loader facts for one emitted table program: the ELF loads, the mapped
    read-only region is exactly `rodataImage pool` with the size `Certify` computes, the program
    is v3 with rodata in the low window, and the verifier accepts the text. -/
def tableLoaderCheck (insns : Array Insn) (pool : ByteArray) : Bool :=
  match tableLoadRes insns pool with
  | none => false
  | some loaded =>
    let p := loaded.toProgram sbpfV3Features false
    decide (loaded.image.extract 0 loaded.rodataSz = rodataImage pool) &&
    decide (loaded.rodataSz = (pool.size + 15) / 8 * 8) &&
    decide (loaded.rodataSz ≤ loaded.image.size) &&
    (p.version == .v3) && p.memCfg.lowerRodata && (!p.memCfg.vasAdjust) &&
    (!p.memCfg.stackGaps) && (p.entryPc == 0) && (p.text.size != 0) &&
    verifyFromFuel p p.text.size 0 && decide (loaded.textSz % 8 = 0)

theorem lutElf_loader_check : tableLoaderCheck lutInsns lutPool = true := by
  decide +kernel

theorem padElf_loader_check : tableLoaderCheck padInsns padPool = true := by
  decide +kernel

/-! ### 3. Pool-generic consequences of the mapped image -/

/-- sBPF v3 maps `.rodata` in the low window (region `0`), where `emitElf` places it. -/
theorem memCfg_lowerRodata_of_v3 (p : Svm.Program) (hVer : p.version = .v3) :
    p.memCfg.lowerRodata = true := by
  unfold Svm.Program.memCfg
  rw [hVer]
  rfl

theorem rodataImage_size (pool : ByteArray) :
    (rodataImage pool).size = 8 + pool.size + rodataImagePad pool := by
  change (Array.replicate 8 (0 : UInt8) ++ pool.data ++
    Array.replicate (rodataImagePad pool) 0).size = _
  rw [Array.size_append, Array.size_append, Array.size_replicate, Array.size_replicate]
  rfl

/-- The image size is the `PF_R` segment size `Certify.verifyCertifiedElfBytes` checks. -/
theorem rodataImage_size_eq (pool : ByteArray) :
    (rodataImage pool).size = (pool.size + 15) / 8 * 8 := by
  rw [rodataImage_size]
  unfold rodataImagePad
  omega

/-- **Loader lemma, byte level**: image byte `8 + k` is pool byte `k`, and `0` past the pool
    (tail padding, or outside the image). -/
theorem rodataImage_get (pool : ByteArray) (k : Nat) :
    (rodataImage pool).get! (8 + k) = rodataByte pool k := by
  change (Array.replicate 8 (0 : UInt8) ++ pool.data ++
    Array.replicate (rodataImagePad pool) 0)[8 + k]! = pool.data.getD k 0
  have h8 : ¬(8 + k < 8) := by omega
  rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
    Array.getElem?_append, Array.getElem?_append]
  simp only [Array.size_append, Array.size_replicate, Array.getElem?_replicate]
  by_cases hk : k < pool.data.size
  · have hk' : 8 + k < 8 + pool.data.size := by omega
    simp only [hk', ↓reduceIte, h8, Nat.add_sub_cancel_left]
    rfl
  · have hk' : ¬(8 + k < 8 + pool.data.size) := by omega
    simp only [hk', ↓reduceIte, Array.getElem?_eq_none (Nat.le_of_not_lt hk), Option.getD_none]
    split
    · rfl
    · rfl

private theorem u64_low_window (a : UInt64) (h : a.toNat < 2 ^ 32) :
    (a >>> 32).toNat = 0 ∧ (a &&& 0xffffffff).toNat = a.toNat := by
  have hMask : (0xffffffff : UInt64).toNat = 2 ^ 32 - 1 := by decide
  have h32 : (32 : UInt64).toNat % 64 = 32 := by decide
  constructor
  · rw [UInt64.toNat_shiftRight, h32, Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt h
  · rw [UInt64.toNat_and, hMask, Nat.and_two_pow_sub_one_eq_mod (n := 32)]
    exact Nat.mod_eq_of_lt h

/-- Under `lowerRodata`, the flat view of a memory whose rodata is `rodataImage pool` shows pool
    byte `k` at VA `8 + k`. -/
theorem flatMemView_rodataImage (cfg : Svm.MemCfg) (m : Svm.Memory) (pool : ByteArray)
    (hLR : cfg.lowerRodata = true) (hRo : m.rodata = rodataImage pool)
    (a : UInt64) (k : Nat) (hA : a.toNat = 8 + k) (hLt : a.toNat < 2 ^ 32) :
    flatMemView cfg m a = rodataByte pool k := by
  have hW := u64_low_window a hLt
  unfold flatMemView
  simp only [hW.1, hW.2, hLR, ↓reduceIte, hRo, hA]
  exact rodataImage_get pool k

private theorem rodataScaled_toNat (sz : MemSize) (idx : UInt64)
    (h : idx.toNat * rodataStride sz < 2 ^ 64) :
    (rodataScaled sz idx).toNat = idx.toNat * rodataStride sz := by
  have h1 : (1 : UInt64).toNat % 64 = 1 := by decide
  have h2 : (2 : UInt64).toNat % 64 = 2 := by decide
  have h3 : (3 : UInt64).toNat % 64 = 3 := by decide
  cases sz
  · simp only [rodataScaled, rodataStride, Nat.mul_one]
  · simp only [rodataScaled, rodataStride] at h ⊢
    rw [UInt64.toNat_shiftLeft, h1, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  · simp only [rodataScaled, rodataStride] at h ⊢
    rw [UInt64.toNat_shiftLeft, h2, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  · simp only [rodataScaled, rodataStride] at h ⊢
    rw [UInt64.toNat_shiftLeft, h3, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]

private theorem rodataAddr_add_toNat (sz : MemSize) (roOff : UInt32) (idx c : UInt64)
    (hc : c.toNat < 8) (hFit : 8 + roOff.toNat + idx.toNat * rodataStride sz + 8 ≤ 2 ^ 32) :
    (rodataAddr 8 sz roOff idx + c).toNat =
      8 + (roOff.toNat + idx.toNat * rodataStride sz + c.toNat) := by
  have hS := rodataScaled_toNat sz idx (by omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  unfold rodataAddr
  rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add, hS, UInt32.toNat_toUInt64, h8]
  omega

private theorem loadBytes_shift (f g : UInt64 → UInt8) (a : UInt64) (sz : MemSize)
    (h : ∀ c : UInt64, c.toNat < 8 → f (a + c) = g c) :
    loadBytes f a sz = loadBytes g 0 sz := by
  have e0 := h 0 (by decide)
  rw [UInt64.add_zero] at e0
  cases sz
  · simp only [loadBytes, e0]
  · simp only [loadBytes, e0, UInt64.zero_add, h 1 (by decide)]
  · simp only [loadBytes, e0, UInt64.zero_add, h 1 (by decide), h 2 (by decide),
      h 3 (by decide)]
  · simp only [loadBytes, e0, UInt64.zero_add, h 1 (by decide), h 2 (by decide),
      h 3 (by decide), h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)]

private theorem rodataSpan_fits (pool : ByteArray) (sz : MemSize) (roOff : UInt32) (n : Nat)
    (idx : UInt64) (hPool : pool.size ≤ rodataMaxPoolBytes) (hIdx : idx.toNat < n)
    (hSpan : roOff.toNat + n * rodataStride sz ≤ pool.size) :
    roOff.toNat + idx.toNat * rodataStride sz + rodataStride sz ≤ pool.size ∧
    8 + roOff.toNat + idx.toNat * rodataStride sz + 8 ≤ 2 ^ 32 := by
  have hMul : (idx.toNat + 1) * rodataStride sz ≤ n * rodataStride sz :=
    Nat.mul_le_mul_right _ hIdx
  rw [Nat.add_mul, Nat.one_mul] at hMul
  unfold rodataMaxPoolBytes at hPool
  omega

/-- **Loader lemma, lookup level**: with rodata mapped as `rodataImage pool` in the low window
    and `rodataBase = 8`, the bytes the emitted `ldx` reads for an in-bounds `.rodataLoad` are
    exactly the IR value `rodataLoadVal pool`. This is the value conjunct of the `.rodataLoad`
    clause of `StmtSpillSafe`. -/
theorem loadBytes_flatMemView_rodataLoad (cfg : Svm.MemCfg) (m : Svm.Memory) (pool : ByteArray)
    (hLR : cfg.lowerRodata = true) (hRo : m.rodata = rodataImage pool)
    (hPool : pool.size ≤ rodataMaxPoolBytes)
    (sz : MemSize) (roOff : UInt32) (n : Nat) (idx : UInt64) (hIdx : idx.toNat < n)
    (hSpan : roOff.toNat + n * rodataStride sz ≤ pool.size) :
    loadBytes (flatMemView cfg m) (rodataAddr 8 sz roOff idx) sz =
      rodataLoadVal pool sz roOff n idx := by
  have hFit := (rodataSpan_fits pool sz roOff n idx hPool hIdx hSpan).2
  unfold rodataLoadVal
  simp only [hIdx, ↓reduceIte]
  apply loadBytes_shift
  intro c hc
  have hA := rodataAddr_add_toNat sz roOff idx c hc hFit
  exact flatMemView_rodataImage cfg m pool hLR hRo _ _ hA (by omega)

private theorem toSvmMemSz_bytes (sz : MemSize) : (toSvmMemSz sz).bytes = rodataStride sz := by
  cases sz
  all_goals rfl

/-- The `ldx` emitted for an in-bounds `.rodataLoad` translates (as a read) into the rodata
    region at image offset `8 + roOff + idx * stride`. -/
theorem translate_rodataLoad_read (cfg : Svm.MemCfg) (m : Svm.Memory) (pool : ByteArray)
    (hLR : cfg.lowerRodata = true) (hRo : m.rodata = rodataImage pool)
    (hPool : pool.size ≤ rodataMaxPoolBytes)
    (sz : MemSize) (roOff : UInt32) (n : Nat) (idx : UInt64) (hIdx : idx.toNat < n)
    (hSpan : roOff.toNat + n * rodataStride sz ≤ pool.size) :
    m.translate cfg (rodataAddr 8 sz roOff idx) (toSvmMemSz sz).bytes false =
      some ⟨.rodata, 8 + (roOff.toNat + idx.toNat * rodataStride sz)⟩ := by
  have hF := rodataSpan_fits pool sz roOff n idx hPool hIdx hSpan
  have hA := rodataAddr_add_toNat sz roOff idx 0 (by decide) hF.2
  rw [UInt64.add_zero] at hA
  have h0 : (0 : UInt64).toNat = 0 := rfl
  rw [h0, Nat.add_zero] at hA
  have hW := u64_low_window (rodataAddr 8 sz roOff idx) (by omega)
  have hSz := rodataImage_size pool
  unfold Svm.Memory.translate
  simp only [hW.1, hW.2, hLR, ↓reduceIte, Bool.false_eq_true, hRo, hSz, hA, toSvmMemSz_bytes]
  split
  · rfl
  · omega

/-- No store into the low window translates: `.rodata` is read-only, so a program that writes
    there faults in `Svm.step` and never satisfies the refinement hypotheses. -/
theorem translate_lowerRodata_write_none (cfg : Svm.MemCfg) (m : Svm.Memory)
    (hLR : cfg.lowerRodata = true) (a : UInt64) (hHi : (a >>> 32).toNat = 0)
    (sz : Nat) (hSz : 0 < sz) :
    m.translate cfg a sz true = none := by
  unfold Svm.Memory.translate
  simp only [hHi, hLR, ↓reduceIte]
  split
  · omega
  · rfl

/-- Canonical `MachState` for a program that ships a table: the flat view of `mkMachStateFromSvm`
    with `rodataBase = 8`, the addend `emitElf` assembles into every `lddw` of a pool offset. -/
def mkTableMachStateFromSvm (cfg : Svm.MemCfg) (m : Svm.Machine) : MachState :=
  { mkMachStateFromSvm cfg m with rodataBase := 8 }

theorem mkTableMachStateFromSvm_rodataBase (cfg : Svm.MemCfg) (m : Svm.Machine) :
    (mkTableMachStateFromSvm cfg m).rodataBase = 8 := rfl

/-- `MachRefinesSvm` does not mention `rodataBase`, so the `rodataBase = 8` state refines every
    well-formed v3 machine exactly as `mkMachStateFromSvm` does. -/
theorem machRefinesSvm_table_of_wf (p : Svm.Program) (m : Svm.Machine)
    (hVer : p.version = .v3) (hWf : WellFormedSvmMem p.memCfg m.mem) :
    MachRefinesSvm p (mkTableMachStateFromSvm p.memCfg m) m :=
  let h := machRefinesSvm_of_wf p m hVer hWf
  ⟨h.ver_v3, h.regs_eq, h.loads_eq⟩

/-- **`Svm.Memory.load` agreement**: on a well-formed v3 machine whose rodata is
    `rodataImage pool`, the in-bounds table read translates and `Svm.Memory.load` returns
    `rodataLoadVal pool`, the value of the IR `.rodataLoad`. -/
theorem svm_load_rodataLoad (p : Svm.Program) (m : Svm.Machine) (pool : ByteArray)
    (hVer : p.version = .v3) (hWf : WellFormedSvmMem p.memCfg m.mem)
    (hRo : m.mem.rodata = rodataImage pool) (hPool : pool.size ≤ rodataMaxPoolBytes)
    (sz : MemSize) (roOff : UInt32) (n : Nat) (idx : UInt64) (hIdx : idx.toNat < n)
    (hSpan : roOff.toNat + n * rodataStride sz ≤ pool.size) :
    ∃ l, m.mem.translate p.memCfg (rodataAddr 8 sz roOff idx) (toSvmMemSz sz).bytes false =
        some l ∧
      m.mem.load l (toSvmMemSz sz).bytes = rodataLoadVal pool sz roOff n idx := by
  have hLR := memCfg_lowerRodata_of_v3 p hVer
  have hTr := translate_rodataLoad_read p.memCfg m.mem pool hLR hRo hPool sz roOff n idx hIdx hSpan
  refine ⟨_, hTr, ?_⟩
  rw [← (machRefinesSvm_table_of_wf p m hVer hWf).loads_eq sz _ _ hTr]
  exact loadBytes_flatMemView_rodataLoad p.memCfg m.mem pool hLR hRo hPool sz roOff n idx hIdx hSpan

/-! ### 4. Deployment predicate for table programs -/

/-- **Deployment predicate for a program that ships a `.rodata` table.** The counterpart of the
    `rp` conjuncts of `DeployedCounterTxn`, with its `rp.loaded.rodataSz = 0` replaced by the
    loader fact a table needs: the region the runtime maps as `Memory.rodata` is `rodataImage`
    of the certified pool. `DeployedCounterTxn` itself is unchanged and stays table-free. -/
structure DeployedTableProgram (pool : ByteArray) (rp : Svm.ReadyProgram) : Prop where
  ver_v3 : rp.program.version = .v3
  no_vas : rp.program.memCfg.vasAdjust = false
  no_gaps : rp.program.memCfg.stackGaps = false
  pool_le : pool.size ≤ rodataMaxPoolBytes
  rodata_image : rp.loaded.image.extract 0 rp.loaded.rodataSz = rodataImage pool

namespace DeployedTableProgram

variable {pool : ByteArray} {rp : Svm.ReadyProgram}

/-- A table program is never a `DeployedCounterTxn` program: its mapped rodata is non-empty. -/
theorem rodataSz_ne_zero (h : DeployedTableProgram pool rp) : rp.loaded.rodataSz ≠ 0 := by
  intro hZ
  have hSz := congrArg ByteArray.size h.rodata_image
  rw [hZ, ByteArray.size_extract, rodataImage_size] at hSz
  omega

theorem lowerRodata (h : DeployedTableProgram pool rp) : rp.program.memCfg.lowerRodata = true :=
  memCfg_lowerRodata_of_v3 rp.program h.ver_v3

/-- The `rodata_le` field of `WellFormedSvmMem` for the memory `Svm.bpfExecute` builds. -/
theorem rodata_le (h : DeployedTableProgram pool rp) :
    (rp.loaded.image.extract 0 rp.loaded.rodataSz).size ≤ 2 ^ 32 := by
  have hP := h.pool_le
  unfold rodataMaxPoolBytes at hP
  rw [h.rodata_image, rodataImage_size_eq]
  omega

/-- `WellFormedSvmMem` for any memory that maps the deployed image, given the runtime bounds on
    the other regions (the facts `DeployedCounterTxn` users establish for stack, heap, input). -/
theorem wellFormed (h : DeployedTableProgram pool rp) (mem : Svm.Memory)
    (hRo : mem.rodata = rp.loaded.image.extract 0 rp.loaded.rodataSz)
    (hStack : mem.stack.size ≤ 2 ^ 32) (hHeap : mem.heap.size ≤ 2 ^ 32)
    (hInput : mem.input.size = 0 ∨
      (mem.input.size = 1 ∧ ∀ r, mem.input[0]? = some r →
        r.vaddrOffset = 0 ∧ r.data.size ≤ r.addressSpaceReserved ∧
          r.addressSpaceReserved ≤ 2 ^ 32)) :
    WellFormedSvmMem rp.program.memCfg mem :=
  ⟨h.no_vas, h.no_gaps, Nat.le_trans (Nat.le_of_eq (congrArg ByteArray.size hRo)) h.rodata_le,
    hStack, hHeap, hInput⟩

/-- On a deployed table program, the `rodataBase = 8` machine state satisfies the value side
    condition of `StmtSpillSafe` for every in-bounds `.rodataLoad` inside a certified table. -/
theorem rodataLoad_value (h : DeployedTableProgram pool rp) (m : Svm.Machine)
    (hRo : m.mem.rodata = rp.loaded.image.extract 0 rp.loaded.rodataSz)
    (sz : MemSize) (roOff : UInt32) (n : Nat) (idx : UInt64) (hIdx : idx.toNat < n)
    (hSpan : roOff.toNat + n * rodataStride sz ≤ pool.size) :
    loadBytes (mkTableMachStateFromSvm rp.program.memCfg m).mem
        (rodataAddr (mkTableMachStateFromSvm rp.program.memCfg m).rodataBase sz roOff idx) sz =
      rodataLoadVal pool sz roOff n idx :=
  loadBytes_flatMemView_rodataLoad rp.program.memCfg m.mem pool h.lowerRodata
    (hRo.trans h.rodata_image) h.pool_le sz roOff n idx hIdx hSpan

/-- The same fact on the `Svm` side: the read translates and `Svm.Memory.load` returns the IR
    value. -/
theorem svm_load (h : DeployedTableProgram pool rp) (m : Svm.Machine)
    (hRo : m.mem.rodata = rp.loaded.image.extract 0 rp.loaded.rodataSz)
    (hWf : WellFormedSvmMem rp.program.memCfg m.mem)
    (sz : MemSize) (roOff : UInt32) (n : Nat) (idx : UInt64) (hIdx : idx.toNat < n)
    (hSpan : roOff.toNat + n * rodataStride sz ≤ pool.size) :
    ∃ l, m.mem.translate rp.program.memCfg (rodataAddr 8 sz roOff idx) (toSvmMemSz sz).bytes
        false = some l ∧
      m.mem.load l (toSvmMemSz sz).bytes = rodataLoadVal pool sz roOff n idx :=
  svm_load_rodataLoad rp.program m pool h.ver_v3 hWf (hRo.trans h.rodata_image) h.pool_le
    sz roOff n idx hIdx hSpan

end DeployedTableProgram

/-! ### 5. The two emitted ELFs satisfy the loader lemma and the deployment predicate -/

/-- Unpacks `tableLoaderCheck`: the emitted ELF loads, its mapped read-only region is
    `rodataImage pool`, and the resulting `ReadyProgram` is a valid v3 program
    (`Svm.verify = .ok ()`, `Loaded.valid`) satisfying `DeployedTableProgram`. -/
theorem tableLoaderCheck_sound (insns : Array Insn) (pool : ByteArray)
    (hPool : pool.size ≤ rodataMaxPoolBytes) (h : tableLoaderCheck insns pool = true) :
    ∃ loaded, tableLoadRes insns pool = some loaded ∧
      loaded.image.extract 0 loaded.rodataSz = rodataImage pool ∧
      loaded.rodataSz = (pool.size + 15) / 8 * 8 ∧
      (loaded.toProgram sbpfV3Features false).memCfg.lowerRodata = true ∧
      (loaded.toProgram sbpfV3Features false).entryPc = 0 ∧
      Svm.verify (loaded.toProgram sbpfV3Features false) = .ok () ∧
      loaded.valid sbpfV3Features false = true ∧
      DeployedTableProgram pool
        { loaded := loaded, program := loaded.toProgram sbpfV3Features false } := by
  unfold tableLoaderCheck at h
  cases hL : tableLoadRes insns pool with
  | none =>
    rw [hL] at h
    cases h
  | some loaded =>
    rw [hL] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne,
      Bool.not_eq_true'] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hImg, hSz⟩, _⟩, hVer⟩, hLR⟩, hVas⟩, hGaps⟩, hEp⟩, hNe⟩, hFuel⟩, hTs⟩
    have hVerify := verify_ok_of_fuel _ hNe hFuel
    have hValid : loaded.valid sbpfV3Features false = true := by
      unfold Svm.Elf.Loaded.valid
      rw [hVerify, hTs]
      rfl
    exact ⟨loaded, rfl, hImg, hSz, hLR, hEp, hVerify, hValid, ⟨hVer, hVas, hGaps, hPool, hImg⟩⟩

/-- **LOADER LEMMA on real compiler output (`mixedEntry`, four tables, no tail padding)**:
    `emitElf` then `Svm.Elf.load` map `8 zeros ++ lutPool` as the read-only region. -/
theorem lutElf_loader_image :
    ∃ loaded, tableLoadRes lutInsns lutPool = some loaded ∧
      loaded.image.extract 0 loaded.rodataSz = rodataImage lutPool ∧
      loaded.rodataSz = (lutPool.size + 15) / 8 * 8 ∧
      (loaded.toProgram sbpfV3Features false).memCfg.lowerRodata = true ∧
      (loaded.toProgram sbpfV3Features false).entryPc = 0 ∧
      Svm.verify (loaded.toProgram sbpfV3Features false) = .ok () ∧
      loaded.valid sbpfV3Features false = true ∧
      DeployedTableProgram lutPool
        { loaded := loaded, program := loaded.toProgram sbpfV3Features false } :=
  tableLoaderCheck_sound lutInsns lutPool (by decide) lutElf_loader_check

/-- **LOADER LEMMA on real compiler output (`getU8Entry`, 5-byte pool, 3 bytes of padding)**:
    `emitElf` then `Svm.Elf.load` map `8 zeros ++ padPool ++ 3 zeros`. -/
theorem padElf_loader_image :
    ∃ loaded, tableLoadRes padInsns padPool = some loaded ∧
      loaded.image.extract 0 loaded.rodataSz = rodataImage padPool ∧
      loaded.rodataSz = (padPool.size + 15) / 8 * 8 ∧
      (loaded.toProgram sbpfV3Features false).memCfg.lowerRodata = true ∧
      (loaded.toProgram sbpfV3Features false).entryPc = 0 ∧
      Svm.verify (loaded.toProgram sbpfV3Features false) = .ok () ∧
      loaded.valid sbpfV3Features false = true ∧
      DeployedTableProgram padPool
        { loaded := loaded, program := loaded.toProgram sbpfV3Features false } :=
  tableLoaderCheck_sound padInsns padPool (by decide) padElf_loader_check

/-- The four tables of `lutPool` decode to the source tables, so on the loaded ELF every
    in-bounds `ldx` returns the corresponding pure `rodataGet*` element. -/
theorem lutPool_decodes :
    RodataProofs.RodataDecodes lutPool .b1 0
      (Examples.Issue47Regression.tblU8.data.toList.map UInt8.toUInt64) ∧
    RodataProofs.RodataDecodes lutPool .b2 6
      (Examples.Issue47Regression.tblU16.toList.map UInt16.toUInt64) ∧
    RodataProofs.RodataDecodes lutPool .b4 16
      (Examples.Issue47Regression.tblU32.toList.map UInt32.toUInt64) ∧
    RodataProofs.RodataDecodes lutPool .b8 32 Examples.Issue47Regression.tblU64.toList := by
  decide +kernel

/-! ### 6. Concrete `Svm.run` agreement -/

/-- 16-byte instruction input holding the two little-endian `u64` indices. -/
def lutInput (i j : UInt64) : ByteArray :=
  ⟨((List.range 8).map (fun k => (i >>> (8 * k).toUInt64).toUInt8) ++
    (List.range 8).map (fun k => (j >>> (8 * k).toUInt64).toUInt8)).toArray⟩

/-- Flat `SolanaM` memory holding `buf` at the input region start `0x400000000`. -/
def lutSourceMem (buf : ByteArray) : UInt64 → UInt8 := fun a =>
  if 0x400000000 ≤ a.toNat ∧ a.toNat < 0x400000000 + buf.size then
    buf.get! (a.toNat - 0x400000000)
  else 0

/-- Result of the Lean source program `mixedEntry` (pure `rodataGet*` lookups) on `buf`. -/
def lutSourceRc (buf : ByteArray) : UInt64 :=
  (SolanaM.runEntry (Examples.Issue47Regression.mixedEntry 0x400000000)
    { SvmState.empty with mem := lutSourceMem buf }).1

/-- `r0` at exit of `Svm.run` on the loaded ELF, started as `Svm.bpfExecute` starts it: rodata is
    `image.extract 0 rodataSz`, the stack is `stackMax` zero bytes, the input is one flat region,
    and registers come from `Program.initState`. `none` on a fault, a gap or a failed load. -/
def tableSvmRunRc (insns : Array Insn) (pool buf : ByteArray) (cu : Nat) : Option UInt64 :=
  match tableLoadRes insns pool with
  | none => none
  | some loaded =>
    let p := loaded.toProgram sbpfV3Features false
    let mem : Svm.Memory :=
      { rodata := loaded.image.extract 0 loaded.rodataSz
        stack := ByteArray.mk (Array.replicate Svm.stackMax 0)
        heap := ByteArray.empty
        input := Svm.FlatInput.regions buf }
    match Svm.run p Svm.noSyscalls (p.initState cu mem) () with
    | .exit s _ => some (s.toMachine.getReg ⟨0, by decide⟩)
    | _ => none

/-- Index pairs covering every table bound (`n - 1`, `n`), the sum bound of the `u32` lookup,
    values above `2^32`, `0x2000000000000000` (which `<<< 3` wraps to `0`) and `2^64 - 1`. -/
def lutGrid : List (UInt64 × UInt64) :=
  [(0, 0), (1, 2), (2, 1), (4, 4), (5, 5), (4, 0), (0, 4), (3, 0), (0, 3), (2, 2), (3, 3),
   (1, 0xFFFFFFFFFFFFFFFF), (0xFFFFFFFFFFFFFFFF, 1), (0x100000000, 0), (0, 0x100000001),
   (0x2000000000000000, 2), (2, 0x2000000000000000), (0x8000000000000000, 0x8000000000000000),
   (0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF), (6, 0), (0, 6)]

/-- The `Svm.run` exit value equals the source program's result on the input `(i, j)`. -/
def lutRunAgrees (ij : UInt64 × UInt64) : Bool :=
  tableSvmRunRc lutInsns lutPool (lutInput ij.1 ij.2) 200 ==
    some (lutSourceRc (lutInput ij.1 ij.2))

theorem lutElf_svm_run_agrees : lutGrid.all lutRunAgrees = true := by
  decide +kernel

end EquivAsymmetricSvm
