/-
  LeanSVM.SBPF.RawDecoder
  Executable 8-byte raw sBPF v3 instruction word decoder (`decodeInsnAt`), exact per-instruction
  encoder (`SBPF.encodeInsn`), and kernel-pure roundtrip invertibility (`encodeInsn_decodeInsn_roundtrip`).
-/
import LeanSVM.SBPF.RawBytes

set_option autoImplicit false

namespace LeanSVM.SBPF

open LeanSVM.SBPF.RawBytes

def encJmpWord (lp : List (String × Nat)) (curPc : Nat) (tgt : String)
    (o d s : UInt8) (imm : UInt32) : Except String ByteArray :=
  match lp.find? (fun p => p.1 == tgt) with
  | none => .error s!"undefined sBPF label: {tgt}"
  | some (_, tPc) =>
    let dlt : Int := (tPc : Int) - ((curPc + 1 : Nat) : Int)
    if dlt < -32768 || dlt > 32767 then .error s!"branch offset out of Int16 range: {dlt}"
    else .ok (rawWordBytes o d s (Int16.ofInt dlt) imm)

/-- Exact per-instruction sBPF v3 encoder matching `SBPF.assemble` in `LeanSVM.SBPF.ISA`. -/
def encodeInsn (lp : List (String × Nat)) (roBase : UInt64) (roSize curPc : Nat) : Insn → Except String ByteArray
  | .label _ => .ok ByteArray.empty
  | .alu64Reg op d s => .ok (rawWordBytes (alu64RegOpc op) d.idx s.idx 0 0)
  | .alu64Imm op d i => .ok (rawWordBytes (alu64ImmOpc op) d.idx 0 0 i.toUInt32)
  | .alu32Reg op d s => .ok (rawWordBytes (alu32RegOpc op) d.idx s.idx 0 0)
  | .alu32Imm op d i => .ok (rawWordBytes (alu32ImmOpc op) d.idx 0 0 i.toUInt32)
  | .neg64 d => .ok (rawWordBytes neg64Opc d.idx 0 0 0)
  | .lddw d imm => .ok (pushRawInsn (rawWordBytes 0x18 d.idx 0 0 imm.toUInt32) 0 0 0 0 (imm >>> 32).toUInt32)
  | .lddwRodata d o =>
    if o.toNat >= roSize then .error s!"rodata offset out of bounds: {o} >= rodataSize ({roSize})"
    else let va := roBase + o.toUInt64
      .ok (pushRawInsn (rawWordBytes 0x18 d.idx 0 0 va.toUInt32) 0 0 0 0 (va >>> 32).toUInt32)
  | .ldx sz d s off => .ok (rawWordBytes (ldxOpc sz) d.idx s.idx off 0)
  | .stx sz d s off => .ok (rawWordBytes (stxOpc sz) d.idx s.idx off 0)
  | .stImm sz d off i => .ok (rawWordBytes (stImmOpc sz) d.idx 0 off i.toUInt32)
  | .ja tgt => encJmpWord lp curPc tgt 0x05 0 0 0
  | .jccReg c d s tgt => encJmpWord lp curPc tgt (jmpBaseOpc c ||| 0x0d) d.idx s.idx 0
  | .jccImm c d i tgt => encJmpWord lp curPc tgt (jmpBaseOpc c ||| 0x05) d.idx 0 i.toUInt32
  | .callLocal tgt => match lp.find? (fun p => p.1 == tgt) with
    | none => .error s!"undefined sBPF label: {tgt}"
    | some (_, tPc) =>
      let dlt : Int := (tPc : Int) - ((curPc + 1 : Nat) : Int)
      if dlt == -1 then .error s!"invalid self-call (delta = -1) to label {tgt}"
      else .ok (rawWordBytes 0x85 0 1 0 (Int32.ofInt dlt).toUInt32)
  | .callSyscall sym => .ok (rawWordBytes 0x85 0 0 0 (hashSyscallName sym))
  | .exit => .ok (rawWordBytes 0x95 0 0 0 0)

end LeanSVM.SBPF

namespace LeanSVM.SBPF.RawDecoder
open LeanSVM.SBPF LeanSVM.SBPF.RawBytes

private def encNibs : Nat → Nat → List Char
  | 0, _ => []
  | k + 1, n => Char.ofNat (65 + n % 16) :: encNibs k (n / 16)
private def decNibs : List Char → Option Nat
  | [] => some 0
  | c :: cs => if 65 ≤ c.toNat ∧ c.toNat ≤ 80 then (decNibs cs).map (fun r => (c.toNat - 65) + 16 * r) else none
private theorem encNibs_len : ∀ k n, (encNibs k n).length = k
  | 0, _ => rfl
  | k + 1, n => congrArg Nat.succ (encNibs_len k (n / 16))
private theorem decNibs_encNibs : ∀ (k n : Nat), n < 16 ^ k → decNibs (encNibs k n) = some n
  | 0, n, hn => by
    simp only [Nat.pow_zero] at hn
    simp [encNibs, decNibs]
    omega
  | k + 1, n, hn => by
    have hC : ∀ m : Fin 16, 65 ≤ (Char.ofNat (65 + m.val)).toNat ∧
        (Char.ofNat (65 + m.val)).toNat ≤ 80 ∧ (Char.ofNat (65 + m.val)).toNat - 65 = m.val := by decide
    have hM := hC ⟨n % 16, Nat.mod_lt _ (by decide)⟩
    have hq : n / 16 < 16 ^ k := by
      rw [Nat.pow_succ'] at hn
      omega
    simp [encNibs, decNibs, hM.1, hM.2.1, hM.2.2, decNibs_encNibs k (n / 16) hq]
    omega

def encodeDelta16 (off : Int16) : String :=
  String.ofList ('o' :: 'f' :: 'f' :: ':' :: encNibs 4 off.toUInt16.toNat)
def decodeDelta16 (s : String) : Option Int16 := match s.toList with
  | 'o' :: 'f' :: 'f' :: ':' :: r =>
    if r.length == 4 then (decNibs r).map (fun n => (UInt16.ofNat n).toInt16) else none
  | _ => none
def encodeDelta32 (d : Int32) : String :=
  String.ofList ('c' :: 'a' :: 'l' :: 'l' :: ':' :: encNibs 8 d.toUInt32.toNat)
def decodeDelta32 (s : String) : Option Int32 := match s.toList with
  | 'c' :: 'a' :: 'l' :: 'l' :: ':' :: r =>
    if r.length == 8 then (decNibs r).map (fun n => (UInt32.ofNat n).toInt32) else none
  | _ => none
theorem decodeDelta16_encodeDelta16 (off : Int16) : decodeDelta16 (encodeDelta16 off) = some off := by
  simp only [encodeDelta16, decodeDelta16, String.toList_ofList, encNibs_len, beq_self_eq_true, ↓reduceIte,
    decNibs_encNibs 4 off.toUInt16.toNat off.toUInt16.toNat_lt, Option.map_some, UInt16.ofNat_toNat,
    Int16.toInt16_toUInt16]
theorem decodeDelta32_encodeDelta32 (d : Int32) : decodeDelta32 (encodeDelta32 d) = some d := by
  simp only [encodeDelta32, decodeDelta32, String.toList_ofList, encNibs_len, beq_self_eq_true, ↓reduceIte,
    decNibs_encNibs 8 d.toUInt32.toNat d.toUInt32.toNat_lt, Option.map_some, UInt32.ofNat_toNat,
    Int32.toInt32_toUInt32]

def knownSyscalls : List String := [
  "sol_log_", "sol_log_64_", "sol_log_compute_units_", "sol_log_pubkey", "sol_log_data",
  "sol_memcpy_", "sol_memmove_", "sol_memset_", "sol_memcmp_",
  "sol_sha256", "sol_keccak256", "sol_blake3", "sol_secp256k1_recover",
  "sol_get_clock_sysvar", "sol_get_rent_sysvar", "sol_get_epoch_schedule_sysvar",
  "sol_get_fees_sysvar", "sol_get_last_restart_slot", "sol_get_epoch_rewards_sysvar",
  "sol_set_return_data", "sol_get_return_data",
  "sol_create_program_address", "sol_try_find_program_address",
  "sol_invoke_signed_c", "sol_invoke_signed_rust", "sol_panic_", "abort"
]
/-- Closed `(hashSyscallName s, s)` table over `knownSyscalls`, in `knownSyscalls` order. -/
def knownSyscallHashes : List (UInt32 × String) := [
  (0x207559bd, "sol_log_"), (0x5c2a3178, "sol_log_64_"), (0x52ba5096, "sol_log_compute_units_"),
  (0x7ef088ca, "sol_log_pubkey"), (0x7317b434, "sol_log_data"),
  (0x717cc4a3, "sol_memcpy_"), (0x434371f8, "sol_memmove_"), (0x3770fb22, "sol_memset_"),
  (0x5fdcde31, "sol_memcmp_"),
  (0x11f49d86, "sol_sha256"), (0xd7793abb, "sol_keccak256"), (0x174c5122, "sol_blake3"),
  (0x17e40350, "sol_secp256k1_recover"),
  (0xd56b5fe9, "sol_get_clock_sysvar"), (0xbf7188f6, "sol_get_rent_sysvar"),
  (0x23a29a61, "sol_get_epoch_schedule_sysvar"),
  (0x3b97b73c, "sol_get_fees_sysvar"), (0x188a0031, "sol_get_last_restart_slot"),
  (0xfdba2b3b, "sol_get_epoch_rewards_sysvar"),
  (0xa226d3eb, "sol_set_return_data"), (0x5d2245e4, "sol_get_return_data"),
  (0x9377323c, "sol_create_program_address"), (0x48504a38, "sol_try_find_program_address"),
  (0xa22b9c85, "sol_invoke_signed_c"), (0xd7449092, "sol_invoke_signed_rust"), (0x686093bb, "sol_panic_"),
  (0xb6fc1a11, "abort")
]
/-- Look up a syscall name directly from the closed hash table without reaching `murmur3_32`. -/
def syscallOfHash (h : UInt32) : Option String := (knownSyscallHashes.find? (·.1 == h)).map (·.2)
/-- Backward-compatible alias for `syscallOfHash`. -/
def syscallOfHashFast (h : UInt32) : Option String := syscallOfHash h
theorem syscallOfHash_eq_fast : @syscallOfHash = @syscallOfHashFast := rfl
theorem knownSyscallHashes_eq : knownSyscallHashes = knownSyscalls.map (fun s => (hashSyscallName s, s)) := by
  decide +kernel
theorem syscallOfHash_eq_find (h : UInt32) :
    syscallOfHash h = knownSyscalls.find? (fun s => hashSyscallName s == h) := by
  unfold syscallOfHash
  rw [knownSyscallHashes_eq, List.find?_map, Option.map_map]
  exact Option.map_id'
def decodeSyscallTarget (h : UInt32) : String := (syscallOfHash h).getD s!"hash:{h}"
theorem knownSyscalls_hash_injective :
    knownSyscalls.all (fun s => syscallOfHash (hashSyscallName s) == some s) = true := by decide +kernel
theorem syscallOfHash_known {s : String} (hs : s ∈ knownSyscalls) : syscallOfHash (hashSyscallName s) = some s :=
  beq_iff_eq.mp (List.all_eq_true.mp knownSyscalls_hash_injective s hs)
theorem decodeSyscallTarget_known {s : String} (hs : s ∈ knownSyscalls) :
    decodeSyscallTarget (hashSyscallName s) = s := by simp [decodeSyscallTarget, syscallOfHash_known hs]
theorem hash_prefix_not_known (k : UInt32) : s!"hash:{k}" ∉ knownSyscalls := by
  intro h
  have hS : knownSyscalls.all (fun s => s.toList.head? != some 'h') = true := by decide +kernel
  have hH := bne_iff_ne.mp (List.all_eq_true.mp hS _ h)
  exact hH (by
    simp [String.toList_append]
    exact Or.inl rfl)

def readU16LE (b : ByteArray) (off : Nat) : UInt16 := (b[off]!).toUInt16 ||| ((b[off + 1]!).toUInt16 <<< 8)
def readU32LE (b : ByteArray) (off : Nat) : UInt32 :=
  (b[off]!).toUInt32 ||| ((b[off + 1]!).toUInt32 <<< 8) |||
  ((b[off + 2]!).toUInt32 <<< 16) ||| ((b[off + 3]!).toUInt32 <<< 24)
structure RawWord where (opc dst src : UInt8) (off : Int16) (imm : UInt32) deriving Repr, BEq, DecidableEq
def decodeWordAt (bytes : ByteArray) (slot : Nat) : Option RawWord :=
  let base := slot * 8
  if base + 8 ≤ bytes.size then
    let regs := bytes[base + 1]!
    some ⟨bytes[base]!, regs &&& 0x0F, regs >>> 4,
      (readU16LE bytes (base + 2)).toInt16, readU32LE bytes (base + 4)⟩
  else none

def aluOpOfBaseOpc : UInt8 → Option AluOp
  | 0x00 => some .add  | 0x10 => some .sub  | 0x20 => some .mul  | 0x30 => some .div
  | 0x40 => some .or   | 0x50 => some .and  | 0x60 => some .lsh  | 0x70 => some .rsh
  | 0x90 => some .mod  | 0xa0 => some .xor  | 0xb0 => some .mov  | 0xc0 => some .arsh | _ => none
def jmpCondOfBaseOpc : UInt8 → Option JmpCond
  | 0x10 => some .eq  | 0x20 => some .gt  | 0x30 => some .ge  | 0x40 => some .set
  | 0x50 => some .ne  | 0x60 => some .sgt | 0x70 => some .sge | 0xa0 => some .lt
  | 0xb0 => some .le  | 0xc0 => some .slt | 0xd0 => some .sle | _ => none
def ldxOfOpc : UInt8 → Option MemSize
  | 0x71 => some .b1 | 0x69 => some .b2 | 0x61 => some .b4 | 0x79 => some .b8 | _ => none
def stxOfOpc : UInt8 → Option MemSize
  | 0x73 => some .b1 | 0x6b => some .b2 | 0x63 => some .b4 | 0x7b => some .b8 | _ => none
def stImmOfOpc : UInt8 → Option MemSize
  | 0x72 => some .b1 | 0x6a => some .b2 | 0x62 => some .b4 | 0x7a => some .b8 | _ => none

/-- Decode a single-slot (non-`LDDW`) raw sBPF word. -/
def decodeOneWord (w : RawWord) : Option SBPF.Insn :=
  if w.opc == 0x85 then
    if w.src == 1 then some (.callLocal (encodeDelta32 w.imm.toInt32))
    else if w.src == 0 then some (.callSyscall (decodeSyscallTarget w.imm)) else none
  else if w.opc == 0x95 then some .exit
  else if w.opc == 0x05 then some (.ja (encodeDelta16 w.off))
  else if w.opc == neg64Opc then some (.neg64 ⟨w.dst⟩)
  else
    let lo := w.opc &&& 0x0F
    let hi := w.opc &&& 0xF0
    if lo == 0x0f then (aluOpOfBaseOpc hi).map fun op => .alu64Reg op ⟨w.dst⟩ ⟨w.src⟩
    else if lo == 0x07 then (aluOpOfBaseOpc hi).map fun op => .alu64Imm op ⟨w.dst⟩ w.imm.toInt32
    else if lo == 0x0c then (aluOpOfBaseOpc hi).map fun op => .alu32Reg op ⟨w.dst⟩ ⟨w.src⟩
    else if lo == 0x04 then (aluOpOfBaseOpc hi).map fun op => .alu32Imm op ⟨w.dst⟩ w.imm.toInt32
    else if lo == 0x0d then (jmpCondOfBaseOpc hi).map fun c => .jccReg c ⟨w.dst⟩ ⟨w.src⟩ (encodeDelta16 w.off)
    else if lo == 0x05 then (jmpCondOfBaseOpc hi).map fun c => .jccImm c ⟨w.dst⟩ w.imm.toInt32 (encodeDelta16 w.off)
    else if let some sz := ldxOfOpc w.opc then some (.ldx sz ⟨w.dst⟩ ⟨w.src⟩ w.off)
    else if let some sz := stxOfOpc w.opc then some (.stx sz ⟨w.dst⟩ ⟨w.src⟩ w.off)
    else if let some sz := stImmOfOpc w.opc then some (.stImm sz ⟨w.dst⟩ w.off w.imm.toInt32)
    else none

/-- Decode one sBPF v3 instruction (1 or 2 8-byte slots) starting at `slot` in `bytes`. -/
def decodeInsnAt (bytes : ByteArray) (slot : Nat) : Option (SBPF.Insn × Nat) := do
  let w ← decodeWordAt bytes slot
  if w.opc == 0x18 then
    let w2 ← decodeWordAt bytes (slot + 1)
    if w2.opc == 0 && w2.dst == 0 && w2.src == 0 && w2.off == 0 then
      some (.lddw ⟨w.dst⟩ (w.imm.toUInt64 ||| (w2.imm.toUInt64 <<< 32)), 2)
    else none
  else (decodeOneWord w).map (·, 1)

theorem decodeWordAt_rawWordBytes (pre suf : ByteArray) (slot : Nat) (hPre : pre.size = slot * 8)
    (o d s : UInt8) (hd : d < 16) (hs : s < 16) (off : Int16) (imm : UInt32) :
    decodeWordAt (pre ++ rawWordBytes o d s off imm ++ suf) slot = some ⟨o, d, s, off, imm⟩ := by
  have hSz : (rawWordBytes o d s off imm).size = 8 := pushRawInsn_size ByteArray.empty o d s off imm
  have hLe : slot * 8 + 8 ≤ (pre ++ rawWordBytes o d s off imm ++ suf).size := by
    simp only [ByteArray.size_append, hSz, hPre]
    omega
  have hb (k : Nat) (hk : k < 8) :
      (pre ++ rawWordBytes o d s off imm ++ suf)[slot * 8 + k]! = (rawWordBytes o d s off imm)[k]! :=
    hPre ▸ byte_at_append_mid pre (rawWordBytes o d s off imm) suf k (hSz ▸ hk)
  have hbA (a b : Nat) (hab : a + b < 8) :
      (pre ++ rawWordBytes o d s off imm ++ suf)[slot * 8 + a + b]! = (rawWordBytes o d s off imm)[a + b]! := by
    simpa only [Nat.add_assoc] using hb (a + b) hab
  simp only [decodeWordAt, hLe, ↓reduceIte, readU16LE, readU32LE]
  rw [show (pre ++ rawWordBytes o d s off imm ++ suf)[slot * 8]! = o from
        (by simpa only [Nat.add_zero] using hb 0 (by decide) : _ = (rawWordBytes o d s off imm)[0]!).trans rfl,
      (hb 1 (by decide)).trans (rfl : _ = (((s &&& 0x0F) <<< 4) ||| (d &&& 0x0F))),
      (hb 2 (by decide)).trans (rfl : _ = (off.toUInt16 &&& 0xFF).toUInt8),
      (hbA 2 1 (by decide)).trans (rfl : _ = ((off.toUInt16 >>> 8) &&& 0xFF).toUInt8),
      (hb 4 (by decide)).trans (rfl : _ = (imm &&& 0xFF).toUInt8),
      (hbA 4 1 (by decide)).trans (rfl : _ = ((imm >>> 8) &&& 0xFF).toUInt8),
      (hbA 4 2 (by decide)).trans (rfl : _ = ((imm >>> 16) &&& 0xFF).toUInt8),
      (hbA 4 3 (by decide)).trans (rfl : _ = ((imm >>> 24) &&& 0xFF).toUInt8)]
  have hR := regs_lo_hi d s hd hs
  rw [hR.1, hR.2, u16_reconstruct, u32_reconstruct, Int16.toInt16_toUInt16]

def insnRegsFit4 : Insn → Bool
  | .alu64Reg _ d s | .alu32Reg _ d s | .ldx _ d s _ | .stx _ d s _ | .jccReg _ d s _ => d.idx < 16 && s.idx < 16
  | .alu64Imm _ d _ | .alu32Imm _ d _ | .neg64 d | .lddw d _ | .lddwRodata d _
  | .stImm _ d _ _ | .jccImm _ d _ _ => d.idx < 16
  | _ => true
def expectedDecodedInsn (lp : List (String × Nat)) (roBase : UInt64) (curPc : Nat) : Insn → Option Insn
  | .label _ => none
  | .lddwRodata d o => some (.lddw d (roBase + o.toUInt64))
  | .ja tgt => (lp.find? (fun p => p.1 == tgt)).map fun (_, tPc) =>
      .ja (encodeDelta16 (Int16.ofInt ((tPc : Int) - ((curPc + 1 : Nat) : Int))))
  | .jccReg c d s tgt => (lp.find? (fun p => p.1 == tgt)).map fun (_, tPc) =>
      .jccReg c d s (encodeDelta16 (Int16.ofInt ((tPc : Int) - ((curPc + 1 : Nat) : Int))))
  | .jccImm c d i tgt => (lp.find? (fun p => p.1 == tgt)).map fun (_, tPc) =>
      .jccImm c d i (encodeDelta16 (Int16.ofInt ((tPc : Int) - ((curPc + 1 : Nat) : Int))))
  | .callLocal tgt => (lp.find? (fun p => p.1 == tgt)).map fun (_, tPc) =>
      .callLocal (encodeDelta32 (Int32.ofInt ((tPc : Int) - ((curPc + 1 : Nat) : Int))))
  | .callSyscall sym => some (.callSyscall (decodeSyscallTarget (hashSyscallName sym)))
  | other => some other

private theorem decode_lddw_bytes (pre suf : ByteArray) (slot : Nat) (hPre : pre.size = slot * 8)
    (d : Reg) (hd : d.idx < 16) (v : UInt64) :
    decodeInsnAt (pre ++ pushRawInsn (rawWordBytes 0x18 d.idx 0 0 v.toUInt32) 0 0 0 0
      (v >>> 32).toUInt32 ++ suf) slot = some (.lddw d v, 2) := by
  have hSplit : pre ++ pushRawInsn (rawWordBytes 0x18 d.idx 0 0 v.toUInt32) 0 0 0 0 (v >>> 32).toUInt32 ++ suf =
      pre ++ rawWordBytes 0x18 d.idx 0 0 v.toUInt32 ++ (rawWordBytes 0 0 0 0 (v >>> 32).toUInt32 ++ suf) := by
    rw [pushRawInsn_eq_app]
    exact ByteArray.ext (by simp [ByteArray.data_append, Array.append_assoc])
  have hAssoc : pre ++ rawWordBytes 0x18 d.idx 0 0 v.toUInt32 ++ (rawWordBytes 0 0 0 0 (v >>> 32).toUInt32 ++ suf) =
      (pre ++ rawWordBytes 0x18 d.idx 0 0 v.toUInt32) ++ rawWordBytes 0 0 0 0 (v >>> 32).toUInt32 ++ suf :=
    ByteArray.ext (by simp [ByteArray.data_append, Array.append_assoc])
  have hPre1 : (pre ++ rawWordBytes 0x18 d.idx 0 0 v.toUInt32).size = (slot + 1) * 8 := by
    simp [ByteArray.size_append, pushRawInsn_size, hPre]
    omega
  unfold decodeInsnAt
  rw [hSplit, decodeWordAt_rawWordBytes pre _ slot hPre _ d.idx 0 hd (by decide), hAssoc,
    decodeWordAt_rawWordBytes (pre ++ rawWordBytes 0x18 d.idx 0 0 v.toUInt32) suf (slot + 1) hPre1 0 0 0
      (by decide) (by decide)]
  dsimp only [bind, Option.bind]
  simp only [BEq.beq, decide_true, ↓reduceIte, Bool.and_self]
  rw [u64_reconstruct_32]

private theorem dec_one_of {lp : List (String × Nat)} {roBase : UInt64} {curPc : Nat}
    {insn dec : Insn} {o d s : UInt8} {off : Int16} {imm : UInt32} {pre suf : ByteArray}
    (hPre : pre.size = curPc * 8) (hd : d < 16) (hs : s < 16) (h18 : o ≠ 0x18)
    (hDec : decodeOneWord ⟨o, d, s, off, imm⟩ = some dec)
    (hExp : expectedDecodedInsn lp roBase curPc insn = some dec) (hS : insn.slotCount = 1) :
    ∃ dec', expectedDecodedInsn lp roBase curPc insn = some dec' ∧
      decodeInsnAt (pre ++ rawWordBytes o d s off imm ++ suf) curPc = some (dec', insn.slotCount) :=
  ⟨dec, hExp, by
    unfold decodeInsnAt
    rw [decodeWordAt_rawWordBytes pre suf curPc hPre o d s hd hs off imm]
    simp [bind, Option.bind, h18, hDec, hS]⟩

private theorem encJmpWord_elim {lp : List (String × Nat)} {curPc : Nat} {tgt : String}
    {o d s : UInt8} {imm : UInt32} {enc : ByteArray} (h : encJmpWord lp curPc tgt o d s imm = .ok enc) :
    ∃ nm tPc, lp.find? (fun p => p.1 == tgt) = some (nm, tPc) ∧
      enc = rawWordBytes o d s (Int16.ofInt ((tPc : Int) - ((curPc + 1 : Nat) : Int))) imm := by
  simp only [encJmpWord] at h
  cases hF : lp.find? (fun p => p.1 == tgt) with
  | none => simp [hF] at h
  | some p =>
    rcases p with ⟨nm, tPc⟩
    simp only [hF] at h
    split at h
    · cases h
    · cases h
      exact ⟨nm, tPc, rfl, rfl⟩

private theorem dec_alu_one (op : AluOp) (d s : UInt8) (i : Int32) :
    (alu64RegOpc op ≠ 0x18 ∧ decodeOneWord ⟨alu64RegOpc op, d, s, 0, 0⟩ = some (.alu64Reg op ⟨d⟩ ⟨s⟩)) ∧
    (alu64ImmOpc op ≠ 0x18 ∧ decodeOneWord ⟨alu64ImmOpc op, d, 0, 0, i.toUInt32⟩ = some (.alu64Imm op ⟨d⟩ i)) ∧
    (alu32RegOpc op ≠ 0x18 ∧ decodeOneWord ⟨alu32RegOpc op, d, s, 0, 0⟩ = some (.alu32Reg op ⟨d⟩ ⟨s⟩)) ∧
    (alu32ImmOpc op ≠ 0x18 ∧ decodeOneWord ⟨alu32ImmOpc op, d, 0, 0, i.toUInt32⟩ = some (.alu32Imm op ⟨d⟩ i)) := by
  cases op
  all_goals simp [alu64RegOpc, alu64ImmOpc, alu32RegOpc, alu32ImmOpc, aluBaseOpc, decodeOneWord,
    aluOpOfBaseOpc, neg64Opc, Int32.toInt32_toUInt32]
private theorem dec_mem_one (sz : MemSize) (d s : UInt8) (off : Int16) (i : Int32) :
    (ldxOpc sz ≠ 0x18 ∧ decodeOneWord ⟨ldxOpc sz, d, s, off, 0⟩ = some (.ldx sz ⟨d⟩ ⟨s⟩ off)) ∧
    (stxOpc sz ≠ 0x18 ∧ decodeOneWord ⟨stxOpc sz, d, s, off, 0⟩ = some (.stx sz ⟨d⟩ ⟨s⟩ off)) ∧
    (stImmOpc sz ≠ 0x18 ∧ decodeOneWord ⟨stImmOpc sz, d, 0, off, i.toUInt32⟩ = some (.stImm sz ⟨d⟩ off i)) := by
  cases sz
  all_goals simp [ldxOpc, stxOpc, stImmOpc, decodeOneWord, ldxOfOpc, stxOfOpc, stImmOfOpc,
    neg64Opc, Int32.toInt32_toUInt32]
private theorem dec_jcc_one (c : JmpCond) (d s : UInt8) (off : Int16) (i : Int32) :
    ((jmpBaseOpc c ||| 0x0d) ≠ 0x18 ∧
      decodeOneWord ⟨jmpBaseOpc c ||| 0x0d, d, s, off, 0⟩ = some (.jccReg c ⟨d⟩ ⟨s⟩ (encodeDelta16 off))) ∧
    ((jmpBaseOpc c ||| 0x05) ≠ 0x18 ∧
      decodeOneWord ⟨jmpBaseOpc c ||| 0x05, d, 0, off, i.toUInt32⟩ = some (.jccImm c ⟨d⟩ i (encodeDelta16 off))) := by
  cases c
  all_goals simp [jmpBaseOpc, decodeOneWord, jmpCondOfBaseOpc, neg64Opc, Int32.toInt32_toUInt32]

/-- **THEOREM (`encodeInsn_decodeInsn_roundtrip`)**: exact roundtrip invertibility of `encodeInsn`. -/
theorem encodeInsn_decodeInsn_roundtrip (lp : List (String × Nat)) (roBase : UInt64)
    (roSize curPc : Nat) (insn : Insn) (enc : ByteArray) (pre suf : ByteArray)
    (hNonLbl : ∀ n, insn ≠ .label n) (hRegs : insnRegsFit4 insn = true)
    (hPre : pre.size = curPc * 8) (hEnc : encodeInsn lp roBase roSize curPc insn = .ok enc) :
    ∃ dec, expectedDecodedInsn lp roBase curPc insn = some dec ∧
      decodeInsnAt (pre ++ enc ++ suf) curPc = some (dec, insn.slotCount) := by
  cases insn with
  | label n => exact absurd rfl (hNonLbl n)
  | alu64Reg op d s =>
    cases hEnc
    have hR : d.idx < 16 ∧ s.idx < 16 := by simpa [insnRegsFit4] using hRegs
    have hD := (dec_alu_one op d.idx s.idx 0).1
    exact dec_one_of hPre hR.1 hR.2 hD.1 hD.2 rfl rfl
  | alu64Imm op d i =>
    cases hEnc
    have hD := (dec_alu_one op d.idx 0 i).2.1
    exact dec_one_of hPre (by simpa [insnRegsFit4] using hRegs) (by decide) hD.1 hD.2 rfl rfl
  | alu32Reg op d s =>
    cases hEnc
    have hR : d.idx < 16 ∧ s.idx < 16 := by simpa [insnRegsFit4] using hRegs
    have hD := (dec_alu_one op d.idx s.idx 0).2.2.1
    exact dec_one_of hPre hR.1 hR.2 hD.1 hD.2 rfl rfl
  | alu32Imm op d i =>
    cases hEnc
    have hD := (dec_alu_one op d.idx 0 i).2.2.2
    exact dec_one_of hPre (by simpa [insnRegsFit4] using hRegs) (by decide) hD.1 hD.2 rfl rfl
  | neg64 d =>
    cases hEnc
    exact dec_one_of hPre (by simpa [insnRegsFit4] using hRegs) (by decide) (by decide)
      (by simp [decodeOneWord, neg64Opc]) rfl rfl
  | lddw d imm =>
    cases hEnc
    exact ⟨_, rfl, decode_lddw_bytes pre suf curPc hPre d (by simpa [insnRegsFit4] using hRegs) imm⟩
  | lddwRodata d roOff =>
    simp only [encodeInsn] at hEnc
    split at hEnc
    · cases hEnc
    · cases hEnc
      exact ⟨_, rfl, decode_lddw_bytes pre suf curPc hPre d (by simpa [insnRegsFit4] using hRegs)
        (roBase + roOff.toUInt64)⟩
  | ldx sz d s off =>
    cases hEnc
    have hR : d.idx < 16 ∧ s.idx < 16 := by simpa [insnRegsFit4] using hRegs
    have hD := (dec_mem_one sz d.idx s.idx off 0).1
    exact dec_one_of hPre hR.1 hR.2 hD.1 hD.2 rfl rfl
  | stx sz d s off =>
    cases hEnc
    have hR : d.idx < 16 ∧ s.idx < 16 := by simpa [insnRegsFit4] using hRegs
    have hD := (dec_mem_one sz d.idx s.idx off 0).2.1
    exact dec_one_of hPre hR.1 hR.2 hD.1 hD.2 rfl rfl
  | stImm sz d off i =>
    cases hEnc
    have hD := (dec_mem_one sz d.idx 0 off i).2.2
    exact dec_one_of hPre (by simpa [insnRegsFit4] using hRegs) (by decide) hD.1 hD.2 rfl rfl
  | ja tgt =>
    obtain ⟨_, tPc, hF, rfl⟩ := encJmpWord_elim hEnc
    exact dec_one_of hPre (by decide) (by decide) (by decide)
      (by
        simp only [decodeOneWord]
        rfl)
      (by simp [expectedDecodedInsn, hF]) rfl
  | jccReg c d s tgt =>
    obtain ⟨_, tPc, hF, rfl⟩ := encJmpWord_elim hEnc
    have hR : d.idx < 16 ∧ s.idx < 16 := by simpa [insnRegsFit4] using hRegs
    have hD := (dec_jcc_one c d.idx s.idx (Int16.ofInt ((tPc : Int) - ((curPc + 1 : Nat) : Int))) 0).1
    exact dec_one_of hPre hR.1 hR.2 hD.1 hD.2 (by simp [expectedDecodedInsn, hF]) rfl
  | jccImm c d i tgt =>
    obtain ⟨_, tPc, hF, rfl⟩ := encJmpWord_elim hEnc
    have hD := (dec_jcc_one c d.idx 0 (Int16.ofInt ((tPc : Int) - ((curPc + 1 : Nat) : Int))) i).2
    exact dec_one_of hPre (by simpa [insnRegsFit4] using hRegs) (by decide) hD.1 hD.2
      (by simp [expectedDecodedInsn, hF]) rfl
  | callLocal tgt =>
    simp only [encodeInsn] at hEnc
    cases hF : lp.find? (fun p => p.1 == tgt) with
    | none => simp [hF] at hEnc
    | some p =>
      rcases p with ⟨nm, tPc⟩
      simp only [hF] at hEnc
      split at hEnc
      · cases hEnc
      · cases hEnc
        exact dec_one_of hPre (by decide) (by decide) (by decide)
          (by
            simp only [decodeOneWord, Int32.toInt32_toUInt32]
            rfl)
          (by simp [expectedDecodedInsn, hF]) rfl
  | callSyscall sym =>
    cases hEnc
    exact dec_one_of hPre (by decide) (by decide) (by decide) (by simp [decodeOneWord]) rfl rfl
  | exit =>
    cases hEnc
    exact dec_one_of hPre (by decide) (by decide) (by decide) (by simp [decodeOneWord]) rfl rfl

theorem encodeInsn_decodeInsn_syscall_known (lp : List (String × Nat)) (roBase : UInt64)
    (roSize curPc : Nat) (sym : String) (hKnown : sym ∈ knownSyscalls) (enc pre suf : ByteArray)
    (hPre : pre.size = curPc * 8) (hEnc : encodeInsn lp roBase roSize curPc (.callSyscall sym) = .ok enc) :
    decodeInsnAt (pre ++ enc ++ suf) curPc = some (.callSyscall sym, 1) := by
  obtain ⟨dec, hExp, hDec⟩ := encodeInsn_decodeInsn_roundtrip lp roBase roSize curPc
    (.callSyscall sym) enc pre suf (fun _ h => by cases h) rfl hPre hEnc
  simp only [expectedDecodedInsn, decodeSyscallTarget_known hKnown, Option.some.injEq] at hExp
  subst hExp
  exact hDec

theorem witness_roundtrip_lddw_alu_branch_syscall :
    let prog : Array Insn := #[
      .label "entry", .lddw .r1 0x123456789ABCDEF0, .alu64Reg .add .r1 .r2,
      .jccImm .eq .r1 0 "done", .callLocal "helper", .callSyscall "sol_log_64_",
      .label "done", .exit, .label "helper", .alu64Imm .mov .r0 42, .exit
    ]
    (match assemble prog 0 0 with
    | .ok asm =>
      decodeInsnAt asm.bytes 0 == some (.lddw .r1 0x123456789ABCDEF0, 2) &&
      decodeInsnAt asm.bytes 2 == some (.alu64Reg .add .r1 .r2, 1) &&
      (match decodeInsnAt asm.bytes 3 with
       | some (.jccImm .eq .r1 0 tgt, 1) => decodeDelta16 tgt == some 2
       | _ => false) &&
      (match decodeInsnAt asm.bytes 4 with
       | some (.callLocal tgt, 1) => decodeDelta32 tgt == some 2
       | _ => false) &&
      decodeInsnAt asm.bytes 5 == some (.callSyscall "sol_log_64_", 1) &&
      decodeInsnAt asm.bytes 6 == some (.exit, 1) &&
      decodeInsnAt asm.bytes 7 == some (.alu64Imm .mov .r0 42, 1) &&
      decodeInsnAt asm.bytes 8 == some (.exit, 1)
    | .error _ => false) = true := by decide +kernel

end LeanSVM.SBPF.RawDecoder

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM
  (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.SBPF.RawDecoder.")
