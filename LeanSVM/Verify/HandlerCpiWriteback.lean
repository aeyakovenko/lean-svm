import LeanSVM.Verify.HandlerCpiValidate
import LeanSVM.Verify.CpiSlotEffect
import LeanSVM.Verify.CpiCommitted
import LeanSVM.Verify.Hygiene

/-!
Generic CPI readback, `ByteArray` word-patching, `Contract` / `Chain` commit, and committed-slot
writeback helpers lifted out of program-specific CPI proofs so every `LeanSVM` handler proof can
reuse them directly.

Note: `not_inSpan_of_spansDisjoint` lives in `LeanSVM.Verify.Memory`, `Contract.words_lamports`
lives in `LeanSVM.Verify.HandlerStore`, and `words_foreign` lives in `LeanSVM.Verify.QueryMultiUpdate`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.HandlerCpiWriteback

open LeanSVM LeanSVM.Verify
open LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.CpiCommitAuto
open LeanSVM.Verify.CpiSlotEffect
open LeanSVM.AccountView (dataPtr)

/-! ### Contract word-list and Chain commit helpers -/

/-- Applying `Contract.words k ws` leaves every other key `x ≠ k` untouched. -/
theorem words_apply_other (k x : Pubkey) (ws : Contract.Words) (db : AccountDb) (ne : x ≠ k) :
    (Contract.words k ws).apply db x = db x := by
  induction ws generalizing db with
  | nil => rfl
  | cons _ _ ih =>
    simp only [Contract.words, Contract.apply]
    rw [ih]
    simp only [ne, ↓reduceIte]

/-- Applying a single-word `Contract.words` patches key `k`'s data at `off`. -/
theorem words_apply_one (k : Pubkey) (off val : UInt64) (db : AccountDb) :
    (Contract.words k [(off, val)]).apply db k =
      { db k with data := patch (db k).data off.toNat (u64ToLeBytes val) } := by
  simp [Contract.words, Contract.apply]

/-- Applying a two-word `Contract.words` sequentially patches key `k`'s data at `o1` then `o2`. -/
theorem words_apply_two (k : Pubkey) (o1 v1 o2 v2 : UInt64) (db : AccountDb) :
    (Contract.words k [(o1, v1), (o2, v2)]).apply db k =
      { db k with
        data := patch (patch (db k).data o1.toNat (u64ToLeBytes v1)) o2.toNat (u64ToLeBytes v2) } := by
  simp [Contract.words, Contract.apply]

/-- `Contract.splTransfer` preserves lamports of every account key. -/
theorem splTransfer_lamports (db0 db1 : Pubkey → ChainAcct) (src dst key : Pubkey) (amt : UInt64) :
    ((Contract.splTransfer db0 src dst amt).apply db1 key).lamports = (db1 key).lamports := by
  simp only [Contract.splTransfer, Contract.apply]
  by_cases h1 : key = dst
  · subst h1
    by_cases h2 : key = src
    · subst h2
      simp only [↓reduceIte]
    · simp only [h2, ↓reduceIte]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : key = src
    · subst h2
      simp only [↓reduceIte]
    · simp only [h2, ↓reduceIte]

/-- Looking up `k` via `Chain.acctOrEmpty` always yields an account whose `.key` equals `k`. -/
theorem acctOrEmpty_key (c : Chain) (k : Pubkey) : (c.acctOrEmpty k).key = k := by
  cases ha : c.accts k with
  | none => simp [Chain.acctOrEmpty, ha]
  | some a =>
    simp only [Chain.acctOrEmpty, ha]
    exact c.keysConsistent k a ha

/-- A live writable account committed under `a.commit s c` reads back as `a.apply c.acctOrEmpty k`. -/
theorem commit_acctOrEmpty_live {a : Contract} {s : Scope} {c c' : Chain} {k : Pubkey}
    (hAccts : c'.accts = a.commit s c) (hWr : metaIsWritable s.metas k = true)
    (hLam : (a.apply c.acctOrEmpty k).lamports = (c.acctOrEmpty k).lamports)
    (hLive : (c.acctOrEmpty k).lamports ≠ 0) :
    c'.acctOrEmpty k = a.apply c.acctOrEmpty k := by
  have hLive' : (a.apply c.acctOrEmpty k).lamports ≠ 0 := hLam.symm ▸ hLive
  simp only [Chain.acctOrEmpty, hAccts, Contract.commit, hWr, ↓reduceIte, beq_iff_eq, hLive']

/-! ### Memory byte/word readback and `ByteArray` patching helpers -/

/-- `readByteArray s p n` equals `ba` when `ba.size = n` and every byte matches `s.mem`. -/
theorem readByteArray_eq_of_bytes {s : SvmState} {p : Ptr} {ba : ByteArray} {n : Nat}
    (hLen : ba.size = n)
    (hBytes : ∀ j, j < n → s.mem (p + UInt64.ofNat j) = byteArrayRead ba j) :
    readByteArray s p n = ba := by
  apply ByteArray.ext
  apply Array.ext
  · simp only [readByteArray, ByteArray.size, Array.size_ofFn] at hLen ⊢
    exact hLen.symm
  · intro i hi1 hi2
    have hi : i < n := by simpa [readByteArray, ByteArray.size] using hi1
    have hL : (readByteArray s p n).data[i]'hi1 = s.mem (p + UInt64.ofNat i) := by
      simp [readByteArray, Array.getElem_ofFn]
    have hR : byteArrayRead ba i = ba.data[i]'hi2 := by
      have hlt : i < ba.size := hLen.symm ▸ hi
      simp [byteArrayRead, hlt]
      rfl
    exact hL.trans ((hBytes i hi).trans hR)

/-- Indexing the `k`-th byte (`k < 8`) of `memReadBytes m p 8` yields `some (m (p + k))`. -/
theorem memReadBytes_get (m : Ptr → UInt8) (p : Ptr) (k : Nat) (hk : k < 8) :
    (memReadBytes m p 8)[k]? = some (m (p + UInt64.ofNat k)) := by
  match k, hk with
  | 0, _ => simp [memReadBytes]
  | 1, _ => simp [memReadBytes, show UInt64.ofNat 1 = 1 from rfl]
  | 2, _ => simp [memReadBytes, u64_add_assoc, show (1 : UInt64) + 1 = UInt64.ofNat 2 from rfl]
  | 3, _ => simp [memReadBytes, u64_add_assoc]
  | 4, _ => simp [memReadBytes, u64_add_assoc]
  | 5, _ => simp [memReadBytes, u64_add_assoc]
  | 6, _ => simp [memReadBytes, u64_add_assoc]
  | 7, _ => simp [memReadBytes, u64_add_assoc]

/-- Indexing the `k`-th byte (`k < 8`) of `u64ToLeBytes (s.readU64 p)` yields `some (s.mem (p + k))`. -/
theorem u64ToLeBytes_readU64_get (s : SvmState) (p : Ptr) (k : Nat) (hk : k < 8) :
    (u64ToLeBytes (s.readU64 p))[k]? = some (s.mem (p + UInt64.ofNat k)) := by
  rw [← memReadU64_eq_readU64, ← memReadBytes_8_eq_u64ToLeBytes s.mem p]
  exact memReadBytes_get s.mem p k hk

/-- Equal 64-bit little-endian reads imply byte-by-byte equality across all 8 bytes. -/
theorem byte_eq_of_memReadU64_eq {m1 m2 : Ptr → UInt8} {p : Ptr}
    (h : memReadU64 m1 p = memReadU64 m2 p) {k : Nat} (hk : k < 8) :
    m1 (p + UInt64.ofNat k) = m2 (p + UInt64.ofNat k) := by
  have hb : memReadBytes m1 p 8 = memReadBytes m2 p 8 := by
    rw [memReadBytes_8_eq_u64ToLeBytes, memReadBytes_8_eq_u64ToLeBytes, h]
  have hget : (memReadBytes m1 p 8)[k]? = (memReadBytes m2 p 8)[k]? :=
    congrArg (fun l => l[k]?) hb
  rw [memReadBytes_get m1 p k hk, memReadBytes_get m2 p k hk] at hget
  exact Option.some.inj hget

/-- Re-associate `dp + j` as `(dp + off) + (j - off)` without wraparound. -/
theorem add_shift_u64 {dp off : Ptr} {j : Nat}
    (hNW : dp.toNat + j < 2 ^ 64) (hGe : off.toNat ≤ j) :
    dp + UInt64.ofNat j = (dp + off) + UInt64.ofNat (j - off.toNat) := by
  apply UInt64.toNat_inj.mp
  rw [u64_add_toNat_noWrap (by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      omega),
    u64_add_toNat_noWrap (by
      rw [u64_add_toNat_noWrap (by omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      omega),
    u64_add_toNat_noWrap (by omega),
    UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega),
    UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  omega

/-- Reconstruct a single-word-patched `ByteArray` from memory agreement outside `[off, off + 8)`. -/
theorem readByteArray_patch_one {s : SvmState} {dp : Ptr} {ba : ByteArray} {off v : UInt64}
    (hNW : dp.toNat + ba.size ≤ 2 ^ 64)
    (hWord : s.readU64 (dp + off) = v)
    (hOut : ∀ j, j < ba.size → j < off.toNat ∨ off.toNat + 8 ≤ j →
      s.mem (dp + UInt64.ofNat j) = byteArrayRead ba j) :
    readByteArray s dp ba.size = patch ba off.toNat (u64ToLeBytes v) := by
  refine readByteArray_eq_of_bytes (patch_size ba off.toNat (u64ToLeBytes v)) fun j hj => ?_
  rw [patch_byte hj]
  by_cases hIn : off.toNat ≤ j ∧ j < off.toNat + 8
  · obtain ⟨hGe, hLt⟩ := hIn
    rw [ite_eq_left hGe, ← hWord,
      u64ToLeBytes_readU64_get s (dp + off) (j - off.toNat) (by omega),
      Option.getD_some, add_shift_u64 (by omega) hGe]
  · have hOutJ : j < off.toNat ∨ off.toNat + 8 ≤ j := by omega
    rw [hOut j hj hOutJ]
    rcases hOutJ with hlt | hge
    · rw [ite_eq_right (by omega)]
      simp [byteArrayRead, hj]
    · rw [ite_eq_left (by omega), List.getElem?_eq_none (by
        simp only [u64ToLeBytes, List.length_cons, List.length_nil]
        omega)]
      simp [byteArrayRead, hj]

/-- Reconstruct a double-word-patched `ByteArray` for two u64 word writes (`o1`, `o2`). -/
theorem readByteArray_patch_two {s : SvmState} {dp : Ptr} {ba : ByteArray}
    {o1 v1 o2 v2 : UInt64}
    (hNW : dp.toNat + ba.size ≤ 2 ^ 64)
    (hW1 : s.readU64 (dp + o1) = v1) (hW2 : s.readU64 (dp + o2) = v2)
    (hOut : ∀ j, j < ba.size →
      (j < o1.toNat ∨ o1.toNat + 8 ≤ j) → (j < o2.toNat ∨ o2.toNat + 8 ≤ j) →
      s.mem (dp + UInt64.ofNat j) = byteArrayRead ba j) :
    readByteArray s dp ba.size =
      patch (patch ba o1.toNat (u64ToLeBytes v1)) o2.toNat (u64ToLeBytes v2) := by
  have hSz1 : (patch ba o1.toNat (u64ToLeBytes v1)).size = ba.size := patch_size ..
  refine readByteArray_eq_of_bytes ((patch_size ..).trans hSz1) fun j hj => ?_
  rw [patch_byte (hSz1.symm ▸ hj)]
  by_cases hIn2 : o2.toNat ≤ j ∧ j < o2.toNat + 8
  · obtain ⟨hGe, hLt⟩ := hIn2
    rw [ite_eq_left hGe, ← hW2,
      u64ToLeBytes_readU64_get s (dp + o2) (j - o2.toNat) (by omega),
      Option.getD_some, add_shift_u64 (by omega) hGe]
  · have hOut2 : j < o2.toNat ∨ o2.toNat + 8 ≤ j := by omega
    have hj1 : j < (patch ba o1.toNat (u64ToLeBytes v1)).size := hSz1.symm ▸ hj
    have hStep2 : (if o2.toNat ≤ j then (u64ToLeBytes v2)[j - o2.toNat]?.getD
          ((patch ba o1.toNat (u64ToLeBytes v1))[j]'hj1)
        else ((patch ba o1.toNat (u64ToLeBytes v1))[j]'hj1)) =
        byteArrayRead (patch ba o1.toNat (u64ToLeBytes v1)) j := by
      rcases hOut2 with hlt | hge
      · rw [ite_eq_right (by omega), byteArrayRead, dite_eq_left hj1]
      · rw [ite_eq_left (by omega), List.getElem?_eq_none (by
          simp only [u64ToLeBytes, List.length_cons, List.length_nil]
          omega), Option.getD_none, byteArrayRead, dite_eq_left hj1]
    rw [hStep2, patch_byte hj]
    by_cases hIn1 : o1.toNat ≤ j ∧ j < o1.toNat + 8
    · obtain ⟨hGe, hLt⟩ := hIn1
      rw [ite_eq_left hGe, ← hW1,
        u64ToLeBytes_readU64_get s (dp + o1) (j - o1.toNat) (by omega),
        Option.getD_some, add_shift_u64 (by omega) hGe]
    · have hOut1 : j < o1.toNat ∨ o1.toNat + 8 ≤ j := by omega
      rw [hOut j hj hOut1 hOut2]
      rcases hOut1 with hlt | hge
      · rw [ite_eq_right (by omega)]
        simp [byteArrayRead, hj]
      · rw [ite_eq_left (by omega), List.getElem?_eq_none (by
          simp only [u64ToLeBytes, List.length_cons, List.length_nil]
          omega)]
        simp [byteArrayRead, hj]

/-- Reading a u64 from a `ByteArray` at `p` is unaffected by a disjoint 8-byte patch at `off`. -/
theorem byteArrayReadU64_patch_disjoint {ba : ByteArray} {off p : Nat} {v : UInt64}
    (hFit : p + 8 ≤ ba.size) (hDisj : p + 8 ≤ off ∨ off + 8 ≤ p) :
    byteArrayReadU64 (patch ba off (u64ToLeBytes v)) p = byteArrayReadU64 ba p := by
  have hLen8 : (u64ToLeBytes v).length = 8 := rfl
  have hB : ∀ j < 8,
      byteArrayRead (patch ba off (u64ToLeBytes v)) (p + j) = byteArrayRead ba (p + j) := by
    intro j hj
    have hlt : p + j < ba.size := by omega
    rw [patch_byte hlt]
    rcases hDisj with hL | hR
    · rw [ite_eq_right (by omega)]
      simp [byteArrayRead, hlt]
    · rw [ite_eq_left (by omega), List.getElem?_eq_none (by omega), Option.getD_none]
      simp [byteArrayRead, hlt]
  unfold byteArrayReadU64 byteArrayReadU32
  have hB0 : byteArrayRead (patch ba off (u64ToLeBytes v)) p = byteArrayRead ba p :=
    hB 0 (by decide)
  have hB1 : byteArrayRead (patch ba off (u64ToLeBytes v)) (p + 1) = byteArrayRead ba (p + 1) :=
    hB 1 (by decide)
  have hB2 : byteArrayRead (patch ba off (u64ToLeBytes v)) (p + 2) = byteArrayRead ba (p + 2) :=
    hB 2 (by decide)
  have hB3 : byteArrayRead (patch ba off (u64ToLeBytes v)) (p + 3) = byteArrayRead ba (p + 3) :=
    hB 3 (by decide)
  have hB4 : byteArrayRead (patch ba off (u64ToLeBytes v)) (p + 4) = byteArrayRead ba (p + 4) :=
    hB 4 (by decide)
  have hB5 : byteArrayRead (patch ba off (u64ToLeBytes v)) (p + 4 + 1) =
      byteArrayRead ba (p + 4 + 1) := hB 5 (by decide)
  have hB6 : byteArrayRead (patch ba off (u64ToLeBytes v)) (p + 4 + 2) =
      byteArrayRead ba (p + 4 + 2) := hB 6 (by decide)
  have hB7 : byteArrayRead (patch ba off (u64ToLeBytes v)) (p + 4 + 3) =
      byteArrayRead ba (p + 4 + 3) := hB 7 (by decide)
  rw [hB0, hB1, hB2, hB3, hB4, hB5, hB6, hB7]

/-- Two `SvmState`s agreeing on `[ptr, ptr + 88 + len)` read back the identical `ChainAcct`. -/
theorem readChainAcctFromSlot_eq_of_mem {s1 s2 : SvmState} {key : Pubkey} {ptr : Ptr} {exe : Bool}
    (hNW : ptr.toNat + 88 + (s2.readU64 (ptr + ABI.accDataLenOffset)).toNat ≤ 2 ^ 64)
    (hMem : ∀ x : Ptr, ptr.toNat ≤ x.toNat →
      x.toNat < ptr.toNat + 88 + (s2.readU64 (ptr + ABI.accDataLenOffset)).toNat →
      s1.mem x = s2.mem x) :
    readChainAcctFromSlot s1 key ptr exe = readChainAcctFromSlot s2 key ptr exe := by
  have hOwnOff : ABI.accOwnerOffset.toNat = 40 := rfl
  have hLamOff : ABI.accLamportsOffset.toNat = 72 := rfl
  have hLenOff : ABI.accDataLenOffset.toNat = 80 := rfl
  have hDatOff : ABI.accDataOffset.toNat = 88 := rfl
  have hLen : s1.readU64 (ptr + ABI.accDataLenOffset) = s2.readU64 (ptr + ABI.accDataLenOffset) := by
    rw [← memReadU64_eq_readU64, ← memReadU64_eq_readU64]
    refine CpiCommitted.word_eq fun k hk => ?_
    have hAdd : (ptr + ABI.accDataLenOffset + UInt64.ofNat k).toNat = ptr.toNat + 80 + k := by
      rw [u64_add_toNat_noWrap (by
        rw [u64_add_toNat_noWrap (by omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        omega), u64_add_toNat_noWrap (by omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      omega
    exact hMem _ (by omega) (by omega)
  have hLam : s1.readU64 (ptr + ABI.accLamportsOffset) =
      s2.readU64 (ptr + ABI.accLamportsOffset) := by
    rw [← memReadU64_eq_readU64, ← memReadU64_eq_readU64]
    refine CpiCommitted.word_eq fun k hk => ?_
    have hAdd : (ptr + ABI.accLamportsOffset + UInt64.ofNat k).toNat = ptr.toNat + 72 + k := by
      rw [u64_add_toNat_noWrap (by
        rw [u64_add_toNat_noWrap (by omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        omega), u64_add_toNat_noWrap (by omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      omega
    exact hMem _ (by omega) (by omega)
  have hOwn : readPubkey s1 (ptr + ABI.accOwnerOffset) =
      readPubkey s2 (ptr + ABI.accOwnerOffset) := by
    have hBase : (ptr + ABI.accOwnerOffset).toNat = ptr.toNat + 40 :=
      u64_add_toNat_noWrap (by omega)
    have h32 : (32 : UInt64).toNat = 32 := rfl
    exact readPubkey_eq_of_memEqRange (by omega) fun x hx => by
      have h1 := hx.1
      have h2 := hx.2
      exact hMem x (by omega) (by omega)
  have hDat : readByteArray s1 (ptr + ABI.accDataOffset)
        (s2.readU64 (ptr + ABI.accDataLenOffset)).toNat =
      readByteArray s2 (ptr + ABI.accDataOffset)
        (s2.readU64 (ptr + ABI.accDataLenOffset)).toNat := by
    apply ByteArray.ext
    apply Array.ext
    · simp [readByteArray]
    · intro i hi1 hi2
      simp only [readByteArray, Array.getElem_ofFn]
      have hi : i < (s2.readU64 (ptr + ABI.accDataLenOffset)).toNat := by
        simpa [readByteArray, ByteArray.size] using hi1
      have hAdd : (ptr + ABI.accDataOffset + UInt64.ofNat i).toNat = ptr.toNat + 88 + i := by
        rw [u64_add_toNat_noWrap (by
          rw [u64_add_toNat_noWrap (by omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
          omega), u64_add_toNat_noWrap (by omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        omega
      exact hMem _ (by omega) (by omega)
  simp only [readChainAcctFromSlot, AccountView.ownerPtr, AccountView.dataPtr,
    hLen, hLam, hOwn, hDat]

/-! ### Signed CPI writeback and `CpiStep` helpers -/

/-- If the CPI proposal leaves `[ptr, endNat)` unchanged, then `t.mem` agrees with `u.mem` there. -/
theorem cpiSlot_unchanged_of_prop {u t : SvmState} {call : CpiCallArgs} {ptr : Ptr} {endNat : Nat}
    (hSpecOk : SignedCpiCallSpec call u t)
    (hProp : ∀ x, ptr.toNat ≤ x.toNat → x.toNat < endNat → proposal call u x = u.mem x)
    (x : Ptr) (hLo : ptr.toNat ≤ x.toNat) (hHi : x.toNat < endNat) :
    t.mem x = u.mem x := by
  rw [hSpecOk.writeback]
  split
  · exact hProp x hLo hHi
  · rfl

private theorem add_ofNat_add_small (base : Ptr) {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (hab : a + b < 2 ^ 64) :
    base + UInt64.ofNat a + UInt64.ofNat b = base + UInt64.ofNat (a + b) := by
  rw [u64_add_assoc]
  congr 1
  apply UInt64.toNat_inj.mp
  rw [u64_add_toNat_noWrap (by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt ha, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hb]
    exact hab), UInt64.toNat_ofNat', Nat.mod_eq_of_lt ha,
    UInt64.toNat_ofNat', Nat.mod_eq_of_lt hb,
    UInt64.toNat_ofNat', Nat.mod_eq_of_lt hab]

/-- Committed-mode writeback readback for a writable non-duplicate CPI slot whose callee only
    mutates account data bytes: caller lamports, data length, and owner are preserved, while each
    data byte `off < info.dataLen` equals the callee's post-state data byte. -/
theorem writable_slot_committed_readback
    {u t cs tCal : SvmState} {call : CpiCallArgs} {resolved : List CpiAccountInfo}
    {views : List AccountView} {ixLen : UInt64} {j : Nat} (hj : j < resolved.length)
    (hSpecOk : SignedCpiCallSpec call u t)
    (hCom : cpiModeOf u (call.inv u) = .committed)
    (hPropEq : proposal call u = commitCpiCalleeWritable u.mem (call.inv u) tCal)
    (hRes : resolveCpiInfos u.mem (call.inv u) = some resolved)
    (hNd : (resolved.map (cpiInfoKey u.mem)).Nodup)
    (geom : CpiSlotsGeom resolved views)
    (hInfosEq : (call.inv u).infos = resolved)
    (hW : cpiMetaAllowsWrite u.mem (call.inv u) (resolved[j]'hj) = true)
    (hLenMax : (resolved[j]'hj).dataLen ≤ MAX_ACCOUNT_DATA_LEN)
    (hValidCs : ValidSerializedInput cs ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) ixLen)
    (hNdCs : ((cpiCalleeAccSpecs u.mem (call.inv u))[j]'(by
      rw [cpiCalleeAccSpecs_length hRes]
      exact hj)).isDup = false)
    (hDataFrame : MemStackOr cs tCal (DataByte ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u))))
    (hCsLam : cs.readU64
        (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) j + ABI.accLamportsOffset) =
      u.readU64 (resolved[j]'hj).lamportsPtr)
    (hCsLen : cs.readU64
        (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) j + ABI.accDataLenOffset) =
      u.readU64 ((resolved[j]'hj).lamportsPtr + 8))
    (hCsOwn : readPubkey cs
        (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) j + ABI.accOwnerOffset) =
      readPubkey u (resolved[j]'hj).ownerPtr) :
    let info := resolved[j]'hj
    let calSlot := accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) j
    t.readU64 info.lamportsPtr = u.readU64 info.lamportsPtr ∧
    t.readU64 (info.lamportsPtr + 8) = u.readU64 (info.lamportsPtr + 8) ∧
    readPubkey t info.ownerPtr = readPubkey u info.ownerPtr ∧
    ∀ off, off < info.dataLen.toNat →
      t.mem (info.dataPtr + UInt64.ofNat off) = tCal.mem (dataPtr calSlot + UInt64.ofNat off) := by
  let info := resolved[j]'hj
  let cSpecs := cpiCalleeAccSpecs u.mem (call.inv u)
  let calSlot := accPtr ACC_MEM_LO cSpecs j
  have hjSpecs : j < cSpecs.length := by
    rw [cpiCalleeAccSpecs_length hRes]
    exact hj
  have hRB := commitCpiCalleeWritable_slot_readback (cs' := tCal) hRes hNd geom hj hW
  have hHdr := CpiSlotEffect.data_headers hValidCs hDataFrame hjSpecs hNdCs
  have hPropLam : memReadU64 (proposal call u) info.lamportsPtr =
      memReadU64 u.mem info.lamportsPtr := by
    rw [hPropEq, hRB.1, hHdr.lamports, hCsLam, memReadU64_eq_readU64]
  have hPropLen : memReadU64 (proposal call u) (info.lamportsPtr + 8) =
      memReadU64 u.mem (info.lamportsPtr + 8) := by
    rw [hPropEq, hRB.2.2.1, hHdr.dataLen, hCsLen, memReadU64_eq_readU64]
  have hActive : info ∈ cpiActiveInfos u.mem (call.inv u) :=
    CpiSlotEffect.resolved_active hRes hj (hInfosEq.symm ▸ List.getElem_mem hj) hSpecOk.privileges hW
  have hOwnWord (off : Nat) (hoff : off + 8 ≤ 32) :
      memReadU64 (proposal call u) (info.ownerPtr + UInt64.ofNat off) =
        memReadU64 tCal.mem (calSlot + ABI.accOwnerOffset + UInt64.ofNat off) := by
    refine CpiCommitted.word_eq fun k hk => ?_
    rw [add_ofNat_add_small info.ownerPtr (by omega) (by omega) (by omega),
      add_ofNat_add_small (calSlot + ABI.accOwnerOffset) (by omega) (by omega) (by omega), hPropEq]
    exact hRB.2.2.2.1 (off + k) (by omega)
  have hOwnEq : memReadPubkey (proposal call u) info.ownerPtr = memReadPubkey u.mem info.ownerPtr := by
    have hP1 : memReadPubkey (proposal call u) info.ownerPtr =
        readPubkey tCal (calSlot + ABI.accOwnerOffset) := by
      unfold memReadPubkey readPubkey
      congr 1
      · rw [← memReadU64_eq_readU64]
        simpa only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] using hOwnWord 0 (by decide)
      · rw [← memReadU64_eq_readU64]
        exact hOwnWord 8 (by decide)
      · rw [← memReadU64_eq_readU64]
        exact hOwnWord 16 (by decide)
      · rw [← memReadU64_eq_readU64]
        exact hOwnWord 24 (by decide)
    have hOwnCal : readPubkey tCal (calSlot + ABI.accOwnerOffset) =
        readPubkey cs (calSlot + ABI.accOwnerOffset) := hHdr.owner
    rw [hP1, hOwnCal, hCsOwn]
    rfl
  have hWordEq (p : Ptr) (hW : memReadU64 (proposal call u) p = memReadU64 u.mem p) :
      t.readU64 p = u.readU64 p := by
    rw [← memReadU64_eq_readU64, ← memReadU64_eq_readU64]
    refine CpiCommitted.word_eq fun k hk => ?_
    rw [hSpecOk.writeback]
    split
    · exact byte_eq_of_memReadU64_eq hW hk
    · rfl
  refine ⟨hWordEq _ hPropLam, hWordEq _ hPropLen, ?_, ?_⟩
  · unfold readPubkey
    have hw0 : memReadU64 (proposal call u) info.ownerPtr = memReadU64 u.mem info.ownerPtr :=
      congrArg Pubkey.w0 hOwnEq
    have hw1 : memReadU64 (proposal call u) (info.ownerPtr + 8) =
        memReadU64 u.mem (info.ownerPtr + 8) := congrArg Pubkey.w1 hOwnEq
    have hw2 : memReadU64 (proposal call u) (info.ownerPtr + 16) =
        memReadU64 u.mem (info.ownerPtr + 16) := congrArg Pubkey.w2 hOwnEq
    have hw3 : memReadU64 (proposal call u) (info.ownerPtr + 24) =
        memReadU64 u.mem (info.ownerPtr + 24) := congrArg Pubkey.w3 hOwnEq
    rw [hWordEq _ hw0, hWordEq _ hw1, hWordEq _ hw2, hWordEq _ hw3]
  · intro off hoff
    have hIn : info.dataPtr + UInt64.ofNat off - info.dataPtr < info.dataLen := by
      have hOffLt : off < 2 ^ 64 := Nat.lt_trans hoff info.dataLen.toNat_lt
      rw [UInt64.add_comm, UInt64.add_sub_cancel, UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt hOffLt]
      exact hoff
    rw [hSpecOk.writeback, hCom,
      ite_eq_left (CpiCommitted.committed_addr_writable hActive hW hLenMax hIn), hPropEq]
    exact hRB.2.2.2.2 off hoff

/-- A successful `CpiStep` guarantees `u.txDataAllocated ≤ MAX_TX_DATA_ALLOC`. -/
theorem cpiStep_txAlloc_le {call : CpiCallArgs} {u t : SvmState}
    (h : CpiStep call 0 u t) : u.txDataAllocated ≤ MAX_TX_DATA_ALLOC := by
  unfold CpiStep sysInvokeSignedC at h
  by_cases hBad :
      (call.ixPtr == 0 || (call.infosLen != 0 && call.infosPtr == 0) || call.infosLen > 255) = true
  · simp -zeta only [hBad, ↓reduceIte] at h
    cases h
  · simp -zeta only [hBad, Bool.false_eq_true, ↓reduceIte] at h
    let inv := decodeCpiInvocation u.mem call.ixPtr call.infosPtr call.infosLen
      call.seedsPtr call.seedsLen u.callerProgramId u.txDataAllocated u.callerSlotPrivileges
      u.slot u.epochStartTimestamp u.epoch u.leaderScheduleEpoch u.unixTimestamp u.rent
      u.callerSlotOrigDataLens
    by_cases hPriv : (!cpiPrivilegesValid u.mem inv || !cpiAccountInfosValid u.mem inv) = true
    · simp only [inv, hPriv, ↓reduceIte] at h
      cases h
    · simp only [inv, hPriv, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hBase : (u.cpiBaselineMem.isSome &&
          !cpiDirectDiffValid (u.cpiBaselineMem.getD u.mem) u.mem u.callerProgramId
            u.cpiBaselineSlots) = true
      · simp only [hBase, ↓reduceIte] at h
        cases h
      · simp only [hBase, Bool.false_eq_true, ↓reduceIte] at h
        cases hCall : u.cpiHandler u.mem inv with
        | mk rc prop =>
          simp only [inv, hCall] at h
          by_cases hRcNe : (rc != 0) = true
          · simp only [hRcNe, ↓reduceIte] at h
            cases h
          · simp only [hRcNe, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hCom : (cpiModeOf u inv == .committed &&
                !cpiCommittedWritebackOk u.mem prop inv) = true
            · simp only [inv, hCom, ↓reduceIte] at h
              cases h
            · simp only [inv, hCom, Bool.false_eq_true, ↓reduceIte] at h
              by_cases hDL : (!cpiDataLensValid u.mem prop inv (cpiActiveInfos u.mem inv)) = true
              · simp only [inv, hDL, ↓reduceIte] at h
                cases h
              · simp only [inv, hDL, Bool.false_eq_true, ↓reduceIte] at h
                by_cases hOver :
                    (u.txDataAllocated +
                        cpiTotalDataIncrease u.mem prop inv (cpiActiveInfos u.mem inv) <
                      u.txDataAllocated ||
                    u.txDataAllocated +
                        cpiTotalDataIncrease u.mem prop inv (cpiActiveInfos u.mem inv) >
                      MAX_TX_DATA_ALLOC) = true
                · simp only [inv, hOver, ↓reduceIte] at h
                  cases h
                · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hOver
                  exact UInt64.le_trans (UInt64.not_lt.mp hOver.1) (UInt64.not_lt.mp hOver.2)

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.HandlerCpiWriteback.")

end LeanSVM.Verify.HandlerCpiWriteback
