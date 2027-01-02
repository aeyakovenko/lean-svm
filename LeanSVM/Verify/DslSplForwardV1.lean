import LeanSVM.Verify.DslSplForwardSigned
import LeanSVM.Verify.CpiPolicyNested

/-!
Shared above-`ACC_MEM_LO` memory/privilege helpers and constructive forward `TransferChecked`
theorems for classic SPL Token v1 (`defaultCpiHandler` and `token2022CpiHandler`), both
unsigned (`splTransferChecked_fwd_ok`) and 3-seed PDA-signed (`splTransferCheckedSigned_fwd_ok`).
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslSplForward

open LeanSVM LeanSVM.Token2022 LeanSVM.Token2022.ExtensionType
open LeanSVM.Verify LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.SplTransferAuto
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.Token2022Cpi

theorem u64_add_k_toNat {p c : UInt64} {k : Nat} (hc : c.toNat = k)
    (h : p.toNat + k < 2 ^ 64) : (p + c).toNat = p.toNat + k := by
  have h1 := u64_add_toNat_noWrap (a := p) (b := c) (by omega)
  omega

theorem mem_add_eq_of_above {u s0 : SvmState} {p c : UInt64} {k : Nat} (hc : c.toNat = k)
    (hLo : ACC_MEM_LO.toNat ≤ p.toNat) (hNW : p.toNat + k < 2 ^ 64)
    (hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = s0.mem x) :
    u.mem (p + c) = s0.mem (p + c) := by
  have hK := u64_add_k_toNat hc hNW
  exact hAbv (p + c) (by omega)

theorem memReadU64_eq_of_above {u s0 : SvmState} {p : UInt64}
    (hLo : ACC_MEM_LO.toNat ≤ p.toNat) (hNW : p.toNat + 8 < 2 ^ 64)
    (hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = s0.mem x) :
    memReadU64 u.mem p = s0.readU64 p := by
  rw [← memReadU64_eq_readU64]
  exact Token2022Cpi.read_congr fun k hk => by
    have hK := u64_add_toNat_noWrap (a := p) (b := k) (by omega)
    exact hAbv (p + k) (by omega)

theorem memReadU64_add_eq_of_above {u s0 : SvmState} {p c : UInt64} {k : Nat} (hc : c.toNat = k)
    (hLo : ACC_MEM_LO.toNat ≤ p.toNat) (hNW : p.toNat + k + 8 < 2 ^ 64)
    (hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = s0.mem x) :
    memReadU64 u.mem (p + c) = s0.readU64 (p + c) := by
  have hK := u64_add_k_toNat (p := p) hc (by omega)
  exact memReadU64_eq_of_above (by omega) (by omega) hAbv

theorem memReadU32_eq_of_above {u s0 : SvmState} {p : UInt64}
    (hLo : ACC_MEM_LO.toNat ≤ p.toNat) (hNW : p.toNat + 4 < 2 ^ 64)
    (hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = s0.mem x) :
    memReadU32 u.mem p = s0.readU32 p := by
  rw [← memReadU32_eq_readU32]
  unfold memReadU32
  have hB : ∀ k : UInt64, k.toNat < 4 → u.mem (p + k) = s0.mem (p + k) := fun k hk => by
    have hK := u64_add_toNat_noWrap (a := p) (b := k) (by omega)
    exact hAbv (p + k) (by omega)
  have h0 := hB 0 (by decide)
  rw [u64_add_0] at h0
  rw [h0, hB 1 (by decide), hB 2 (by decide), hB 3 (by decide)]

theorem memReadU32_add_eq_of_above {u s0 : SvmState} {p c : UInt64} {k : Nat} (hc : c.toNat = k)
    (hLo : ACC_MEM_LO.toNat ≤ p.toNat) (hNW : p.toNat + k + 4 < 2 ^ 64)
    (hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = s0.mem x) :
    memReadU32 u.mem (p + c) = s0.readU32 (p + c) := by
  have hK := u64_add_k_toNat (p := p) hc (by omega)
  exact memReadU32_eq_of_above (by omega) (by omega) hAbv

theorem readU16_eq_of_above {u s0 : SvmState} {p : UInt64}
    (hLo : ACC_MEM_LO.toNat ≤ p.toNat) (hNW : p.toNat + 2 < 2 ^ 64)
    (hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = s0.mem x) :
    SvmState.readU16 { mem := u.mem } p = s0.readU16 p := by
  unfold SvmState.readU16
  have h0 : u.mem p = s0.mem p := hAbv p hLo
  have h1 := mem_add_eq_of_above (c := 1) (k := 1) rfl hLo (by omega) hAbv
  simp only [h0, h1]

theorem readPubkey_eq_of_above {u s0 : SvmState} {p : UInt64}
    (hLo : ACC_MEM_LO.toNat ≤ p.toNat) (hNW : p.toNat + 32 < 2 ^ 64)
    (hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = s0.mem x) :
    readPubkey u p = readPubkey s0 p := by
  unfold readPubkey
  have hW : ∀ c : UInt64, c.toNat ≤ 24 → u.readU64 (p + c) = s0.readU64 (p + c) := fun c hc => by
    have hC := u64_add_toNat_noWrap (a := p) (b := c) (by omega)
    rw [← memReadU64_eq_readU64]
    exact memReadU64_eq_of_above (by omega) (by omega) hAbv
  have h0 := hW 0 (by decide)
  rw [u64_add_0] at h0
  rw [h0, hW 8 (by decide), hW 16 (by decide), hW 24 (by decide)]

theorem memEq32_of_above {u s0 : SvmState} {p1 p2 : UInt64}
    (hLo1 : ACC_MEM_LO.toNat ≤ p1.toNat) (hNW1 : p1.toNat + 32 < 2 ^ 64)
    (hLo2 : ACC_MEM_LO.toNat ≤ p2.toNat) (hNW2 : p2.toNat + 32 < 2 ^ 64)
    (hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = s0.mem x) :
    memEq32 u.mem p1 p2 = decide (readPubkey s0 p1 = readPubkey s0 p2) := by
  by_cases hEq : readPubkey s0 p1 = readPubkey s0 p2
  · rw [decide_eq_true hEq]
    exact (memEq32_iff_readPubkey u p1 p2).mpr
      ((readPubkey_eq_of_above hLo1 hNW1 hAbv).trans (hEq.trans (readPubkey_eq_of_above hLo2 hNW2 hAbv).symm))
  · rw [decide_eq_false hEq]
    cases hB : memEq32 u.mem p1 p2
    · rfl
    · have hU := (memEq32_iff_readPubkey u p1 p2).mp hB
      exact absurd ((readPubkey_eq_of_above hLo1 hNW1 hAbv).symm.trans
        (hU.trans (readPubkey_eq_of_above hLo2 hNW2 hAbv))) hEq

theorem accPtr_key_bounds {a : AccountView} (h : AccPtrOk a) :
    ACC_MEM_LO.toNat ≤ (AccountView.keyPtr a).toNat ∧ (AccountView.keyPtr a).toNat + 32 < 2 ^ 64 := by
  have h1 := h.1
  have h2 := h.2
  have hK := keyPtr_toNat_of_lt (a := a) (by omega)
  exact ⟨by omega, by omega⟩

theorem accPtr_owner_bounds {a : AccountView} (h : AccPtrOk a) :
    ACC_MEM_LO.toNat ≤ (AccountView.ownerPtr a).toNat ∧ (AccountView.ownerPtr a).toNat + 32 < 2 ^ 64 := by
  have h1 := h.1
  have h2 := h.2
  have hO := ownerPtr_toNat_of_lt (a := a) (by omega)
  exact ⟨by omega, by omega⟩

theorem accPtr_data_bounds {a : AccountView} (h : AccPtrOk a) {n : Nat}
    (hSpan : (AccountView.dataPtr a).toNat + n < 2 ^ 64) :
    ACC_MEM_LO.toNat ≤ (AccountView.dataPtr a).toNat ∧ (AccountView.dataPtr a).toNat + n < 2 ^ 64 := by
  have h1 := h.1
  have h2 := h.2
  have hD := dataPtr_toNat_of_lt (a := a) (by omega)
  exact ⟨by omega, hSpan⟩

theorem cpiCallerPrivileges_expected {u s0 : SvmState} {ip : Ptr} {acc : AccountView}
    (hOk : AccPtrOk acc) (hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = s0.mem x) :
    cpiCallerPrivileges s0.callerSlotPrivileges u.mem (expectedCpiInfo s0 ip acc) =
      (accCallerSigner s0 acc, accCallerWritable s0 acc) := by
  have h1 := hOk.1
  have h2 := hOk.2
  have hLam := u64_add_k_toNat (p := acc) (c := ABI.accLamportsOffset) (k := 72) rfl (by omega)
  have hSig := u64_add_k_toNat (p := acc) (c := ABI.accIsSignerOffset) (k := 1) rfl (by omega)
  have hWr := u64_add_k_toNat (p := acc) (c := ABI.accIsWritableOffset) (k := 2) rfl (by omega)
  have h71 : (71 : UInt64).toNat = 71 := rfl
  have h70 : (70 : UInt64).toNat = 70 := rfl
  have hSub71 : acc + ABI.accLamportsOffset - 71 = acc + ABI.accIsSignerOffset := by
    apply UInt64.toNat_inj.mp
    rw [u64_sub_toNat_noWrap (by omega), hLam, hSig, h71]
    omega
  have hSub70 : acc + ABI.accLamportsOffset - 70 = acc + ABI.accIsWritableOffset := by
    apply UInt64.toNat_inj.mp
    rw [u64_sub_toNat_noWrap (by omega), hLam, hWr, h70]
    omega
  unfold cpiCallerPrivileges accCallerSigner accCallerWritable expectedCpiInfo
  simp only [hSub71, hSub70, hAbv _ (by omega : ACC_MEM_LO.toNat ≤ (acc + ABI.accIsSignerOffset).toNat),
    hAbv _ (by omega : ACC_MEM_LO.toNat ≤ (acc + ABI.accIsWritableOffset).toNat)]
  cases s0.callerSlotPrivileges (acc + ABI.accLamportsOffset) with
  | some p => rfl
  | none => rfl

theorem cpiCalleeIsWritable_4 {u s0 : SvmState} {inv : CpiInvocation}
    {src mint dst auth : AccountView} {buf ip : Ptr} {idx : Nat} {a : AccountView}
    (hBufPos : 0 < buf.toNat) (hBufHi : buf.toNat + 344 ≤ STACK_MEM_HI.toNat)
    (hMPtr : inv.metasPtr = buf + 40) (hMLen : inv.metasLen = 4)
    (hMetas : decodeCpiMetas u.mem inv.metasPtr 4 =
      expectedCpiMetasList [(src, 1, 0), (mint, 0, 0), (dst, 1, 0), (auth, 0, 1)])
    (hPriv : inv.callerSlotPrivileges = s0.callerSlotPrivileges)
    (hOk : AccPtrOk a) (hWr : accCallerWritable s0 a = true)
    (hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = s0.mem x)
    (hAt : (idx = 0 ∧ a = src) ∨ (idx = 2 ∧ a = dst)) :
    cpiCalleeIsWritable u.mem inv idx (expectedCpiInfo s0 ip a) = true := by
  have hStackLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have hMNz : (inv.metasPtr == 0) = false := by
    rw [hMPtr]
    exact decide_eq_false (buf_add_ne_zero hBufPos (by omega))
  have hK := accPtr_key_bounds hOk
  have hSelf := memEq32_of_above hK.1 hK.2 hK.1 hK.2 hAbv
  rw [decide_eq_true rfl] at hSelf
  have hCP := cpiCallerPrivileges_expected (ip := ip) hOk hAbv
  unfold cpiCalleeIsWritable
  rw [hPriv, hCP, hWr, hMLen, hMNz]
  simp only [show ((4 : UInt64) == 0) = false by decide, Bool.not_true, Bool.false_or,
    Bool.false_eq_true, ↓reduceIte, show (4 : UInt64).toNat = 4 from rfl, hMetas,
    expectedCpiMetasList, expectedCpiInfo]
  rcases hAt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [expectedCpiMeta, hSelf]
  · simp [expectedCpiMeta, hSelf]

theorem cpiCalleeIsSigner_4_3 {u s0 : SvmState} {inv : CpiInvocation}
    {src mint dst auth : AccountView} {buf ip : Ptr}
    (hBufPos : 0 < buf.toNat) (hBufHi : buf.toNat + 344 ≤ STACK_MEM_HI.toNat)
    (hMPtr : inv.metasPtr = buf + 40) (hMLen : inv.metasLen = 4)
    (hMetas : decodeCpiMetas u.mem inv.metasPtr 4 =
      expectedCpiMetasList [(src, 1, 0), (mint, 0, 0), (dst, 1, 0), (auth, 0, 1)])
    (hPriv : inv.callerSlotPrivileges = s0.callerSlotPrivileges)
    (hOk : AccPtrOk auth)
    (hAuth : accCallerSigner s0 auth = true ∨
      cpiSignedBySeeds u.mem inv.callerProgramId (AccountView.keyPtr auth) inv.seedsPtr inv.seedsLen = true)
    (hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = s0.mem x) :
    cpiCalleeIsSigner u.mem inv 3 (expectedCpiInfo s0 ip auth) = true := by
  have hStackLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have hMNz : (inv.metasPtr == 0) = false := by
    rw [hMPtr]
    exact decide_eq_false (buf_add_ne_zero hBufPos (by omega))
  have hK := accPtr_key_bounds hOk
  have hSelf := memEq32_of_above hK.1 hK.2 hK.1 hK.2 hAbv
  rw [decide_eq_true rfl] at hSelf
  have hCP := cpiCallerPrivileges_expected (ip := ip) hOk hAbv
  have hAuthB : (accCallerSigner s0 auth ||
      cpiSignedBySeeds u.mem inv.callerProgramId (AccountView.keyPtr auth) inv.seedsPtr inv.seedsLen) = true :=
    (Bool.or_eq_true _ _).mpr hAuth
  unfold cpiCalleeIsSigner
  rw [hPriv, hCP, hMLen, hMNz]
  simp only [show ((4 : UInt64) == 0) = false by decide, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
    show (4 : UInt64).toNat = 4 from rfl, hMetas, expectedCpiMetasList, expectedCpiInfo]
  simp [expectedCpiMeta, hSelf, hAuthB]

/-- The token program is handed the four accounts it was named, also when the last one is the source again. -/
theorem resolveDefaultCpiInfos_4_keys {u s0 : SvmState} {inv : CpiInvocation}
    {src mint dst auth : AccountView} {buf : Ptr}
    (hBufPos : 0 < buf.toNat) (hBufHi : buf.toNat + 344 ≤ STACK_MEM_HI.toNat)
    (hMPtr : inv.metasPtr = buf + 40) (hMLen : inv.metasLen = 4)
    (hInfos : inv.infos = expectedCpiInfosList s0 (buf + 104) [src, mint, dst, auth])
    (hMetas : decodeCpiMetas u.mem inv.metasPtr 4 =
      expectedCpiMetasList [(src, 1, 0), (mint, 0, 0), (dst, 1, 0), (auth, 0, 1)])
    (hSrcOk : AccPtrOk src) (hMintOk : AccPtrOk mint) (hDstOk : AccPtrOk dst) (hAuthOk : AccPtrOk auth)
    (keys : TransferKeys s0 src mint dst auth)
    (hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = s0.mem x)
    (hSlots : inv.callerSlots = s0.callerSlots)
    (srcRec : OwnRecord s0 src) (mintRec : OwnRecord s0 mint) (dstRec : OwnRecord s0 dst)
    (authRec : OwnRecord s0 auth) :
    ∃ i0 i1 i2 i3, resolveDefaultCpiInfos u.mem inv = some [expectedCpiInfo s0 i0 src, expectedCpiInfo s0 i1 mint,
      expectedCpiInfo s0 i2 dst, expectedCpiInfo s0 i3 auth] := by
  have hK : ∀ a, AccPtrOk a → ACC_MEM_LO.toNat ≤ (AccountView.keyPtr a).toNat ∧
      (AccountView.keyPtr a).toNat + 32 < 2 ^ 64 := fun _ h => accPtr_key_bounds h
  have hEq : ∀ a b, AccPtrOk a → AccPtrOk b →
      memEq32 u.mem (AccountView.keyPtr a) (AccountView.keyPtr b) =
        decide (accKey s0 a = accKey s0 b) := fun a b ha hb =>
    memEq32_of_above (hK a ha).1 (hK a ha).2 (hK b hb).1 (hK b hb).2 hAbv
  have bytes : ∀ a, AccPtrOk a → memReadBytes u.mem a.keyPtr 32 = memReadBytes s0.mem a.keyPtr 32 := fun a ok =>
    keyBytes_of_above ok.1 ok.2 hAbv
  have list : decodeCpiMetas u.mem inv.metasPtr 4 =
      [{ pubkeyPtr := memReadU64 u.mem inv.metasPtr, isWritable := u.mem (inv.metasPtr + 8) != 0,
         isSigner := u.mem (inv.metasPtr + 9) != 0 },
       { pubkeyPtr := memReadU64 u.mem (inv.metasPtr + 16), isWritable := u.mem (inv.metasPtr + 16 + 8) != 0,
         isSigner := u.mem (inv.metasPtr + 16 + 9) != 0 },
       { pubkeyPtr := memReadU64 u.mem (inv.metasPtr + 16 + 16), isWritable := u.mem (inv.metasPtr + 16 + 16 + 8) != 0,
         isSigner := u.mem (inv.metasPtr + 16 + 16 + 9) != 0 },
       { pubkeyPtr := memReadU64 u.mem (inv.metasPtr + 16 + 16 + 16),
         isWritable := u.mem (inv.metasPtr + 16 + 16 + 16 + 8) != 0,
         isSigner := u.mem (inv.metasPtr + 16 + 16 + 16 + 9) != 0 }] := rfl
  have keys := congrArg (List.map CpiAccountMeta.pubkeyPtr) (list.symm.trans hMetas)
  simp only [List.map_cons, List.map_nil, expectedCpiMetasList, expectedCpiMeta, List.cons.injEq,
    and_true] at keys
  obtain ⟨k0, k1, k2, k3⟩ := keys
  obtain ⟨b0, c0, d0, a', b', c', d', mb, mc, md, eb, ec, ed, -, -, ta, tb, tc, td, resolved⟩ :=
    resolveDefaultCpiInfos_metas4_any u.mem inv (expectedCpiInfo s0 (buf + 104) src)
      (expectedCpiInfo s0 (buf + 104 + 56) mint) (expectedCpiInfo s0 (buf + 104 + 56 + 56) dst)
      (expectedCpiInfo s0 (buf + 104 + 56 + 56 + 56) auth) [] (by simpa only [expectedCpiInfosList] using hInfos)
      hMLen (by
        rw [hMPtr]
        exact buf_add_ne_zero hBufPos (by
          have : (40 : UInt64).toNat = 40 := rfl
          have : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
          omega))
      (by
        rw [k0]
        exact memEq32_self ..) (by
        rw [k1]
        exact memEq32_self ..) (by
        rw [k2]
        exact memEq32_self ..) (by
        rw [k3]
        exact memEq32_self ..)
  have isB : b0 = expectedCpiInfo s0 (buf + 104 + 56) mint := by
    rcases mb with rfl | rfl
    · change memEq32 u.mem src.keyPtr mint.keyPtr = true at eb
      rw [hEq src mint hSrcOk hMintOk, decide_eq_false keys.srcMint] at eb
      cases eb
    · rfl
  have isC : c0 = expectedCpiInfo s0 (buf + 104 + 56 + 56) dst := by
    rcases mc with rfl | rfl | rfl
    · change memEq32 u.mem src.keyPtr dst.keyPtr = true at ec
      rw [hEq src dst hSrcOk hDstOk, decide_eq_false keys.srcDst] at ec
      cases ec
    · change memEq32 u.mem mint.keyPtr dst.keyPtr = true at ec
      rw [hEq mint dst hMintOk hDstOk, decide_eq_false keys.mintDst] at ec
      cases ec
    · rfl
  have isD : ∃ ip, d0 = expectedCpiInfo s0 ip auth := by
    have named (a : AccountView) (ha : a ∈ ([src, mint, dst] : List AccountView)) (ok : AccPtrOk a)
        (same : memEq32 u.mem a.keyPtr auth.keyPtr = true) : a = auth := by
      rw [hEq a auth ok hAuthOk] at same
      exact keys.isAuth a ha (of_decide_eq_true same)
    rcases md with rfl | rfl | rfl | rfl
    · exact ⟨_, by rw [named src (by simp) hSrcOk ed]⟩
    · exact ⟨_, by rw [named mint (by simp) hMintOk ed]⟩
    · exact ⟨_, by rw [named dst (by simp) hDstOk ed]⟩
    · exact ⟨_, rfl⟩
  obtain ⟨ip, isD⟩ := isD
  rw [isB] at tb
  rw [isC] at tc
  rw [isD] at td
  rw [hSlots] at ta tb tc td
  obtain ⟨i0, q0⟩ := expected_of_taken srcRec k0 (by rw [k0]; exact bytes src hSrcOk) ta
  obtain ⟨i1, q1⟩ := expected_of_taken mintRec k1 (by rw [k1]; exact bytes mint hMintOk) tb
  obtain ⟨i2, q2⟩ := expected_of_taken dstRec k2 (by rw [k2]; exact bytes dst hDstOk) tc
  obtain ⟨i3, q3⟩ := expected_of_taken authRec k3 (by rw [k3]; exact bytes auth hAuthOk) td
  exact ⟨i0, i1, i2, i3, by rw [resolved, q0, q1, q2, q3]⟩

theorem resolveDefaultCpiInfos_4 {u s0 : SvmState} {inv : CpiInvocation}
    {src mint dst auth : AccountView} {buf : Ptr}
    (hBufPos : 0 < buf.toNat) (hBufHi : buf.toNat + 344 ≤ STACK_MEM_HI.toNat)
    (hMPtr : inv.metasPtr = buf + 40) (hMLen : inv.metasLen = 4)
    (hInfos : inv.infos = expectedCpiInfosList s0 (buf + 104) [src, mint, dst, auth])
    (hMetas : decodeCpiMetas u.mem inv.metasPtr 4 =
      expectedCpiMetasList [(src, 1, 0), (mint, 0, 0), (dst, 1, 0), (auth, 0, 1)])
    (hSrcOk : AccPtrOk src) (hMintOk : AccPtrOk mint) (hDstOk : AccPtrOk dst) (hAuthOk : AccPtrOk auth)
    (hNodup : ([src, mint, dst, auth].map (accKey s0)).Nodup)
    (hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = s0.mem x)
    (hSlots : inv.callerSlots = s0.callerSlots)
    (srcRec : OwnRecord s0 src) (mintRec : OwnRecord s0 mint) (dstRec : OwnRecord s0 dst)
    (authRec : OwnRecord s0 auth) :
    ∃ i0 i1 i2 i3, resolveDefaultCpiInfos u.mem inv = some [expectedCpiInfo s0 i0 src, expectedCpiInfo s0 i1 mint,
      expectedCpiInfo s0 i2 dst, expectedCpiInfo s0 i3 auth] :=
  resolveDefaultCpiInfos_4_keys hBufPos hBufHi hMPtr hMLen hInfos hMetas hSrcOk hMintOk hDstOk hAuthOk
    (.separate hNodup) hAbv hSlots srcRec mintRec dstRec authRec

theorem isProgInv_of_above {u s0 : SvmState} {tokProg : AccountView} {inv : CpiInvocation}
    {pk : Pubkey} (hTokOk : AccPtrOk tokProg) (hProgPtr : inv.progKeyPtr = AccountView.keyPtr tokProg)
    (hKey : accKey s0 tokProg = pk)
    (hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = s0.mem x) :
    isProgInv pk u.mem inv := by
  have hK := accPtr_key_bounds hTokOk
  have hPK : readPubkey u (AccountView.keyPtr tokProg) = pk :=
    (readPubkey_eq_of_above hK.1 hK.2 hAbv).trans hKey
  unfold isProgInv
  rw [hProgPtr]
  unfold readPubkey at hPK
  have hInj := congrArg (fun p : Pubkey => (p.w0, p.w1, p.w2, p.w3)) hPK
  simp only [Prod.mk.injEq, ← memReadU64_eq_readU64] at hInj
  exact ⟨hInj.1, hInj.2.1, hInj.2.2.1, hInj.2.2.2⟩

theorem apart_of_stack_acc {p q : UInt64} {n m : Nat}
    (hAcc : ACC_MEM_LO.toNat ≤ p.toNat) (hStk : q.toNat + m ≤ STACK_MEM_HI.toNat) :
    apart p n q m := by
  have hLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  exact Or.inr (by omega)

theorem apart_symm {a b : UInt64} {n m : Nat} (h : apart a n b m) : apart b m a n := by
  rcases h with h1 | h2
  · exact Or.inr h1
  · exact Or.inl h2

theorem apart_sub_left {a a' b : UInt64} {n n' m : Nat}
    (hSub : a.toNat ≤ a'.toNat ∧ a'.toNat + n' ≤ a.toNat + n) (h : apart a n b m) :
    apart a' n' b m := by
  rcases h with h1 | h2
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

theorem apart_sub_right {a b b' : UInt64} {n m m' : Nat}
    (hSub : b.toNat ≤ b'.toNat ∧ b'.toNat + m' ≤ b.toNat + m) (h : apart a n b m) :
    apart a n b' m' :=
  apart_symm (apart_sub_left hSub (apart_symm h))

private theorem apart_to_spansDisjoint_8 {a b : UInt64}
    (h : apart a 8 b 8) : spansDisjoint a 8 b 8 := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  unfold apart at h
  unfold spansDisjoint
  omega

private theorem inSpan_8_iff_inSpanNat {p x : UInt64} :
    inSpan p 8 x ↔ inSpanNat p 8 x := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  unfold inSpan inSpanNat
  omega

/-! ### Classic SPL Token v1 Forward Theorems (`defaultCpiHandler` & `token2022CpiHandler`) -/

/-- Semantic preconditions for a classic SPL Token v1 `TransferChecked` (op 12) to succeed
    and move exactly `amt` from `src` to `dst` under `defaultCpiHandler` or `token2022CpiHandler`. -/
structure SplV1TransferPre (s0 : SvmState) (tokProg src mint dst auth : AccountView)
    (amt : UInt64) (decimals : UInt8) : Prop where
  tokKey       : accKey s0 tokProg = splTokenProgId
  srcOwn       : accOwner s0 src = splTokenProgId
  dstOwn       : accOwner s0 dst = splTokenProgId
  mintOwn      : accOwner s0 mint = splTokenProgId
  srcLen       : s0.readU64 (src + ABI.accDataLenOffset) = 165
  dstLen       : s0.readU64 (dst + ABI.accDataLenOffset) = 165
  mintLen      : s0.readU64 (mint + ABI.accDataLenOffset) = 82
  mintSpan     : (AccountView.dataPtr mint).toNat + 82 < 2 ^ 64
  mintInit     : s0.mem (AccountView.dataPtr mint + 45) = 1
  mintDec      : s0.mem (AccountView.dataPtr mint + 44) = decimals
  srcState     : s0.mem (AccountView.dataPtr src + 108) = 1
  dstState     : s0.mem (AccountView.dataPtr dst + 108) = 1
  srcNotNative : s0.readU32 (AccountView.dataPtr src + 109) = 0
  dstNotNative : s0.readU32 (AccountView.dataPtr dst + 109) = 0
  srcMint      : readPubkey s0 (AccountView.dataPtr src) = accKey s0 mint
  dstMint      : readPubkey s0 (AccountView.dataPtr dst) = accKey s0 mint
  srcAuth      : readPubkey s0 (AccountView.dataPtr src + 32) = accKey s0 auth
  /-- The source has no delegate that is the authority. -/
  noDelegate   : s0.readU32 (AccountView.dataPtr src + 72) ≠ 1 ∨
    readPubkey s0 (AccountView.dataPtr src + 76) ≠ accKey s0 auth
  balLe        : amt.toNat ≤ (splBalance s0 src).toNat
  noOv         : (splBalance s0 dst).toNat + amt.toNat < 2 ^ 64
  disjBal      : apart (AccountView.dataPtr src + 64) 8 (AccountView.dataPtr dst + 64) 8

theorem no_matching_delegate {u s0 : SvmState} {src auth : AccountView}
    (hSrcD : ACC_MEM_LO.toNat ≤ (AccountView.dataPtr src).toNat ∧ (AccountView.dataPtr src).toNat + 165 < 2 ^ 64)
    (hAuthK : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr auth).toNat ∧ (AccountView.keyPtr auth).toNat + 32 < 2 ^ 64)
    (hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = s0.mem x)
    (noDelegate : s0.readU32 (AccountView.dataPtr src + 72) ≠ 1 ∨
      readPubkey s0 (AccountView.dataPtr src + 76) ≠ accKey s0 auth) :
    (memReadU32 u.mem (AccountView.dataPtr src + 72) == 1 &&
      memEq32 u.mem (AccountView.dataPtr src + 76) (AccountView.keyPtr auth)) = false := by
  rcases noDelegate with free | other
  · have tag : memReadU32 u.mem (AccountView.dataPtr src + 72) ≠ 1 := fun one =>
      free ((memReadU32_add_eq_of_above (k := 72) rfl hSrcD.1 (by omega) hAbv).symm.trans one)
    rw [beq_eq_false_iff_ne.mpr tag]
    rfl
  · have at76 : (AccountView.dataPtr src + 76).toNat = (AccountView.dataPtr src).toNat + 76 :=
      u64_add_k_toNat (p := AccountView.dataPtr src) (c := 76) (k := 76) rfl (by omega)
    have key : memEq32 u.mem (AccountView.dataPtr src + 76) (AccountView.keyPtr auth) = false := by
      rw [memEq32_of_above (by omega) (by omega) hAuthK.1 hAuthK.2 hAbv]
      exact decide_eq_false other
    rw [key, Bool.and_false]

/-- Classic SPL Token v1 callee obligation holds under every handler that behaves like `defaultCpiHandler` on the
    calls it models, as `CpiPolicyNested` requires. The authority is a fourth account or the
    source. -/
theorem splV1_callee_admits_keys {s0 : SvmState} {tokProg src mint dst auth : AccountView}
    {amt : UInt64} {decimals : UInt8}
    (hHand : ∀ mem inv, IsModelledCall mem inv → s0.cpiHandler mem inv = defaultCpiHandler mem inv)
    (geom : TransferAccounts s0 tokProg src mint dst auth) (keys : TransferKeys s0 src mint dst auth)
    (pre : SplV1TransferPre s0 tokProg src mint dst auth amt decimals) :
    TransferCalleeAdmits s0 tokProg src mint dst auth amt decimals := by
  intro u buf signersPtr entries views sgCount L inv hBufHi hBufPos hAbv hCaller hPriv hSlots
    hProgPtr hMPtr hMLen hDPtr hDLen hInfos hMetas hOp hAmtU hDecU _ _ hAuth
  have hProgV1 : isSplTokenV1Inv u.mem inv :=
    isProgInv_of_above geom.tokOk hProgPtr pre.tokKey hAbv
  have hHandEq : s0.cpiHandler u.mem inv = defaultCpiHandler u.mem inv :=
    hHand _ _ (Or.inr ⟨hProgV1, by
      rw [show u.mem inv.dataPtr = 12 from hDPtr ▸ hOp]
      decide⟩)
  have hSrcSpan : (AccountView.dataPtr src).toNat + 165 < 2 ^ 64 := by
    have hS := geom.srcSpan
    rw [pre.srcLen] at hS
    have : (165 : UInt64).toNat = 165 := rfl
    omega
  have hDstSpan : (AccountView.dataPtr dst).toNat + 165 < 2 ^ 64 := by
    have hD := geom.dstSpan
    rw [pre.dstLen] at hD
    have : (165 : UInt64).toNat = 165 := rfl
    omega
  have hSrcD := accPtr_data_bounds geom.srcOk hSrcSpan
  have hDstD := accPtr_data_bounds geom.dstOk hDstSpan
  have hMintD := accPtr_data_bounds geom.mintOk pre.mintSpan
  have hTokK := accPtr_key_bounds geom.tokOk
  have hSrcK := accPtr_key_bounds geom.srcOk
  have hDstK := accPtr_key_bounds geom.dstOk
  have hMintK := accPtr_key_bounds geom.mintOk
  have hAuthK := accPtr_key_bounds geom.authOk
  have hSrcO := accPtr_owner_bounds geom.srcOk
  have hDstO := accPtr_owner_bounds geom.dstOk
  have hMintO := accPtr_owner_bounds geom.mintOk
  have hInvPriv : inv.callerSlotPrivileges = s0.callerSlotPrivileges := hPriv
  have hInvCaller : inv.callerProgramId = u.callerProgramId := rfl
  have hInvSeeds : inv.seedsPtr = signersPtr ∧ inv.seedsLen = sgCount := ⟨rfl, rfl⟩
  obtain ⟨i0, i1, i2, i3, hRes⟩ := resolveDefaultCpiInfos_4_keys hBufPos hBufHi hMPtr hMLen hInfos hMetas
    geom.srcOk geom.mintOk geom.dstOk geom.authOk keys hAbv hSlots
    (.of_noProgramRecord geom.srcCon.plain.2) geom.mintRec (.of_noProgramRecord geom.dstCon.plain.2) geom.authRec
  have hW0 := cpiCalleeIsWritable_4 (ip := i0) hBufPos hBufHi hMPtr hMLen hMetas hInvPriv
    geom.srcOk geom.srcWr hAbv (Or.inl ⟨rfl, rfl⟩)
  have hW2 := cpiCalleeIsWritable_4 (ip := i2) hBufPos hBufHi hMPtr hMLen hMetas
    hInvPriv geom.dstOk geom.dstWr hAbv (Or.inr ⟨rfl, rfl⟩)
  have hS3 := cpiCalleeIsSigner_4_3 (ip := i3) hBufPos hBufHi hMPtr hMLen
    hMetas hInvPriv geom.authOk (by rwa [hInvCaller, hInvSeeds.1, hInvSeeds.2]) hAbv
  have hOp' : u.mem inv.dataPtr = 12 := hDPtr ▸ hOp
  have hAmt' : memReadU64 u.mem (inv.dataPtr + 1) = amt := by
    rw [hDPtr, u64_add_assoc, show (328 : UInt64) + 1 = 329 from rfl]
    exact hAmtU
  have hDec' : u.mem (inv.dataPtr + 9) = decimals := by
    rw [hDPtr, u64_add_assoc, show (328 : UInt64) + 9 = 337 from rfl]
    exact hDecU
  have hSrc64 := u64_add_k_toNat (p := AccountView.dataPtr src) (c := 64) (k := 64) rfl (by omega)
  have hDst64 := u64_add_k_toNat (p := AccountView.dataPtr dst) (c := 64) (k := 64) rfl (by omega)
  have hSrc32 := u64_add_k_toNat (p := AccountView.dataPtr src) (c := 32) (k := 32) rfl (by omega)
  have hSrcBalU : memReadU64 u.mem (AccountView.dataPtr src + 64) = splBalance s0 src :=
    memReadU64_add_eq_of_above (k := 64) rfl hSrcD.1 (by omega) hAbv
  have hDstBalU : memReadU64 u.mem (AccountView.dataPtr dst + 64) = splBalance s0 dst :=
    memReadU64_add_eq_of_above (k := 64) rfl hDstD.1 (by omega) hAbv
  have hLen10 : inv.dataLen ≥ 10 := by
    rw [hDLen]
    decide
  have hSO : memEq32 u.mem (AccountView.ownerPtr src) inv.progKeyPtr = true := by
    rw [hProgPtr, memEq32_of_above hSrcO.1 hSrcO.2 hTokK.1 hTokK.2 hAbv]
    exact decide_eq_true (pre.srcOwn.trans pre.tokKey.symm)
  have hMO : memEq32 u.mem (AccountView.ownerPtr mint) inv.progKeyPtr = true := by
    rw [hProgPtr, memEq32_of_above hMintO.1 hMintO.2 hTokK.1 hTokK.2 hAbv]
    exact decide_eq_true (pre.mintOwn.trans pre.tokKey.symm)
  have hDO : memEq32 u.mem (AccountView.ownerPtr dst) inv.progKeyPtr = true := by
    rw [hProgPtr, memEq32_of_above hDstO.1 hDstO.2 hTokK.1 hTokK.2 hAbv]
    exact decide_eq_true (pre.dstOwn.trans pre.tokKey.symm)
  have hMI : u.mem (AccountView.dataPtr mint + 45) = 1 :=
    (mem_add_eq_of_above (k := 45) rfl hMintD.1 (by omega) hAbv).trans pre.mintInit
  have hMD : u.mem (AccountView.dataPtr mint + 44) = u.mem (inv.dataPtr + 9) := by
    rw [hDec']
    exact (mem_add_eq_of_above (k := 44) rfl hMintD.1 (by omega) hAbv).trans pre.mintDec
  have hSSt : u.mem (AccountView.dataPtr src + 108) = 1 :=
    (mem_add_eq_of_above (k := 108) rfl hSrcD.1 (by omega) hAbv).trans pre.srcState
  have hDSt : u.mem (AccountView.dataPtr dst + 108) = 1 :=
    (mem_add_eq_of_above (k := 108) rfl hDstD.1 (by omega) hAbv).trans pre.dstState
  have hSM : memEq32 u.mem (AccountView.dataPtr src) (AccountView.keyPtr mint) = true := by
    rw [memEq32_of_above hSrcD.1 (by omega) hMintK.1 hMintK.2 hAbv]
    exact decide_eq_true pre.srcMint
  have hSDM : memEq32 u.mem (AccountView.dataPtr src) (AccountView.dataPtr dst) = true := by
    rw [memEq32_of_above hSrcD.1 (by omega) hDstD.1 (by omega) hAbv]
    exact decide_eq_true (pre.srcMint.trans pre.dstMint.symm)
  have hSNN : memReadU32 u.mem (AccountView.dataPtr src + 109) = 0 :=
    (memReadU32_add_eq_of_above (k := 109) rfl hSrcD.1 (by omega) hAbv).trans pre.srcNotNative
  have hDNN : memReadU32 u.mem (AccountView.dataPtr dst + 109) = 0 :=
    (memReadU32_add_eq_of_above (k := 109) rfl hDstD.1 (by omega) hAbv).trans pre.dstNotNative
  have hAO : memEq32 u.mem (AccountView.dataPtr src + 32) (AccountView.keyPtr auth) = true := by
    rw [memEq32_of_above (by omega) (by omega) hAuthK.1 hAuthK.2 hAbv]
    exact decide_eq_true pre.srcAuth
  have hNoDel := no_matching_delegate ⟨hSrcD.1, hSrcSpan⟩ hAuthK hAbv pre.noDelegate
  have hNSelf : memEq32 u.mem (AccountView.keyPtr src) (AccountView.keyPtr dst) = false := by
    rw [memEq32_of_above hSrcK.1 hSrcK.2 hDstK.1 hDstK.2 hAbv]
    exact decide_eq_false keys.srcDst
  have hBalU : (memReadU64 u.mem (inv.dataPtr + 1)).toNat ≤
      (memReadU64 u.mem (AccountView.dataPtr src + 64)).toNat := by
    rw [hAmt', hSrcBalU]
    exact pre.balLe
  have hNoOvU : (memReadU64 u.mem (AccountView.dataPtr dst + 64)).toNat +
      (memReadU64 u.mem (inv.dataPtr + 1)).toNat < 2 ^ 64 := by
    rw [hAmt', hDstBalU]
    exact pre.noOv
  have hSrc64NW : (AccountView.dataPtr src + 64).toNat + 8 ≤ 2 ^ 64 := by omega
  have hDst64NW : (AccountView.dataPtr dst + 64).toNat + 8 ≤ 2 ^ 64 := by omega
  have hSucc := defaultCpiHandler_splTransferChecked_succeeds u.mem inv
    (expectedCpiInfo s0 i0 src)
    (expectedCpiInfo s0 i1 mint)
    (expectedCpiInfo s0 i2 dst)
    (expectedCpiInfo s0 i3 auth) []
    hProgV1 hLen10 hOp' hRes hW0 hW2 hS3
    hSO hMO hDO pre.srcLen pre.dstLen pre.mintLen hMI hMD hSSt hDSt hSM hSDM hSNN hDNN
    hAO hNoDel hNSelf (apart_to_spansDisjoint_8 pre.disjBal)
    hSrc64NW hDst64NW hBalU hNoOvU
  simp only [expectedCpiInfo, hAmt', hSrcBalU, hDstBalU] at hSucc
  refine ⟨_, hHandEq.trans hSucc.1, hSucc.2.1, hSucc.2.2, fun x hNS hND => ?_⟩
  rw [memWriteU64_outside _ (AccountView.dataPtr dst + 64) x _ hDst64NW (fun h => hND (inSpan_8_iff_inSpanNat.mp h)),
      memWriteU64_outside _ (AccountView.dataPtr src + 64) x _ hSrc64NW (fun h => hNS (inSpan_8_iff_inSpanNat.mp h))]

/-- `splV1_callee_admits_keys` for four different accounts. -/
theorem splV1_callee_admits {s0 : SvmState} {tokProg src mint dst auth : AccountView}
    {amt : UInt64} {decimals : UInt8}
    (hHand : ∀ mem inv, IsModelledCall mem inv → s0.cpiHandler mem inv = defaultCpiHandler mem inv)
    (geom : TransferViewsGeom s0 tokProg src mint dst auth)
    (pre : SplV1TransferPre s0 tokProg src mint dst auth amt decimals) :
    TransferCalleeAdmits s0 tokProg src mint dst auth amt decimals :=
  splV1_callee_admits_keys hHand geom.toTransferAccounts (.separate geom.nodup) pre

/-- **THEOREM (`splTransferChecked_fwd_ok`)**: Generic constructive forward execution for unsigned
    classic SPL Token v1 `CPI.tokenTransferChecked`, for every handler that agrees with `defaultCpiHandler` on the
    modelled calls. -/
theorem splTransferChecked_fwd_ok
    {tokProg src mint dst auth : AccountView} {amt : UInt64} {decimals : UInt8} {s0 : SvmState}
    (hHand : ∀ mem inv, IsModelledCall mem inv → s0.cpiHandler mem inv = defaultCpiHandler mem inv)
    (geom : TransferViewsGeom s0 tokProg src mint dst auth)
    (pre : SplV1TransferPre s0 tokProg src mint dst auth amt decimals)
    (hSpLo : 377 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAuthSig : accCallerSigner s0 auth = true) :
    ∃ sPost, CPI.tokenTransferChecked tokProg src mint dst auth amt decimals s0 = .ok () sPost ∧
      SplTransferFwdPost s0 sPost src dst amt 376 :=
  tokenTransferChecked_fwd_core geom hSpLo hSpHi (pre.srcOwn.trans pre.tokKey.symm)
    (pre.dstOwn.trans pre.tokKey.symm)
    (by rw [pre.srcLen]
        decide)
    (by rw [pre.dstLen]
        decide)
    hAuthSig (splV1_callee_admits hHand geom pre)

/-- **THEOREM (`splTransferCheckedSigned_fwd_ok`)**: Generic constructive forward execution for
    3-seed PDA-signed classic SPL Token v1 `CPI.tokenTransferCheckedSigned`, for every handler that agrees with
    `defaultCpiHandler` on the modelled calls. -/
theorem splTransferCheckedSigned_fwd_ok
    {tokProg src mint dst pdaAuth : AccountView} {amt : UInt64} {decimals : UInt8}
    {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8} {s0 : SvmState}
    (hHand : ∀ mem inv, IsModelledCall mem inv → s0.cpiHandler mem inv = defaultCpiHandler mem inv)
    (geom : TransferViewsGeom s0 tokProg src mint dst pdaAuth)
    (pre : SplV1TransferPre s0 tokProg src mint dst pdaAuth amt decimals)
    (hSpLo : 449 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSeedLo : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat) (hSeedNW : keySeedPtr.toNat + 32 < 2 ^ 64)
    (hProgLen : s0.callerProgramId.length = 32)
    (hDer : pdaDerive (pda3SeedsBytes tagU32 (readPubkey s0 keySeedPtr) bump) s0.callerProgramId =
      pubkeyToBytes (accKey s0 pdaAuth))
    (hOff : ConcreteIsOffCurvePda (accKey s0 pdaAuth)) :
    ∃ sPost, CPI.tokenTransferCheckedSigned tokProg src mint dst pdaAuth amt decimals tagU32
      keySeedPtr bump s0 = .ok () sPost ∧ SplTransferFwdPost s0 sPost src dst amt 448 :=
  tokenTransferCheckedSigned_fwd_core geom hSpLo hSpHi hSeedLo hSeedNW hProgLen
    (pre.srcOwn.trans pre.tokKey.symm) (pre.dstOwn.trans pre.tokKey.symm)
    (by rw [pre.srcLen]
        decide)
    (by rw [pre.dstLen]
        decide)
    hDer hOff (splV1_callee_admits hHand geom pre)

/-- Explicit TLV suffix preservation: any forward transfer satisfying `SplTransferFwdPost` leaves
    all 5 bytes `165..169` (`AccountType::Account` + `ImmutableOwner` TLV) of both `src` and `dst`
    byte-for-byte identical when their data regions are disjoint. -/
theorem SplTransferFwdPost.tlv170_preserved {s0 sPost : SvmState} {src dst : AccountView}
    {amt stackUsed : UInt64} (post : SplTransferFwdPost s0 sPost src dst amt stackUsed)
    (hSrcOk : AccPtrOk src) (hDstOk : AccPtrOk dst)
    (hSrcSpan : (AccountView.dataPtr src).toNat + 170 < 2 ^ 64)
    (hDstSpan : (AccountView.dataPtr dst).toNat + 170 < 2 ^ 64)
    (hApart : apart (AccountView.dataPtr src) 170 (AccountView.dataPtr dst) 170) :
    (∀ k : UInt64, 165 ≤ k.toNat → k.toNat < 170 →
      sPost.mem (AccountView.dataPtr src + k) = s0.mem (AccountView.dataPtr src + k)) ∧
    (∀ k : UInt64, 165 ≤ k.toNat → k.toNat < 170 →
      sPost.mem (AccountView.dataPtr dst + k) = s0.mem (AccountView.dataPtr dst + k)) := by
  have hSD := accPtr_data_bounds hSrcOk hSrcSpan
  have hDD := accPtr_data_bounds hDstOk hDstSpan
  have hS64 := u64_add_k_toNat (p := AccountView.dataPtr src) (c := 64) (k := 64) rfl (by omega)
  have hD64 := u64_add_k_toNat (p := AccountView.dataPtr dst) (c := 64) (k := 64) rfl (by omega)
  constructor
  · intro k hkLo hkHi
    have hK := u64_add_toNat_noWrap (a := AccountView.dataPtr src) (b := k) (by omega)
    exact post.frame (AccountView.dataPtr src + k) (by omega)
      (by unfold inSpanNat
          omega)
      (apart_excludes (apart_sub_left (by omega) (apart_symm hApart)) ⟨by omega, by omega⟩)
  · intro k hkLo hkHi
    have hK := u64_add_toNat_noWrap (a := AccountView.dataPtr dst) (b := k) (by omega)
    exact post.frame (AccountView.dataPtr dst + k) (by omega)
      (apart_excludes (apart_sub_left (by omega) hApart) ⟨by omega, by omega⟩)
      (by unfold inSpanNat
          omega)

end LeanSVM.Verify.DslSplForward
