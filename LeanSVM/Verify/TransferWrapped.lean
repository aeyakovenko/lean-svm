import LeanSVM.Verify.TransferAccepted

/-!
# `Transfer` of wrapped SOL is accepted

`SplTransfer.accepts_of_ready` leaves out wrapped SOL, where the token program also moves lamports.
`accepts_of_ready_any` covers both: the accounts are `TransferReady` and neither is executable.

The limit on lamports that `Accepts` asks for counts the accounts that the call may write and does not take for
executable. One of the two being taken for executable would leave the other's change unbalanced.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.SplTransfer
open LeanSVM LeanSVM.CPI LeanSVM.Verify
open LeanSVM.Verify.SplTransferAuto LeanSVM.Verify.SplTokenSpecs

/-- Where the program answers as Solana's token program does, a `Transfer` from accounts that are ready and not
executable, of wrapped SOL or any other mint, is accepted with the limits that `Accepts` asks for. -/
theorem accepts_of_ready_any {pid : Pubkey} {cpi : VerifyCpiHandler}
    {c : Chain} {src dst auth : Pubkey} {amount : UInt64}
    (policy : CpiPolicyNested pid cpi) (apart : [src, dst, auth].Nodup) (ready : TransferReady c src dst auth amount)
    (plain : (c.acctOrEmpty src).executable = false ∧ (c.acctOrEmpty dst).executable = false) :
    Accepts cpi splTokenProgId (data amount) (accounts src dst auth) c := by
  by_cases unwrapped : (c.acctOrEmpty src).splIsNative = 0
  · exact accepts_of_ready policy apart ready unwrapped
  intro mem inv shown_
  obtain ⟨differ, other⟩ : src ≠ dst ∧ dst ≠ auth := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at apart
    exact ⟨apart.1.1, apart.2.1⟩
  obtain ⟨s, d, a, h⟩ := shown shown_
  have declared := shown_.privileges
  have writeSrc : cpiCalleeIsWritable mem inv 0 s = true := by
    refine (declared 0 _ s rfl ?_).1 rfl
    rw [h.infos]
    rfl
  have writeDst : cpiCalleeIsWritable mem inv 1 d = true := by
    refine (declared 1 _ d rfl ?_).1 rfl
    rw [h.infos]
    rfl
  have signs : cpiCalleeIsSigner mem inv 2 a = true := by
    refine (declared 2 _ a rfl ?_).2 rfl
    rw [h.infos]
    rfl
  obtain ⟨mem', accepted⟩ := accepted_of_ready shown_ apart ready fun s' d' a' infos => by
    rw [h.infos] at infos
    simp only [List.cons.injEq, and_true] at infos
    obtain ⟨rfl, rfl, rfl⟩ := infos
    exact ⟨writeSrc, writeDst, signs⟩
  have writes := (inverted shown_ h differ other accepted).2
  have srcMember : s ∈ inv.infos := h.infos ▸ List.mem_cons_self
  have dstMember : d ∈ inv.infos := h.infos ▸ List.mem_cons_of_mem _ List.mem_cons_self
  have srcLen : s.dataLen.toNat = 165 := h.srcAt.size.trans ready.source.2.1
  have dstLen : d.dataLen.toNat = 165 := h.dstAt.size.trans ready.destination.2.1
  have small : ∀ info ∈ inv.infos, cpiMetaAllowsWrite mem inv info = true → info.dataLen ≤ MAX_ACCOUNT_DATA_LEN :=
      fun info listed allows => by
    have max : MAX_ACCOUNT_DATA_LEN.toNat = 10485760 := rfl
    refine UInt64.le_iff_toNat_le.mpr ?_
    rcases written shown_ h apart listed allows with rfl | rfl
    · omega
    · omega
  have g := geometry shown_ h differ srcLen dstLen
  have srcData : Words mem s (c.acctOrEmpty src) := words h.srcAt ready.source.2.1
  have native : (memReadU32 mem (s.dataPtr + 109) != 0) = true := by
    rw [srcData.native]
    exact bne_iff_ne.mpr unwrapped
  have only : ∀ x : Ptr, (∀ info ∈ inv.infos, ¬ inSpanNat info.dataPtr info.dataLen.toNat x ∧
      ¬ inSpan info.lamportsPtr 8 x) → mem' x = mem x := fun x outside => by
    have offset : ∀ (info : CpiAccountInfo), info ∈ inv.infos → ∀ (k : Nat), k < 165 → info.dataLen.toNat = 165 →
        (info.dataPtr + UInt64.ofNat k).toNat = info.dataPtr.toNat + k := fun info listed k lt len => by
      have placed := shown_.placed listed
      have high := placed.high
      have data_ := placed.data
      have : (UInt64.ofNat k).toNat = k := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      rw [u64_add_toNat_noWrap (by omega), this]
    have off : ∀ (info : CpiAccountInfo), info ∈ inv.infos → info.dataLen.toNat = 165 → ∀ (k len : Nat),
        k + len ≤ 165 → ¬ (info.dataPtr.toNat + k ≤ x.toNat ∧ x.toNat < info.dataPtr.toNat + k + len) :=
      fun info listed width k len fits within => by
        refine (outside info listed).1 ?_
        unfold inSpanNat
        omega
    have at64s := offset s srcMember 64 (by omega) srcLen
    have at72s := offset s srcMember 72 (by omega) srcLen
    have at121s := offset s srcMember 121 (by omega) srcLen
    have at64d := offset d dstMember 64 (by omega) dstLen
    rw [show UInt64.ofNat 64 = 64 from rfl] at at64s at64d
    rw [show UInt64.ofNat 72 = 72 from rfl] at at72s
    rw [show UInt64.ofNat 121 = 121 from rfl] at at121s
    have eight : (8 : UInt64).toNat = 8 := rfl
    have delegate : splDelegateMem mem s a amount x = mem x := by
      refine splDelegateMem_frame g.srcData x (fun inside => ?_) (fun inside => ?_)
      · unfold inSpan at inside
        rw [at121s, eight] at inside
        exact off s srcMember srcLen 121 8 (by omega) inside
      · unfold inSpanNat at inside
        rw [at72s] at inside
        exact off s srcMember srcLen 72 36 (by omega) inside
    rw [writes]
    refine (splTransferResultMem_agrees g x (fun inside => ?_) (fun inside => ?_) (outside s srcMember).2
      (outside d dstMember).2).trans delegate
    · unfold inSpan at inside
      rw [at64s, eight] at inside
      exact off s srcMember srcLen 64 8 (by omega) inside
    · unfold inSpan at inside
      rw [at64d, eight] at inside
      exact off d dstMember dstLen 64 8 (by omega) inside
  -- the lamports that the call may write have the same sum before and after
  have allows : ∀ (i : Nat) (info : CpiAccountInfo), cpiCalleeIsWritable mem inv i info = true →
      cpiMetaAllowsWrite mem inv info = true := fun i info writable_ => by
    unfold cpiCalleeIsWritable at writable_
    unfold cpiMetaAllowsWrite
    split at writable_
    · exact absurd writable_ Bool.false_ne_true
    next fine =>
      rw [ite_eq_right fine]
      dsimp only at writable_
      split at writable_
      · exact (Bool.and_eq_true _ _ ▸ writable_).2
      · exact absurd writable_ Bool.false_ne_true
  have allowsSrc := allows 0 s writeSrc
  have allowsDst := allows 1 d writeDst
  have allowsAuth : cpiMetaAllowsWrite mem inv a = false := by
    refine Bool.eq_false_iff.mpr fun yes => ?_
    have member : a ∈ inv.infos := by
      rw [h.infos]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have keys : src ≠ auth := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at apart
      exact apart.1.2
    rcases written shown_ h apart member yes with same | same
    · exact keys (by rw [← h.srcAt.key, ← h.authAt.key, same])
    · exact other (by rw [← h.dstAt.key, ← h.authAt.key, same])
  have lamportsApart : s.lamportsPtr ≠ d.lamportsPtr := fun same => by
    refine differ ?_
    rw [← h.srcAt.key, ← h.dstAt.key, (shown_.slots s srcMember).key, (shown_.slots d dstMember).key, same]
  have pointer : inv.metasPtr ≠ 0 := fun zero => by
    unfold cpiCalleeIsWritable at writeSrc
    rw [zero] at writeSrc
    simp at writeSrc
  obtain ⟨m₀, m₁, m₂, metas, k₀, k₁, -⟩ := h.metas
  have active : ∃ rest, cpiActiveInfos mem inv = s :: d :: rest ∧ (rest = [] ∨ rest = [a]) := by
    have byKey : ∀ (p q : UInt64), memReadPubkey mem p = memReadPubkey mem q →
        cpiIsExecutableKey mem inv p = cpiIsExecutableKey mem inv q := fun p q same => by
      unfold cpiIsExecutableKey cpiCallerSlotLookup
      have each : (fun slot : CpiCallerSlot => memEq32 mem slot.info.keyPtr p) =
          fun slot => memEq32 mem slot.info.keyPtr q := funext fun slot => by
        rw [pubkey_eq rfl same, pubkey_eq rfl rfl]
      rw [each]
    have srcFree := shown_.executable 0 _ s rfl (by
      rw [h.infos]
      rfl) plain.1
    have dstFree := shown_.executable 1 _ d rfl (by
      rw [h.infos]
      rfl) plain.2
    rw [byKey s.keyPtr m₀.pubkeyPtr (h.srcAt.key.trans k₀.symm)] at srcFree
    rw [byKey d.keyPtr m₁.pubkeyPtr (h.dstAt.key.trans k₁.symm)] at dstFree
    have nonExec : cpiNonExecMetas mem inv = m₀ :: m₁ :: [m₂].filter fun m =>
        !cpiIsExecutableKey mem inv m.pubkeyPtr := by
      unfold cpiNonExecMetas
      have no : (inv.metasLen == 0 || inv.metasPtr == 0 || decide (inv.metasLen > 255)) = false := by
        rw [h.count, beq_eq_false_iff_ne.mpr pointer]
        decide
      rw [ite_eq_right (Bool.eq_false_iff.mp no), metas]
      simp only [List.filter_cons, srcFree, dstFree, Bool.not_false, ↓reduceIte]
    have eq : ∀ (p q : UInt64) (j k : Pubkey), memReadPubkey mem p = j → memReadPubkey mem q = k →
        memEq32 mem p q = decide (j = k) := fun p q j k hp hq => pubkey_eq hp hq
    have first : inv.infos.findIdx? (fun j => memEq32 mem j.keyPtr m₀.pubkeyPtr) = some 0 := by
      rw [h.infos]
      simp only [List.findIdx?_cons, eq _ _ _ _ h.srcAt.key k₀, decide_true, ↓reduceIte]
    have second : inv.infos.findIdx? (fun j => memEq32 mem j.keyPtr m₁.pubkeyPtr) = some 1 := by
      rw [h.infos]
      simp only [List.findIdx?_cons, eq _ _ _ _ h.srcAt.key k₁, eq _ _ _ _ h.dstAt.key k₁, decide_true,
        decide_eq_false differ, Bool.false_eq_true, ↓reduceIte, Option.map_some, Nat.zero_add]
    unfold cpiActiveInfos
    rw [nonExec]
    dsimp only
    generalize hrest : [m₂].filter (fun m => !cpiIsExecutableKey mem inv m.pubkeyPtr) = tail
    have zero : (m₀ :: m₁ :: tail).any (fun m =>
        inv.infos.findIdx? (fun j => memEq32 mem j.keyPtr m.pubkeyPtr) == some 0) = true := by
      rw [List.any_cons, first]
      rfl
    have one : (m₀ :: m₁ :: tail).any (fun m =>
        inv.infos.findIdx? (fun j => memEq32 mem j.keyPtr m.pubkeyPtr) == some 1) = true := by
      rw [List.any_cons, List.any_cons, second]
      simp
    have listed : inv.infos.zipIdx = [(s, 0), (d, 1), (a, 2)] := by
      rw [h.infos]
      rfl
    rw [listed]
    simp only [List.filterMap_cons, List.filterMap_nil, zero, one, ↓reduceIte]
    split
    · exact ⟨[], rfl, .inl rfl⟩
    next info found =>
      refine ⟨[info], rfl, .inr ?_⟩
      split at found
      · rw [Option.some.inj found]
      · cases found
  obtain ⟨rest, activeIs, restIs⟩ := active
  have eight : (8 : UInt64).toNat = 8 := rfl
  have funds := ready.lamports unwrapped
  have srcNow : memReadU64 mem' s.lamportsPtr = (c.acctOrEmpty src).lamports - amount := by
    rw [writes, splTransferResultMem_srcLamports g native, h.srcAt.lamports]
  have dstNow : memReadU64 mem' d.lamportsPtr = (c.acctOrEmpty dst).lamports + amount := by
    rw [writes, splTransferResultMem_dstLamports g native, h.dstAt.lamports]
  have total : ∀ now : UInt64 → UInt8, cpiLamportsSumDedup mem mem' inv now (s :: d :: rest) =
      (memReadU64 now s.lamportsPtr).toNat + (memReadU64 now d.lamportsPtr).toNat := fun now => by
    rcases restIs with rfl | rfl
    all_goals
      simp only [cpiLamportsSumDedup, allowsSrc, allowsDst, allowsAuth, List.any_cons, List.any_nil,
        Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and, Bool.or_false, Bool.false_eq_true,
        ↓reduceIte, beq_eq_false_iff_ne.mpr lamportsApart.symm, Nat.add_zero]
  have sum : cpiLamportsSumDedup mem mem' inv mem (cpiActiveInfos mem inv) =
      cpiLamportsSumDedup mem mem' inv mem' (cpiActiveInfos mem inv) := by
    rw [activeIs, total, total, h.srcAt.lamports, h.dstAt.lamports, srcNow, dstNow,
      UInt64.toNat_sub_of_le _ _ funds.1, UInt64.toNat_add, Nat.mod_eq_of_lt funds.2]
    have := UInt64.le_iff_toNat_le.mp funds.1
    omega
  exact ⟨mem', (policy.token_call shown_.program (h.op ▸ by decide)) ▸ accepted,
    shown_.within_limits_moving small only sum⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.SplTransfer.accepts_of_ready_any"

end LeanSVM.Verify.SplTransfer
