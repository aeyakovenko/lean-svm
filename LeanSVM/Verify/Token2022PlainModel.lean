import LeanSVM.Verify.Token2022Cpi
import LeanSVM.Verify.Token2022Plain
import LeanSVM.Verify.TokenLayout

/-!
# The Token-2022 model does plain transfers as `Token2022PlainTransfer` says

`token2022CpiHandler` is a full model of `TransferChecked` on Token-2022, with fees and the other extensions, and also
says which calls fail. `token2022CpiHandler_plainTransfer` proves `Token2022PlainTransfer` for it, so that assumption
asks no more of Token-2022 than this model, and is not vacuous.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.Token2022PlainModel
open LeanSVM LeanSVM.Verify CallRecord
open LeanSVM.Verify.DslPdaExt (memReadBytes_congr)
open LeanSVM.Verify.SplTokenSpecs (memReadU64_eq_of_span)
open LeanSVM.Verify.SplMintTo (Of of_snapshot Shows shows_of_bytes pubkey_of_bytes bytes_length)

/-- The four accounts of the call, in order. -/
structure Shown (mem : UInt64 → UInt8) (inv : CpiInvocation) (c : Chain) (src mint dst auth : Pubkey)
    (amount : UInt64) (s m d a : CpiAccountInfo) : Prop where
  infos : inv.infos = [s, m, d, a]
  srcAt : Of mem s c src
  mintAt : Of mem m c mint
  dstAt : Of mem d c dst
  authAt : Of mem a c auth
  token : isToken2022Inv mem inv
  op : mem inv.dataPtr = 12
  amount : memReadU64 mem (inv.dataPtr + 1) = amount

theorem shown {mem : UInt64 → UInt8} {inv : CpiInvocation} {c : Chain} {src mint dst auth : Pubkey} {amount : UInt64}
    {decimals : UInt8} (at_ : Presents mem inv splToken2022ProgId (transferCheckedData amount decimals)
      (transferCheckedAccounts src mint dst auth) c) :
    ∃ s m d a, Shown mem inv c src mint dst auth amount s m d a := by
  have infos := at_.infos
  unfold transferCheckedAccounts at infos
  have four : inv.infos.length = 4 := by
    have := congrArg List.length infos
    rwa [List.length_map] at this
  obtain ⟨s, m, d, a, h⟩ : ∃ s m d a, inv.infos = [s, m, d, a] := by
    match list : inv.infos, four with
    | [s, m, d, a], _ => exact ⟨s, m, d, a, rfl⟩
  rw [h] at infos
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at infos
  have bytes := at_.data
  have length : inv.dataLen.toNat = 10 := by
    have := congrArg List.length bytes
    rw [bytes_length] at this
    exact this
  rw [length] at bytes
  change mem inv.dataPtr :: memReadBytes mem (inv.dataPtr + 1) 9 = 12 :: (u64ToLeBytes amount ++ [decimals]) at bytes
  injection bytes with op rest
  have value : memReadU64 mem (inv.dataPtr + 1) = amount := by
    have cut : memReadBytes mem (inv.dataPtr + 1) 8 = u64ToLeBytes amount := congrArg (List.take 8) rest
    rw [memReadBytes_8_eq_u64ToLeBytes] at cut
    have both : pubkeyToBytes ⟨memReadU64 mem (inv.dataPtr + 1), 0, 0, 0⟩ =
        pubkeyToBytes ⟨amount, 0, 0, 0⟩ := by
      unfold pubkeyToBytes
      dsimp only
      rw [cut]
    exact congrArg Pubkey.w0 (pubkeyToBytes_injective both)
  have program : memReadPubkey mem inv.progKeyPtr = splToken2022ProgId := pubkey_of_bytes at_.program
  have token : isToken2022Inv mem inv :=
    ⟨congrArg Pubkey.w0 program, congrArg Pubkey.w1 program, congrArg Pubkey.w2 program, congrArg Pubkey.w3 program⟩
  exact ⟨s, m, d, a, h, of_snapshot infos.1, of_snapshot infos.2.1, of_snapshot infos.2.2.1, of_snapshot infos.2.2.2,
    token, op, value⟩

/-- A mint of 82 bytes has no extension to find. -/
theorem no_extension {mem : UInt64 → UInt8} {m : CpiAccountInfo} (size : m.dataLen.toNat = 82) (ty : UInt16) :
    Token2022.findExtensionOffset m.dataPtr m.dataLen ty { mem := mem } = .ok 0 { mem := mem } := by
  have base : m.dataLen = Token2022.BASE_MINT_SIZE := UInt64.toNat_inj.mp size
  unfold Token2022.findExtensionOffset
  rw [base]
  rfl

theorem no_fee {mem : UInt64 → UInt8} {inv : CpiInvocation} {m : CpiAccountInfo} (size : m.dataLen.toNat = 82)
    (amount : UInt64) : Token2022Cpi.transferFee mem inv m amount = 0 := by
  unfold Token2022Cpi.transferFee Token2022Cpi.transferFeeOpt
  rw [no_extension size]
  rfl

theorem no_permanentDelegate {mem : UInt64 → UInt8} {m a : CpiAccountInfo} (size : m.dataLen.toNat = 82) :
    Token2022Cpi.permanentDelegate mem m a = false := by
  unfold Token2022Cpi.permanentDelegate
  rw [no_extension size]
  rfl

theorem offset (p : UInt64) (k : Nat) (fits : p.toNat + k < 2 ^ 64) : (p + UInt64.ofNat k).toNat = p.toNat + k := by
  have : (UInt64.ofNat k).toNat = k := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [u64_add_toNat_noWrap (by omega), this]

/-- Where a transfer without a fee can write: the two balances and, for a delegate, what the source says of it. -/
theorem untouched {mem : UInt64 → UInt8} {inv : CpiInvocation} {s m d a : CpiAccountInfo}
    (size : m.dataLen.toNat = 82) (srcFits : s.dataPtr.toNat + 165 < 2 ^ 64) (dstFits : d.dataPtr.toNat + 165 < 2 ^ 64)
    {x : UInt64} (one : x.toNat < s.dataPtr.toNat + 64 ∨ s.dataPtr.toNat + 129 ≤ x.toNat ∨
      memReadU32 mem (s.dataPtr + 72) = 0 ∧ s.dataPtr.toNat + 72 ≤ x.toNat)
    (two : x.toNat < d.dataPtr.toNat + 64 ∨ d.dataPtr.toNat + 72 ≤ x.toNat) :
    Token2022Cpi.applyPatches mem (Token2022Cpi.transferPatches mem inv s m d a) x = mem x := by
  have at64 : (s.dataPtr + 64).toNat = s.dataPtr.toNat + 64 := offset s.dataPtr 64 (by omega)
  have at72 : (s.dataPtr + 72).toNat = s.dataPtr.toNat + 72 := offset s.dataPtr 72 (by omega)
  have at121 : (s.dataPtr + 121).toNat = s.dataPtr.toNat + 121 := offset s.dataPtr 121 (by omega)
  have to64 : (d.dataPtr + 64).toNat = d.dataPtr.toNat + 64 := offset d.dataPtr 64 (by omega)
  refine Token2022Cpi.applyPatches_frame _ _ _ fun p member inside => ?_
  unfold Token2022Cpi.transferPatches at member
  split at member
  · cases member
  dsimp only at member
  rw [no_fee size] at member
  simp only [beq_self_eq_true, ↓reduceIte, List.append_nil, List.cons_append, List.nil_append,
    List.mem_cons] at member
  unfold inSpanNat at inside
  rcases member with rfl | rfl | member
  · dsimp only [Token2022Cpi.wordPatch] at inside
    omega
  · dsimp only [Token2022Cpi.wordPatch] at inside
    omega
  split at member
  next spends =>
    have some_ : memReadU32 mem (s.dataPtr + 72) ≠ 0 := by
      unfold Token2022Cpi.delegated at spends
      simp only [Bool.and_eq_true, beq_iff_eq] at spends
      rw [spends.1.2]
      decide
    have one : x.toNat < s.dataPtr.toNat + 64 ∨ s.dataPtr.toNat + 129 ≤ x.toNat :=
      one.imp_right fun right => right.resolve_right fun none => some_ none.1
    rcases List.mem_cons.mp member with rfl | member
    · dsimp only [Token2022Cpi.wordPatch] at inside
      omega
    split at member
    · obtain rfl := List.mem_singleton.mp member
      dsimp only at inside
      omega
    · cases member
  next => cases member

/-- The model does what `Token2022PlainTransfer` says. -/
theorem _root_.LeanSVM.Verify.token2022CpiHandler_plainTransfer : Token2022PlainTransfer token2022CpiHandler := by
  intro c c' src mint dst auth amount decimals distinct plain ⟨mem, inv, mem', at_, accepted, _, answered⟩
  obtain ⟨s, m, d, a, h⟩ := shown at_
  obtain ⟨_, _, _, _, infos, checks, writes, enough, moved, _, _, _⟩ :=
    token2022_transferChecked_effect h.token h.op accepted
  rw [h.infos] at infos
  simp only [List.cons.injEq, and_true] at infos
  obtain ⟨rfl, rfl, rfl, rfl⟩ := infos
  have mintSize : m.dataLen.toNat = 82 := h.mintAt.size.trans plain.mintPlain.2
  have atLeast : ∀ {k : Pubkey}, IsPlainToken2022 (c.acctOrEmpty k) → 165 ≤ (c.acctOrEmpty k).data.size :=
    fun plain => plain.2.elim (fun is => by omega) fun is => by omega
  have srcSize := atLeast plain.source
  have dstSize := atLeast plain.destination
  have srcLen := h.srcAt.size
  have dstLen := h.dstAt.size
  have differ : memReadPubkey mem s.keyPtr ≠ memReadPubkey mem d.keyPtr := by
    rw [h.srcAt.key, h.dstAt.key]
    exact distinct
  have notSelf : Token2022Cpi.selfTransfer mem s d = false :=
    Bool.eq_false_iff.mpr fun same => differ ((memEq32_iff_memReadPubkey ..).mp same)
  rw [ite_eq_right (Bool.eq_false_iff.mp notSelf)] at moved
  dsimp only at moved
  rw [no_fee mintSize, UInt64.sub_zero, h.amount] at moved
  rw [h.amount] at enough
  have srcMember : s ∈ inv.infos := h.infos ▸ List.mem_cons_self
  have dstMember : d ∈ inv.infos := h.infos ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have ps := at_.placed srcMember
  have pd := at_.placed dstMember
  have between := at_.disjoint srcMember dstMember differ
  have sHigh := ps.high
  have dHigh := pd.high
  have sData := ps.data
  have dData := pd.data
  have sOwner := ps.owner
  have dOwner := pd.owner
  have sLow := ps.low
  have dLow := pd.low
  have kept : ∀ x : UInt64, (x.toNat < s.dataPtr.toNat + 64 ∨ s.dataPtr.toNat + 129 ≤ x.toNat ∨
      memReadU32 mem (s.dataPtr + 72) = 0 ∧ s.dataPtr.toNat + 72 ≤ x.toNat) →
      (x.toNat < d.dataPtr.toNat + 64 ∨ d.dataPtr.toNat + 72 ≤ x.toNat) → mem' x = mem x := fun x one two => by
    rw [writes]
    exact untouched mintSize (by omega) (by omega) one two
  -- a token account after the call
  have now : ∀ (info : CpiAccountInfo) (k : Pubkey), Of mem info c k → Placed info → info ∈ inv.infos →
      (c.acctOrEmpty k).owner = splToken2022ProgId →
      (∃ i : Nat, (transferCheckedAccounts src mint dst auth)[i]? = some (k, true, false) ∧
        inv.infos[i]? = some info) →
      (∀ x : UInt64, info.lamportsPtr.toNat - 32 ≤ x.toNat → x.toNat < info.lamportsPtr.toNat + 16 →
        mem' x = mem x) →
      (c'.acctOrEmpty k).lamports = (c.acctOrEmpty k).lamports ∧
      (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
      (c'.acctOrEmpty k).data.size = (c.acctOrEmpty k).data.size ∧
      Shows mem' info.dataPtr (c'.acctOrEmpty k).data := by
    intro info k of_ placed member owned ⟨i, declared, here⟩ same
    have low := placed.low
    have high := placed.high
    have owner := placed.owner
    have lenAt : (info.lamportsPtr + 8).toNat = info.lamportsPtr.toNat + 8 := offset info.lamportsPtr 8 (by omega)
    have eight : (8 : UInt64).toNat = 8 := rfl
    have snap := answered i _ info declared here rfl owned (by
      refine (memReadU64_eq_of_span (by omega) fun x inside => same x ?_ ?_).trans (at_.lengths info member).symm
      all_goals
        unfold inSpan at inside
        omega)
    unfold CpiAccountSnapshot.of cpiSnapshot at snap
    injection snap with _ lamports ownerNow bytes
    have shows := shows_of_bytes bytes.symm
    refine ⟨?_, pubkeyToBytes_injective (ownerNow.trans ?_), shows.1.symm.trans of_.size, shows.2⟩
    · rw [lamports, ← of_.lamports]
      refine memReadU64_eq_of_span (by omega) fun x inside => same x ?_ ?_
      all_goals
        unfold inSpan at inside
        omega
    · rw [← of_.owner, ← memReadBytes_32_eq_pubkeyToBytes_mem]
      refine memReadBytes_congr 32 fun j lt => same _ ?_ ?_
      all_goals
        rw [offset _ j (by omega)]
        omega
  obtain ⟨srcLamports, srcOwner, srcSizeNow, srcShows⟩ := now s src h.srcAt ps srcMember plain.source.1
    ⟨0, rfl, h.infos ▸ rfl⟩ fun x low high => kept x (by omega) (by omega)
  obtain ⟨dstLamports, dstOwner, dstSizeNow, dstShows⟩ := now d dst h.dstAt pd dstMember plain.destination.1
    ⟨2, rfl, h.infos ▸ rfl⟩ fun x low high => kept x (by omega) (by omega)
  have bytes : ∀ {info : CpiAccountInfo} {k : Pubkey}, Of mem info c k →
      (c'.acctOrEmpty k).data.size = (c.acctOrEmpty k).data.size → Shows mem' info.dataPtr (c'.acctOrEmpty k).data →
      ∀ j, (j < (c.acctOrEmpty k).data.size →
        mem' (info.dataPtr + UInt64.ofNat j) = mem (info.dataPtr + UInt64.ofNat j)) →
      byteArrayRead (c'.acctOrEmpty k).data j = byteArrayRead (c.acctOrEmpty k).data j :=
    fun {info k} of_ size shows j kept => by
      by_cases lt : j < (c.acctOrEmpty k).data.size
      · rw [← shows.read j (by omega), ← of_.bytes.read j lt]
        exact kept lt
      · unfold byteArrayRead
        rw [dite_eq_right (by omega), dite_eq_right lt]
  have srcAmount : memReadU64 mem (s.dataPtr + 64) = (c.acctOrEmpty src).splAmount :=
    h.srcAt.bytes.read64 64 (by omega)
  have dstAmount : memReadU64 mem (d.dataPtr + 64) = (c.acctOrEmpty dst).splAmount :=
    h.dstAt.bytes.read64 64 (by omega)
  have srcAmountNow : memReadU64 mem' (s.dataPtr + 64) = (c'.acctOrEmpty src).splAmount := srcShows.read64 64 (by omega)
  have dstAmountNow : memReadU64 mem' (d.dataPtr + 64) = (c'.acctOrEmpty dst).splAmount := dstShows.read64 64 (by omega)
  have delegateOpt : memReadU32 mem (s.dataPtr + 72) = (c.acctOrEmpty src).splDelegateOpt :=
    h.srcAt.bytes.read32 72 (by omega)
  rw [srcAmount] at enough
  rw [srcAmount, srcAmountNow, dstAmount, dstAmountNow] at moved
  have authority := Token2022Cpi.transferChecks_authority checks
  have mints : memEq32 mem s.dataPtr m.keyPtr = true ∧ memEq32 mem d.dataPtr m.keyPtr = true := by
    unfold Token2022Cpi.transferChecks at checks
    dsimp only at checks
    simp only [Bool.and_eq_true] at checks
    exact ⟨checks.1.1.1.1.1.1.1.1.2, checks.1.1.1.1.1.1.1.2⟩
  have mintOf : ∀ {info : CpiAccountInfo} {k : Pubkey}, Of mem info c k → 165 ≤ (c.acctOrEmpty k).data.size →
      memEq32 mem info.dataPtr m.keyPtr = true → (c.acctOrEmpty k).splMint = mint := fun {info k} of_ long same => by
    have read := of_.bytes.readPubkey 0 (by omega)
    rw [show info.dataPtr + UInt64.ofNat 0 = info.dataPtr from UInt64.add_zero _] at read
    exact read.symm.trans (((memEq32_iff_memReadPubkey ..).mp same).trans h.mintAt.key)
  refine ⟨⟨plain.source, mintOf h.srcAt srcSize mints.1⟩, ⟨plain.destination, mintOf h.dstAt dstSize mints.2⟩,
    ?_, by omega, moved.2.2, ?_, fun none => ?_, ?_, fun wrapped => absurd plain.unwrapped wrapped,
    fun _ => dstLamports⟩
  · rw [no_permanentDelegate mintSize, Bool.false_or] at authority
    split at authority
    next spends =>
      unfold Token2022Cpi.delegated at spends
      simp only [Bool.and_eq_true, beq_iff_eq] at spends
      have covered := UInt64.le_iff_toNat_le.mp (of_decide_eq_true authority)
      rw [h.amount, show memReadU64 mem (s.dataPtr + 121) = (c.acctOrEmpty src).splAllowance from
        h.srcAt.bytes.read64 121 (by omega)] at covered
      refine Or.inr ⟨delegateOpt.symm.trans spends.1.2, ?_, covered⟩
      exact (h.srcAt.bytes.readPubkey 76 (by omega)).symm.trans
        (((memEq32_iff_memReadPubkey ..).mp spends.2).trans h.authAt.key)
    next =>
      exact Or.inl ((h.srcAt.bytes.readPubkey 32 (by omega)).symm.trans
        (((memEq32_iff_memReadPubkey ..).mp authority).trans h.authAt.key))
  · refine ⟨srcOwner, srcSizeNow, fun _ => srcLamports, fun j out =>
      bytes h.srcAt srcSizeNow srcShows j fun lt => ?_⟩
    have := offset s.dataPtr j (by omega)
    exact kept _ (by omega) (by omega)
  · refine ⟨srcOwner, srcSizeNow, fun _ => srcLamports, fun j out =>
      bytes h.srcAt srcSizeNow srcShows j fun lt => ?_⟩
    have := offset s.dataPtr j (by omega)
    have none := delegateOpt.trans none
    refine kept _ ?_ (by omega)
    rcases out with low | high
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inr ⟨none, by omega⟩)
  · refine ⟨dstOwner, dstSizeNow, fun _ => dstLamports, fun j out =>
      bytes h.dstAt dstSizeNow dstShows j fun lt => ?_⟩
    have := offset d.dataPtr j (by omega)
    exact kept _ (by omega) (by omega)

/-- `CpiPolicyAgaveToken2022` asks Token-2022 to be this model, so it implies `Token2022PlainTransfer`, which asks
less: nothing of a call that fails, or of an account with a fee or another extension that changes a transfer. -/
theorem _root_.LeanSVM.Verify.CpiPolicyAgaveToken2022.plainTransfer {pid : Pubkey} {cpi : VerifyCpiHandler}
    (policy : CpiPolicyAgaveToken2022 pid cpi) : Token2022PlainTransfer cpi := by
  intro c c' src mint dst auth amount decimals distinct plain ⟨mem, inv, mem', at_, accepted, rest⟩
  obtain ⟨_, _, _, _, h⟩ := shown at_
  exact token2022CpiHandler_plainTransfer c c' src mint dst auth amount decimals distinct plain
    ⟨mem, inv, mem', at_, (policy.2 mem inv h.token).symm.trans accepted, rest⟩

/-- The model is a handler that a step of the program can have. It gives no account to another program. -/
theorem _root_.LeanSVM.Verify.token2022CpiHandler_satisfies_cpiPolicyNested (pid : Pubkey) :
    CpiPolicyNested pid token2022CpiHandler := by
  refine cpiPolicyNested_of_agave (token2022CpiHandler_satisfies_cpiPolicyAgave pid)
    fun mem mem' inv other _ run info listed _ foreign ours _ _ => absurd (ownedByProg_of_owner_kept ?_ ours) foreign
  have token : isToken2022Inv mem inv := Classical.byContradiction fun no => by
    have fails := defaultCpiHandler_other_fails other
    rw [← token2022CpiHandler_agree_default mem inv no, run] at fails
    exact absurd (show (0 : UInt64) = 1 from fails) (by decide)
  have exec : Token2022Cpi.execToken2022 mem inv = (0, mem') := by
    simpa only [token2022CpiHandler, (isToken2022InvB_iff ..).mpr token, ↓reduceIte] using run
  obtain ⟨patches, done⟩ := Token2022Cpi.exec_finish exec
  intro k small
  by_cases fits : info.ownerPtr.toNat + k < 2 ^ 64
  · have at_ := offset info.ownerPtr k fits
    have thirtytwo : (32 : UInt64).toNat = 32 := rfl
    unfold Token2022Cpi.finish at done
    split at done
    next safe =>
      obtain ⟨-, rfl⟩ := Prod.mk.inj done
      refine (Token2022Cpi.patches_metadata safe info listed).1 _ ?_
      unfold inSpan
      omega
    next => cases done
  · have low : (32 : Nat) < ACC_MEM_LO.toNat := by decide
    have := info.ownerPtr.toNat_lt
    refine (Token2022Cpi.finish_frame done).2.2 _ ?_
    rw [UInt64.toNat_add, UInt64.toNat_ofNat']
    omega

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.Token2022PlainModel."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CpiPolicyAgaveToken2022.plainTransfer"
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.token2022CpiHandler_satisfies_cpiPolicyNested"
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.token2022CpiHandler_plainTransfer"

end LeanSVM.Verify.Token2022PlainModel
