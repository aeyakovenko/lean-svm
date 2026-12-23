import LeanSVM.Verify.DslCpiSignedBurnStage
import LeanSVM.Verify.DslSplForwardBridge

/-!
# LeanSVM.Verify.DslCpiBurnBackward

Backward soundness of the 3-seed PDA-signed SPL `Burn` CPI under `defaultCpiHandler`, stated on the
caller's state before and after the call. `SignedBurnRequest.burned_of_run`: if `CPI.tokenBurnSigned`
returned `.ok`, then exactly `BurnEffect` happened. No hypothesis mentions the CPI's success or writeback.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslCpiMintBurn

open LeanSVM LeanSVM.Verify LeanSVM.CPI MathSpecs CpiInvokeAuto CpiSlotEffect
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.DslSplForward

/-! ### 1. Inversion of the default handler's `Burn` branch -/

/-- Every check that `defaultCpiHandler` makes on the owner path of `Burn`. -/
structure BurnChecks (mem : Ptr → UInt8) (inv : CpiInvocation) (src mint auth : CpiAccountInfo)
    (amount : UInt64) : Prop where
  srcWrite : cpiCalleeIsWritable mem inv 0 src = true
  mintWrite : cpiCalleeIsWritable mem inv 1 mint = true
  signed : cpiCalleeIsSigner mem inv 2 auth = true
  srcOwner : memEq32 mem src.ownerPtr inv.progKeyPtr = true
  mintOwner : memEq32 mem mint.ownerPtr inv.progKeyPtr = true
  srcSize : src.dataLen = 165
  mintSize : mint.dataLen = 82
  mintInit : mem (mint.dataPtr + 45) = 1
  srcInit : mem (src.dataPtr + 108) = 1
  nonNative : memReadU32 mem (src.dataPtr + 109) = 0
  srcMint : memEq32 mem src.dataPtr mint.keyPtr = true
  debit : amount ≤ memReadU64 mem (src.dataPtr + 64)
  supply : amount ≤ memReadU64 mem (mint.dataPtr + 36)

/-- A successful `Burn` passed every check. The authority is the owner, or the delegate with enough
    allowance. The proposed memory is the two word writes, on a memory `m0` that differs from the caller's only
    in the allowance and the delegate option, and only if the authority is the delegate. -/
theorem burn_handler_inv {mem mem' : Ptr → UInt8} {inv : CpiInvocation}
    {src mint auth : CpiAccountInfo} {rest : List CpiAccountInfo}
    (prog : isSplTokenV1Inv mem inv) (len : inv.dataLen ≥ 9) (op : mem inv.dataPtr = 8)
    (resolved : resolveDefaultCpiInfos mem inv = some (src :: mint :: auth :: rest))
    (span : src.dataPtr.toNat + 129 ≤ 2 ^ 64)
    (ok : defaultCpiHandler mem inv = (0, mem')) :
    let amt := memReadU64 mem (inv.dataPtr + 1)
    let delegated := (memReadU32 mem (src.dataPtr + 72) == 1 && memEq32 mem (src.dataPtr + 76) auth.keyPtr) = true
    BurnChecks mem inv src mint auth amt ∧
      (memEq32 mem (src.dataPtr + 32) auth.keyPtr = true ∨
        (delegated ∧ amt ≤ memReadU64 mem (src.dataPtr + 121))) ∧
      ∃ m0 : Ptr → UInt8,
        (∀ x, ¬ inSpan (src.dataPtr + 121) 8 x → ¬ inSpan (src.dataPtr + 72) 4 x → m0 x = mem x) ∧
        (¬ delegated → m0 = mem) ∧
        mem' = memWriteU64 (memWriteU64 m0 (src.dataPtr + 64) (memReadU64 mem (src.dataPtr + 64) - amt))
          (mint.dataPtr + 36) (memReadU64 mem (mint.dataPtr + 36) - amt) := by
  obtain ⟨sys, tok⟩ := isSplTokenV1Inv_flags prog
  have len1 : ¬ inv.dataLen < 1 := UInt64.not_lt.mpr (UInt64.le_trans (by decide) len)
  have len9 : ¬ inv.dataLen < 9 := UInt64.not_lt.mpr len
  unfold defaultCpiHandler at ok
  simp only [sys, tok, len1, len9, op, resolved, Bool.false_eq_true, ↓reduceIte,
    show ((8 : UInt8) == 3) = false by decide, show ((8 : UInt8) == 12) = false by decide,
    show ((8 : UInt8) == 7) = false by decide, show ((8 : UInt8) == 8) = true by decide] at ok
  split at ok
  · cases ok
  rename_i checks
  simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq, not_or, Bool.not_eq_false,
    Decidable.not_not, beq_iff_eq] at checks
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sw, mw⟩, sg⟩, so⟩, mo⟩, ss⟩, ms⟩, mi⟩, si⟩, nn⟩, sm⟩ := checks
  dsimp only
  cases who : (memReadU32 mem (src.dataPtr + 72) == 1 && memEq32 mem (src.dataPtr + 76) auth.keyPtr) with
  | false =>
    simp only [who, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at ok
    split at ok
    · cases ok
    rename_i owner
    split at ok
    · cases ok
    rename_i funds
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false, decide_eq_true_eq] at owner funds
    exact ⟨⟨sw, mw, sg, so, mo, ss, ms, mi, si, nn, sm, UInt64.not_lt.mp funds.1, UInt64.not_lt.mp funds.2⟩,
      Or.inl owner, mem, fun _ _ _ => rfl, fun _ => rfl, (congrArg Prod.snd ok).symm⟩
  | true =>
    simp only [who, Bool.true_and, ↓reduceIte] at ok
    split at ok
    · cases ok
    rename_i allowed
    split at ok
    · cases ok
    rename_i funds
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false, decide_eq_true_eq] at allowed funds
    have enough : memReadU64 mem (inv.dataPtr + 1) ≤ memReadU64 mem (src.dataPtr + 121) := allowed
    have isDelegate : decide (memReadU64 mem (src.dataPtr + 121) ≥ memReadU64 mem (inv.dataPtr + 1)) = true :=
      decide_eq_true enough
    have h121 : (121 : UInt64).toNat = 121 := rfl
    have h72 : (72 : UInt64).toNat = 72 := rfl
    have at121 : (src.dataPtr + 121).toNat + 8 ≤ 2 ^ 64 := by
      rw [u64_add_toNat_noWrap (by omega)]
      omega
    have at72 : (src.dataPtr + 72).toNat + 4 ≤ 2 ^ 64 := by
      rw [u64_add_toNat_noWrap (by omega)]
      omega
    simp only [isDelegate, ↓reduceIte] at ok
    refine ⟨⟨sw, mw, sg, so, mo, ss, ms, mi, si, nn, sm, UInt64.not_lt.mp funds.1, UInt64.not_lt.mp funds.2⟩,
      Or.inr ⟨rfl, enough⟩, _, fun x far far' => ?_, fun no => absurd rfl no, (congrArg Prod.snd ok).symm⟩
    split
    · rw [memWriteU32_outside _ _ _ _ at72 far', memWriteU64_outside _ _ _ _ at121 far]
    · rw [memWriteU64_outside _ _ _ _ at121 far]

/-! ### 2. Effect on the caller's state -/

namespace SignedBurnRequest
variable (q : SignedBurnRequest)

/-- Caller-side layout for a `Burn` request: stack room, three accounts with distinct keys in
    account memory, and data regions that do not wrap or overlap. Says nothing about the CPI. -/
structure BurnGeom (s : SvmState) : Prop where
  room : StackRoom s 369
  token : AccPtrOk q.token
  account : AccPtrOk q.account
  mint : AccPtrOk q.mint
  auth : AccPtrOk q.auth
  seed : ACC_MEM_LO.toNat ≤ q.seed.toNat ∧ q.seed.toNat + 32 < 2 ^ 64
  accountSpan : q.account.dataPtr.toNat + (s.readU64 (q.account + ABI.accDataLenOffset)).toNat +
    MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64
  mintSpan : q.mint.dataPtr.toNat + (s.readU64 (q.mint + ABI.accDataLenOffset)).toNat +
    MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64
  apart : q.account.dataPtr.toNat + (s.readU64 (q.account + ABI.accDataLenOffset)).toNat ≤ q.mint.dataPtr.toNat ∨
    q.mint.dataPtr.toNat + (s.readU64 (q.mint + ABI.accDataLenOffset)).toNat ≤ q.account.dataPtr.toNat
  keys : ([q.account, q.mint, q.auth].map (accKey s)).Nodup

/-- What a successful burn of `q.amount` did, read from the caller's states `s` (before) and `t` (after). -/
structure BurnEffect (s t : SvmState) : Prop where
  /-- Both accounts belong to the token program, are writable, and have the classic sizes. -/
  accountOwner : accOwner s q.account = splTokenProgId
  mintOwner : accOwner s q.mint = splTokenProgId
  accountWritable : accCallerWritable s q.account = true
  mintWritable : accCallerWritable s q.mint = true
  accountSize : s.readU64 (q.account + ABI.accDataLenOffset) = 165
  mintSize : s.readU64 (q.mint + ABI.accDataLenOffset) = 82
  /-- The token account holds this mint, and its owner field is the authority. -/
  accountMint : readPubkey s q.account.dataPtr = accKey s q.mint
  authority : readPubkey s (q.account.dataPtr + 32) = accKey s q.auth
  /-- If the authority did not sign the transaction, the three seeds derive it for this program. -/
  signed : accCallerSigner s q.auth = false →
    pdaDerive (pda3SeedsBytes q.tag (readPubkey s q.seed) q.bump) s.callerProgramId =
      pubkeyToBytes (accKey s q.auth) ∧ ConcreteIsOffCurvePda (accKey s q.auth)
  debit : q.amount ≤ s.readU64 (q.account.dataPtr + 64)
  supply : q.amount ≤ s.readU64 (q.mint.dataPtr + 36)
  balance_after : t.readU64 (q.account.dataPtr + 64) = s.readU64 (q.account.dataPtr + 64) - q.amount
  supply_after : t.readU64 (q.mint.dataPtr + 36) = s.readU64 (q.mint.dataPtr + 36) - q.amount
  /-- No other byte at or above the caller's stack pointer changed. -/
  frame : ∀ x, s.stackSp.toNat ≤ x.toNat → ¬ inSpan (q.account.dataPtr + 64) 8 x →
    ¬ inSpan (q.mint.dataPtr + 36) 8 x → t.mem x = s.mem x

/-- What a successful burn of `q.amount` did, whoever the authority is to the account. `BurnEffect` is the case
    of an account that did not delegate to the authority. -/
structure BurnMoved (s t : SvmState) : Prop where
  accountOwner : accOwner s q.account = splTokenProgId
  mintOwner : accOwner s q.mint = splTokenProgId
  accountWritable : accCallerWritable s q.account = true
  mintWritable : accCallerWritable s q.mint = true
  accountSize : s.readU64 (q.account + ABI.accDataLenOffset) = 165
  mintSize : s.readU64 (q.mint + ABI.accDataLenOffset) = 82
  accountMint : readPubkey s q.account.dataPtr = accKey s q.mint
  /-- The authority owns the account, or is its delegate with an allowance that covers the amount. -/
  allowed : readPubkey s (q.account.dataPtr + 32) = accKey s q.auth ∨
    (s.readU32 (q.account.dataPtr + 72) = 1 ∧ readPubkey s (q.account.dataPtr + 76) = accKey s q.auth ∧
      q.amount ≤ s.readU64 (q.account.dataPtr + 121))
  signed : accCallerSigner s q.auth = false →
    pdaDerive (pda3SeedsBytes q.tag (readPubkey s q.seed) q.bump) s.callerProgramId =
      pubkeyToBytes (accKey s q.auth) ∧ ConcreteIsOffCurvePda (accKey s q.auth)
  debit : q.amount ≤ s.readU64 (q.account.dataPtr + 64)
  supply : q.amount ≤ s.readU64 (q.mint.dataPtr + 36)
  balance_after : t.readU64 (q.account.dataPtr + 64) = s.readU64 (q.account.dataPtr + 64) - q.amount
  supply_after : t.readU64 (q.mint.dataPtr + 36) = s.readU64 (q.mint.dataPtr + 36) - q.amount
  /-- At or above the stack pointer only the balance and delegate fields (bytes 64 to 128) and the supply change. -/
  frame : ∀ x, s.stackSp.toNat ≤ x.toNat → ¬ inSpan (q.account.dataPtr + 64) 65 x →
    ¬ inSpan (q.mint.dataPtr + 36) 8 x → t.mem x = s.mem x
  /-- Without a delegation to the authority only the balance and the supply change. -/
  tight : ¬ (s.readU32 (q.account.dataPtr + 72) = 1 ∧ readPubkey s (q.account.dataPtr + 76) = accKey s q.auth) →
    ∀ x, s.stackSp.toNat ≤ x.toNat → ¬ inSpan (q.account.dataPtr + 64) 8 x →
      ¬ inSpan (q.mint.dataPtr + 36) 8 x → t.mem x = s.mem x

/-- `moved_of_run` for any staged call `u`: the staging facts are hypotheses, so that elaboration never
    unfolds the concrete staged state. -/
private theorem effect_of_call {s P u t : SvmState} {call : CpiCallArgs} {ix : ByteSlice} {sbuf : Ptr}
    (geom : BurnGeom q s)
    (model : ∀ mem inv, isSplTokenV1Inv mem inv → mem inv.dataPtr = 8 →
      u.cpiHandler mem inv = defaultCpiHandler mem inv)
    (program : accKey s q.token = splTokenProgId)
    (wire : CpiInvokeSpec P u call q.token ix q.entries q.views) (len : ix.len = 9)
    (hi : P.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (bytes : memReadBytes u.mem (call.inv u).dataPtr 9 = [8] ++ u64ToLeBytes q.amount)
    (above : ∀ x, s.stackSp.toNat ≤ x.toNat → u.mem x = s.mem x)
    (prepAbove : ∀ x, s.stackSp.toNat ≤ x.toNat → P.mem x = s.mem x)
    (caller : u.callerProgramId = s.callerProgramId) (priv : u.callerSlotPrivileges = s.callerSlotPrivileges)
    (seeds : Pda3BufAt u sbuf q.tag q.seed q.bump) (sbufPos : 0 < sbuf.toNat) (sbufEnd : sbuf.toNat + 72 < 2 ^ 64)
    (metasPtr : (call.inv u).metasPtr ≠ 0) (metasLen : (call.inv u).metasLen = 3)
    (groups : (call.inv u).seedsPtr = sbuf + 56) (count : (call.inv u).seedsLen = 1)
    (ok : SignedCpiCallSpec call u t) : BurnMoved q s t := by
  obtain ⟨room, tokOk, srcOk, mintOk, authOk, seedOk, srcSpan, mintSpan, apart, nodup⟩ := geom
  have sepHi : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have room2 := room.2
  have uAcc : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = s.mem x := fun x hx => above x (by omega)
  have pAcc : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → P.mem x = s.mem x := fun x hx => prepAbove x (by omega)
  have headers : ∀ a ∈ q.views, WireAuto.CpiBufAuto.inAccMem a 88 := by
    intro a ha
    simp only [views, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact ⟨Nat.le_trans sepHi srcOk.1, srcOk.2⟩
    · exact ⟨Nat.le_trans sepHi mintOk.1, mintOk.2⟩
    · exact ⟨Nat.le_trans sepHi authOk.1, authOk.2⟩
  have pKey {a : AccountView} (h : AccPtrOk a) : accKey P a = accKey s a :=
    readPubkey_eq_of_above (accPtr_key_bounds h).1 (accPtr_key_bounds h).2 pAcc
  have pLen {a : AccountView} (h : AccPtrOk a) :
      P.readU64 (a + ABI.accDataLenOffset) = s.readU64 (a + ABI.accDataLenOffset) :=
    (accHeader_eq_of_above h.1 h.2 pAcc).1
  have unique : (q.views.map (accKey P)).Nodup := by
    simpa only [views, List.map_cons, List.map_nil, pKey srcOk, pKey mintOk, pKey authOk] using nodup
  have res := (ordered wire hi headers rfl unique).1
  let src := expectedCpiInfo P call.infosPtr q.account
  let mint := expectedCpiInfo P (call.infosPtr + 56) q.mint
  let auth := expectedCpiInfo P (call.infosPtr + 56 + 56) q.auth
  change resolveCpiInfos u.mem (call.inv u) = some [src, mint, auth] at res
  have infos : (call.inv u).infos = [src, mint, auth] := wire.infos
  have resolve : resolveDefaultCpiInfos u.mem (call.inv u) = some [src, mint, auth] := by
    rw [← resolveCpiInfos_eq_resolveDefaultCpiInfos, res]
    rw [metasLen, beq_false_of_ne metasPtr]
    decide
  change u.mem (call.inv u).dataPtr :: memReadBytes u.mem ((call.inv u).dataPtr + 1) 8 =
    8 :: u64ToLeBytes q.amount at bytes
  rw [memReadBytes_8_eq_u64ToLeBytes] at bytes
  obtain ⟨op, data⟩ := List.cons.inj bytes
  have amt := u64ToLeBytes_injective data
  -- account words read by the handler are the caller's
  have inc : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have srcD := accPtr_data_bounds srcOk (n := 10240) (by omega)
  have mintD := accPtr_data_bounds mintOk (n := 10240) (by omega)
  have srcLen : src.dataLen = s.readU64 (q.account + ABI.accDataLenOffset) := pLen srcOk
  have mintLen : mint.dataLen = s.readU64 (q.mint + ABI.accDataLenOffset) := pLen mintOk
  have progPtr : (call.inv u).progKeyPtr = q.token.keyPtr := wire.programPtr
  have progKey : readPubkey u (call.inv u).progKeyPtr = splTokenProgId := by
    rw [progPtr]
    exact (readPubkey_eq_of_above (accPtr_key_bounds tokOk).1 (accPtr_key_bounds tokOk).2 uAcc).trans program
  have token := (isSplTokenV1Inv_iff_readPubkey u (call.inv u)).mpr progKey
  have key {a : AccountView} (h : AccPtrOk a) : readPubkey u a.keyPtr = accKey s a :=
    readPubkey_eq_of_above (accPtr_key_bounds h).1 (accPtr_key_bounds h).2 uAcc
  have pk {p : Ptr} (lo : ACC_MEM_LO.toNat ≤ p.toNat) (nw : p.toNat + 10240 < 2 ^ 64) (c : UInt64)
      (hc : c.toNat + 32 ≤ 165) : readPubkey u (p + c) = readPubkey s (p + c) := by
    have e := u64_add_toNat_noWrap (a := p) (b := c) (by omega)
    exact readPubkey_eq_of_above (by omega) (by omega) uAcc
  have word {p : Ptr} (lo : ACC_MEM_LO.toNat ≤ p.toNat) (nw : p.toNat + 10240 < 2 ^ 64) (c : UInt64)
      (hc : c.toNat + 8 ≤ 165) : memReadU64 u.mem (p + c) = s.readU64 (p + c) :=
    memReadU64_add_eq_of_above rfl lo (by omega) uAcc
  have run := ok.success
  rw [model _ _ token op] at run
  have size : (call.inv u).dataLen ≥ 9 := by
    rw [wire.dataLen, len]
    exact UInt64.le_refl 9
  obtain ⟨checks, who, m0, delegateOnly, untouched, proposed⟩ := burn_handler_inv token size op resolve (by
      change q.account.dataPtr.toNat + 129 ≤ 2 ^ 64
      omega) run
  rw [amt] at checks who proposed
  have rights {a : AccountView} {p : Ptr} (h : AccPtrOk a) :
      cpiCallerPrivileges (call.inv u).callerSlotPrivileges u.mem (expectedCpiInfo P p a) =
        (accCallerSigner s a, accCallerWritable s a) := by
    change cpiCallerPrivileges u.callerSlotPrivileges _ _ = _
    rw [priv]
    refine cpiCallerPrivileges_eq_accCaller rfl rfl h.1 ?_ uAcc
    have := h.2
    omega
  have writable {a : AccountView} {p : Ptr} {i : Nat} (h : AccPtrOk a)
      (w : cpiCalleeIsWritable u.mem (call.inv u) i (expectedCpiInfo P p a) = true) :
      accCallerWritable s a = true := by
    unfold cpiCalleeIsWritable at w
    rw [rights h] at w
    split at w
    · cases w
    · rename_i no
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at no
      exact no.1.1
  have owned {a : AccountView} {p : Ptr} (h : AccPtrOk a)
      (e : memEq32 u.mem (expectedCpiInfo P p a).ownerPtr (call.inv u).progKeyPtr = true) :
      accOwner s a = splTokenProgId :=
    (readPubkey_eq_of_above (accPtr_owner_bounds h).1 (accPtr_owner_bounds h).2 uAcc).symm.trans
      (((memEq32_iff_readPubkey u _ _).mp e).trans progKey)
  have srcVal := word srcD.1 srcD.2 64 (by decide)
  have mintVal := word mintD.1 mintD.2 36 (by decide)
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have h36 : (36 : UInt64).toNat = 36 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have srcSize : s.readU64 (q.account + ABI.accDataLenOffset) = 165 := srcLen.symm.trans checks.srcSize
  have mintSize : s.readU64 (q.mint + ABI.accDataLenOffset) = 82 := mintLen.symm.trans checks.mintSize
  have n165 : (165 : UInt64).toNat = 165 := rfl
  have n82 : (82 : UInt64).toNat = 82 := rfl
  rw [srcSize, mintSize, n165, n82] at apart
  have e64 : (q.account.dataPtr + 64).toNat = q.account.dataPtr.toNat + 64 := u64_add_toNat_noWrap (by omega)
  have e36 : (q.mint.dataPtr + 36).toNat = q.mint.dataPtr.toNat + 36 := u64_add_toNat_noWrap (by omega)
  have dis : spansDisjoint (q.account.dataPtr + 64) 8 (q.mint.dataPtr + 36) 8 := by
    unfold spansDisjoint
    omega
  -- the callee's proposal is the two word writes, and the runtime commits both to the caller
  have both := ConstructiveTokenOpsAuto.twoWords (mem := m0)
    (memReadU64 u.mem (q.account.dataPtr + 64) - q.amount) (memReadU64 u.mem (q.mint.dataPtr + 36) - q.amount)
    (by omega) (by omega) dis
  change proposal call u = memWriteU64
    (memWriteU64 m0 (q.account.dataPtr + 64) (memReadU64 u.mem (q.account.dataPtr + 64) - q.amount))
    (q.mint.dataPtr + 36) (memReadU64 u.mem (q.mint.dataPtr + 36) - q.amount) at proposed
  rw [← proposed, srcVal, mintVal] at both
  have srcAllow := cpiMetaAllowsWrite_of_calleeWritable _ _ _ _ checks.srcWrite
  have mintAllow := cpiMetaAllowsWrite_of_calleeWritable _ _ _ _ checks.mintWrite
  have srcPassed : src ∈ (call.inv u).infos := by simp [infos]
  have mintPassed : mint ∈ (call.inv u).infos := by simp [infos]
  have srcActive := resolved_active res (i := 0) (by simp) srcPassed ok.privileges srcAllow
  have mintActive := resolved_active res (i := 1) (by simp) mintPassed ok.privileges mintAllow
  have srcW := ok.writeback_owned_u64 (off := 64) srcActive srcAllow checks.srcOwner
    (by
      change src.dataLen.toNat + _ < _
      rw [checks.srcSize]
      decide)
    (by
      change q.account.dataPtr.toNat + src.dataLen.toNat ≤ _
      rw [checks.srcSize]
      omega)
    (by
      change _ ≤ src.dataLen.toNat
      rw [checks.srcSize]
      decide)
  have mintW := ok.writeback_owned_u64 (off := 36) mintActive mintAllow checks.mintOwner
    (by
      change mint.dataLen.toNat + _ < _
      rw [checks.mintSize]
      decide)
    (by
      change q.mint.dataPtr.toNat + mint.dataLen.toNat ≤ _
      rw [checks.mintSize]
      omega)
    (by
      change _ ≤ mint.dataLen.toNat
      rw [checks.mintSize]
      decide)
  -- the delegate fields, read by the caller
  have delegation : (memReadU32 u.mem (q.account.dataPtr + 72) == 1 &&
      memEq32 u.mem (q.account.dataPtr + 76) auth.keyPtr) = true ↔
      s.readU32 (q.account.dataPtr + 72) = 1 ∧ readPubkey s (q.account.dataPtr + 76) = accKey s q.auth := by
    rw [Bool.and_eq_true, beq_iff_eq, memEq32_iff_readPubkey,
      memReadU32_add_eq_of_above (k := 72) rfl srcD.1 (by omega) uAcc, pk srcD.1 srcD.2 76 (by decide)]
    exact and_congr Iff.rfl (by rw [show readPubkey u auth.keyPtr = accKey s q.auth from key authOk])
  have allowance := word srcD.1 srcD.2 121 (by decide)
  have after (x : Ptr) (hx : s.stackSp.toNat ≤ x.toNat) (hs : ¬ inSpan (q.account.dataPtr + 64) 8 x)
      (hm : ¬ inSpan (q.mint.dataPtr + 36) 8 x) (same : m0 x = u.mem x) : t.mem x = s.mem x := by
    rw [ok.writeback x]
    split
    · exact (both.2.2 x hs hm).trans (same.trans (above x hx))
    · exact above x hx
  have e65 : (65 : UInt64).toNat = 65 := rfl
  have dataRoom := srcD.2
  have e72 : (q.account.dataPtr + 72).toNat = q.account.dataPtr.toNat + 72 := u64_add_toNat_noWrap (by
    change q.account.dataPtr.toNat + 72 < 2 ^ 64
    omega)
  have e121 : (q.account.dataPtr + 121).toNat = q.account.dataPtr.toNat + 121 := u64_add_toNat_noWrap (by
    change q.account.dataPtr.toNat + 121 < 2 ^ 64
    omega)
  have h4 : (4 : UInt64).toNat = 4 := rfl
  refine
    { accountOwner := owned srcOk checks.srcOwner
      mintOwner := owned mintOk checks.mintOwner
      accountWritable := writable srcOk checks.srcWrite
      mintWritable := writable mintOk checks.mintWrite
      accountSize := srcSize
      mintSize := mintSize
      accountMint := ?_
      allowed := ?_
      signed := fun unsigned => ?_
      debit := srcVal ▸ checks.debit
      supply := mintVal ▸ checks.supply
      balance_after := srcW.trans both.1
      supply_after := mintW.trans both.2.1
      frame := fun x hx hs hm => after x hx (fun inside => hs (by
          unfold inSpan at inside ⊢
          omega)) hm (delegateOnly x
          (fun inside => hs (by
            change inSpan (q.account.dataPtr + 121) 8 x at inside
            unfold inSpan at inside ⊢
            omega))
          (fun inside => hs (by
            change inSpan (q.account.dataPtr + 72) 4 x at inside
            unfold inSpan at inside ⊢
            omega)))
      tight := fun none x hx hs hm => after x hx hs hm
          (congrFun (untouched fun yes => none (delegation.mp yes)) x) }
  · exact (readPubkey_eq_of_above srcD.1 (by omega) uAcc).symm.trans
      (((memEq32_iff_readPubkey u _ _).mp checks.srcMint).trans (key mintOk))
  · rcases who with owner | ⟨isDelegate, enough⟩
    · exact Or.inl ((pk srcD.1 srcD.2 32 (by decide)).symm.trans
        (((memEq32_iff_readPubkey u _ _).mp owner).trans (key authOk)))
    · have d := delegation.mp isDelegate
      exact Or.inr ⟨d.1, d.2, allowance ▸ enough⟩
  · have sg := checks.signed
    unfold cpiCalleeIsSigner at sg
    rw [rights authOk, unsigned] at sg
    split at sg
    · cases sg
    · dsimp only at sg
      split at sg
      · simp only [Bool.false_or, Bool.and_eq_true] at sg
        have sd := sg.1.2
        rw [groups, count] at sd
        have k := accPtr_key_bounds authOk
        have d := pda3_derive_from_buf (by omega) (by omega) seedOk.1 seedOk.2 k.1 k.2 uAcc seeds sd
        exact caller ▸ d
      · cases sg

/-- **If `CPI.tokenBurnSigned` succeeded, exactly this was burned.** The handler answers a token `Burn` as
    `defaultCpiHandler` does, and the called program is the token program. -/
theorem moved_of_run {s t : SvmState} (geom : BurnGeom q s)
    (model : ∀ mem inv, isSplTokenV1Inv mem inv → mem inv.dataPtr = 8 →
      s.cpiHandler mem inv = defaultCpiHandler mem inv)
    (program : accKey s q.token = splTokenProgId) (ok : run q s = .ok () t) : BurnMoved q s t := by
  have room := geom.room
  have sepHi : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have accHi : ACC_MEM_LO.toNat < 2 ^ 64 := by decide
  have h24 : (24 : Ptr).toNat = 24 := rfl
  have room1 := room.1
  have room2 := room.2
  have mem : ∀ a ∈ views q, WireAuto.CpiBufAuto.inAccMem a 88 := by
    intro a ha
    simp only [views, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact ⟨Nat.le_trans sepHi geom.account.1, geom.account.2⟩
    · exact ⟨Nat.le_trans sepHi geom.mint.1, geom.mint.2⟩
    · exact ⟨Nat.le_trans sepHi geom.auth.1, geom.auth.2⟩
  obtain ⟨wire, -, -, bytes, runEq⟩ := stage q s room mem
  obtain ⟨metasPtr, metasLen, -, seeds⟩ := staged_wire_meta q s room mem
  have base : (s.stackSp - 96).toNat = s.stackSp.toNat - 96 :=
    u64_sub_toNat_noWrap (show 96 ≤ s.stackSp.toNat by omega)
  have base24 : (s.stackSp - 96 + 24).toNat = s.stackSp.toNat - 96 + 24 := by
    rw [u64_add_toNat_noWrap (by omega), base, h24]
  have h272 : (272 : Ptr).toNat = 272 := rfl
  have h40 : (40 : Ptr).toNat = 40 := rfl
  have buf : (s.stackSp - 96 - 272).toNat = s.stackSp.toNat - 96 - 272 := by
    rw [u64_sub_toNat_noWrap (by omega), base, h272]
  have metasNe : s.stackSp - 96 - 272 + 40 ≠ 0 := fun h => by
    have hn := congrArg UInt64.toNat h
    rw [u64_add_toNat_noWrap (by omega), buf, h40] at hn
    change _ = 0 at hn
    omega
  exact effect_of_call q geom (fun m i token tag => (congrFun (congrFun wire.handler m) i).trans
      (model m i token tag)) program wire rfl
    (by
      change (s.stackSp - 96).toNat ≤ _
      omega)
    bytes (staged_mem_above q s room wire) (prepared_mem_above q s room) wire.caller wire.privileges
    seeds (by omega) (by omega) (metasPtr ▸ metasNe) metasLen (u64_add_assoc (s.stackSp - 96) 24 56).symm rfl
    (signedCall_of_checked (err := id) (runEq.symm.trans ok))

/-- `moved_of_run` for an account that has not delegated to the authority. -/
theorem burned_of_run {s t : SvmState} (geom : BurnGeom q s) (handler : s.cpiHandler = defaultCpiHandler)
    (program : accKey s q.token = splTokenProgId)
    (noDelegate : s.readU64 (q.account + ABI.accDataLenOffset) = 165 →
      ¬ (s.readU32 (q.account.dataPtr + 72) = 1 ∧ readPubkey s (q.account.dataPtr + 76) = accKey s q.auth))
    (ok : run q s = .ok () t) : BurnEffect q s t := by
  have moved := moved_of_run q geom (fun m i _ _ => congrFun (congrFun handler m) i) program ok
  have none := noDelegate moved.accountSize
  exact
    { accountOwner := moved.accountOwner
      mintOwner := moved.mintOwner
      accountWritable := moved.accountWritable
      mintWritable := moved.mintWritable
      accountSize := moved.accountSize
      mintSize := moved.mintSize
      accountMint := moved.accountMint
      authority := moved.allowed.resolve_right fun d => none ⟨d.1, d.2.1⟩
      signed := moved.signed
      debit := moved.debit
      supply := moved.supply
      balance_after := moved.balance_after
      supply_after := moved.supply_after
      frame := moved.tight none }

end SignedBurnRequest
end LeanSVM.Verify.DslCpiMintBurn

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCpiMintBurn."
