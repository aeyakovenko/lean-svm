import LeanSVM.Verify.CallLinked
import LeanSVM.Verify.TransactionHandler
import LeanSVM.Verify.TransactionStepCpi
import LeanSVM.Verify.Token2022Transfer
import LeanSVM.Verify.TransactionTransfer
import LeanSVM.Verify.DslLedgerExt

/-!
# `after` is a declared token transfer (`lean-svm#188`, `#206`)

`SplTransferCall.recorded` says which call a successful `spl.run` made: `TransferChecked` to the program in `tokProg`,
with the source, mint and destination, the authority as the only signer, and the amount and decimals.
`Handler.ran_transfer` says what a successful instruction of a handler with `after` = `spl.run` did to the chain.
-/
set_option autoImplicit false

namespace LeanSVM.Verify
open LeanSVM LeanSVM.Verify ConstructiveChainAuto HandlerContract TxForward TxCommitFrame
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.CallRecord LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.SplTokenSpecs
open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslMultiWrite

namespace CallRecord

/-- The data of `TransferChecked`. -/
def transferCheckedData (amount : UInt64) (decimals : UInt8) : List UInt8 :=
  (IxBytes.u8 12 (IxBytes.u64 amount (IxBytes.u8 decimals IxBytes.nil))).toBytes

theorem keeps_load (p off : UInt64) : KeepsCalls (loadU64 p off) := fun _ _ _ run => by
  cases run
  rfl

theorem keeps_inputAddr (p room : UInt64) : KeepsCalls (inputAddr p room) := fun _ _ _ run => by
  obtain ⟨-, same⟩ := inputAddr_inv run
  rw [same]

theorem keeps_store (p off v : UInt64) : KeepsCalls (storeU64 p off v) := fun _ _ _ run => by
  cases run
  rfl

theorem keeps_store32 (p off : UInt64) (v : UInt32) : KeepsCalls (storeU32 p off v) := fun _ _ _ run => by
  cases run
  rfl

theorem keeps_store8 (p off : UInt64) (v : UInt8) : KeepsCalls (storeU8 p off v) := fun _ _ _ run => by
  cases run
  rfl

theorem keeps_meta (p : Ptr) (a : AccountView) (w g : UInt8) : KeepsCalls (CPI.writeMeta p a w g) :=
  fun _ _ _ run => by
    cases (writeMeta_ok run).2
    rfl

theorem keeps_info (p : Ptr) (a : AccountView) : KeepsCalls (CPI.writeAccountInfo p a) := fun _ _ _ run => by
  unfold CPI.writeAccountInfo AccountView.dataLen rawLoadU64 rawLoadU8 storeU64 rawStoreU64 storeU8 rawStoreU8 at run
  cases run
  rfl

/-- A call that `defaultCpiHandler` let succeed is not to Token-2022: that handler knows System and SPL Token. -/
private theorem default_program {call : CpiCallArgs} {u t : SvmState} (step : CpiStep call 0 u t)
    (handler : u.cpiHandler = defaultCpiHandler) :
    memReadBytes u.mem (call.inv u).progKeyPtr 32 ≠ pubkeyToBytes splToken2022ProgId := by
  intro same
  rw [memReadBytes_32_eq_pubkeyToBytes_mem] at same
  have key := pubkeyToBytes_injective same
  obtain ⟨-, -, -, proposed, accepted, -⟩ := sysInvokeSignedC_ok0_elim _ _ _ _ _ u t step
  have done : (defaultCpiHandler u.mem (call.inv u)).1 = 0 := by
    rw [← handler]
    exact congrArg Prod.fst accepted
  have spl : ¬ isSplTokenV1Inv u.mem (call.inv u) := fun is => by
    have word := congrArg Pubkey.w0 key
    exact absurd (is.1.symm.trans word) (by decide)
  have nonzero : ¬ (memReadU64 u.mem (call.inv u).progKeyPtr ||| memReadU64 u.mem ((call.inv u).progKeyPtr + 8) |||
      memReadU64 u.mem ((call.inv u).progKeyPtr + 16) |||
      memReadU64 u.mem ((call.inv u).progKeyPtr + 24)) = 0 := fun zero => by
    have word := congrArg Pubkey.w0 key
    have all := (UInt64.or_eq_zero_iff ..).mp zero
    have first := (UInt64.or_eq_zero_iff ..).mp ((UInt64.or_eq_zero_iff ..).mp all.1).1
    exact absurd (first.1.symm.trans word) (by decide)
  have v : (memReadU64 u.mem (call.inv u).progKeyPtr == 0x93a165d7e1f6dd06) = false := by
    have word := congrArg Pubkey.w0 key
    change memReadU64 u.mem (call.inv u).progKeyPtr = splToken2022ProgId.w0 at word
    rw [word]
    decide
  revert done
  unfold defaultCpiHandler
  split
  · intro no
    cases no
  · simp only [beq_iff_eq, nonzero, v, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    intro no
    cases no

/-- The body that the signed and the unsigned transfer share makes one call, whatever it was given. -/
theorem one_transferChecked (tokProg : AccountView) (accs : Ptr) (amount : UInt64) (decimals : UInt8)
    (signers : Ptr) : MakesOneCall (mirrorExecTransferChecked tokProg accs amount decimals signers) := by
  refine (keeps_load _ _).then fun _ => (keeps_inputAddr _ _).then fun source =>
    (keeps_load _ _).then fun _ => (keeps_inputAddr _ _).then fun mint =>
    (keeps_load _ _).then fun _ => (keeps_inputAddr _ _).then fun dest =>
    (keeps_load _ _).then fun _ => (keeps_inputAddr _ _).then fun authority => (keeps_stackAlloc _).then fun buf => ?_
  refine (keeps_store8 _ _ _).then fun _ => (keeps_store _ _ _).then fun _ => (keeps_store8 _ _ _).then fun _ => ?_
  refine (keeps_meta _ _ _ _).then fun _ => (keeps_meta _ _ _ _).then fun _ => (keeps_meta _ _ _ _).then fun _ =>
    (keeps_meta _ _ _ _).then fun _ => ?_
  refine (keeps_info _ _).then fun _ => (keeps_info _ _).then fun _ => (keeps_info _ _).then fun _ =>
    (keeps_info _ _).then fun _ => (keeps_writeInstruction _ _ _ _ _ _).then fun _ => ?_
  intro s _ t run
  exact ⟨_, cpiCalls_of_step (call := ⟨buf, buf + 104, 4, signers, if signers == 0 then 0 else 1⟩)
    (cpi_require_rc0_elim (err := id) run)⟩

/-- The record of that body, run with the four accounts at `accs` and the stack pointer below them. -/
theorem transferChecked_record {tokProg source mint dest authority : AccountView} {accs signers : Ptr}
    {amount : UInt64} {decimals : UInt8} {s t : SvmState}
    (windows : ∀ a ∈ [tokProg, source, mint, dest, authority], AccWindow a)
    (low : 344 ≤ s.stackSp.toNat) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h0 : s.readU64 accs = source) (h1 : s.readU64 (accs + 8) = mint) (h2 : s.readU64 (accs + 16) = dest)
    (h3 : s.readU64 (accs + 24) = authority)
    (run : mirrorExecTransferChecked tokProg accs amount decimals signers s = .ok () t) :
    ∃ made : CpiCall, t.cpiCalls = s.cpiCalls ++ [made] ∧ made.Is (accKey s tokProg)
      [(accKey s source, true, false), (accKey s mint, false, false), (accKey s dest, true, false),
        (accKey s authority, false, true)] (transferCheckedData amount decimals) ∧
      (s.cpiHandler = defaultCpiHandler → made.program ≠ pubkeyToBytes splToken2022ProgId) ∧
      Wired s t tokProg [(source, 1, 0), (mint, 0, 0), (dest, 1, 0), (authority, 0, 1)]
        [source, mint, dest, authority] := by
  have stackLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  unfold mirrorExecTransferChecked at run
  obtain ⟨source', s1, l0, run⟩ := (bind_ok_iff ..).mp run
  cases l0
  obtain ⟨_, _, c0, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨checked0, kept0⟩ := inputAddr_inv c0
  rw [checked0, kept0] at run
  obtain ⟨mint', s2, l1, run⟩ := (bind_ok_iff ..).mp run
  cases l1
  obtain ⟨_, _, c1, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨checked1, kept1⟩ := inputAddr_inv c1
  rw [checked1, kept1] at run
  obtain ⟨dest', s3, l2, run⟩ := (bind_ok_iff ..).mp run
  cases l2
  obtain ⟨_, _, c2, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨checked2, kept2⟩ := inputAddr_inv c2
  rw [checked2, kept2] at run
  obtain ⟨authority', s4, l3, run⟩ := (bind_ok_iff ..).mp run
  cases l3
  obtain ⟨_, _, c3, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨checked3, kept3⟩ := inputAddr_inv c3
  rw [checked3, kept3] at run
  rw [show accs + 0 = accs from u64_add_0 _] at run
  rw [h0, h1, h2, h3] at run
  obtain ⟨buf, s5, alloc, run⟩ := (bind_ok_iff ..).mp run
  have h344 : (344 : UInt64).toNat = 344 := rfl
  obtain ⟨atBuf, -, rfl⟩ := SplTokenSpecs.stackAlloc_ok (n := 344) (by decide) (by omega) alloc
  have bufNat : buf.toNat = s.stackSp.toNat - 344 := by
    rw [atBuf]
    exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
  have off (k : UInt64) (small : k.toNat ≤ 344) : (buf + k).toNat = buf.toNat + k.toNat :=
    u64_add_toNat_noWrap (by omega)
  have o40 : (buf + 40).toNat = buf.toNat + 40 := off 40 (by decide)
  have o104 : (buf + 104).toNat = buf.toNat + 104 := off 104 (by decide)
  have o328 : (buf + 328).toNat = buf.toNat + 328 := off 328 (by decide)
  let data := IxBytes.u8 12 (IxBytes.u64 amount (IxBytes.u8 decimals IxBytes.nil))
  have len : data.byteLen = 10 := rfl
  let start : SvmState := { s with stackSp := buf }
  obtain ⟨u, same, bytes, kept, sp, handler, caller, trace, privileges, -, -, alloc', lens, -⟩ :=
    IxBytes.write_spec (buf + 328) 0 data (Pure.pure ()) start (by
      rw [u64_add_0, o328, len]
      omega) (by
      rw [len]
      decide)
  rw [u64_add_0, len] at bytes kept
  rw [o328] at kept
  let L : CpiBufLayout := ⟨buf, buf + 40, buf + 104,
    [(source, 1, 0), (mint, 0, 0), (dest, 1, 0), (authority, 0, 1)], [source, mint, dest, authority],
    signers, if signers == 0 then 0 else 1⟩
  have split : ∃ v, marshalLayout .metasFirst L tokProg ⟨buf + 328, 10⟩ u = .ok () v ∧
      CpiStep L.call 0 v t := by
    have eq : (marshalLayout .metasFirst L tokProg ⟨buf + 328, 10⟩ >>= fun _ =>
        sysInvokeSignedC buf (buf + 104) 4 signers (if signers == 0 then 0 else 1) >>= fun rc =>
          SolanaM.require (rc == 0) rc) u = .ok () t := by
      have written : data.emit (buf + 328) 0 (Pure.pure ()) start = .ok () u := same
      cases written
      have a1 : buf + 40 + 16 = buf + 56 := by
        rw [u64_add_assoc]
        rfl
      have a2 : buf + 40 + 32 = buf + 72 := by
        rw [u64_add_assoc]
        rfl
      have a3 : buf + 40 + 48 = buf + 88 := by
        rw [u64_add_assoc]
        rfl
      have b1 : buf + 56 + 16 = buf + 72 := by
        rw [u64_add_assoc]
        rfl
      have b2 : buf + 72 + 16 = buf + 88 := by
        rw [u64_add_assoc]
        rfl
      have c1 : buf + 104 + 56 = buf + 160 := by
        rw [u64_add_assoc]
        rfl
      have c2 : buf + 104 + 112 = buf + 216 := by
        rw [u64_add_assoc]
        rfl
      have c3 : buf + 104 + 168 = buf + 272 := by
        rw [u64_add_assoc]
        rfl
      have d1 : buf + 160 + 56 = buf + 216 := by
        rw [u64_add_assoc]
        rfl
      have d2 : buf + 216 + 56 = buf + 272 := by
        rw [u64_add_assoc]
        rfl
      simp only [marshalLayout, writeMetasList, writeInfosList, L, a1, b1, b2, c1, d1, d2, bind_assoc, pure_bind]
      simp only [a1, a2, a3, c1, c2, c3] at run
      exact run
    obtain ⟨_, v, write, rest⟩ := (bind_ok_iff ..).mp eq
    exact ⟨v, write, cpi_require_rc0_elim (err := id) rest⟩
  obtain ⟨v, write, step⟩ := split
  have fit : L.Fits buf (buf + 328) := by
    have e1 : L.ixPtr = buf := rfl
    have e2 : L.metasPtr = buf + 40 := rfl
    have e3 : L.infosPtr = buf + 104 := rfl
    have n4 : L.entries.length = 4 := rfl
    have m4 : L.views.length = 4 := rfl
    constructor
    all_goals
      simp only [e1, e2, e3, n4, m4, o40, o104, o328]
      omega
  have uAbove (x : Ptr) (hx : STACK_MEM_HI.toNat ≤ x.toNat) : u.mem x = s.mem x :=
    kept x (Or.inr (by omega))
  have scratch : CpiScratchFrame buf (buf + 328) { u with stackSp := buf + 328 } u :=
    ⟨sp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, rfl⟩
  have window (a : AccountView) (member : a ∈ [tokProg, source, mint, dest, authority]) := windows a member
  have live (a : AccountView) (member : a ∈ [tokProg, source, mint, dest, authority]) :
      (buf + 328).toNat ≤ a.toNat ∧ a.toNat + 40 ≤ 2 ^ 64 := by
    have := window a member
    omega
  have step' : CpiStep L.call 0 v t := step
  have sent : memReadBytes v.mem (buf + 328) 10 = data.toBytes := by
    have frame := (marshalLayout_spec fit scratch (Nat.le_refl _) (fun a member => window a
      (List.mem_cons_of_mem _ member)) write).2
    refine Eq.trans (memReadBytes_congr_ext (by omega) fun i hi => ?_) bytes
    have at_ : (buf + 328 + UInt64.ofNat i).toNat = (buf + 328).toNat + i := by
      rw [u64_add_ofNat_toNat_noWrap (by omega)]
    exact frame.outside _ (Or.inr (by
      change (buf + 328).toNat ≤ _
      omega))
  have program := window tokProg List.mem_cons_self
  have keyAt : (AccountView.keyPtr tokProg).toNat = tokProg.toNat + 8 := keyPtr_toNat_of_lt (by omega)
  obtain ⟨made, grown, is, wired⟩ := recorded_of_tables (data := data.toBytes) fit scratch (Nat.le_refl _)
    (fun a member => window a (List.mem_cons_of_mem _ member)) write step' sent (by
      change (buf + 328).toNat ≤ _ ∧ _
      omega) (fun e member => live e.1 (List.mem_cons_of_mem _ (by
      revert member
      simp only [L, List.mem_cons, List.not_mem_nil, or_false]
      rintro (rfl | rfl | rfl | rfl)
      all_goals simp)))
  have key (a : AccountView) (member : a ∈ [tokProg, source, mint, dest, authority]) :
      accKey { u with stackSp := buf + 328 } a = accKey s a := keyAbove_window (window a member) uAbove
  have wired : Wired s t tokProg [(source, 1, 0), (mint, 0, 0), (dest, 1, 0), (authority, 0, 1)]
      [source, mint, dest, authority] := by
    obtain ⟨s', u', call, ix, same_, rest, sp', wire, step⟩ := wired
    refine ⟨s', u', call, ix, fun x far => (same_ x far).trans (uAbove x far), ?_, fun top => sp' (by
      change (buf + 328).toNat ≤ _
      omega), wire, step⟩
    have written : data.emit (buf + 328) 0 (Pure.pure ()) start = .ok () u := same
    cases written
    exact rest
  refine ⟨made, ?_, ?_, ?_, wired⟩
  rotate_left 2
  · intro default
    have same_ : v.cpiHandler = defaultCpiHandler := by
      have frame := (marshalLayout_spec fit scratch (Nat.le_refl _) (fun a member => window a
        (List.mem_cons_of_mem _ member)) write).2
      have first : u.cpiHandler = s.cpiHandler := by
        have written : data.emit (buf + 328) 0 (Pure.pure ()) start = .ok () u := same
        cases written
        rfl
      exact frame.handler.trans (first.trans default)
    have one := grown.symm.trans (cpiCalls_of_step step')
    obtain ⟨-, last⟩ := List.append_inj' one rfl
    rw [List.singleton_inj.mp last]
    exact default_program step' same_
  · have old : u.cpiCalls = s.cpiCalls := by
      have written : data.emit (buf + 328) 0 (Pure.pure ()) start = .ok () u := same
      cases written
      rfl
    exact grown.trans (congrArg (· ++ [made]) old)
  have named : (L.entries.map fun e => (accKey { u with stackSp := buf + 328 } e.1, e.2.1 != 0, e.2.2 != 0)) =
      [(accKey s source, true, false), (accKey s mint, false, false), (accKey s dest, true, false),
        (accKey s authority, false, true)] := by
    change [(accKey _ source, true, false), (accKey _ mint, false, false), (accKey _ dest, true, false),
      (accKey _ authority, false, true)] = _
    rw [key source (by simp), key mint (by simp), key dest (by simp), key authority (by simp)]
  rw [named, key tokProg List.mem_cons_self] at is
  exact is

end CallRecord

namespace VerifiedCpiHandler.SplTransferCall

variable {ι α β : Type} {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- The call that a successful `spl.run` made: `TransferChecked` to the program in `tokProg`, the source and the
destination writable, the mint read-only, the authority as the only signer, the declared amount and decimals. -/
theorem recorded (spl : SplTransferCall ι α β) (b : TxSlotBundle c ms sg ix pid ms.length) (idx : ι → Fin ms.length)
    (full : ∀ i, b.nonDup (idx i) = true) {a : α} {r : β} {mid post : SvmState}
    (low : spl.auth.minStack ≤ mid.stackSp.toNat) (high : mid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : spl.run a r (Query.slotCursor b idx) mid = .ok () post) :
    ∃ made : CpiCall, post.cpiCalls = mid.cpiCalls ++ [made] ∧
      made.Is (accKey mid (b.slotPtr (idx spl.tokProg).val))
        [(accKey mid (b.slotPtr (idx spl.src).val), true, false),
          (accKey mid (b.slotPtr (idx spl.mint).val), false, false),
          (accKey mid (b.slotPtr (idx spl.dst).val), true, false),
          (accKey mid (b.slotPtr (idx spl.authAcct).val), false, true)]
        (transferCheckedData (spl.amount a r) (spl.decimals a)) ∧
      (mid.cpiHandler = defaultCpiHandler → made.program ≠ pubkeyToBytes splToken2022ProgId) ∧
      Wired mid post (b.slotPtr (idx spl.tokProg).val)
        [(b.slotPtr (idx spl.src).val, 1, 0), (b.slotPtr (idx spl.mint).val, 0, 0),
          (b.slotPtr (idx spl.dst).val, 1, 0), (b.slotPtr (idx spl.authAcct).val, 0, 1)]
        [b.slotPtr (idx spl.src).val, b.slotPtr (idx spl.mint).val, b.slotPtr (idx spl.dst).val,
          b.slotPtr (idx spl.authAcct).val] := by
  have sent := ((spl.run_ok_iff).mp run).2
  have above : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have at_ (i : ι) : ACC_MEM_LO.toNat ≤ (b.slotPtr (idx i).val).toNat ∧
      (b.slotPtr (idx i).val).toNat + 88 < 2 ^ 64 := by
    have info := b.slot_info (full i)
    exact ⟨info.1, by omega⟩
  have windows : ∀ v ∈ [b.slotPtr (idx spl.tokProg).val, b.slotPtr (idx spl.src).val, b.slotPtr (idx spl.mint).val,
      b.slotPtr (idx spl.dst).val, b.slotPtr (idx spl.authAcct).val], AccWindow v := by
    have window (i : ι) : AccWindow (b.slotPtr (idx i).val) := by
      have := at_ i
      exact ⟨Nat.le_trans above this.1, Nat.le_of_lt this.2⟩
    intro v member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    all_goals exact window _
  have keyOf {sA : SvmState} (after : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sA.mem x = mid.mem x) (i : ι) :
      accKey sA (b.slotPtr (idx i).val) = accKey mid (b.slotPtr (idx i).val) := by
    have := at_ i
    have at8 : (AccountView.keyPtr (b.slotPtr (idx i).val)).toNat = (b.slotPtr (idx i).val).toNat + 8 :=
      keyPtr_toNat_of_lt (by omega)
    exact readPubkey_eq_of_memEqRange (by omega) fun x hx => after x (by
      have := hx.1
      omega)
  have finish {sA : SvmState} {accs signers : Ptr} {made0 : CpiCall}
      (one : post.cpiCalls = mid.cpiCalls ++ [made0])
      (after : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → sA.mem x = mid.mem x)
      (stack : sA = { mid with mem := sA.mem, stackSp := sA.stackSp })
      (handler : sA.cpiHandler = mid.cpiHandler)
      (lo : 344 ≤ sA.stackSp.toNat) (hi : sA.stackSp.toNat ≤ STACK_MEM_HI.toNat)
      (h0 : sA.readU64 accs = b.slotPtr (idx spl.src).val)
      (h1 : sA.readU64 (accs + 8) = b.slotPtr (idx spl.mint).val)
      (h2 : sA.readU64 (accs + 16) = b.slotPtr (idx spl.dst).val)
      (h3 : sA.readU64 (accs + 24) = b.slotPtr (idx spl.authAcct).val)
      (exec : mirrorExecTransferChecked (b.slotPtr (idx spl.tokProg).val) accs (spl.amount a r) (spl.decimals a)
        signers sA = .ok () post) :
      ∃ made : CpiCall, post.cpiCalls = mid.cpiCalls ++ [made] ∧
        made.Is (accKey mid (b.slotPtr (idx spl.tokProg).val))
          [(accKey mid (b.slotPtr (idx spl.src).val), true, false),
            (accKey mid (b.slotPtr (idx spl.mint).val), false, false),
            (accKey mid (b.slotPtr (idx spl.dst).val), true, false),
            (accKey mid (b.slotPtr (idx spl.authAcct).val), false, true)]
          (transferCheckedData (spl.amount a r) (spl.decimals a)) ∧
        (mid.cpiHandler = defaultCpiHandler → made.program ≠ pubkeyToBytes splToken2022ProgId) ∧
        Wired mid post (b.slotPtr (idx spl.tokProg).val)
          [(b.slotPtr (idx spl.src).val, 1, 0), (b.slotPtr (idx spl.mint).val, 0, 0),
            (b.slotPtr (idx spl.dst).val, 1, 0), (b.slotPtr (idx spl.authAcct).val, 0, 1)]
          [b.slotPtr (idx spl.src).val, b.slotPtr (idx spl.mint).val, b.slotPtr (idx spl.dst).val,
            b.slotPtr (idx spl.authAcct).val] := by
    obtain ⟨made, grown, is, known, s, u, call, ix, same, rest, sp', wire, step⟩ :=
      transferChecked_record windows lo hi h0 h1 h2 h3 exec
    obtain ⟨old, -⟩ := List.append_inj' (one.symm.trans grown) rfl
    simp only [keyOf fun x far => after x (Nat.le_trans above far)] at is
    exact ⟨made, old ▸ grown, is, fun default => known (handler.trans default), s, u, call, ix,
      fun x far => (same x far).trans (after x far), by
      rw [stack] at rest
      exact rest, fun _ => sp' hi, wire, step⟩
  unfold SplTransferCall.send at sent
  cases auth : spl.auth with
  | signer k =>
    have authAcct : spl.authAcct = k := by
      unfold SplTransferCall.authAcct
      rw [auth]
      rfl
    simp only [auth] at sent
    rw [authAcct] at finish ⊢
    have need : 376 ≤ mid.stackSp.toNat := by
      rw [auth] at low
      exact low
    have one : ∃ made0, post.cpiCalls = mid.cpiCalls ++ [made0] := by
      have whole : MakesOneCall (CPI.tokenTransferChecked (b.slotPtr (idx spl.tokProg).val)
          (b.slotPtr (idx spl.src).val) (b.slotPtr (idx spl.mint).val) (b.slotPtr (idx spl.dst).val)
          (b.slotPtr (idx k).val) (spl.amount a r) (spl.decimals a)) := by
        have eq : CPI.tokenTransferChecked (b.slotPtr (idx spl.tokProg).val) (b.slotPtr (idx spl.src).val)
            (b.slotPtr (idx spl.mint).val) (b.slotPtr (idx spl.dst).val) (b.slotPtr (idx k).val)
            (spl.amount a r) (spl.decimals a) = (do
              let accs4 ← stackAlloc 32
              storeU64 accs4 0 (b.slotPtr (idx spl.src).val)
              storeU64 accs4 8 (b.slotPtr (idx spl.mint).val)
              storeU64 accs4 16 (b.slotPtr (idx spl.dst).val)
              storeU64 accs4 24 (b.slotPtr (idx k).val)
              mirrorExecTransferChecked (b.slotPtr (idx spl.tokProg).val) accs4 (spl.amount a r)
                (spl.decimals a) 0) := rfl
        rw [eq]
        exact (keeps_stackAlloc _).then fun _ => (keeps_store _ _ _).then fun _ => (keeps_store _ _ _).then fun _ =>
          (keeps_store _ _ _).then fun _ => (keeps_store _ _ _).then fun _ => one_transferChecked _ _ _ _ _
      exact whole _ _ _ sent
    obtain ⟨made0, one⟩ := one
    obtain ⟨accs, sA, sp, lo, hi, handler, -, -, spA, after, stack, h0, h1, h2, h3, exec⟩ :=
      Token2022Transfer.unsigned_prep_sA b need high sent
    exact finish one after stack handler (spA ▸ lo) (spA ▸ hi) h0 h1 h2 h3 exec
  | pda k tag seedAcct bump =>
    have authAcct : spl.authAcct = k := by
      unfold SplTransferCall.authAcct
      rw [auth]
      rfl
    simp only [auth] at sent
    rw [authAcct] at finish ⊢
    have need : 449 ≤ mid.stackSp.toNat := by
      rw [auth] at low
      exact low
    obtain ⟨accs, sA, sp, lo, hi, handler, -, -, -, spA, after, stack, h0, h1, h2, h3, -, exec⟩ :=
      Token2022Transfer.signed_prep_sA b need high sent
    have one : ∃ made0, post.cpiCalls = mid.cpiCalls ++ [made0] := by
      have whole : MakesOneCall (CPI.tokenTransferCheckedSigned (b.slotPtr (idx spl.tokProg).val)
          (b.slotPtr (idx spl.src).val) (b.slotPtr (idx spl.mint).val) (b.slotPtr (idx spl.dst).val)
          (b.slotPtr (idx k).val) (spl.amount a r) (spl.decimals a) tag
          (AccountView.keyPtr (b.slotPtr (idx seedAcct).val)) (bump a)) := by
        unfold CPI.tokenTransferCheckedSigned
        refine (keeps_stackAlloc _).then fun _ => ?_
        refine (keeps_store _ _ _).then fun _ => (keeps_store _ _ _).then fun _ => (keeps_store _ _ _).then fun _ =>
          (keeps_store _ _ _).then fun _ => (keeps_store32 _ _ _).then fun _ => (keeps_store8 _ _ _).then fun _ => ?_
        refine (keeps_store _ _ _).then fun _ => (keeps_store _ _ _).then fun _ => (keeps_store _ _ _).then fun _ =>
          (keeps_store _ _ _).then fun _ => (keeps_store _ _ _).then fun _ => (keeps_store _ _ _).then fun _ =>
          (keeps_store _ _ _).then fun _ => (keeps_store _ _ _).then fun _ => ?_
        intro s _ t run
        have mirror : mirrorExecTransferChecked (b.slotPtr (idx spl.tokProg).val) _ (spl.amount a r) (spl.decimals a)
            _ s = .ok () t := run
        exact one_transferChecked _ _ _ _ _ _ _ _ mirror
      exact whole _ _ _ sent
    obtain ⟨made0, one⟩ := one
    exact finish one after stack handler (spA ▸ lo) (spA ▸ hi) h0 h1 h2 h3 exec

private theorem lens_transferChecked (tokProg : AccountView) (accs : Ptr) (amount : UInt64) (decimals : UInt8)
    (signers : Ptr) : CallLinked.KeepsTables (mirrorExecTransferChecked tokProg accs amount decimals signers) := by
  unfold mirrorExecTransferChecked
  have info (p : Ptr) (a : AccountView) : CallLinked.KeepsTables (CPI.writeAccountInfo p a) := fun _ _ _ run => by
    cases run
    exact ⟨rfl, rfl⟩
  have meta_ (p : Ptr) (a : AccountView) (w g : UInt8) : CallLinked.KeepsTables (CPI.writeMeta p a w g) :=
    fun _ _ _ run => by
      cases (writeMeta_ok run).2
      exact ⟨rfl, rfl⟩
  have load (p off : UInt64) : CallLinked.KeepsTables (loadU64 p off) := fun _ _ _ run => by
    cases run
    exact ⟨rfl, rfl⟩
  have check (p room : UInt64) : CallLinked.KeepsTables (inputAddr p room) := fun _ _ _ run => by
    obtain ⟨-, same⟩ := inputAddr_inv run
    rw [same]
    exact ⟨rfl, rfl⟩
  exact .bind (load _ _) fun _ => .bind (check _ _) fun _ => .bind (load _ _) fun _ => .bind (check _ _) fun _ =>
    .bind (load _ _) fun _ => .bind (check _ _) fun _ => .bind (load _ _) fun _ => .bind (check _ _) fun _ =>
    .bind (.stack _) fun _ => .bind (.store8 _ _ _) fun _ => .bind (.store64 _ _ _) fun _ =>
    .bind (.store8 _ _ _) fun _ => .bind (meta_ _ _ _ _) fun _ => .bind (meta_ _ _ _ _) fun _ =>
    .bind (meta_ _ _ _ _) fun _ => .bind (meta_ _ _ _ _) fun _ => .bind (info _ _) fun _ =>
    .bind (info _ _) fun _ => .bind (info _ _) fun _ => .bind (info _ _) fun _ =>
    .bind (.instruction _ _ _ _ _ _) fun _ => .call ⟨_, _, _, _, _⟩

/-- `TransferChecked` leaves the data lengths that the runtime holds for the accounts. -/
theorem lens_tokenTransferChecked {tokProg source mint dest authority : AccountView} {amount : UInt64}
    {decimals : UInt8} {s t : SvmState}
    (run : CPI.tokenTransferChecked tokProg source mint dest authority amount decimals s = .ok () t) :
    t.callerSlots = s.callerSlots := by
  have whole : CallLinked.KeepsTables (CPI.tokenTransferChecked tokProg source mint dest authority amount decimals) :=
      by
    have eq : CPI.tokenTransferChecked tokProg source mint dest authority amount decimals = (do
        let accs4 ← stackAlloc 32
        storeU64 accs4 0 source
        storeU64 accs4 8 mint
        storeU64 accs4 16 dest
        storeU64 accs4 24 authority
        mirrorExecTransferChecked tokProg accs4 amount decimals 0) := rfl
    rw [eq]
    exact .bind (.stack _) fun _ => .bind (.store64 _ _ _) fun _ => .bind (.store64 _ _ _) fun _ =>
      .bind (.store64 _ _ _) fun _ => .bind (.store64 _ _ _) fun _ => lens_transferChecked _ _ _ _ _
  exact (whole s () t run).2

/-- A transfer leaves the data lengths that the runtime holds for the accounts. -/
theorem lens_run (spl : SplTransferCall ι α β) {a : α} {r : β} {p : Query.Cursor ι} {s t : SvmState}
    (run : spl.run a r p s = .ok () t) : t.callerSlots = s.callerSlots := by
  have whole : CallLinked.KeepsTables (spl.send a r p) := by
    unfold SplTransferCall.send
    split
    · exact .bind (.stack _) fun _ => .bind (.store64 _ _ _) fun _ => .bind (.store64 _ _ _) fun _ =>
        .bind (.store64 _ _ _) fun _ => .bind (.store64 _ _ _) fun _ => lens_transferChecked _ _ _ _ _
    · exact .bind (.stack _) fun _ => .bind (.store64 _ _ _) fun _ => .bind (.store64 _ _ _) fun _ =>
        .bind (.store64 _ _ _) fun _ => .bind (.store64 _ _ _) fun _ => .bind (.store32 _ _ _) fun _ =>
        .bind (.store8 _ _ _) fun _ => .bind (.store64 _ _ _) fun _ => .bind (.store64 _ _ _) fun _ =>
        .bind (.store64 _ _ _) fun _ => .bind (.store64 _ _ _) fun _ => .bind (.store64 _ _ _) fun _ =>
        .bind (.store64 _ _ _) fun _ => .bind (.store64 _ _ _) fun _ => .bind (.store64 _ _ _) fun _ =>
        lens_transferChecked _ _ _ _ _
  exact (whole s () t ((spl.run_ok_iff).mp run).2).2

end VerifiedCpiHandler.SplTransferCall

/-- `Transferred` reads only the accounts. -/
private theorem transferred_congr {c c' c'' : Chain} {mint src dst auth : Pubkey} {amount : UInt64}
    (same : ∀ q, c'.accts q = c''.accts q) (moved : Transferred c c'' mint src dst auth amount) :
    Transferred c c' mint src dst auth amount := by
  have eq (q : Pubkey) : c'.acctOrEmpty q = c''.acctOrEmpty q := by
    unfold Chain.acctOrEmpty
    rw [same q]
  exact ⟨moved.source, moved.destination, moved.allowed, eq src ▸ moved.left, eq dst ▸ moved.arrived,
    eq src ▸ moved.sourceBytes, eq src ▸ moved.sourceByOwner, eq dst ▸ moved.destinationBytes,
    eq src ▸ eq dst ▸ moved.wrapped, eq dst ▸ moved.unwrapped⟩

namespace Handler

variable {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- What one successful instruction of a handler did whose `after` is the declared transfer `spl`, made only when
`when_` holds. With the transfer: the program is an accepted token program, and the one call is `TransferChecked`
with these accounts and signer. With SPL Token in the slot, the authority was allowed to, the tokens moved, and
apart from source and destination the accounts are as the writes leave them. Without it: no call, only the writes.
With Token-2022 nothing is said about any account; for that see `ran_transfer_token2022`. -/
theorem ran_transfer {k n : Nat} {len : UInt64} {α β : Type} (h : UInt64 → Handler k (Fin n) len α β)
    (safe : (h c.slot).toUpdateN.Safe) (bound : (h c.slot).toUpdateN.Bounded)
    {spl : SplTransferCall (Fin n) α β} {when_ : α → UInt64 → β → Bool}
    (declared : ∀ a slot new p, (h c.slot).after a slot new p = if when_ a slot new then spl.run a new p
      else Pure.pure ())
    {dupErr : UInt64} {calls : List CpiCall} (bounds : AgaveTxBounds c ms sg ix)
    (success : RanCalling (entry h getClockSlot dupErr) c ms sg ix pid c' calls)
    (distinct : spl.src ≠ spl.dst)
    (clean : ∀ i, (h c.slot).targets i ≠ spl.src ∧ (h c.slot).targets i ≠ spl.dst)
    (fits : n < 2 ^ 64 := by decide) :
    ∃ count : n ≤ ms.length,
      let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
      ∃ (v : α) (new : β), Saw x c ms sg ix pid ∧ (∀ p ∈ (h c.slot).specs, p.2.Sat x p.1) ∧
        (h c.slot).read.eval x = .ok v ∧ ((h c.slot).compute v c.slot).eval = .ok new ∧
        (∀ i j, i ≠ j → x.key ((h c.slot).targets i) ≠ x.key ((h c.slot).targets j)) ∧
        let writes := List.ofFn fun i => (x.key ((h c.slot).targets i), ((h c.slot).fields i v c.slot new).words)
        if when_ v c.slot new then
          spl.programs.allows (x.key spl.tokProg) = true ∧
          (∃ made, calls = [made] ∧ made.Is (x.key spl.tokProg)
            [(x.key spl.src, true, false), (x.key spl.mint, false, false), (x.key spl.dst, true, false),
              (x.key spl.authAcct, false, true)] (transferCheckedData (spl.amount v new) (spl.decimals v))) ∧
          (x.key spl.tokProg = splTokenProgId → spl.auth.AuthOk x sg v ∧
            Transferred c c' (x.key spl.mint) (x.key spl.src) (x.key spl.dst) (x.key spl.authAcct)
              (spl.amount v new) ∧
            WroteBut c c' pid writes [x.key spl.src, x.key spl.dst])
        else calls = [] ∧ WroteBut c c' pid writes [] := by
  obtain ⟨st, post, rest⟩ := success
  obtain ⟨count, v, new, b, before, done, saw, sat, read, computed, apart, at_, memory, low, _, silent, policy, _,
    caller, privileges, _, wrote, stepped, agree, slotKept, made, _, _, lens, _⟩ :=
    Handler.ran_with h safe bound bounds ⟨st, post, rfl, rest⟩ fits
  refine ⟨count, v, new, saw, sat, read, computed, apart, ?_⟩
  rw [declared] at stepped
  dsimp only
  split
  · next yes =>
    rw [ite_eq_left yes] at stepped
    let idx := prefixIndex n count
    have full : ∀ i, b.nonDup (idx i) = true := fun i => (at_ i).1
    have keys : ∀ i, b.key (idx i) = (trailingInputs c ms sg ix pid idx n).key i := fun i => (at_ i).2
    have inj : ∀ i j, idx i = idx j → i = j := fun i j same => Fin.ext (by
      have := congrArg Fin.val same
      exact this)
    have run : spl.run v new (Query.slotCursor b idx) before = .ok () done := stepped
    have minimum : spl.auth.minStack ≤ 449 := by
      unfold SplAuthKind.minStack
      split
      all_goals decide
    have room : 449 ≤ (STACK_MEM_HI - 40).toNat := by decide
    have enough : spl.auth.minStack ≤ before.stackSp.toNat := by
      rw [low]
      omega
    have high : before.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
      rw [low]
      decide
    have outside (i : Fin n) (free : ∀ j, (h c.slot).targets j ≠ i) :
        idx i ∉ slotsListN k fun j => idx ((h c.slot).targets j) := fun member => by
      obtain ⟨j, same⟩ := (DslLedgerExt.mem_slotsListN_iff ..).mp member
      exact free j (inj _ _ same)
    obtain ⟨allows, token⟩ := spl.transferred b idx full policy memory enough high caller privileges lens
      (outside _ fun j => (clean j).1) (outside _ fun j => (clean j).2) (fun same => distinct (inj _ _ same)) run
      (final := done) (fun _ _ => rfl)
    obtain ⟨call, grown, is, -⟩ := spl.recorded b idx full enough high run
    have header (i : Fin n) : accKey before (b.slotPtr (idx i).val) = (trailingInputs c ms sg ix pid idx n).key i :=
      (b.slot_hdr_info_of_unchanged (full i) (b.hdr_unchanged_of_inDirtyDataSlots memory (full i))).1.trans (keys i)
    simp only [keys] at allows token
    simp only [header] at is
    refine ⟨allows, ⟨call, by
      rw [made, grown, silent]
      rfl, is⟩, fun tokenKey => ?_⟩
    obtain ⟨auth, moved, rest⟩ := token tokenKey
    refine ⟨auth, transferred_congr agree moved, WroteBut.of_agree wrote (fun q free => ?_) slotKept⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at free
    exact (agree q).trans (rest q free.1 free.2)
  · next no =>
    rw [ite_eq_right no] at stepped
    cases stepped
    exact ⟨by rw [made, silent], WroteBut.of_agree wrote (fun q _ => agree q) slotKept⟩

/-- `ran_transfer` for a run with `defaultCpiHandler`, as `executeChainTxn` does it: a transfer that succeeded went
to SPL Token, whatever programs the handler accepts, because that handler does not know Token-2022. -/
theorem ran_transfer_classic {k n : Nat} {len : UInt64} {α β : Type} (h : UInt64 → Handler k (Fin n) len α β)
    (safe : (h c.slot).toUpdateN.Safe) (bound : (h c.slot).toUpdateN.Bounded)
    {spl : SplTransferCall (Fin n) α β} {when_ : α → UInt64 → β → Bool}
    (declared : ∀ a slot new p, (h c.slot).after a slot new p = if when_ a slot new then spl.run a new p
      else Pure.pure ())
    {dupErr : UInt64} {calls : List CpiCall} (bounds : AgaveTxBounds c ms sg ix)
    (success : RanWith defaultCpiHandler (entry h getClockSlot dupErr) c ms sg ix pid c' calls)
    (distinct : spl.src ≠ spl.dst)
    (clean : ∀ i, (h c.slot).targets i ≠ spl.src ∧ (h c.slot).targets i ≠ spl.dst)
    (fits : n < 2 ^ 64 := by decide) :
    ∃ count : n ≤ ms.length,
      let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
      ∃ (v : α) (new : β), Saw x c ms sg ix pid ∧ (∀ p ∈ (h c.slot).specs, p.2.Sat x p.1) ∧
        (h c.slot).read.eval x = .ok v ∧ ((h c.slot).compute v c.slot).eval = .ok new ∧
        (∀ i j, i ≠ j → x.key ((h c.slot).targets i) ≠ x.key ((h c.slot).targets j)) ∧
        let writes := List.ofFn fun i => (x.key ((h c.slot).targets i), ((h c.slot).fields i v c.slot new).words)
        if when_ v c.slot new then
          x.key spl.tokProg = splTokenProgId ∧
          (∃ made, calls = [made] ∧ made.Is splTokenProgId
            [(x.key spl.src, true, false), (x.key spl.mint, false, false), (x.key spl.dst, true, false),
              (x.key spl.authAcct, false, true)] (transferCheckedData (spl.amount v new) (spl.decimals v))) ∧
          spl.auth.AuthOk x sg v ∧
          Transferred c c' (x.key spl.mint) (x.key spl.src) (x.key spl.dst) (x.key spl.authAcct)
            (spl.amount v new) ∧
          WroteBut c c' pid writes [x.key spl.src, x.key spl.dst]
        else calls = [] ∧ WroteBut c c' pid writes []  := by
  obtain ⟨count, v, new, saw, sat, read, computed, apart, did⟩ :=
    ran_transfer h safe bound declared bounds success.ranCalling distinct clean fits
  refine ⟨count, v, new, saw, sat, read, computed, apart, ?_⟩
  dsimp only at did ⊢
  split
  · next yes =>
    rw [ite_eq_left yes] at did
    obtain ⟨allowed, ⟨made, one, is⟩, token⟩ := did
    obtain ⟨_, v', new', b, before, done, _, _, read', computed', _, at_, _, low, _, silent, _, _, _, _, _, _,
      stepped, _, _, sent, handler, -⟩ := Handler.ran_with h safe bound bounds success fits
    have value : v' = v := Except.ok.inj (read'.symm.trans read)
    subst value
    have result : new' = new := Except.ok.inj (computed'.symm.trans computed)
    subst result
    rw [declared, ite_eq_left yes] at stepped
    have run : spl.run v' new' (Query.slotCursor b (prefixIndex n count)) before = .ok () done := stepped
    have minimum : spl.auth.minStack ≤ before.stackSp.toNat := by
      rw [low]
      have : 450 ≤ (STACK_MEM_HI - 40).toNat := by decide
      have : spl.auth.minStack ≤ 449 := by
        unfold SplAuthKind.minStack
        split
        all_goals decide
      omega
    have high : before.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
      rw [low]
      decide
    obtain ⟨other, grown, -, known, -⟩ := spl.recorded b _ (fun i => (at_ i).1) minimum high run
    have same : made = other := by
      rw [sent, grown, silent] at one
      exact (List.singleton_inj.mp one).symm
    have classic : (trailingInputs c ms sg ix pid (prefixIndex n count) n).key spl.tokProg = splTokenProgId := by
      cases programs : spl.programs with
      | classic =>
        rw [programs] at allowed
        exact beq_iff_eq.mp allowed
      | tokenOr2022 =>
        rw [programs] at allowed
        rcases Bool.or_eq_true_iff.mp allowed with v1 | v2
        · exact beq_iff_eq.mp v1
        · have program := is.1
          rw [same, beq_iff_eq.mp v2] at program
          exact absurd program (known handler)
    obtain ⟨auth, moved, wrote⟩ := token classic
    exact ⟨classic, ⟨made, one, classic ▸ is⟩, auth, moved, wrote⟩
  · next no =>
    rw [ite_eq_right no] at did
    exact did

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.Handler."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.VerifiedCpiHandler.SplTransferCall."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CallRecord."

end Handler
end LeanSVM.Verify
