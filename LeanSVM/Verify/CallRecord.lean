import LeanSVM.Verify.DslBoundCpiExt
import LeanSVM.Verify.Transaction

/-!
# LeanSVM.Verify.CallRecord

What a program can prove about one call it made (`sol_invoke_signed_c`), from the fact that the call succeeded:

* `call_recorded`: the record `SvmState.cpiCalls` got exactly one more entry, and that entry has the program, the
  accounts with their flags, and the data that the program asked for (`CpiCall.Is`).
* `call_keeps`: memory outside the fields of the passed accounts is as before the call.

Both are about `invokeBoundExt`, signed or not. Other forms of the first one:

* `call_of_after`: for a DSL handler whose `after` is `BoundCpiSpecExt.toAfter`, with the accounts named by the
  addresses that the instruction gave.
* `recorded_of_tables`: for code that writes the tables of a call at addresses of its own choice and then makes the
  call. `recorded_of_step` is for any other code.

Not said here: what the called program did to the accounts it was given. For that see `CpiPolicyNested`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.CallRecord

open LeanSVM LeanSVM.Verify LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.DslBoundCpiExt
open LeanSVM.Verify.DslCpiBind LeanSVM.Verify.DslCpiEffect LeanSVM.Verify.MathSpecs

/-! ### The record grows by one -/

/-- A successful call adds one entry to the record: what memory held when the call was made and right after it. -/
theorem cpiCalls_of_step {call : CpiCallArgs} {u t : SvmState} (step : CpiStep call 0 u t) :
    t.cpiCalls = u.cpiCalls ++ [cpiCallOf u.mem t.mem (call.inv u)] := by
  unfold CpiStep sysInvokeSignedC at step
  split at step
  · cases step
  dsimp only at step
  split at step
  · cases step
  split at step
  · cases step
  split at step
  · cases step
  split at step
  · cases step
  split at step
  · cases step
  split at step
  · cases step
  cases step
  rfl

/-- Writing words to memory, as a DSL handler does before its call, leaves the record alone. -/
theorem writeWords_cpiCalls (p : Ptr) (s : SvmState) (ws : HandlerContract.Contract.Words) :
    (HandlerContract.Contract.writeWords p s ws).cpiCalls = s.cpiCalls := by
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih => exact ih _

/-- `m` makes no call. -/
def KeepsCalls {α : Type} (m : SolanaM α) : Prop := ∀ s v t, m s = .ok v t → t.cpiCalls = s.cpiCalls

/-- `m` makes exactly one call. -/
def MakesOneCall {α : Type} (m : SolanaM α) : Prop := ∀ s v t, m s = .ok v t → ∃ c, t.cpiCalls = s.cpiCalls ++ [c]

theorem KeepsCalls.pure {α : Type} (a : α) : KeepsCalls (Pure.pure a : SolanaM α) := fun _ _ _ run => by
  cases run
  rfl

theorem KeepsCalls.bind {α β : Type} {m : SolanaM α} {k : α → SolanaM β} (hm : KeepsCalls m)
    (hk : ∀ a, KeepsCalls (k a)) : KeepsCalls (m >>= k) := fun _ _ _ run => by
  obtain ⟨a, _, first, rest⟩ := (bind_ok_iff ..).mp run
  exact (hk a _ _ _ rest).trans (hm _ _ _ first)

theorem KeepsCalls.then {α β : Type} {m : SolanaM α} {k : α → SolanaM β} (hm : KeepsCalls m)
    (hk : ∀ a, MakesOneCall (k a)) : MakesOneCall (m >>= k) := fun _ _ _ run => by
  obtain ⟨a, _, first, rest⟩ := (bind_ok_iff ..).mp run
  obtain ⟨c, grown⟩ := hk a _ _ _ rest
  exact ⟨c, grown.trans (congrArg (· ++ [c]) (hm _ _ _ first))⟩

theorem keeps_stackAlloc (n : UInt64) : KeepsCalls (stackAlloc n) := fun _ _ _ run => by
  obtain ⟨_, rfl⟩ := (stackAlloc_ok_iff ..).mp run
  rfl

theorem keeps_writeMetasList (p : Ptr) (es : List MetaEntry) : KeepsCalls (writeMetasList p es) := by
  induction es generalizing p with
  | nil => exact .pure ()
  | cons e es ih =>
    exact .bind (fun _ _ _ run => by
      cases run
      rfl) fun _ => ih (p + 16)

theorem keeps_writeInfosList (p : Ptr) (views : List AccountView) : KeepsCalls (writeInfosList p views) := by
  induction views generalizing p with
  | nil => exact .pure ()
  | cons a views ih =>
    exact .bind (fun _ _ _ run => by
      cases run
      rfl) fun _ => ih (p + 56)

theorem keeps_writeInstruction (a b c d e f : UInt64) : KeepsCalls (CPI.writeInstruction a b c d e f) :=
  fun _ _ _ run => by
    cases run
    rfl

/-- Writing the tables of a call, in either order and at any addresses, makes no call. -/
theorem keeps_marshalLayout (order : CpiMarshalOrder) (L : CpiBufLayout) (program : AccountView) (ix : ByteSlice) :
    KeepsCalls (marshalLayout order L program ix) := by
  cases order with
  | metasFirst =>
    exact .bind (keeps_writeMetasList _ _) fun _ => .bind (keeps_writeInfosList _ _) fun _ =>
      keeps_writeInstruction _ _ _ _ _ _
  | infosFirst =>
    exact .bind (keeps_writeInfosList _ _) fun _ => .bind (keeps_writeMetasList _ _) fun _ =>
      keeps_writeInstruction _ _ _ _ _ _

theorem one_invokeSigned (reserve : UInt64) (program : AccountView) (ix : ByteSlice) (entries : List MetaEntry)
    (views : List AccountView) (groups count : Ptr) :
    MakesOneCall (invokeSigned reserve program ix entries views groups count) := by
  refine (keeps_stackAlloc _).then fun buf => KeepsCalls.then (.bind (keeps_writeInfosList _ _) fun _ =>
    .bind (keeps_writeMetasList _ _) fun _ => keeps_writeInstruction _ _ _ _ _ _) fun _ => fun s _ t run => ?_
  exact ⟨_, cpiCalls_of_step (call := callArgs buf entries views groups count) (cpi_require_rc0_elim (err := id) run)⟩

theorem one_emit (ix : IxBytes) (buf off : UInt64) {done : SolanaM Unit} (one : MakesOneCall done) :
    MakesOneCall (ix.emit buf off done) := by
  rw [ix.valid]
  induction ix.atoms generalizing off with
  | nil => exact one
  | cons x xs ih =>
    unfold writeIxAtoms
    refine KeepsCalls.then ?_ fun _ => ih _
    intro _ _ _ run
    cases x
    all_goals
      cases run
      rfl

theorem keeps_pdaWrite {ι : Type} (pda : PdaSpecN ι) (p : Query.Cursor ι) : KeepsCalls (pda.write p) := by
  unfold PdaSpecN.write
  split
  all_goals
    refine .bind (keeps_stackAlloc _) fun _ => fun _ _ _ run => ?_
    cases run
    rfl

theorem one_invokeBoundExt {ι : Type} (target : TargetKey ι) (reserve ixReserve : UInt64) (program : AccountView)
    (ix : IxBytes) (entries : BoundEntries ι) (signer : Option (PdaSpecN ι)) (p : Query.Cursor ι) (err : UInt64) :
    MakesOneCall (invokeBoundExt target reserve ixReserve program ix entries signer p err) := by
  have body (ixBuf groups count : UInt64) := invokeBody_eq_invokeSigned reserve program ixBuf ix.len entries
    groups count p ▸ one_invokeSigned reserve program ⟨ixBuf, ix.len⟩ (toMetaEntries p entries.list)
      (toAccountViews p entries.list) groups count
  refine KeepsCalls.then (fun _ _ _ run => ?_) fun _ => (keeps_stackAlloc _).then fun ixBuf => one_emit _ _ _ ?_
  · rw [((requireProgTarget_ok_iff ..).mp run).1]
  · cases signer with
    | none => exact body ixBuf 0 0
    | some pda => exact (keeps_pdaWrite pda p).then fun groups => body ixBuf groups 1

/-! ### What the new entry says -/

theorem metas_named {s u : SvmState} (above : ∀ x, s.stackSp.toNat ≤ x.toNat → u.mem x = s.mem x)
    (entries : List MetaEntry) (live : ∀ e ∈ entries, s.stackSp.toNat ≤ e.1.toNat ∧ e.1.toNat + 40 ≤ 2 ^ 64) :
    (expectedCpiMetasList entries).map (fun m => (memReadBytes u.mem m.pubkeyPtr 32, m.isWritable, m.isSigner)) =
      entries.map fun e => (pubkeyToBytes (accKey s e.1), e.2.1 != 0, e.2.2 != 0) := by
  induction entries with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨a, w, g⟩ := e
    have here := live _ List.mem_cons_self
    dsimp only at here
    have at8 : (AccountView.keyPtr a).toNat = a.toNat + 8 := keyPtr_toNat_of_lt (by omega)
    refine congr (congrArg List.cons (congrArg (·, _) ?_)) (ih fun e member => live e (List.mem_cons_of_mem _ member))
    refine (memReadBytes_32_eq_pubkeyToBytes u (AccountView.keyPtr a)).trans (congrArg pubkeyToBytes ?_)
    exact readPubkey_eq_of_memEqRange (by omega) fun x hx => above x (by
      have := hx.1
      omega)

/-- For any code that wrote the tables of a call and then made it. `s` is the state before the tables were written,
    `u` the one in which the call was made: `wire` says that `u` holds the tables, wherever they are, and `sent` that
    it holds the data. The accounts and the program's address lie above the stack pointer of `s`. -/
theorem recorded_of_step {s u t : SvmState} {call : CpiCallArgs} {program : AccountView} {ix : ByteSlice}
    {entries : List MetaEntry} {views : List AccountView} {data : List UInt8}
    (wire : CpiInvokeSpec s u call program ix entries views) (step : CpiStep call 0 u t)
    (sent : memReadBytes u.mem ix.ptr ix.len.toNat = data)
    (liveProgram : s.stackSp.toNat ≤ program.keyPtr.toNat ∧ program.keyPtr.toNat + 32 ≤ 2 ^ 64)
    (live : ∀ e ∈ entries, s.stackSp.toNat ≤ e.1.toNat ∧ e.1.toNat + 40 ≤ 2 ^ 64) :
    ∃ made : CpiCall, t.cpiCalls = u.cpiCalls ++ [made] ∧
      made.Is (accKey s program) (entries.map fun e => (accKey s e.1, e.2.1 != 0, e.2.2 != 0)) data := by
  refine ⟨_, cpiCalls_of_step step, ?_, ?_, ?_⟩
  · change memReadBytes u.mem (call.inv u).progKeyPtr 32 = _
    rw [wire.programPtr]
    refine (memReadBytes_32_eq_pubkeyToBytes u _).trans (congrArg pubkeyToBytes ?_)
    exact readPubkey_eq_of_memEqRange liveProgram.2 fun x hx => wire.above x (Nat.le_trans liveProgram.1 hx.1)
  · change (decodeCpiMetas u.mem _ _).map _ = _
    rw [wire.metas, metas_named wire.above entries live, List.map_map]
    rfl
  · change memReadBytes u.mem (call.inv u).dataPtr (call.inv u).dataLen.toNat = data
    rw [wire.dataPtr, wire.dataLen]
    exact sent

/-- The same for tables written by `marshalLayout`: at any addresses and in either order, as long as the three tables
    lie in `[lo, hi)` and do not overlap (`fit`). `s₀` is a state before anything was written there, and `s` the one
    in which the writing starts, with the stack pointer at `lo`. The data may lie anywhere: `sent` says what is at
    `ix.ptr` when the call is made. -/
theorem recorded_of_tables {lo hi : Ptr} {s₀ s u t : SvmState} {order : CpiMarshalOrder} {L : CpiBufLayout}
    {program : AccountView} {ix : ByteSlice} {data : List UInt8} (fit : L.Fits lo hi)
    (scratch : CpiScratchFrame lo hi s₀ s) (below : hi.toNat ≤ s₀.stackSp.toNat)
    (windows : ∀ a ∈ L.views, AccWindow a) (write : marshalLayout order L program ix s = .ok () u)
    (step : CpiStep L.call 0 u t) (sent : memReadBytes u.mem ix.ptr ix.len.toNat = data)
    (liveProgram : s₀.stackSp.toNat ≤ program.keyPtr.toNat ∧ program.keyPtr.toNat + 32 ≤ 2 ^ 64)
    (live : ∀ e ∈ L.entries, s₀.stackSp.toNat ≤ e.1.toNat ∧ e.1.toNat + 40 ≤ 2 ^ 64) :
    ∃ made : CpiCall, t.cpiCalls = s.cpiCalls ++ [made] ∧
      made.Is (accKey s₀ program) (L.entries.map fun e => (accKey s₀ e.1, e.2.1 != 0, e.2.2 != 0)) data :=
  keeps_marshalLayout order L program ix _ _ _ write ▸
    recorded_of_step (marshalLayout_spec fit scratch below windows write).1 step sent liveProgram live

/-! ### What the call cannot have changed -/

theorem span_of_sub_lt {x p k : UInt64} (hNW : p.toNat + k.toNat ≤ 2 ^ 64) (h : x - p < k) :
    p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + k.toNat := by
  have hLt := UInt64.lt_iff_toNat_lt.mp h
  rw [UInt64.toNat_sub] at hLt
  have := x.toNat_lt
  have := p.toNat_lt
  omega

theorem info_of_mem {s : SvmState} {info : CpiAccountInfo} (p : Ptr) (views : List AccountView)
    (bound : p.toNat + 56 * views.length ≤ STACK_MEM_HI.toNat) (member : info ∈ expectedCpiInfosList s p views) :
    ∃ a ∈ views, info = expectedCpiInfo s info.infoPtr a ∧ p.toNat ≤ info.infoPtr.toNat ∧
      info.infoPtr.toNat + 56 ≤ p.toNat + 56 * views.length := by
  induction views generalizing p with
  | nil => contradiction
  | cons a rest ih =>
    simp only [List.length_cons, Nat.mul_succ] at bound ⊢
    have limit : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have h56 : (56 : UInt64).toNat = 56 := rfl
    rcases List.mem_cons.mp member with rfl | tail
    · refine ⟨a, List.mem_cons_self, rfl, ?_⟩
      dsimp only [expectedCpiInfo]
      omega
    · have addr : (p + 56).toNat = p.toNat + 56 := u64_add_toNat_noWrap (by omega)
      obtain ⟨b, hb, fields, lo, hi⟩ := ih (p + 56) (by omega) tail
      exact ⟨b, List.mem_cons_of_mem _ hb, fields, by omega, by omega⟩

/-- A callee writes only into the info array and behind the key of each passed account. -/
theorem unwritten {s u t : SvmState} {call : CpiCallArgs} {program : AccountView} {ix : ByteSlice}
    {entries : List MetaEntry} {views : List AccountView} (wire : CpiInvokeSpec s u call program ix entries views)
    (signed : SignedCpiCallSpec call u t)
    (span : ∀ a ∈ views, a.toNat + 88 + (s.readU64 (a + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    {x : Ptr} (offInfos : x.toNat < call.infosPtr.toNat ∨ call.infosPtr.toNat + 56 * views.length ≤ x.toNat)
    (offViews : ∀ a ∈ views, ∀ q, cpiMetaAllowsWrite u.mem (call.inv u) (expectedCpiInfo s q a) = true →
      x.toNat < a.toNat + 40 ∨ a.toNat + 88 +
        (s.readU64 (a + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat ≤ x.toNat) :
    t.mem x = u.mem x := by
  refine (signed.writeback x).trans (ite_eq_right fun hw => ?_)
  obtain ⟨info, hMem, hAllowed⟩ := List.any_eq_true.mp hw
  have hMem' := cpiActiveInfos_mem hMem
  rw [wire.infos] at hMem'
  obtain ⟨a, ha, hInfo, hLo, hHi⟩ := info_of_mem _ views wire.infosEnd hMem'
  have hSpan := span a ha
  have metaOk : cpiMetaAllowsWrite u.mem (call.inv u) info = true := by
    cases allows : cpiMetaAllowsWrite u.mem (call.inv u) info with
    | true => rfl
    | false =>
      unfold cpiAccountWritable cpiWriteWindowOf at hAllowed
      rw [allows] at hAllowed
      cases hAllowed
  have hOff := offViews a ha info.infoPtr (hInfo ▸ metaOk)
  have hEnd := wire.infosEnd
  have hStack : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have field {k : UInt64} (hk : k.toNat ≤ 88) : (a + k).toNat = a.toNat + k.toNat := u64_add_toNat_noWrap (by omega)
  have hLam : info.lamportsPtr = a + 72 := congrArg CpiAccountInfo.lamportsPtr hInfo
  have hOwn : info.ownerPtr = a + 40 := congrArg CpiAccountInfo.ownerPtr hInfo
  have hDat : info.dataPtr = a + 88 := congrArg CpiAccountInfo.dataPtr hInfo
  have hLen : info.dataLen = s.readU64 (a + ABI.accDataLenOffset) := congrArg CpiAccountInfo.dataLen hInfo
  have h40 := field (k := 40) (by decide)
  have h72 := field (k := 72) (by decide)
  have h80 := field (k := 80) (by decide)
  have h88 := field (k := 88) (by decide)
  have h16 : (info.infoPtr + 16).toNat = info.infoPtr.toNat + 16 :=
    u64_add_toNat_noWrap (by
      have : (16 : UInt64).toNat = 16 := rfl
      omega)
  have hLen80 : info.lamportsPtr + 8 = a + 80 := by
    rw [hLam, u64_add_assoc]
    rfl
  have hMax (n : UInt64) : (cpiWritebackDataLen info.dataLen n).toNat ≤
      (s.readU64 (a + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat := by
    have hSum : (info.dataLen + MAX_PERMITTED_DATA_INCREASE).toNat =
        info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat := u64_add_toNat_noWrap (by
      rw [hLen]
      omega)
    have := UInt64.le_iff_toNat_le.mp (cpiWritebackDataLen_le (newLen := n)
      (UInt64.le_iff_toNat_le.mpr (by omega : info.dataLen.toNat ≤ (info.dataLen + MAX_PERMITTED_DATA_INCREASE).toNat)))
    rw [hSum, hLen] at this
    rw [hLen]
    exact this
  unfold cpiAccountWritable cpiWriteWindowOf at hAllowed
  split at hAllowed
  · cases hAllowed
  · next w hEq =>
    split at hEq
    · cases hEq
    · cases hEq
      simp only [CpiWriteWindow.contains, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hAllowed
      have n8 : (8 : UInt64).toNat = 8 := rfl
      have n16 : (16 : UInt64).toNat = 16 := rfl
      have n32 : (32 : UInt64).toNat = 32 := rfl
      have n40 : (40 : UInt64).toNat = 40 := rfl
      have n72 : (72 : UInt64).toNat = 72 := rfl
      have n80 : (80 : UInt64).toNat = 80 := rfl
      have n88 : (88 : UInt64).toNat = 88 := rfl
      rcases hAllowed with ⟨_, h⟩ | ⟨_, ((h | h) | h) | h⟩
      · rw [hLam] at h
        have := span_of_sub_lt (by omega) h
        omega
      · rw [hOwn] at h
        have := span_of_sub_lt (by omega) h
        omega
      · have := span_of_sub_lt (by omega) h
        omega
      · rw [hLen80] at h
        have := span_of_sub_lt (by omega) h
        omega
      · rw [hDat] at h
        have hCap {p : Prop} [Decidable p] {n : UInt64} : (if p then cpiWritebackDataLen info.dataLen n else 0).toNat ≤
            (s.readU64 (a + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat := by
          split
          · exact hMax _
          · exact Nat.zero_le _
        have hIn := span_of_sub_lt (Nat.le_trans (Nat.add_le_add_left hCap _) (by omega)) h
        have := Nat.lt_of_lt_of_le hIn.2 (Nat.add_le_add_left hCap _)
        omega

variable {ι : Type} {target : TargetKey ι} {reserve ixReserve : UInt64} {s t : SvmState} {program : AccountView}
  {ix : IxBytes} {entries : BoundEntries ι} {signer : Option (PdaSpecN ι)} {p : Query.Cursor ι} {err : UInt64}

/-- Address `x` is in no field that the called program may write: for every passed account it lies in front of the
    owner field, or behind the data and the room for growth. An account's key is always such a place. -/
def OffAccounts (s : SvmState) (p : Query.Cursor ι) (entries : BoundEntries ι) (x : Ptr) : Prop :=
  ∀ e ∈ entries.list, x.toNat < (p.slot e.1).toNat + 40 ∨ (p.slot e.1).toNat + 88 +
    (s.readU64 (p.slot e.1 + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat ≤ x.toNat

/-- A call that succeeded had the wanted program in the program's place. -/
theorem program_wanted (run : invokeBoundExt target reserve ixReserve program ix entries signer p err s = .ok () t) :
    accKey s program = target.read s p := by
  unfold invokeBoundExt at run
  obtain ⟨⟨⟩, _, pin, _⟩ := (bind_ok_iff ..).mp run
  exact ((requireProgTarget_ok_iff ..).mp pin).2

/-- A call that succeeded added exactly one entry to the record: a call to the wanted program, with these accounts and
    flags in this order, and with these bytes as its data. `signer` may be a program-derived address or none. -/
theorem call_recorded (ixAligned : ((ixReserve + 7) &&& 0xfffffffffffffff8) = ixReserve)
    (ixFits : ix.byteLen ≤ ixReserve.toNat) (aligned : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve)
    (fits : 40 + 72 * entries.list.length ≤ reserve.toNat)
    (room : STACK_MEM_LO.toNat + ixReserve.toNat + (PdaSpecN.optReserve signer).toNat + reserve.toNat ≤
      s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (headers : ∀ e ∈ entries.list, ACC_MEM_LO.toNat ≤ (p.slot e.1).toNat ∧ (p.slot e.1).toNat + 88 ≤ 2 ^ 64)
    (liveProgram : s.stackSp.toNat ≤ program.keyPtr.toNat ∧ program.keyPtr.toNat + 32 ≤ 2 ^ 64)
    (run : invokeBoundExt target reserve ixReserve program ix entries signer p err s = .ok () t) :
    ∃ made : CpiCall, t.cpiCalls = s.cpiCalls ++ [made] ∧
      made.Is (target.read s p) (entries.list.map fun e => (accKey s (p.slot e.1), e.2)) ix.toBytes := by
  have low : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have top : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  obtain ⟨_, _, _, u, trace, sent, len, _, _, _, _, _, above⟩ :=
    invokeBoundExt_spec ixAligned ixFits aligned fits room headers liveProgram.1 liveProgram.2 run
  obtain ⟨c, grown⟩ := one_invokeBoundExt target reserve ixReserve program ix entries signer p err _ _ _ run
  have last := cpiCalls_of_step trace.signed.run
  obtain ⟨-, same⟩ := List.append_inj' (grown.symm.trans last) rfl
  refine ⟨c, grown, ?_⟩
  rw [List.cons.inj same |>.1]
  refine ⟨?_, ?_, ?_⟩
  · exact (memReadBytes_32_eq_pubkeyToBytes u _).trans (congrArg pubkeyToBytes trace.targetEq)
  · change (decodeCpiMetas u.mem _ _).map _ = _
    rw [trace.metasEq, metas_named above _ fun e member => ?_]
    · simp only [toMetaEntries, List.map_map]
      refine List.map_congr_left fun e _ => ?_
      obtain ⟨i, w, g⟩ := e
      cases w
      all_goals
        cases g
        all_goals rfl
    · obtain ⟨e', member', rfl⟩ := List.mem_map.mp member
      have := headers e' member'
      dsimp only
      omega
  · change memReadBytes u.mem _ _ = _
    rw [len, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    exact sent

/-- The state in which the tables are written: only the stack pointer and memory below the old one have changed. -/
theorem before_tables (ixAligned : ((ixReserve + 7) &&& 0xfffffffffffffff8) = ixReserve)
    (ixFits : ix.byteLen ≤ ixReserve.toNat)
    (room : STACK_MEM_LO.toNat + ixReserve.toNat + (PdaSpecN.optReserve signer).toNat + reserve.toNat ≤
      s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : invokeBoundExt target reserve ixReserve program ix entries signer p err s = .ok () t) :
    ∃ groups count w, invokeSigned reserve program ⟨s.stackSp - ixReserve, ix.len⟩ (toMetaEntries p entries.list)
        (toAccountViews p entries.list) groups count w = .ok () t ∧
      w.stackSp.toNat = s.stackSp.toNat - ixReserve.toNat - (PdaSpecN.optReserve signer).toNat ∧
      ∀ x, s.stackSp.toNat ≤ x.toNat → w.mem x = s.mem x := by
  have top : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have sp : (s.stackSp - ixReserve).toNat = s.stackSp.toNat - ixReserve.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
  unfold invokeBoundExt at run
  obtain ⟨⟨⟩, _, pin, rest⟩ := (bind_ok_iff ..).mp run
  obtain ⟨same, _⟩ := (requireProgTarget_ok_iff ..).mp pin
  rw [same] at rest
  simp only [Bind.bind, SolanaM.bind, stackAlloc_ok_ext _ ixReserve ixAligned] at rest
  obtain ⟨v, wrote, _, kept, vsp, _⟩ := IxBytes.write_spec (s.stackSp - ixReserve) 0 ix _
    { s with stackSp := s.stackSp - ixReserve } (by
      rw [u64_add_0]
      omega) (by
      change 0 + ix.byteLen < 2 ^ 64
      omega)
  have body := wrote.symm.trans rest
  have above (x : Ptr) (live : s.stackSp.toNat ≤ x.toNat) : v.mem x = s.mem x := kept x (Or.inr (by
    rw [u64_add_0]
    omega))
  have vsp' : v.stackSp.toNat = s.stackSp.toNat - ixReserve.toNat := (congrArg UInt64.toNat vsp).trans sp
  cases signer with
  | none =>
    exact ⟨0, 0, v, (congrFun (invokeBody_eq_invokeSigned ..) v).symm.trans body, vsp', above⟩
  | some pda =>
    simp only [PdaSpecN.optReserve] at room ⊢
    obtain ⟨groups, w, wrotePda, wsp, keptPda, _⟩ := pdaWrite_spec pda p v ⟨by omega, by omega⟩
    dsimp only [PdaSpecN.withOpt] at body
    simp only [Bind.bind, SolanaM.bind, wrotePda] at body
    refine ⟨groups, 1, w, (congrFun (invokeBody_eq_invokeSigned ..) w).symm.trans body, ?_, fun x live =>
      (keptPda x (by omega)).trans (above x live)⟩
    rw [wsp, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), vsp']

/-- What a successful call left alone: every byte above the stack pointer that is in no field of an account that it
    was passed writable. An account that is passed only read-only is left as it was, signer or not. -/
theorem call_keeps_readonly (ixAligned : ((ixReserve + 7) &&& 0xfffffffffffffff8) = ixReserve)
    (ixFits : ix.byteLen ≤ ixReserve.toNat) (aligned : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve)
    (fits : 40 + 72 * entries.list.length ≤ reserve.toNat)
    (room : STACK_MEM_LO.toNat + ixReserve.toNat + (PdaSpecN.optReserve signer).toNat + reserve.toNat ≤
      s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (headers : ∀ e ∈ entries.list, ACC_MEM_LO.toNat ≤ (p.slot e.1).toNat ∧ (p.slot e.1).toNat + 88 +
      (s.readU64 (p.slot e.1 + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (liveProgram : s.stackSp.toNat ≤ program.keyPtr.toNat ∧ program.keyPtr.toNat + 32 ≤ 2 ^ 64)
    (run : invokeBoundExt target reserve ixReserve program ix entries signer p err s = .ok () t)
    {x : Ptr} (live : s.stackSp.toNat ≤ x.toNat)
    (off : ∀ e ∈ entries.list, (∃ e' ∈ entries.list, e'.2.1 = true ∧ accKey s (p.slot e'.1) = accKey s (p.slot e.1)) →
      x.toNat < (p.slot e.1).toNat + 40 ∨ (p.slot e.1).toNat + 88 +
        (s.readU64 (p.slot e.1 + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat ≤ x.toNat) :
    t.mem x = s.mem x := by
  have low : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have top : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have count : (toAccountViews p entries.list).length = entries.list.length := List.length_map _
  have count' : (toMetaEntries p entries.list).length = entries.list.length := List.length_map _
  obtain ⟨groups, n, w, run, sp, above⟩ := before_tables ixAligned ixFits room run
  have base : (w.stackSp - reserve).toNat = w.stackSp.toNat - reserve.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
  obtain ⟨u, _, wire, signed, _⟩ := invokeSigned_spec aligned (by omega) ⟨by omega, by omega⟩ (by
    intro a member
    obtain ⟨e, listed, rfl⟩ := List.mem_map.mp member
    have := headers e listed
    omega) run
  have len (e) (member : e ∈ entries.list) : w.readU64 (p.slot e.1 + ABI.accDataLenOffset) =
      s.readU64 (p.slot e.1 + ABI.accDataLenOffset) := by
    have here := headers e member
    have at80 : (p.slot e.1 + ABI.accDataLenOffset).toNat = (p.slot e.1).toNat + 80 :=
      u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun x hx => above x (by
      have := hx.1
      omega)
  refine (unwritten wire signed ?_ (Or.inr ?_) ?_).trans ((wire.above x (by omega)).trans (above x live))
  · intro a member
    obtain ⟨e, listed, rfl⟩ := List.mem_map.mp member
    rw [len e listed]
    exact (headers e listed).2
  · dsimp only [callArgs]
    rw [add_ofNat_toNat_ext (by omega), base]
    omega
  · intro a member q allows
    obtain ⟨e, listed, rfl⟩ := List.mem_map.mp member
    rw [len e listed]
    refine off e listed ?_
    have keys (e' : ι × Bool × Bool) (member' : e' ∈ entries.list) :
        readPubkey u (AccountView.keyPtr (p.slot e'.1)) = accKey s (p.slot e'.1) := by
      have here := headers e' member'
      have size : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
      have at8 : (AccountView.keyPtr (p.slot e'.1)).toNat = (p.slot e'.1).toNat + 8 := keyPtr_toNat_of_lt (by omega)
      have same : memEqRange u.mem s.mem (AccountView.keyPtr (p.slot e'.1)) 32 := fun y hy => by
        have := hy.1
        have at32 : (32 : UInt64).toNat = 32 := rfl
        exact (wire.above y (by omega)).trans (above y (by omega))
      exact readPubkey_eq_of_memEqRange (by omega) same
    unfold cpiMetaAllowsWrite at allows
    split at allows
    · cases allows
    obtain ⟨m, listedMeta, both⟩ := List.any_eq_true.mp allows
    obtain ⟨writable, equal⟩ := Bool.and_eq_true_iff.mp both
    have named : ∀ es : List (ι × Bool × Bool), m ∈ expectedCpiMetasList (toMetaEntries p es) →
        ∃ e' ∈ es, m = expectedCpiMeta (p.slot e'.1) (if e'.2.1 then 1 else 0) (if e'.2.2 then 1 else 0) := by
      intro es
      induction es with
      | nil => exact fun none => nomatch none
      | cons head tail ih =>
        intro found
        rcases List.mem_cons.mp found with first | later
        · exact ⟨head, List.mem_cons_self, first⟩
        · obtain ⟨e', member', is⟩ := ih later
          exact ⟨e', List.mem_cons_of_mem _ member', is⟩
    obtain ⟨e', member', rfl⟩ := named _ (wire.metas ▸ listedMeta)
    refine ⟨e', member', ?_, ?_⟩
    · cases flag : e'.2.1 with
      | true => rfl
      | false =>
        rw [flag] at writable
        cases writable
    · have equalKeys := (memEq32_iff_readPubkey u _ _).mp equal
      exact (keys e' member').symm.trans (equalKeys.symm.trans (keys e listed))

/-- What a successful call left alone: every byte above the stack pointer that is in no field of a passed account. -/
theorem call_keeps (ixAligned : ((ixReserve + 7) &&& 0xfffffffffffffff8) = ixReserve)
    (ixFits : ix.byteLen ≤ ixReserve.toNat) (aligned : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve)
    (fits : 40 + 72 * entries.list.length ≤ reserve.toNat)
    (room : STACK_MEM_LO.toNat + ixReserve.toNat + (PdaSpecN.optReserve signer).toNat + reserve.toNat ≤
      s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (headers : ∀ e ∈ entries.list, ACC_MEM_LO.toNat ≤ (p.slot e.1).toNat ∧ (p.slot e.1).toNat + 88 +
      (s.readU64 (p.slot e.1 + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (liveProgram : s.stackSp.toNat ≤ program.keyPtr.toNat ∧ program.keyPtr.toNat + 32 ≤ 2 ^ 64)
    (run : invokeBoundExt target reserve ixReserve program ix entries signer p err s = .ok () t)
    {x : Ptr} (live : s.stackSp.toNat ≤ x.toNat) (off : OffAccounts s p entries x) : t.mem x = s.mem x :=
  call_keeps_readonly ixAligned ixFits aligned fits room headers liveProgram run live fun e listed _ => off e listed

/-- The call of a DSL handler that ends in `spec.toAfter`, on the accounts of the instruction. `mid` is the state in
    which the handler makes its call: `same` says that so far it wrote only account data and stack, and `low` that it
    used 40 bytes of stack (the clock). The program, the accounts and the data of the recorded call are then the
    ones `spec` names, with the addresses that the instruction gave. -/
theorem call_of_after {α β : Type} {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ixd : ByteArray}
    {pid : Pubkey} {spec : BoundCpiSpecExt ι α β} {a : α} {slot : UInt64} {r : β}
    {b : TxSlotBundle c ms sg ixd pid ms.length} {idx : ι → Fin ms.length} {dirty : List (Fin ms.length)}
    {mid post : SvmState} (full : ∀ i, b.nonDup (idx i) = true)
    (ixAligned : ((spec.ixReserve + 7) &&& 0xfffffffffffffff8) = spec.ixReserve)
    (ixFits : (spec.data a slot r).byteLen ≤ spec.ixReserve.toNat)
    (aligned : ((spec.reserve + 7) &&& 0xfffffffffffffff8) = spec.reserve)
    (fits : 40 + 72 * (spec.entries a slot r).list.length ≤ spec.reserve.toNat)
    (room : STACK_MEM_LO.toNat + spec.ixReserve.toNat + (PdaSpecN.optReserve (spec.signer a slot r)).toNat +
      spec.reserve.toNat ≤ (STACK_MEM_HI - 40).toNat)
    (same : MemStackOr b.sPre mid (TxCommitFrame.dirtyData b dirty)) (low : mid.stackSp = STACK_MEM_HI - 40)
    (run : spec.toAfter a slot r (Query.slotCursor b idx) mid = .ok () post) :
    ∃ made : CpiCall, post.cpiCalls = mid.cpiCalls ++ [made] ∧
      made.Is (b.key (idx spec.progSlot)) ((spec.entries a slot r).list.map fun e => (b.key (idx e.1), e.2))
        (spec.data a slot r).toBytes := by
  have below : (STACK_MEM_HI - 40).toNat ≤ STACK_MEM_HI.toNat := by decide
  have above : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have key (i : ι) : accKey mid (b.slotPtr (idx i).val) = b.key (idx i) :=
    (b.slot_hdr_info_of_unchanged (full i) (b.hdr_unchanged_of_inDirtyDataSlots same (full i))).1
  have at_ (i : ι) : ACC_MEM_LO.toNat ≤ (b.slotPtr (idx i).val).toNat ∧
      (b.slotPtr (idx i).val).toNat + 88 < 2 ^ 64 := by
    have info := b.slot_info (full i)
    exact ⟨info.1, by omega⟩
  have program := at_ spec.progSlot
  have keyAt : (AccountView.keyPtr (b.slotPtr (idx spec.progSlot).val)).toNat =
      (b.slotPtr (idx spec.progSlot).val).toNat + 8 := keyPtr_toNat_of_lt (by omega)
  obtain ⟨made, grown, is⟩ := call_recorded (s := mid) ixAligned ixFits aligned fits (by
      rw [low]
      exact ⟨room, below⟩) (fun e _ => ⟨(at_ e.1).1, Nat.le_of_lt (at_ e.1).2⟩) (by
      change mid.stackSp.toNat ≤ (AccountView.keyPtr (b.slotPtr (idx spec.progSlot).val)).toNat ∧
        (AccountView.keyPtr (b.slotPtr (idx spec.progSlot).val)).toNat + 32 ≤ 2 ^ 64
      rw [low]
      omega) run
  refine ⟨made, grown, ?_⟩
  have named : ((spec.entries a slot r).list.map fun e => (accKey mid ((Query.slotCursor b idx).slot e.1), e.2)) =
      (spec.entries a slot r).list.map fun e => (b.key (idx e.1), e.2) :=
    List.map_congr_left fun e _ => congrArg (·, e.2) (key e.1)
  rw [← program_wanted run, named] at is
  exact key spec.progSlot ▸ is

end LeanSVM.Verify.CallRecord
