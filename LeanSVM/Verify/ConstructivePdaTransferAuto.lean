import LeanSVM.Verify.ConstructiveChainAuto
import LeanSVM.Verify.SplTransport
import LeanSVM.Verify.TypedTrail

/-! PDA-signed classic SPL Token transfers over `ConstructiveChainAuto.LocalTxSetup`: CPI metadata
preservation (`Keeps`), transport of `TransferInputsGeneral` across stack-only steps such as
`getClockSlot`, the `authority = source` / `authority = pda` builder `pdaTransferInputs`
with its step lemma `pdaTransfer_ok`, and `parseStrict{3..7}Trail` forward rules. -/

namespace LeanSVM.Verify.ConstructivePdaTransferAuto

open LeanSVM LeanSVM.Verify MathSpecs ConstructiveAuto ConstructiveChainAuto
  WireAuto.CpiBufAuto

/-! ### 1. CPI metadata preservation -/
/-- Only memory and the stack pointer moved, so every CPI metadata field is kept. -/
def PlainStep (s t : SvmState) : Prop := ∃ mem sp, t = { s with mem := mem, stackSp := sp }

/-- The CPI caller-slot tables are kept. Unlike `PlainStep` this also holds across a CPI. -/
def SlotsKept (s t : SvmState) : Prop :=
  t.callerSlotPrivileges = s.callerSlotPrivileges ∧ t.callerSlotOrigDataLens = s.callerSlotOrigDataLens

/-- Every successful run of `m` relates its pre-state and post-state by `R`. -/
def Keeps (R : SvmState → SvmState → Prop) {α : Type} (m : SolanaM α) : Prop :=
  ∀ s a t, m s = .ok a t → R s t

instance : Std.Refl PlainStep := ⟨fun _ => ⟨_, _, rfl⟩⟩
instance : Trans PlainStep PlainStep PlainStep := ⟨fun ⟨_, _, h⟩ ⟨_, _, k⟩ => ⟨_, _, h ▸ k⟩⟩
instance : Std.Refl SlotsKept := ⟨fun _ => ⟨rfl, rfl⟩⟩
instance : Trans SlotsKept SlotsKept SlotsKept := ⟨fun h k => ⟨k.1.trans h.1, k.2.trans h.2⟩⟩

/-- The metadata a CPI reads is untouched by a plain step. -/
theorem PlainStep.cpiMeta {s t : SvmState} (h : PlainStep s t) :
    t.callerSlotPrivileges = s.callerSlotPrivileges ∧ t.callerSlotOrigDataLens = s.callerSlotOrigDataLens ∧
      t.cpiHandler = s.cpiHandler ∧ t.cpiTrace = s.cpiTrace := by
  obtain ⟨_, _, rfl⟩ := h
  exact ⟨rfl, rfl, rfl, rfl⟩

namespace Keeps

variable {R : SvmState → SvmState → Prop} {α β : Type} {m : SolanaM α} {f : α → SolanaM β}

theorem bind [Trans R R R] (hm : Keeps R m) (hf : ∀ a, Keeps R (f a)) : Keeps R (m >>= f) := fun s b u h => by
  obtain ⟨a, t, h₁, h₂⟩ := (bind_ok_iff ..).mp h
  exact Trans.trans (hm s a t h₁) (hf a t b u h₂)

theorem of_pureM [Std.Refl R] (hp : PureM m) : Keeps R m := fun s a t h => (hp s a t h).symm ▸ (Std.Refl.refl s : R s s)

/-- A leaf whose successful run computes its post-state outright. -/
local macro "leaf " w:term : term => `(fun _ _ _ h => by
  cases h
  exact $w)

theorem stackAlloc (n : UInt64) : Keeps PlainStep (LeanSVM.stackAlloc n) := leaf ⟨_, _, rfl⟩
theorem storeU8 (p o : UInt64) (v : UInt8) : Keeps PlainStep (LeanSVM.storeU8 p o v) := leaf ⟨_, _, rfl⟩
theorem storeU16 (p o : UInt64) (v : UInt16) : Keeps PlainStep (LeanSVM.storeU16 p o v) := leaf ⟨_, _, rfl⟩
theorem storeU32 (p o : UInt64) (v : UInt32) : Keeps PlainStep (LeanSVM.storeU32 p o v) := leaf ⟨_, _, rfl⟩
theorem storeU64 (p o v : UInt64) : Keeps PlainStep (LeanSVM.storeU64 p o v) := leaf ⟨_, _, rfl⟩

theorem addU64At (p o d : UInt64) : Keeps PlainStep (LeanSVM.addU64At p o d) :=
  bind (of_pureM (PureM.loadU64 p o)) fun _ => bind (of_pureM (PureM.checkedAdd64 _ d)) fun _ =>
    bind (storeU64 p o _) fun _ => of_pureM (PureM.pure _)
theorem subU64At (p o d err : UInt64) : Keeps PlainStep (LeanSVM.subU64At p o d err) :=
  bind (of_pureM (PureM.loadU64 p o)) fun _ => bind (of_pureM (PureM.checkedSub64 _ d err)) fun _ =>
    bind (storeU64 p o _) fun _ => of_pureM (PureM.pure _)

theorem getClockSlot : Keeps PlainStep LeanSVM.getClockSlot :=
  bind (stackAlloc 40) fun buf => bind (fun _ _ _ h => by
    unfold getClock sysGetClock at h
    repeat' split at h
    all_goals
      cases h
      try exact ⟨_, _, rfl⟩) fun _ =>
    bind (of_pureM (PureM.require _ _)) fun _ => of_pureM (PureM.rawLoadU64 buf)

theorem sysInvokeSignedC (ixPtr infos n seeds seedsLen : UInt64) :
    Keeps SlotsKept (LeanSVM.sysInvokeSignedC ixPtr infos n seeds seedsLen) := fun _ _ _ h => by
  unfold LeanSVM.sysInvokeSignedC at h
  split at h
  · cases h
  · dsimp only at h
    repeat' split at h
    all_goals
      cases h
      try exact ⟨rfl, rfl⟩

theorem tokenTransferCheckedSigned (tok src mint dst auth : AccountView) (amt : UInt64) (dec bump : UInt8)
    (tag : UInt32) (seed : Ptr) :
    Keeps SlotsKept (CPI.tokenTransferCheckedSigned tok src mint dst auth amt dec tag seed bump) := by
  unfold CPI.tokenTransferCheckedSigned
  repeat refine bind (leaf ⟨rfl, rfl⟩) fun _ => ?_
  exact bind (sysInvokeSignedC _ _ _ _ _) fun _ => of_pureM (PureM.require _ _)

end Keeps

/-! ### 2. SPL transfer inputs across stack-only steps -/
/-- Caller-slot consistency only reads memory at or above `STACK_MEM_HI` and the length table. -/
theorem callerSlotConsistent_of_above {s t : SvmState} {acc : AccountView} {m : Bool}
    (h : AgaveAuto.CallerSlotConsistent s acc m) (lens : t.callerSlotOrigDataLens = s.callerSlotOrigDataLens)
    (mem : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → t.mem x = s.mem x) : AgaveAuto.CallerSlotConsistent t acc m := by
  have up (mem' : UInt64 → UInt8) (hm : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → mem' x = t.mem x) :
      ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → mem' x = s.mem x := fun x hx => (hm x hx).trans (mem x hx)
  unfold AgaveAuto.CallerSlotConsistent at h ⊢
  rw [lens]
  rcases h with ⟨_, all⟩ | ⟨cs, _, ex, key, lam, all⟩
  · exact .inl ⟨all t.mem mem, fun m' hm => all m' (up m' hm)⟩
  · exact .inr ⟨cs, all t.mem mem, ex, key, lam, fun m' hm => all m' (up m' hm)⟩

/-- A stack-only plain step keeps the whole SPL CPI metadata contract. -/
theorem tailMeta_of_stackStep {s t : SvmState} (p : PlainStep s t) (mem : MemStackOr s t (fun _ => False)) :
    SplTransport.TailMeta s t :=
  .of_plain p fun _ _ h => callerSlotConsistent_of_above h p.cpiMeta.2.1 (stackOnly_iff.mp mem)

/-- Account-memory spans are untouched by a stack-only step. -/
theorem stackOnly_accMem {s t : SvmState} (mem : MemStackOr s t (fun _ => False)) {a : Ptr} {n : UInt64}
    (span : inAccMem a n.toNat) : AccMemUnchanged t s a n := memEqRange_symm (stackOnly_accMemUnchanged mem span)

/-- SPL transfer inputs survive a stack-only plain step such as `getClockSlot` before the CPI. -/
theorem transferInputs_of_stackStep {s t : SvmState} {tok src mint dst auth : AccountView} {amt : UInt64}
    {dec : UInt8} (I : TransferInputsGeneral s tok src mint dst auth amt dec) (p : PlainStep s t)
    (mem : MemStackOr s t (fun _ => False)) (base : s.cpiBaselineMem = none) :
    TransferInputsGeneral t tok src mint dst auth amt dec :=
  SplTransport.transfer_transport_core I (tailMeta_of_stackStep p mem) base (stackOnly_accMem mem I.tokenSpan)
    (stackOnly_accMem mem I.sourceSpan) (stackOnly_accMem mem I.mintSpan) (stackOnly_accMem mem I.destSpan)
    (stackOnly_accMem mem I.authoritySpan)

/-- `getClockSlot` succeeds as a stack-only plain step, so CPI inputs thread across it. -/
theorem getClockSlot_plain (s : SvmState) (room : StackRoom s 41) (align : s.stackSp.toNat % 8 = 0) :
    ∃ t, getClockSlot s = .ok s.slot t ∧ PlainStep s t ∧ MemStackOr s t (fun _ => False) ∧
      t.stackSp.toNat = s.stackSp.toNat - 40 := by
  obtain ⟨_, t, cert, rfl, sp⟩ := TxForward.fwd_getClockSlot s room align
  exact ⟨t, cert.run, Keeps.getClockSlot _ _ _ cert.run, cert.mem,
    sp ▸ u64_sub_toNat_noWrap (Nat.le_trans (by decide) room.1)⟩

/-! ### 3. PDA-signed transfer inputs and step from chain facts -/
/-- Close a size bound after rewriting with the account-size fact `e`. -/
local macro "fits " e:term : tactic => `(tactic| (
  rw [$e:term]
  decide))

section Kit

open TxForward TxBuilderAuto

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {n : Nat}
  (S : LocalTxSetup c metas signers ix progId) (b : TxSlotBundle c metas signers ix progId n)
  {tok src mint dst auth : Fin metas.length} {amount : UInt64} {decimals : UInt8}

/-- `TransferInputsGeneral` of a PDA-signed classic SPL Token transfer between three distinct slots:
    `LocalTxSetup.transferInputsOf` lifted by `toGeneral`. The authority slot is unconstrained, so it
    covers both `authority = source` and a separate `authority = pda` slot. -/
theorem pdaTransferInputs (distinct : [src, mint, dst].Nodup)
    (wSrc : metaIsWritable metas (S.slots.key src) = true) (wDst : metaIsWritable metas (S.slots.key dst) = true)
    (facts : SplTransferFacts (S.slots.acct src) (S.slots.acct mint) (S.slots.acct dst) (S.slots.key mint)
      (S.slots.key auth) amount decimals) (tokenId : S.slots.key tok = splTokenProgId := by rfl) :
    TransferInputsGeneral S.slots.sPre (S.slots.slotPtr tok) (S.slots.slotPtr src) (S.slots.slotPtr mint)
      (S.slots.slotPtr dst) (S.slots.slotPtr auth) amount decimals := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at distinct
  obtain ⟨⟨sm, sd⟩, md, -⟩ := distinct
  have pad {a n : Nat} (h : a ≤ n) := Nat.le_add_right_of_le (k := ABI.maxPermittedDataIncrease.toNat) h
  exact (S.transferInputsOf sd wSrc wDst facts tokenId).toGeneral
    (S.slotSpanDisjoint (wi := 253) (wj := 170) sm (pad (by fits facts.srcSize)) (pad (by fits facts.mintSize)))
    (S.slotSpanDisjoint (wi := 253) (wj := 170) (Ne.symm md) (pad (by fits facts.dstSize))
      (pad (by fits facts.mintSize)))

/-- **PDA-signed SPL transfer step.** From transfer inputs and a PDA witness on the serialized
    pre-state, the signed CPI succeeds at any state `s` reached by a stack-only plain step (the
    pre-state itself, or after `getClockSlot`), with the exact debit and credit of the pre-state
    balances, the two-word balance footprint and the caller-slot tables kept. -/
theorem pdaTransfer_ok {s : SvmState} {tag : UInt32} {seed : Ptr} {bump : UInt8}
    (I : TransferInputsGeneral S.slots.sPre (S.slots.slotPtr tok) (S.slots.slotPtr src) (S.slots.slotPtr mint)
      (S.slots.slotPtr dst) (S.slots.slotPtr auth) amount decimals) (plain : PlainStep S.slots.sPre s)
    (stack : MemStackOr S.slots.sPre s (fun _ => False)) (room : StackRoom s 449) (seedSpan : inAccMem seed 32)
    (pda : pdaDerive (pda3SeedsBytes tag (readPubkey S.slots.sPre seed) bump) (pubkeyToBytes progId) =
      pubkeyToBytes (S.slots.key auth)) (offCurve : ConcreteIsOffCurvePda (S.slots.key auth)) :
    ∃ t, CPI.tokenTransferCheckedSigned (S.slots.slotPtr tok) (S.slots.slotPtr src) (S.slots.slotPtr mint)
        (S.slots.slotPtr dst) (S.slots.slotPtr auth) amount decimals tag seed bump s = .ok () t ∧
      splBalance t (S.slots.slotPtr src) = splBalance S.slots.sPre (S.slots.slotPtr src) - amount ∧
      splBalance t (S.slots.slotPtr dst) = splBalance S.slots.sPre (S.slots.slotPtr dst) + amount ∧
      MemStackOr S.slots.sPre t (transferBalanceWrites (S.slots.slotPtr src) (S.slots.slotPtr dst)) ∧
      SlotsKept S.slots.sPre t ∧ t.stackSp.toNat ≤ s.stackSp.toNat ∧ t.slot = S.slots.sPre.slot := by
  have kA := (stackOnly_preserves_hdr stack I.authoritySpan).key
  have seedEq := stackOnly_preserves_readPubkey stack seedSpan
  have bal {a : AccountView} (h : inAccMem a 253) : splBalance s a = splBalance S.slots.sPre a :=
    stackOnly_preserves_readU64 stack (inAccMem_data_field (len := 165) (off := 64) (w := 8) h (by decide))
  have same : s.slot = S.slots.sPre.slot ∧ s.callerProgramId = pubkeyToBytes progId := by
    obtain ⟨_, _, rfl⟩ := plain
    exact ⟨rfl, rfl⟩
  rw [← (S.facts auth.val auth.isLt).key, ← kA, ← seedEq, ← same.2] at pda
  rw [← (S.facts auth.val auth.isLt).key, ← kA] at offCurve
  obtain ⟨⟨⟩, t, cert, debit, credit⟩ := tokenTransferCheckedSigned_succeeds_general
    (transferInputs_of_stackStep I plain stack rfl) room seedSpan ((congrArg List.length same.2).trans rfl) pda
    offCurve
  exact ⟨t, cert.run, debit.trans (congrArg (· - amount) (bal I.sourceSpan)),
    credit.trans (congrArg (· + amount) (bal I.destSpan)), (stackOnly_weaken _ stack).trans_same cert.mem,
    Trans.trans (r := SlotsKept) ⟨plain.cpiMeta.1, plain.cpiMeta.2.1⟩
      (Keeps.tokenTransferCheckedSigned _ _ _ _ _ _ _ _ _ _ _ _ _ cert.run), cert.spGe, cert.slotEq.trans same.1⟩

/-! ### 4. `parseStrict{3..7}Trail` forward rules -/
/-- Account count, count check, trailing count and instruction length shared by every trail parser. -/
private theorem trailHead {k : Nat} (hk : k ≤ metas.length) :
    Input.numAccounts ACC_MEM_LO b.sPre = .ok (UInt64.ofNat metas.length) b.sPre ∧
      decide (UInt64.ofNat metas.length ≥ UInt64.ofNat k) = true ∧
      UInt64.ofNat metas.length - UInt64.ofNat k = UInt64.ofNat (metas.length - k) ∧
      rawLoadU64 (afterAccsPtr ACC_MEM_LO b.specs) b.sPre = .ok (UInt64.ofNat ix.size) b.sPre := by
  have hL : metas.length < 2 ^ 64 := Nat.lt_of_le_of_lt b.hB.1 (by decide)
  have eN (m : Nat) (h : m ≤ metas.length) : (UInt64.ofNat m).toNat = m := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h hL)]
  have le : UInt64.ofNat k ≤ UInt64.ofNat metas.length := UInt64.le_iff_toNat_le.mpr (by
    rw [eN k hk, eN _ (Nat.le_refl _)]
    exact hk)
  have num := b.validInput.numAccsEq
  rw [TxSlotBundle.specs, txAccSpecs_length] at num
  refine ⟨(rawLoadU64_ok_iff ..).mpr ⟨num.symm, rfl⟩, decide_eq_true le, UInt64.toNat_inj.mp ?_,
    (rawLoadU64_ok_iff ..).mpr ⟨b.validInput.ixLenEq.symm, rfl⟩⟩
  rw [UInt64.toNat_sub_of_le _ _ le, eN k hk, eN _ (Nat.le_refl _), eN _ (Nat.sub_le _ _)]

/-- Run the `k`-account trail parser `p` on the serialized pre-state of bundle `b`. -/
local macro "trail_fwd " p:ident k:num b:ident err:ident len:ident nd:ident : tactic => `(tactic| (
  unfold $p
  apply fwd_of_eq
  have hk := Nat.le_trans $len ($b).hLen
  obtain ⟨num, ge, sub, ixl⟩ := trailHead $b hk
  have dup : ∀ j < $k, AccountView.requireNonDup (($b).slotPtr j) $err ($b).sPre = .ok () ($b).sPre :=
    fun j hj => (AccountView.requireNonDup_ok_iff ..).mpr
      ⟨(($b).slot_info (i := ⟨j, Nat.lt_of_lt_of_le hj $len⟩) ($nd _ hj)).2.2.1, rfl⟩
  have cur : ∀ j < $k, AccountView.nextCursor (($b).slotPtr j) ($b).sPre =
      .ok (($b).slotPtr (j + 1)) ($b).sPre := fun j hj => ($b).nextCursor_at (Nat.lt_of_lt_of_le hj hk)
  rw [show ($k : UInt64) = UInt64.ofNat $k from rfl] at *
  simp only [Bind.bind, SolanaM.bind, num, ge, sub, ixl, dup, cur, ($b).firstAcc_eq, ($b).skipAccounts_ok hk,
    require_succeeds, Nat.reduceLT, Nat.reduceAdd]
  rfl))

theorem fwd_parseStrict3Trail (err : UInt64) (len : 3 ≤ n) (nd : ∀ j : Fin n, j.val < 3 → b.nonDup j = true) :
    TxExecState (fun _ => False) (parseStrict3Trail ACC_MEM_LO err) b.sPre (b.slotPtr 0, b.slotPtr 1,
      b.slotPtr 2, b.slotPtr 3, UInt64.ofNat (metas.length - 3), ixSlice b, b.progIdPtr) b.sPre := by
  trail_fwd parseStrict3Trail 3 b err len nd
theorem fwd_parseStrict4Trail (err : UInt64) (len : 4 ≤ n) (nd : ∀ j : Fin n, j.val < 4 → b.nonDup j = true) :
    TxExecState (fun _ => False) (parseStrict4Trail ACC_MEM_LO err) b.sPre (b.slotPtr 0, b.slotPtr 1,
      b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, UInt64.ofNat (metas.length - 4), ixSlice b, b.progIdPtr) b.sPre := by
  trail_fwd parseStrict4Trail 4 b err len nd
theorem fwd_parseStrict5Trail (err : UInt64) (len : 5 ≤ n) (nd : ∀ j : Fin n, j.val < 5 → b.nonDup j = true) :
    TxExecState (fun _ => False) (parseStrict5Trail ACC_MEM_LO err) b.sPre (b.slotPtr 0, b.slotPtr 1,
      b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5, UInt64.ofNat (metas.length - 5), ixSlice b,
      b.progIdPtr) b.sPre := by
  trail_fwd parseStrict5Trail 5 b err len nd
theorem fwd_parseStrict6Trail (err : UInt64) (len : 6 ≤ n) (nd : ∀ j : Fin n, j.val < 6 → b.nonDup j = true) :
    TxExecState (fun _ => False) (parseStrict6Trail ACC_MEM_LO err) b.sPre (b.slotPtr 0, b.slotPtr 1,
      b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5, b.slotPtr 6, UInt64.ofNat (metas.length - 6),
      ixSlice b, b.progIdPtr) b.sPre := by
  trail_fwd parseStrict6Trail 6 b err len nd
theorem fwd_parseStrict7Trail (err : UInt64) (len : 7 ≤ n) (nd : ∀ j : Fin n, j.val < 7 → b.nonDup j = true) :
    TxExecState (fun _ => False) (parseStrict7Trail ACC_MEM_LO err) b.sPre (b.slotPtr 0, b.slotPtr 1,
      b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5, b.slotPtr 6, b.slotPtr 7,
      UInt64.ofNat (metas.length - 7), ixSlice b, b.progIdPtr) b.sPre := by
  trail_fwd parseStrict7Trail 7 b err len nd
attribute [svm_fwd_rule] fwd_parseStrict3Trail fwd_parseStrict4Trail fwd_parseStrict5Trail fwd_parseStrict6Trail
  fwd_parseStrict7Trail

end Kit

/-! ### 5. Self-test: trail parse, clock read, PDA-signed payout, commit -/
namespace SelfTest

/-- Parse five fixed accounts plus a trail, read the clock, then pay out with a PDA-signed CPI whose
    authority is the source itself (`self = true`) or the dedicated PDA slot. -/
private def payout (self : Bool) (amt : UInt64) (bump : UInt8) (input : Ptr) : SolanaM Unit := do
  let (tok, src, mint, dst, pda, _, _, _, _) ← parseStrict5Trail input
  let _ ← getClockSlot
  CPI.tokenTransferCheckedSigned tok src mint dst (if self then src else pda) amt 6 7 (AccountView.keyPtr mint) bump

private def payoutMetas (src mint dst pda : Pubkey) : List TxAccMeta :=
  [⟨splTokenProgId, false⟩, ⟨src, true⟩, ⟨mint, false⟩, ⟨dst, true⟩, ⟨pda, false⟩]
local macro "slot!" : term => `(by simp [payoutMetas])

private theorem payout_commit {P : AgavePolicy} {c : Chain} {src mint dst pda pid : Pubkey} {ix : ByteArray}
    {signers : List Pubkey} {amount : UInt64} {bump : UInt8} (self : Bool)
    (S : LocalTxSetup c (payoutMetas src mint dst pda) signers ix pid) (signed : P.Signed signers)
    (facts : SplTransferFacts (S.slots.acct ⟨1, slot!⟩) (S.slots.acct ⟨2, slot!⟩) (S.slots.acct ⟨3, slot!⟩) mint
      (if self then src else pda) amount 6)
    (srcLam : (S.slots.acct ⟨1, slot!⟩).lamports ≠ 0) (dstLam : (S.slots.acct ⟨3, slot!⟩).lamports ≠ 0)
    (seed : pdaDerive (pda3SeedsBytes 7 mint bump) (pubkeyToBytes pid) = pubkeyToBytes (if self then src else pda))
    (offCurve : ConcreteIsOffCurvePda (if self then src else pda)) :
    ∃ t, LocalStepPost P pid (payout self amount bump) S [⟨1, slot!⟩, ⟨3, slot!⟩] t ∧
      splBalance t (S.slots.slotPtr 1) = (S.slots.acct ⟨1, slot!⟩).splAmount - amount ∧
      splBalance t (S.slots.slotPtr 3) = (S.slots.acct ⟨3, slot!⟩).splAmount + amount ∧
      SlotsKept S.slots.sPre t := by
  have fm := S.facts 2 slot!
  have parse := (fwd_parseStrict5Trail S.slots Err.invalidAccountData (Nat.le_refl 5) fun j _ => S.nonDup j).run
  obtain ⟨_, clock, plain, stack, sp⟩ := getClockSlot_plain S.slots.sPre (S.room (by decide))
    (show STACK_MEM_HI.toNat % 8 = 0 by decide)
  have ⟨lo, hi⟩ := S.room (k := 489) (by decide)
  rw [← show accKey S.slots.sPre (S.slots.slotPtr 2) = mint from fm.key] at seed
  rw [← (S.facts 1 slot!).splAmount (by fits facts.srcSize), ← (S.facts 3 slot!).splAmount (by fits facts.dstSize)]
  obtain ⟨auth, key, view⟩ : ∃ auth : Fin (payoutMetas src mint dst pda).length,
      S.slots.key auth = (if self then src else pda) ∧
      (if self then S.slots.slotPtr 1 else S.slots.slotPtr 4) = S.slots.slotPtr auth := by
    cases self
    · exact ⟨⟨4, slot!⟩, rfl, rfl⟩
    · exact ⟨⟨1, slot!⟩, rfl, rfl⟩
  obtain ⟨t, run, debit, credit, frame, kept, -, -⟩ := pdaTransfer_ok S (tag := 7) (bump := bump)
    (pdaTransferInputs S (tok := ⟨0, slot!⟩) (mint := ⟨2, slot!⟩) (auth := auth) (by simp)
      (S.metaWritable _ rfl) (S.metaWritable _ rfl) (key ▸ facts))
    plain stack ⟨by omega, by omega⟩ fm.keySpan (key ▸ seed) (key ▸ offCurve)
  have live : ∀ i : Fin 5, metaIsWritable (payoutMetas src mint dst pda) (S.slots.key i) = true →
      (S.slots.acct i).lamports ≠ 0 := by
    intro i hw
    match i with
    | ⟨1, _⟩ => exact srcLam
    | ⟨3, _⟩ => exact dstLam
    | ⟨0, _⟩ | ⟨2, _⟩ | ⟨4, _⟩ =>
      have hK := S.keys
      simp [TxSlotBundle.key, TxSlotBundle.accMeta, metaIsWritable, payoutMetas] at hw hK
      rcases hw with h | h
      · exact False.elim (by simp [h] at hK)
      · exact False.elim (by simp [h] at hK)
  exact ⟨t, constructive_local_step S signed
    ((bind_ok_iff ..).mpr ⟨_, _, parse, (bind_ok_iff ..).mpr ⟨_, _, clock, view ▸ run⟩⟩)
    (frame.weaken (S.transferWrites_dirty (src := ⟨1, slot!⟩) (dst := ⟨3, slot!⟩) (by simp) (by simp)
      (by fits facts.srcSize) (by fits facts.dstSize))) (by svm_slots_writable) live, debit, credit, kept⟩

/-- Both authority shapes instantiate: the source signs for itself, or the dedicated PDA slot signs. -/
example {P : AgavePolicy} {c : Chain} {src mint dst pda pid : Pubkey} {ix : ByteArray} {signers : List Pubkey}
    {amount : UInt64} {bump : UInt8} (S : LocalTxSetup c (payoutMetas src mint dst pda) signers ix pid)
    (signed : P.Signed signers)
    (srcLam : (S.slots.acct ⟨1, slot!⟩).lamports ≠ 0) (dstLam : (S.slots.acct ⟨3, slot!⟩).lamports ≠ 0) :
    (SplTransferFacts (S.slots.acct ⟨1, slot!⟩) (S.slots.acct ⟨2, slot!⟩) (S.slots.acct ⟨3, slot!⟩) mint src amount 6 →
      pdaDerive (pda3SeedsBytes 7 mint bump) (pubkeyToBytes pid) = pubkeyToBytes src → ConcreteIsOffCurvePda src →
      ∃ t, LocalStepPost P pid (payout true amount bump) S [⟨1, slot!⟩, ⟨3, slot!⟩] t) ∧
    (SplTransferFacts (S.slots.acct ⟨1, slot!⟩) (S.slots.acct ⟨2, slot!⟩) (S.slots.acct ⟨3, slot!⟩) mint pda amount 6 →
      pdaDerive (pda3SeedsBytes 7 mint bump) (pubkeyToBytes pid) = pubkeyToBytes pda → ConcreteIsOffCurvePda pda →
      ∃ t, LocalStepPost P pid (payout false amount bump) S [⟨1, slot!⟩, ⟨3, slot!⟩] t) :=
  ⟨fun facts seed offCurve => (payout_commit true S signed facts srcLam dstLam seed offCurve).imp fun _ h => h.1,
    fun facts seed offCurve => (payout_commit false S signed facts srcLam dstLam seed offCurve).imp fun _ h => h.1⟩

end SelfTest

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM
  (Hygiene.auditNamespace "LeanSVM.Verify.ConstructivePdaTransferAuto.")

end LeanSVM.Verify.ConstructivePdaTransferAuto
