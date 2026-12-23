import LeanSVM.Verify.AskHandlerMeets
set_option autoImplicit false
namespace LeanSVM.Verify.FrameCall
open LeanSVM LeanSVM.Verify ConstructiveChainAuto HandlerContract TxForward
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslBoundCpiExt

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {n : Nat}

/-- The passed accounts with their flags: writable or not, never a signer. -/
def flags (accounts : List (Fin n × Bool)) : List (Fin n × Bool × Bool) := accounts.map fun a => (a.1, a.2, false)

/-- An unsigned call whose data already lies in the caller's stack frame: `len` bytes at `data`. -/
@[inline] def frameCall (reserve : UInt64) (program : Fin n) (accounts : List (Fin n × Bool)) (p : Query.Cursor (Fin n))
    (data len : UInt64) : SolanaM Unit :=
  CpiInvokeAuto.invokeSigned reserve (p.slot program) ⟨data, len⟩ (toMetaEntries p (flags accounts))
    (toAccountViews p (flags accounts)) 0 0

/-- The state in which the call is made: nothing but the stack was written since the start of the instruction, the
data lies above the stack pointer, and the tables of the call have room below it. -/
structure Ready (bounds : AgaveTxBounds c ms sg ix) (pid : Pubkey) (reserve data len : UInt64) (s : SvmState) :
    Prop where
  inputs : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat →
    s.mem x = (canonical (ix := ix) (sg := sg) bounds pid).sPre.mem x
  rights : s.callerSlotPrivileges = (canonical (ix := ix) (sg := sg) bounds pid).sPre.callerSlotPrivileges
  lens : s.callerSlotOrigDataLens = (canonical (ix := ix) (sg := sg) bounds pid).sPre.callerSlotOrigDataLens
  room : STACK_MEM_LO.toNat + reserve.toNat ≤ s.stackSp.toNat
  above : s.stackSp.toNat ≤ data.toNat
  top : data.toNat + len.toNat ≤ STACK_MEM_HI.toNat

/-- `x` is in no part of the record of account `i` that a call can change: from its owner to the end of the space it
can grow into. -/
def Outside (bounds : AgaveTxBounds c ms sg ix) (pid : Pubkey) (i : Fin ms.length) (x : Ptr) : Prop :=
  x.toNat < ((canonical (ix := ix) (sg := sg) bounds pid).slotPtr i.val).toNat + 40 ∨
    ((canonical (ix := ix) (sg := sg) bounds pid).slotPtr i.val).toNat + 88 +
      ((canonical (ix := ix) (sg := sg) bounds pid).acct i).data.size + 10240 ≤ x.toNat

variable {pid : Pubkey} {reserve data len : UInt64} {program : Fin n} {accounts : List (Fin n × Bool)}

/-- What the call did, if it returned. -/
theorem ran (bounds : AgaveTxBounds c ms sg ix) (count : n ≤ ms.length)
    (unique : ((ms.take n).map TxAccMeta.key).Nodup)
    (aligned : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve)
    (sized : 40 + 72 * accounts.length ≤ reserve.toNat)
    {before after : SvmState} (ready : Ready bounds pid reserve data len before)
    (called : frameCall reserve program accounts
      (trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count) n) data len before =
        .ok () after) :
    let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
    let bytes := memReadBytes before.mem data len.toNat
    let passed := accounts.map fun a => (x.key a.1, a.2, false)
    -- the chain it left
    AfterCall before.cpiHandler (x.key program) bytes passed c (commitIx c ms sg after) ∧
    (∃ made : CpiCall, after.cpiCalls = before.cpiCalls ++ [made] ∧ made.Is (x.key program) passed bytes) ∧
    (∀ a ∈ accounts, a.2 = true → metaIsWritable ms (x.key a.1) = true ∧ (x.acct a.1).executable = false) ∧
    -- the memory it left: queries can read the accounts, and all the rest is as before, the frame included
    KeptAfterCall bounds pid n after ∧
    (∀ y : Ptr, before.stackSp.toNat ≤ y.toNat →
      (∀ a ∈ accounts, a.2 = true → Outside bounds pid (prefixIndex n count a.1) y) → after.mem y = before.mem y) ∧
    before.stackSp.toNat - reserve.toNat ≤ after.stackSp.toNat ∧ after.stackSp.toNat ≤ before.stackSp.toNat := by
  sorry

/-- A called program that accepts the call makes it return. With `ran` this says what it left. -/
theorem runs (bounds : AgaveTxBounds c ms sg ix) (count : n ≤ ms.length)
    (unique : ((ms.take n).map TxAccMeta.key).Nodup)
    (aligned : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve)
    (sized : 40 + 72 * accounts.length ≤ reserve.toNat) (apart : (accounts.map Prod.fst).Nodup)
    {before : SvmState} (ready : Ready bounds pid reserve data len before)
    (allocated : before.txDataAllocated = 0) (base : before.cpiBaselineMem = none) :
    let p := trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count) n
    let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
    (∀ a ∈ accounts, a.2 = true → x.writable a.1 = true ∧ (x.acct a.1).executable = false) →
    Accepts before.cpiHandler (x.key program) (memReadBytes before.mem data len.toNat)
      (accounts.map fun a => (x.key a.1, a.2, false)) c →
    ∃ after, frameCall reserve program accounts p data len before = .ok () after := by
  sorry

/-- The answer is read from the accounts of the chain that the call left. Both directions. -/
theorem answer_read {γ : Type} {l : Nat} (bounds : AgaveTxBounds c ms sg ix) (count : n ≤ ms.length)
    (unique : ((ms.take n).map TxAccMeta.key).Nodup) (long : l ≤ ix.size)
    (specs : List (Fin n × AccountSpec (Fin n))) (err : UInt64) (q : Query (Fin n) l γ) {after t : SvmState}
    (kept : KeptAfterCall bounds pid n after) (g : γ) :
    let y := trailingInputs (commitIx c ms sg after) ms sg ix pid (prefixIndex n count) n
    (guardedRead specs err [] q).run
        (trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count) n) after = .ok g t ↔
      t = after ∧ (∀ e ∈ specs, e.2.Sat y e.1) ∧ q.eval y = .ok g := by
  sorry
end LeanSVM.Verify.FrameCall
