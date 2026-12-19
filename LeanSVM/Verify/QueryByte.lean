import LeanSVM.Verify.QueryUpdate

namespace LeanSVM.Verify.Query
open ConstructiveChainAuto HandlerContract TxForward TxCommitFrame

/-- A status or flag change. The clock separates two read-only phases, so the
program can reject a malformed request before paying for the syscall. -/
structure ByteUpdate (ι α : Type) where
  target : ι
  offset : UInt64
  read : Query ι 0 α
  value : α → UInt64 → Query ι 0 UInt8

namespace ByteUpdate
variable {ι α : Type} (u : ByteUpdate ι α)

@[inline] def run (clock : SolanaM UInt64) (p : Cursor ι) : SolanaM Unit := do
  let a ← u.read.run p
  let slot ← clock
  let v ← (u.value a slot).run p
  storeU8 (AccountView.dataPtr (p.slot u.target)) u.offset v

def eval (x : Inputs ι) (slot : UInt64) : Except UInt64 UInt8 :=
  u.read.eval x >>= fun a => (u.value a slot).eval x

def Bounded : Prop := ∀ x slot, u.read.bounded x ∧ ∀ a, u.read.eval x = .ok a → (u.value a slot).bounded x

def Safe : Prop := ∀ x slot v, u.eval x slot = .ok v →
  x.writable u.target = true ∧ (x.acct u.target).owner = x.pid ∧ u.offset.toNat + 1 ≤ (x.acct u.target).data.size

def contract (k : Pubkey) : Except UInt64 UInt8 → Contract
  | .error _ => .require false
  | .ok v => .store k u.offset.toNat [v]

def model (x : Inputs ι) (slot : UInt64) := u.contract (x.key u.target) (u.eval x slot)

def Written (x : Inputs ι) (slot : UInt64) (p : Ptr) (s t : SvmState) : Prop :=
  ∃ v w, u.eval x slot = .ok v ∧ MemStackOr s w (fun _ => False) ∧ t = w.writeU8 (p + u.offset) v

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

theorem enabled (safe : u.Safe) (index : ι → Fin ms.length) :
    let x := inputs c ms sg ix pid index
    (u.model x c.slot).Enabled (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty ↔
      ∃ v, u.eval x c.slot = .ok v := by
  dsimp only [model]
  cases eq : u.eval (inputs c ms sg ix pid index) c.slot with
  | error => simp [contract, Contract.Enabled]
  | ok v => exact ⟨fun _ => ⟨v, rfl⟩, fun _ => safe _ _ _ eq⟩

def Performs (out : SvmStep Unit) (w : SvmState) (p : Ptr) : Except UInt64 UInt8 → Prop
  | .error e => ∃ t, out = .err e t
  | .ok v => out = .ok () (w.writeU8 (p + u.offset) v)

theorem performs (bound : u.Bounded) {x : Inputs ι} {p : Cursor ι} {s w : SvmState}
    {clock : SolanaM UInt64} {slot : UInt64}
    (pre : Decodes 0 x p s) (post : Decodes 0 x p w) (time : clock s = .ok slot w) :
    u.Performs (u.run clock p s) w (AccountView.dataPtr (p.slot u.target)) (u.eval x slot) := by
  simp only [run, eval, Bind.bind, SolanaM.bind, Except.bind, u.read.valid pre (bound x slot).1]
  cases read : u.read.eval x with
  | error => exact ⟨s, rfl⟩
  | ok a =>
    simp only [result, time, (u.value a slot).valid post ((bound x slot).2 a read)]
    cases (u.value a slot).eval x with
    | error => exact ⟨w, rfl⟩
    | ok => rfl

theorem verify (safe : u.Safe) (bound : u.Bounded) (S : LocalTxSetup c ms sg ix pid) (index : ι → Fin ms.length)
    (sp : UInt64) {clock : SolanaM UInt64} {w : SvmState} {prog : SolanaM Unit}
    (time : TxExecState (fun _ => False) clock { S.slots.sPre with stackSp := sp } c.slot w)
    (route : let st := { S.slots.sPre with stackSp := sp }
      prog st = u.run clock (cursor S index) st) :
    let i := index u.target
    let x := inputs c ms sg ix pid index
    Verified (u.model x c.slot) (fun _ _ => False) ⟨pid, ms, sg⟩ c { S.slots.sPre with stackSp := sp }
      prog (dirtyData S.slots [i]) (u.Written x c.slot (S.slots.dataPtr i) S.slots.sPre) := by
  let i := index u.target
  let x := inputs c ms sg ix pid index
  let st := { S.slots.sPre with stackSp := sp }
  have perf : u.Performs (prog st) w (S.slots.dataPtr i) (u.eval x c.slot) := by
    rw [show prog st = _ from route]
    exact u.performs bound (decode S index sp (Nat.zero_le _)) (decode_after S index time.mem (Nat.zero_le _))
      time.run
  dsimp only [model]
  cases eq : u.eval (inputs c ms sg ix pid index) c.slot with
  | error e =>
    rw [show u.eval x c.slot = _ from eq] at perf
    obtain ⟨t, err⟩ := perf
    have disabled : ¬ (u.contract (S.slots.key i) (.error e)).Enabled (fun _ _ => False)
        ⟨pid, ms, sg⟩ c.acctOrEmpty := by simp [contract, Contract.Enabled]
    refine ⟨?_, fun h => False.elim (disabled h)⟩
    rw [show prog _ = _ from err]
    exact .err disabled
  | ok v =>
    rw [show u.eval x c.slot = _ from eq] at perf
    have ok := safe x c.slot v eq
    have fit : u.offset.toNat + (1 : UInt64).toNat ≤ (S.slots.acct i).data.size := ok.2.2
    let p := S.slots.dataPtr i + u.offset
    have mem : MemStackOr S.slots.sPre (w.writeU8 p v) (inSpan p 1) :=
      MemStackOr.stack_then time.mem (fwd_rawStoreU8 p v w).mem
    have bytes := Contract.encode_store (s := ⟨pid, ms, sg⟩) (b := S.slots) (i := i)
      (bytes := [v]) (S.nonDup i) fit mem (congrArg (fun a => [a]) (readU8_writeU8_same w p v))
    have exec : TxExecState (dirtyData S.slots [i]) prog st () (w.writeU8 p v) :=
      ⟨perf, mem.weaken (fun _ hx => in_dirtyData List.mem_cons_self (S.nonDup i) fit hx),
        time.spGe, time.slotEq, time.clockUnixTs, time.clockEpoch⟩
    refine ⟨?_, fun _ => ⟨(), _, exec, v, w, eq, time.mem, rfl⟩⟩
    rw [show prog _ = _ from exec.run]
    exact .ok ok bytes

end ByteUpdate
end LeanSVM.Verify.Query
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.Query."
