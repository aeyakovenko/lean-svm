/-
  LeanSVM.Compiler.RuntimeHostHandlers — Support module for Milestone M12 (`#169` / `lean-svm#73`):
  Proves that all 18 `solanaSyscallSem` syscalls, `evalIRProgBlocks`, and all `CertifiedAdmissibility.Reach`
  states preserve `cpiHandler`, `cpiReturnDataHandler`, and `cpiBaselineMem = none`.
-/
import LeanSVM.Compiler.CertifiedAdmissibilityCore
import LeanSVM.Compiler.LowerSyscallFraming
import LeanSVM.Compiler.ProgramCallRefinement
import LeanSVM.Verify.Hygiene
set_option autoImplicit false
namespace LeanSVM.Compiler.RuntimeHostHandlers
open LeanSVM LeanSVM.Verify LeanSVM.Compiler CompileProofs LowerObservation LowerProofs
open ProgramRefinement ProgramMachine ProgramCallRefinement LowerSyscallFraming CertifiedAdmissibility

/-- Preservation of CPI handler, return-data handler, and absent baseline snapshot. -/
def HostHandlersPreserved (e₁ e₂ : Host) : Prop :=
  e₁.cpiHandler = e₂.cpiHandler ∧ e₁.cpiReturnDataHandler = e₂.cpiReturnDataHandler ∧
    (e₁.cpiBaselineMem = none → e₂.cpiBaselineMem = none)

theorem sfOf {S F : Ptr → Prop} {run : Memory → Option (UInt64 × Memory × Host)} {irMem machMem : Memory}
    {rv : UInt64} {mem' : Memory} {env' : Host} (h : run irMem = some (rv, mem', env') →
      ∃ m₂, run machMem = some (rv, m₂, env') ∧ MemAgreeOutside S mem' m₂ ∧ ∀ a, F a → m₂ a = machMem a) :
    SpillFrame S F run irMem machMem rv mem' env' :=
  ⟨fun hr => let ⟨m₂, h2, _, _⟩ := h hr
             ⟨m₂, h2⟩, fun hr _ h2' => let ⟨_, h2, hm, hf⟩ := h hr
                                       by rw [h2] at h2'
                                          cases h2'
                                          exact ⟨hm, hf⟩⟩
def dummyIn (priv : Ptr → Prop) (m : Memory) (md : SvmMeta) : Input :=
  { ptr := ACC_MEM_LO, initMem := m, initStackSp := STACK_MEM_LO + 4096, hostState := md,
    rodataBase := 0, privateRegion := priv }
theorem step_ite : ∀ {c : Bool} {e : UInt64} {s0 : SvmState} {rest : SvmStep UInt64}
    {r : UInt64 × Memory × Host},
    (match (if c then .err e s0 else rest) with | .ok v s => some (v, s.mem, s.toMeta) | .err _ _ => none) = some r →
    c = false ∧ (match rest with | .ok v s => some (v, s.mem, s.toMeta) | .err _ _ => none) = some r
  | false, _, _, _, _, h => ⟨rfl, h⟩ | true, _, _, _, _, h => by cases h
theorem step_ite_u : ∀ {c : Bool} {e : UInt64} {s0 : SvmState} {rest : SvmStep Unit}
    {r : UInt64 × Memory × Host},
    (match (if c then .err e s0 else rest) with | .ok () s => some (0, s.mem, s.toMeta) | .err _ _ => none) = some r →
    c = false ∧ (match rest with | .ok () s => some (0, s.mem, s.toMeta) | .err _ _ => none) = some r
  | false, _, _, _, _, h => ⟨rfl, h⟩ | true, _, _, _, _, h => by cases h
theorem svmWr8 {S : Ptr → Prop} {s₁ s₂ : SvmState} (p : UInt64) (v : UInt8)
    (hm : MemAgreeOutside S s₁.mem s₂.mem) : MemAgreeOutside S (s₁.writeU8 p v).mem (s₂.writeU8 p v).mem :=
  fun a ha => if h : a = p then by simp [SvmState.writeU8, h] else by simp [SvmState.writeU8, h, hm a ha]
theorem svmWr64 {S : Ptr → Prop} {s₁ s₂ : SvmState} (p v : UInt64) (hm : MemAgreeOutside S s₁.mem s₂.mem) :
    MemAgreeOutside S (s₁.writeU64 p v).mem (s₂.writeU64 p v).mem :=
  svmWr8 _ _ (svmWr8 _ _ (svmWr8 _ _ (svmWr8 _ _ (svmWr8 _ _ (svmWr8 _ _ (svmWr8 _ _ (svmWr8 _ _ hm)))))))
theorem wb_out {F : Ptr → Prop} (s : SvmState) (p addr : UInt64) (bs : List UInt8) (n : Nat)
    (hl : bs.length = n) (hw : p.toNat + n ≤ 2 ^ 64) (hs : BufferSeparated p n F) (hF : F addr) :
    (s.writeBytes p bs).mem addr = s.mem addr :=
  SvmState.writeBytes_mem_outside s p bs addr (hl ▸ hw) (if h1 : addr.toNat < p.toNat then Or.inl h1 else
    Or.inr (Nat.le_of_not_lt fun h2 => hs addr ⟨Nat.le_of_not_lt h1, hl ▸ h2⟩ hF))

private theorem hp_tr {e₁ e₂ e₃ : Host} (h1 : HostHandlersPreserved e₁ e₂) (h2 : HostHandlersPreserved e₂ e₃) :
    HostHandlersPreserved e₁ e₃ :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, fun h => h2.2.2 (h1.2.2 h)⟩
private def InvocationPreserved (e e' : Host) : Prop :=
  e.roMapped = e'.roMapped ∧ HostHandlersPreserved e e'

private theorem invocation_rfl (e : Host) : InvocationPreserved e e := ⟨rfl, rfl, rfl, id⟩
private theorem hp_wb {e : Host} {s : SvmState} {p : UInt64} {bs : List UInt8} (h : InvocationPreserved e s.toMeta) :
    InvocationPreserved e (s.writeBytes p bs).toMeta := writeBytes_meta s p bs ▸ h
private theorem hp_ite {α} {c : Bool} {t e : SvmStep α} {e₀ : Host}
    (ht : ∀ v s', t = .ok v s' → InvocationPreserved e₀ s'.toMeta)
    (he : ∀ v s', e = .ok v s' → InvocationPreserved e₀ s'.toMeta)
    {v : α} {s' : SvmState} (h : (if c then t else e) = .ok v s') : InvocationPreserved e₀ s'.toMeta :=
  match c with | false => he v s' h | true => ht v s' h
private theorem hp_err {α} {code : UInt64} {st : SvmState} {e₀ : Host} (v : α) (s' : SvmState)
    (h : SvmStep.err code st = .ok v s') : InvocationPreserved e₀ s'.toMeta := nomatch h
private theorem hp_ok {α} {v₀ v : α} {s s' : SvmState} {e₀ : Host} (hp : InvocationPreserved e₀ s.toMeta)
    (h : SvmStep.ok v₀ s = .ok v s') : InvocationPreserved e₀ s'.toMeta := by
  cases h
  exact hp
private theorem memcpy_loop_hp (d s l : UInt64) (n : Nat) (st : SvmState) :
    InvocationPreserved st.toMeta (sysMemcpy.loop d s l n st).toMeta := by
  induction n generalizing st with
  | zero => exact invocation_rfl _
  | succ k ih =>
    unfold sysMemcpy.loop
    exact (show (st.writeU8 (d + (l.toNat - (k + 1)).toUInt64)
      (st.readU8 (s + (l.toNat - (k + 1)).toUInt64))).toMeta = st.toMeta from rfl) ▸ ih _

local macro "hpa" f:ident t:tactic : tactic =>
  `(tactic| (split at *
             · cases ‹_ = some _›
               unfold $f at *
               $t
             · cases ‹_ = some _›))

private theorem syscall_invocation (sym : String) (a : Args) (m m' : Memory) (e e' : Host) (rv : UInt64)
    (h : solanaSyscallSem.call sym a m e = some (rv, m', e')) : InvocationPreserved e e' := by
  rcases a with ⟨a1, a2, a3, a4, a5⟩
  unfold solanaSyscallSem at h
  dsimp only at h
  split at h
  · unfold sysLog at h
    cases h
    exact invocation_rfl _
  · unfold sysLog64 at h
    cases h
    exact invocation_rfl _
  · unfold sysLogComputeUnits at h
    cases h
    exact invocation_rfl _
  · hpa sysMemcpy (exact hp_ite hp_err (fun _ _ => hp_ite (fun _ _ h' => hp_ok (invocation_rfl e) h')
      (fun _ _ h' => hp_ok (memcpy_loop_hp _ _ _ _ _) h')) ‹_›)
  · hpa sysMemset (exact hp_ite hp_err (fun _ _ h' => hp_ok (invocation_rfl _) h') ‹_›)
  · hpa sysMemcmp (exact hp_ite hp_err (fun _ _ h' => hp_ok (invocation_rfl _) h') ‹_›)
  · hpa sysSha256 (exact hp_ite hp_err (fun _ _ h' => hp_ok (hp_wb (invocation_rfl _)) h') ‹_›)
  · hpa sysKeccak256 (exact hp_ite hp_err (fun _ _ h' => hp_ok (hp_wb (invocation_rfl _)) h') ‹_›)
  · hpa sysBlake3 (exact hp_ite hp_err (fun _ _ h' => hp_ok (hp_wb (invocation_rfl _)) h') ‹_›)
  · split at h
    · cases h
      unfold sysSecp256k1Recover at *
      refine hp_ite hp_err (fun _ _ h' => ?_) ‹_›
      dsimp only at h'
      split at h'
      · exact hp_ok (invocation_rfl _) h'
      · split at h'
        · exact hp_ite (fun _ _ h2 => hp_ok (hp_wb (invocation_rfl _)) h2) (fun _ _ h2 => hp_ok (invocation_rfl _) h2) h'
        · exact hp_ite (fun _ _ h2 => hp_ok (invocation_rfl _) h2) (fun _ _ h2 => hp_ok (invocation_rfl _) h2) h'
    · cases h
  · split at h
    · rename_i rc s' hs
      cases h
      unfold sysGetClock at hs
      exact hp_ite (fun _ _ h' => hp_ok (invocation_rfl _) h') (fun _ _ h0 => hp_ite hp_err (fun _ _ h' => by
        cases h'
        exact invocation_rfl e) h0) hs
    · cases h
  · split at h
    · rename_i rc s' hs
      cases h
      unfold sysGetRent at hs
      exact hp_ite (fun _ _ h' => hp_ok (invocation_rfl _) h')
        (fun _ _ h0 => hp_ite hp_err (fun _ _ h' => hp_ok (hp_wb (invocation_rfl _)) h') h0) hs
    · cases h
  · hpa sysSetReturnData (exact hp_ite hp_err (fun _ _ h' => hp_ok (invocation_rfl _) h') ‹_›)
  · split at h
    · rename_i rc s' hs
      cases h
      unfold sysGetReturnData at hs
      exact hp_ite (fun _ _ h' => hp_ok (invocation_rfl _) h')
        (fun _ _ h0 => hp_ite hp_err (fun _ _ h' => hp_ok (hp_wb (hp_wb (invocation_rfl _))) h') h0) hs
    · cases h
  · split at h
    · cases h
      unfold sysCreateProgramAddress at *
      refine hp_ite hp_err (fun _ _ h0 => hp_ite hp_err (fun _ _ h' => ?_) h0) ‹_›
      generalize decodeSignerSeedGroup (SvmState.ofMemMeta m e).mem a1 a2.toNat = sd at h'
      cases sd with | none => cases h' | some _ =>
        dsimp only at h'
        exact hp_ite (fun _ _ h2 => hp_ite hp_err (fun _ _ h3 => hp_ok (hp_wb (invocation_rfl _)) h3) h2)
          (fun _ _ h3 => hp_ok (invocation_rfl _) h3) h'
    · cases h
  · split at h
    · cases h
      unfold sysTryFindProgramAddress at *
      refine hp_ite hp_err (fun _ _ h' => ?_) ‹_›
      generalize decodeSignerSeedGroup (SvmState.ofMemMeta m e).mem a1 a2.toNat = sd at h'
      cases sd with | none => cases h' | some seedBytes =>
        refine hp_ite (fun _ _ h'' => hp_ok (invocation_rfl _) h'') (fun _ _ h'' => ?_) h'
        unfold tryFindPdaDecoded at h''
        dsimp only at h''
        generalize tryFindPda seedBytes ((SvmState.ofMemMeta m e).readBytes a3 32) = res at h''
        cases res with | none => exact hp_ok (invocation_rfl _) h'' | some pda =>
          cases pda with | mk _ _ =>
            unfold applyPdaResult at h''
            dsimp only at h''
            exact hp_ite hp_err (fun _ _ h3 => hp_ok (by rw [writeBytes_meta]
                                                         exact invocation_rfl e) h3) h''
    · cases h
  · split at h
    · rename_i rc s' hs
      cases h
      unfold sysInvokeSignedC at hs
      split at hs
      · cases hs
      · dsimp only at hs
        split at hs
        · cases hs
        · split at hs
          · cases hs
          · split at hs
            · cases hs
            · split at hs
              · cases hs
              · split at hs
                · cases hs
                · split at hs
                  · cases hs
                  · cases hs
                    exact ⟨rfl, rfl, rfl, fun hb => by simp only [SvmState.toMeta, SvmState.ofMemMeta] at hb ⊢
                                                       simp [hb]⟩
    · cases h
  · cases h

private theorem hp_rfl (e : Host) : HostHandlersPreserved e e := (invocation_rfl e).2

theorem solanaSyscallSem_hp (sym : String) (a : Args) (m m' : Memory) (e e' : Host) (rv : UInt64)
    (h : solanaSyscallSem.call sym a m e = some (rv, m', e')) : HostHandlersPreserved e e' :=
  (syscall_invocation sym a m m' e e' rv h).2

/-- Returning from a syscall, including CPI, retains the caller's mapping. -/
theorem solanaSyscallSem_roMapped (sym : String) (a : Args) (m m' : Memory) (e e' : Host) (rv : UInt64)
    (h : solanaSyscallSem.call sym a m e = some (rv, m', e')) : e.roMapped = e'.roMapped :=
  (syscall_invocation sym a m m' e e' rv h).1

/-- The host state of a finished run, whichever way it returned. -/
private def outcomeHost? {σ : Type} : IRProgOutcome σ → Option σ
  | .halted _ _ e => some e
  | .haltedTagWord _ _ _ e => some e
  | .stuck => none

private theorem evalIRProg_hp (p : Program) (fuel : Nat) :
    (∀ f bid ir env o, evalIRProgBlocks p solanaSyscallSem f fuel bid ir env = o →
      ∀ e', outcomeHost? o = some e' → HostHandlersPreserved env e') ∧
    (∀ ss ir env ir' e', evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem fuel ss ir env = some (ir', e') →
      HostHandlersPreserved env e') := by
  have hS : ∀ n, (∀ f bid ir env o, evalIRProgBlocks p solanaSyscallSem f n bid ir env = o →
      ∀ e', outcomeHost? o = some e' → HostHandlersPreserved env e') →
      ∀ ss ir env ir' e', evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem n ss ir env = some (ir', e') →
        HostHandlersPreserved env e' := by
    intro n ihB ss
    induction ss with
    | nil => intro _ _ _ _ h
             simp only [evalIRProgBlocks.evalIRProgStmts] at h
             cases h
             exact hp_rfl _
    | cons s _ iht =>
      intro ir env ir' e' h
      cases s
      case syscall _ sym _ =>
        simp only [evalIRProgBlocks.evalIRProgStmts] at h
        split at h
        · cases h
        · rename_i rv m1 e1 hc
          exact hp_tr (solanaSyscallSem_hp sym _ _ _ _ _ _ hc) (iht _ _ _ _ h)
      case call _ _ _ =>
        simp only [evalIRProgBlocks.evalIRProgStmts] at h
        split at h
        · cases h
        · rename_i hf _
          split at h
          · split at h
            all_goals first | (cases h; done) | skip
            rename_i rv m1 e1 hc
            exact hp_tr (ihB hf 0 _ env _ hc _ rfl) (iht _ _ _ _ h)
          · cases h
      case callTagWord _ _ _ _ =>
        simp only [evalIRProgBlocks.evalIRProgStmts] at h
        split at h
        · cases h
        · rename_i hf _
          split at h
          · split at h
            all_goals first | (cases h; done) | skip
            rename_i a b m1 e1 hc
            exact hp_tr (ihB hf 0 _ env _ hc _ rfl) (iht _ _ _ _ h)
          · cases h
      all_goals simp only [evalIRProgBlocks.evalIRProgStmts] at h
      all_goals split at h
      all_goals try cases h
      all_goals exact iht _ _ _ _ h
  induction fuel with
  | zero =>
    have h0 : ∀ f bid ir env o, evalIRProgBlocks p solanaSyscallSem f 0 bid ir env = o →
        ∀ e', outcomeHost? o = some e' → HostHandlersPreserved env e' := fun _ _ _ _ o h _ he => by
      simp only [evalIRProgBlocks] at h
      subst h
      cases he
    exact ⟨h0, hS 0 h0⟩
  | succ k ih =>
    have hK : ∀ f bid ir env o, evalIRProgBlocks p solanaSyscallSem f (k + 1) bid ir env = o →
        ∀ e', outcomeHost? o = some e' → HostHandlersPreserved env e' := by
      intro f bid ir env o h e' he
      simp only [evalIRProgBlocks] at h
      split at h
      · subst h; cases he
      · rename_i b _
        split at h
        · subst h; cases he
        · rename_i ir1 e1 hs
          have h1 := ih.2 b.stmts.toList ir env ir1 e1 hs
          split at h
          all_goals first
            | (subst h; cases he; done)
            | (subst h; cases he; exact h1)
            | skip
          split at h
          · subst h; cases he
          · split at h
            · exact hp_tr h1 (ih.1 f _ _ e1 _ h _ he)
            · subst h; cases he
    exact ⟨hK, hS (k + 1) hK⟩

theorem reach_host_handlers {p ec hs x f fc d saved loc ir env}
    (hr : Reach p ec hs x f fc d saved loc ir env) : HostHandlersPreserved x.hostState env := by
  induction hr with
  | entry => exact hp_rfl _
  | body _ _ ih | plain _ _ ih | callee _ _ _ _ _ ih | calleeTagWord _ _ _ _ _ ih => exact ih
  | syscall _ hc ih => exact hp_tr ih (solanaSyscallSem_hp _ _ _ _ _ _ _ hc)
  | resume _ _ _ hc ih | resumeTagWord _ _ _ hc ih => exact hp_tr ih ((evalIRProg_hp p _).1 _ _ _ _ _ hc _ rfl)
  | jump _ _ hs _ _ _ ih => exact hp_tr ih ((evalIRProg_hp p _).2 _ _ _ _ _ hs)

end LeanSVM.Compiler.RuntimeHostHandlers

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.RuntimeHostHandlers."
