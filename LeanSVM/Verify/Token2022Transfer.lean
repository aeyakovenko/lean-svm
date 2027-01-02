import LeanSVM.Verify.AccountHeaderTactic
import LeanSVM.Verify.ExitViewAuto
import LeanSVM.Verify.CpiInvokeAuto
import LeanSVM.Verify.CpiCallerTransport
import LeanSVM.Verify.SlotFrameAuto
import LeanSVM.Verify.SplTransferAuto
import LeanSVM.Verify.Token2022Cpi
import LeanSVM.Verify.Hygiene

/-!
A checked Token-2022 transfer stages four account views, with or without a PDA signer.
`unsigned_prep_sA` and `signed_prep_sA` give the state at the inner executor of a successful invocation.
-/
set_option autoImplicit false
namespace LeanSVM.Verify.Token2022Transfer

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.SplTransferAuto
open LeanSVM.Verify.ExitViewAuto (ExistingFunded)
open WireAuto.CpiBufAuto

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler}
variable {count : Nat} {token : Fin count}

/-- `m` changes only the memory and the stack pointer. -/
private def OnlyMem {α : Type} (m : SolanaM α) : Prop :=
  ∀ s v t, m s = .ok v t → t = { s with mem := t.mem, stackSp := t.stackSp }

private theorem OnlyMem.bind {α β : Type} {m : SolanaM α} {k : α → SolanaM β} (first : OnlyMem m)
    (rest : ∀ a, OnlyMem (k a)) : OnlyMem (m >>= k) := fun s _ t run => by
  obtain ⟨a, u, one, two⟩ := (bind_ok_iff ..).mp run
  have at_u := first _ _ _ one
  have at_t := rest a _ _ _ two
  rw [at_u] at at_t
  exact at_t

private theorem OnlyMem.store64 (p off v : UInt64) : OnlyMem (storeU64 p off v) := fun _ _ _ run => by
  cases run
  rfl

private theorem alloc_store4_ptrs
    {n : UInt64} {v0 v1 v2 v3 : UInt64} {s0 t : SvmState} {k : Ptr → SolanaM Unit}
    (hAlign : (n + 7 &&& 18446744073709551608) = n) (hn : 32 ≤ n.toNat)
    (hLo : n.toNat ≤ s0.stackSp.toNat) (hHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : (stackAlloc n >>= fun a => storeU64 a 0 v0 >>= fun _ => storeU64 a 8 v1 >>= fun _ =>
      storeU64 a 16 v2 >>= fun _ => storeU64 a 24 v3 >>= fun _ => k a) s0 = .ok () t) :
    ∃ a sA0, a.toNat + n.toNat = s0.stackSp.toNat ∧ a.toNat ≤ STACK_MEM_HI.toNat ∧
      sA0.cpiHandler = s0.cpiHandler ∧ sA0.callerProgramId = s0.callerProgramId ∧
      sA0.callerSlotPrivileges = s0.callerSlotPrivileges ∧
      sA0.callerSlots = s0.callerSlots ∧ sA0.stackSp = a ∧
      sA0 = { s0 with mem := sA0.mem, stackSp := sA0.stackSp } ∧
      (∀ x, ¬ inSpanNat a 32 x → sA0.mem x = s0.mem x) ∧
      sA0.readU64 a = v0 ∧ sA0.readU64 (a + 8) = v1 ∧
      sA0.readU64 (a + 16) = v2 ∧ sA0.readU64 (a + 24) = v3 ∧ k a sA0 = .ok () t := by
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  simp only [bind_ok_iff] at run
  obtain ⟨a, s1, hAlloc, _, s2, hW0, _, s3, hW1, _, s4, hW2, _, sA0, hW3, hK⟩ := run
  obtain ⟨_, hAHi, hs1⟩ := stackAlloc_ok (n := n) hAlign hLo hAlloc
  have only : sA0 = { s0 with mem := sA0.mem, stackSp := sA0.stackSp } := by
    have stores := OnlyMem.bind (.store64 a 0 v0) (fun _ => .bind (.store64 a 8 v1) fun _ =>
      .bind (.store64 a 16 v2) fun _ => .store64 a 24 v3) _ _ _
      ((bind_ok_iff ..).mpr ⟨_, _, hW0, (bind_ok_iff ..).mpr ⟨_, _, hW1, (bind_ok_iff ..).mpr ⟨_, _, hW2, hW3⟩⟩⟩)
    rw [hs1] at stores
    exact stores
  have hsA0 : sA0 = writePubkey s1 a ⟨v0, v1, v2, v3⟩ := by
    rw [storeU64_ok_elim hW3, storeU64_ok_elim hW2, storeU64_ok_elim hW1, storeU64_ok_elim hW0, u64_add_0]
    rfl
  subst hsA0
  have hS4 := store4_u64_spec (a := a) (v0 := v0) (v1 := v1) (v2 := v2) (v3 := v3) (s := s1) (by omega)
  exact ⟨a, _, by omega, by omega, hs1 ▸ rfl, hs1 ▸ rfl, hs1 ▸ rfl, hs1 ▸ rfl, hs1 ▸ rfl, only,
    fun x hx => hs1 ▸ hS4.2.2.2.2 x hx, hS4.1, hS4.2.1, hS4.2.2.1, hS4.2.2.2.1, hK⟩

theorem unsigned_prep_sA (b : TxSlotBundle c metas signers ix pid count) {src dst mint auth : Fin count}
    {amount : UInt64} {dec : UInt8} {s0 t : SvmState}
    (hSpLo : 376 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : CPI.tokenTransferChecked (b.slotPtr token.val) (b.slotPtr src.val) (b.slotPtr mint.val)
      (b.slotPtr dst.val) (b.slotPtr auth.val) amount dec s0 = .ok () t) :
    ∃ a sA, a.toNat + 32 = s0.stackSp.toNat ∧ 344 ≤ a.toNat ∧ a.toNat ≤ STACK_MEM_HI.toNat ∧
      sA.cpiHandler = s0.cpiHandler ∧ sA.callerProgramId = s0.callerProgramId ∧
      sA.callerSlotPrivileges = s0.callerSlotPrivileges ∧ sA.stackSp = a ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → sA.mem x = s0.mem x) ∧
      sA = { s0 with mem := sA.mem, stackSp := sA.stackSp } ∧
      sA.readU64 a = b.slotPtr src.val ∧ sA.readU64 (a + 8) = b.slotPtr mint.val ∧
      sA.readU64 (a + 16) = b.slotPtr dst.val ∧ sA.readU64 (a + 24) = b.slotPtr auth.val ∧
      mirrorExecTransferChecked (b.slotPtr token.val) a amount dec 0 sA = .ok () t := by
  have : (32 : UInt64).toNat = 32 := rfl
  obtain ⟨a, sA, hSpEq, hAHi, hH, hC, hP, -, hSp, hS, hOut, r0, r1, r2, r3, hExec⟩ :=
    alloc_store4_ptrs (n := 32) (by decide) (by decide) (by omega) hSpHi run
  exact ⟨a, sA, hSpEq, by omega, hAHi, hH, hC, hP, hSp, fun x hx => hOut x (by
    unfold inSpanNat
    omega), hS,
    r0, r1, r2, r3, hExec⟩
private theorem pda3_stores_lens {k : SolanaM Unit} {sbuf keySeedPtr : Ptr} {tagU32 : UInt32} {bump : UInt8}
    {s sPost : SvmState} (hNW : sbuf.toNat + 72 ≤ 2 ^ 64)
    (hOk : (storeU32 sbuf 0 tagU32 >>= fun _ => storeU8 sbuf 4 bump >>= fun _ =>
      storeU64 (sbuf + 8) 0 sbuf >>= fun _ => storeU64 (sbuf + 8) 8 4 >>= fun _ =>
      storeU64 (sbuf + 8) 16 keySeedPtr >>= fun _ => storeU64 (sbuf + 8) 24 32 >>= fun _ =>
      storeU64 (sbuf + 8) 32 (sbuf + 4) >>= fun _ => storeU64 (sbuf + 8) 40 1 >>= fun _ =>
      storeU64 (sbuf + 56) 0 (sbuf + 8) >>= fun _ => storeU64 (sbuf + 56) 8 3 >>= fun _ => k) s = .ok () sPost) :
    ∃ s', s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧
      s'.callerSlotPrivileges = s.callerSlotPrivileges ∧ s'.callerSlots = s.callerSlots ∧
      s' = { s with mem := s'.mem, stackSp := s'.stackSp } ∧
      Pda3BufAt s' sbuf tagU32 keySeedPtr bump ∧
      (∀ x : UInt64, ¬ inSpanNat sbuf 72 x → s'.mem x = s.mem x) ∧ k s' = .ok () sPost := by
  have stored : (storeU32 sbuf 0 tagU32 >>= fun _ => storeU8 sbuf 4 bump >>= fun _ =>
      storeU64 (sbuf + 8) 0 sbuf >>= fun _ => storeU64 (sbuf + 8) 8 4 >>= fun _ =>
      storeU64 (sbuf + 8) 16 keySeedPtr >>= fun _ => storeU64 (sbuf + 8) 24 32 >>= fun _ =>
      storeU64 (sbuf + 8) 32 (sbuf + 4) >>= fun _ => storeU64 (sbuf + 8) 40 1 >>= fun _ =>
      storeU64 (sbuf + 56) 0 (sbuf + 8) >>= fun _ => storeU64 (sbuf + 56) 8 3 >>= fun _ => pure ()) s =
        .ok () _ := rfl
  obtain ⟨s', hSp, hH, hC, -, -, ⟨hP, hSlots⟩, hBuf, hOut, hk⟩ := pda3_stores_bind_ok (k := pure ()) hNW stored
  have only := OnlyMem.bind (fun _ _ _ run => by cases run; rfl) (fun _ => .bind (fun _ _ _ run => by cases run; rfl)
    fun _ => .bind (.store64 _ _ _) fun _ => .bind (.store64 _ _ _) fun _ => .bind (.store64 _ _ _) fun _ =>
    .bind (.store64 _ _ _) fun _ => .bind (.store64 _ _ _) fun _ => .bind (.store64 _ _ _) fun _ =>
    .bind (.store64 _ _ _) fun _ => .bind (.store64 _ _ _) fun _ => fun _ _ _ run => by cases run; rfl) _ _ _ stored
  cases hk
  exact ⟨_, hSp, hH, hC, hP, hSlots, only, hBuf, hOut, hOk⟩

theorem signed_prep_sA (b : TxSlotBundle c metas signers ix pid count) {src dst mint auth : Fin count}
    {amount : UInt64} {dec : UInt8} {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8} {s0 t : SvmState}
    (hSpLo : 449 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : CPI.tokenTransferCheckedSigned (b.slotPtr token.val) (b.slotPtr src.val) (b.slotPtr mint.val)
      (b.slotPtr dst.val) (b.slotPtr auth.val) amount dec tagU32 keySeedPtr bump s0 = .ok () t) :
    ∃ a sA, a.toNat + 104 = s0.stackSp.toNat ∧ 344 ≤ a.toNat ∧ a.toNat ≤ STACK_MEM_HI.toNat ∧
      sA.cpiHandler = s0.cpiHandler ∧ sA.callerProgramId = s0.callerProgramId ∧
      sA.callerSlotPrivileges = s0.callerSlotPrivileges ∧
      sA.callerSlots = s0.callerSlots ∧ sA.stackSp = a ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → sA.mem x = s0.mem x) ∧
      sA = { s0 with mem := sA.mem, stackSp := sA.stackSp } ∧
      sA.readU64 a = b.slotPtr src.val ∧ sA.readU64 (a + 8) = b.slotPtr mint.val ∧
      sA.readU64 (a + 16) = b.slotPtr dst.val ∧ sA.readU64 (a + 24) = b.slotPtr auth.val ∧
      Pda3BufAt sA (a + 32) tagU32 keySeedPtr bump ∧
      mirrorExecTransferChecked (b.slotPtr token.val) a amount dec (a + 32 + 56) sA = .ok () t := by
  have : (104 : UInt64).toNat = 104 := rfl
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  unfold CPI.tokenTransferCheckedSigned at run
  obtain ⟨a, sA0, hSpEq, hAHi, hH0, hC0, hP0, hL0, hSp0, hS0, hOut0, r0, r1, r2, r3, run⟩ :=
    alloc_store4_ptrs (n := 104) (by decide) (by decide) (by omega) hSpHi run
  have ha32 := ptr_add (b := a) 32 32 (by omega)
  rw [show a + 40 = a + 32 + 8 from (u64_add_assoc a 32 8).symm,
    show a + 88 = a + 32 + 56 from (u64_add_assoc a 32 56).symm] at run
  obtain ⟨sA, hASp, hAH, hAC, hAPriv, hALens, hAS, hPdaBuf, hPdaOut, hExec⟩ := pda3_stores_lens (by omega) run
  have hEq (off : UInt64) (ho : off.toNat ≤ 24) : sA.readU64 (a + off) = sA0.readU64 (a + off) :=
    have := u64_add_toNat_noWrap (a := a) (b := off) (by omega)
    have : (8 : UInt64).toNat = 8 := rfl
    readU64_eq_of_memEqRange (by omega) fun x hx =>
      hPdaOut x fun hin => Nat.not_lt_of_le (ha32 ▸ hin.1) (Nat.lt_of_lt_of_le hx.2 (by omega))
  exact ⟨a, sA, hSpEq, by omega, hAHi, hAH.trans hH0, hAC.trans hC0, hAPriv.trans hP0, hALens.trans hL0,
    hASp.trans hSp0, fun x hx => (hPdaOut x (by
      unfold inSpanNat
      omega)).trans (hOut0 x (by
      unfold inSpanNat
      omega)), by
      rw [hS0] at hAS
      exact hAS,
    (u64_add_0 a ▸ hEq 0 (by decide)).trans r0, (hEq 8 (by decide)).trans r1,
    (hEq 16 (by decide)).trans r2, (hEq 24 (by decide)).trans r3, hPdaBuf, hExec⟩
end LeanSVM.Verify.Token2022Transfer
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.Token2022Transfer."
