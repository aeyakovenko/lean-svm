import LeanSVM.Verify.CalleeAnswers
import LeanSVM.Verify.StepHandler

/-! `Runs` for a `StepHandler.withLoop` handler (lean-svm#235). -/
set_option autoImplicit false

namespace LeanSVM.Verify.StepHandler
open LeanSVM LeanSVM.Verify Query ConstructiveChainAuto VerifiedHandler PassedWalk Handler HandlerContract
open LeanSVM.Verify.CalleeAnswers (opened offsets_of_opened ownChange_refl)

private theorem encodes_holding {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {b : TxSlotBundle c ms sg ix pid ms.length} {j : Fin ms.length} {tbl : ByteArray} {s : SvmState}
    (m : Mem b (holding b j tbl) s) (ks : (ms.map TxAccMeta.key).Nodup)
    (all : ∀ i : Fin ms.length, b.nonDup i = true) :
    Contract.Encodes c ⟨pid, opened ms, sg⟩
      (fun k => if k = b.key j then { c.acctOrEmpty k with data := tbl } else c.acctOrEmpty k) s := by
  intro i hi key _ _
  dsimp only
  have hi' : i < ms.length := by simpa only [opened, List.length_map] using hi
  let fi : Fin ms.length := ⟨i, hi'⟩
  let p := b.slotPtr i
  let a := b.acct fi
  have ke : key = ms[i].key := by simp only [key, opened, List.getElem_map]
  have nd := all fi
  have info := b.slot_info nd
  have sp := header_span (b := b) nd
  have hdr : AccMemUnchanged b.sPre s p 88 := fun x hx => (m.rest x fun h =>
    h.elim (fun lo => Nat.not_le.mpr lo (Nat.le_trans sp.1 hx.1)) (header_apart (b := b) nd x hx.1 hx.2)).symm
  have f := b.slot_hdr_info_of_unchanged nd hdr
  have sm : (UInt64.ofNat a.data.size).toNat = a.data.size :=
    UInt64.toNat_ofNat_of_lt' (by
      have h := info.2.1
      change p.toNat + 88 + a.data.size + ABI.maxPermittedDataIncrease.toNat < UInt64.size at h
      omega)
  have ac : a = c.acctOrEmpty key := ke ▸ rfl
  rw [show accPtr ACC_MEM_LO (txAccSpecs c (opened ms) sg) i = p by
    change accPtr ACC_MEM_LO (txAccSpecs c (opened ms) sg) i = accPtr ACC_MEM_LO (txAccSpecs c ms sg) i
    unfold accPtr txAccSpecs
    rw [offsets_of_opened]]
  unfold readChainAcctFromSlot
  dsimp only
  rw [show readPubkey s (AccountView.ownerPtr p) = a.owner from f.2.1,
    show s.readU64 (p + ABI.accLamportsOffset) = a.lamports from
      (hdr.readU64 sp (by decide)).symm.trans info.2.2.2.2.2.1, f.2.2.1, sm,
    show readByteArray s (AccountView.dataPtr p) a.data.size = holding b j tbl fi from m.data fi nd, ac]
  by_cases hEq : key = b.key j
  · have ie : fi = j := Fin.ext ((List.Nodup.getElem_inj ks
      (hi := by simpa only [List.length_map] using hi') (hj := by simpa only [List.length_map] using j.isLt)).mp (by
        simp only [List.getElem_map]
        exact ke.symm.trans hEq))
    rw [ite_eq_left hEq, ie, show holding b j tbl j = tbl from ite_eq_left rfl]
    exact rebuilt _ _ (acct_key c key) _
  · rw [ite_eq_right hEq, show holding b j tbl fi = a.data from
      ite_eq_right (fun (h : fi = j) => hEq (ke.trans (congrArg b.key h))), ac]
    exact rebuilt _ _ (acct_key c key) _

/-- `Runs` for a `StepHandler.withLoop` handler: zero CPI, updates only data of its owned writable table account. -/
theorem runs_of_step {c : Chain} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {n : Nat} {len : UInt64} {α β : Type} (h : UInt64 → Handler 1 (Fin n) len α β) (l : Loop n α)
    (safe : (withLoop h l c.slot).toUpdateN.Safe) (bound : (withLoop h l c.slot).toUpdateN.Bounded)
    (refines : l.Refines) (checked : Checked h l) {accounts : List (Pubkey × Bool × Bool)}
    (whole : accounts.length = n) (caller : Pubkey) {dupErr : UInt64} {data : List UInt8}
    (dataIs : ix.data.toList = data) (signers : ∀ key, key ∈ sg ↔ ∃ w, (key, w, true) ∈ accounts)
    (unique : (accounts.map Prod.fst).Nodup) (bounds : AgaveTxBounds c (metasOf accounts) sg ix)
    (succeeds : ∀ inner linked returns, CpiPolicyNested pid inner → PinnedUnlinked linked →
      ∃ post, Handler.entry (withLoop h l) getClockSlot dupErr ACC_MEM_LO
        { serializeTxWithCpi c (metasOf accounts) sg ix pid inner with
          linkedCalleeProgs := linked, cpiReturnDataHandler := returns } = .ok () post)
    (fits : n < 2 ^ 64 := by decide) :
    Runs caller pid (Handler.entry (withLoop h l) getClockSlot dupErr) data accounts c := by
  refine ⟨sg, ix, dataIs, signers, unique, bounds, fun inner linked returns policy unlinked => ?_⟩
  obtain ⟨post, run⟩ := succeeds inner linked returns policy unlinked
  refine ⟨post, run, ?_⟩
  let ms := metasOf accounts
  let st := { serializeTxWithCpi c ms sg ix pid inner with
    linkedCalleeProgs := linked, cpiReturnDataHandler := returns }
  have ks : (ms.map TxAccMeta.key).Nodup := by
    simp only [ms, metasOf, List.map_map]
    exact unique
  have lst : ms.length = n := by simpa only [ms, metasOf, List.length_map] using whole
  obtain ⟨cnt, v, new, _, _, _, long, _, sat, read, comp, -, at_, -, -, -, -, -, -, -, -, -, wrote,
    -, -, -, -, -, isB, -, -⟩ :=
    Handler.ran_from (withLoop h l) safe bound bounds (st := st) rfl rfl rfl rfl run fits
  subst isB
  let b := canonical bounds pid
  let pi := prefixIndex n cnt
  let x := trailingInputs c ms sg ix pid pi n
  let cur := trailingCursor b pi n
  let j := pi l.table
  have full : ∀ i : Fin n, b.nonDup (pi i) = true := fun i => (at_ i).1
  obtain ⟨_, w, clk, rfl⟩ := fwd_getClockSlot_at_entry st rfl
  have run' : (withLoop h l c.slot).run (pure c.slot) cur w = .ok () post := by
    unfold Handler.entry at run
    rw [withPrefixTrailing_run n dupErr _ b
      (validSerializedInput_of_mem_eq (s1 := serializeTx c ms sg ix pid) (s2 := st) rfl
        (serializeTx_valid_input_of_bounds c ms sg ix pid bounds)) cnt full] at run
    exact (CheckedDispatch.bind_ok clk.run).symm.trans run
  have frm : MemStackOr b.sPre w (fun _ => False) := fun a ha => clk.mem a ha
  have apt : ∀ p ∈ (h c.slot).distinct, x.key p.1 ≠ x.key p.2 := by
    have en : SolanaM.require (decide (cur.ix.len >= len)) Err.invalidInstructionData w = .ok () w :=
      (require_ok_iff ..).mpr ⟨decide_eq_true (UInt64.le_iff_toNat_le.mpr (b.ixSlice_len_toNat.symm ▸ long)), rfl⟩
    obtain ⟨_, _, rr, _⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp ((CheckedDispatch.bind_ok en).symm.trans run')
    let u := (withLoop h l c.slot).toUpdateN
    rw [u.read.valid (decodeTrailing (l := len.toNat) b pi full (t := w) frm long n cnt) (bound x long)] at rr
    cases hR : u.read.eval x with
    | error _ =>
      rw [hR] at rr
      cases rr
    | ok _ => exact ((guardedRead_eval_ok_iff _ _ _ _ x _).mp hR).2.1
  obtain ⟨wr, bef, mem, sz, sil, wh⟩ := run_loop bounds safe bound cnt full long sat apt read comp frm
  rw [wh] at run'
  have lps := loop_runs refines bounds cnt full v (checked _ _ _ sat read) mem sz
    (sil.trans (congrArg SvmState.cpiCalls (getClockSlot_frame clk.run)))
  cases fld : l.result v ix (startTable h l x v c.slot new) with
  | error _ =>
    rw [fld] at lps
    obtain ⟨_, lp⟩ := lps
    simp only [Bind.bind, SolanaM.bind, lp] at run'
    cases run'
  | ok tbl =>
    rw [fld] at lps
    obtain ⟨done, lp, held, tSz, cls⟩ := lps
    replace run' := (CheckedDispatch.bind_ok lp).symm.trans run'
    let ev := (h c.slot).event v c.slot new
    obtain ⟨_, log, -⟩ := Contract.logged ev.id ev.a ev.b ev.c ev.d done
    have lgs : ∃ lg, post = { done with logs := lg } := by
      have rL := log.run
      cases run'.symm.trans rL
      cases rL
      exact ⟨_, rfl⟩
    obtain ⟨lg, rfl⟩ := lgs
    have own : (c.acctOrEmpty (b.key j)).owner = pid := wrote.owned _ (List.mem_ofFn.mpr ⟨0, rfl⟩)
    have enc := encodes_holding held ks (fun i => full ⟨i.val, lst ▸ i.isLt⟩)
    let om := opened ms
    have aEq : ∀ a ∈ accounts, (commitIx c om sg { done with logs := lg }).acctOrEmpty a.1 =
        if a.1 = b.key j then { c.acctOrEmpty a.1 with data := tbl } else c.acctOrEmpty a.1 := by
      intro a ma
      have cmt : (commitIx c om sg { done with logs := lg }).accts a.1 = (commitIx c om sg done).accts a.1 :=
        congrFun (commitIxAcctsGo_logs om (txAccSpecs c om sg) done lg 0 om _ _) a.1
      have wO : metaIsWritable om a.1 = true := List.any_eq_true.mpr ⟨{ key := a.1, isWritable := true },
        List.mem_map_of_mem (List.mem_map_of_mem ma), by simp only [beq_self_eq_true, Bool.and_self]⟩
      unfold Chain.acctOrEmpty
      rw [cmt, commitIx_of_encodes enc a.1, wO, ite_eq_left rfl]
      rfl
    have hC : ({ done with logs := lg } : SvmState).cpiCalls = [] := cls
    rw [cls] at aEq
    refine ⟨fun a ma => ?_, ?_, by
      rw [hC]
      exact fun _ h => nomatch h⟩
    · change OwnChanges pid a.2.1 (pubkeyToBytes a.1) _ ({ done with logs := lg } : SvmState).cpiCalls _ ∧ _
      rw [hC]
      unfold OwnChanges
      dsimp only
      rw [aEq a ma]
      by_cases sk : a.1 = b.key j
      · rw [ite_eq_left sk]
        have wF : a.2.1 = true := by
          obtain ⟨_, mm, hit⟩ := List.any_eq_true.mp wr
          obtain ⟨a', ma', rfl⟩ := List.mem_map.mp mm
          obtain ⟨i1, hi1, rfl⟩ := List.mem_iff_getElem.mp ma'
          obtain ⟨i2, hi2, rfl⟩ := List.mem_iff_getElem.mp ma
          have ⟨h1, h2⟩ := (Bool.and_eq_true ..).mp hit
          exact ((List.Nodup.getElem_inj unique (hi := by simpa only [List.length_map] using hi1)
            (hj := by simpa only [List.length_map] using hi2)).mp
            (by simpa only [List.getElem_map] using (beq_iff_eq.mp h1).trans sk.symm)) ▸ h2
        refine ⟨⟨fun hF => absurd (wF.symm.trans hF) (by decide),
          fun hNe => absurd (congrArg pubkeyToBytes (sk ▸ own)) hNe, fun hNe => absurd rfl hNe⟩, ?_⟩
        simpa only [Array.length_toList] using sk ▸ tSz
      · rw [ite_eq_right sk]
        exact ⟨ownChange_refl .., rfl⟩
    · rw [cls]
      refine congrArg List.sum (List.map_congr_left fun a ma => ?_)
      dsimp only
      rw [aEq a ma]
      split
      all_goals rfl

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.StepHandler.runs_of_step"

end LeanSVM.Verify.StepHandler
