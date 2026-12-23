import LeanSVM.Verify.DslPdaExtSpec
import LeanSVM.Verify.DslStageCheckKit
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslPdaSeedFrame

A handler that writes to an account that also holds seeds (`lean-svm#137`). A pool is the usual case: its address has
seeds from its own data, and its totals change in the same call.
`PdaSeeds.flatBytes_writeWords`: writes that do not overlap a seed (`PdaSeeds.apartFrom`) leave the seeds unchanged.
`key_writeWords`: the same for one key, such as the key of the program to call.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslPdaExt

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.TxForward TxCommitFrame LeanSVM.Verify.DslStageRunKit LeanSVM.Verify.DslPostStage

variable {ι : Type} [DecidableEq ι]

omit [DecidableEq ι] in
private theorem readU64_congr_bytes {d₁ d₂ : ByteArray} {o : Nat}
    (h : ∀ k, o ≤ k → k < o + 8 → byteArrayRead d₁ k = byteArrayRead d₂ k) :
    byteArrayReadU64 d₁ o = byteArrayReadU64 d₂ o := by
  unfold byteArrayReadU64 byteArrayReadU32
  rw [h o (by omega) (by omega), h (o + 1) (by omega) (by omega), h (o + 2) (by omega) (by omega),
    h (o + 3) (by omega) (by omega), h (o + 4) (by omega) (by omega), h (o + 4 + 1) (by omega) (by omega),
    h (o + 4 + 2) (by omega) (by omega), h (o + 4 + 3) (by omega) (by omega)]

omit [DecidableEq ι] in
private theorem readPubkey_congr_bytes {d₁ d₂ : ByteArray} {o : Nat}
    (h : ∀ k, o ≤ k → k < o + 32 → byteArrayRead d₁ k = byteArrayRead d₂ k) :
    byteArrayReadPubkey d₁ o = byteArrayReadPubkey d₂ o := by
  unfold byteArrayReadPubkey
  rw [readU64_congr_bytes (o := o) fun k h1 h2 => h k (by omega) (by omega),
    readU64_congr_bytes (o := o + 8) fun k h1 h2 => h k (by omega) (by omega),
    readU64_congr_bytes (o := o + 16) fun k h1 h2 => h k (by omega) (by omega),
    readU64_congr_bytes (o := o + 24) fun k h1 h2 => h k (by omega) (by omega)]

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

omit [DecidableEq ι] in
/-- Bytes of account data that no write overlaps. -/
private theorem midAcct_byte (b : TxSlotBundle c ms sg ix pid ms.length) {q r : Fin ms.length}
    (hq : b.nonDup q = true) (hr : b.nonDup r = true) {fs : Contract.Words} (w : SvmState)
    (hFit : Contract.Fits (b.acct q).data.size fs) {k : Nat} (hk : k < (b.acct r).data.size)
    (hOut : r = q → ∀ f ∈ fs, k < f.1.toNat ∨ f.1.toNat + 8 ≤ k) :
    byteArrayRead (midAcct b (Contract.writeWords (b.dataPtr q) w fs) r).data k =
      byteArrayRead (midAcct b w r).data k := by
  unfold midAcct
  rw [byteArrayRead_readByteArray _ _ _ _ hk, byteArrayRead_readByteArray _ _ _ _ hk]
  have hData : ∀ j, b.nonDup j = true → (b.dataPtr j).toNat + (b.acct j).data.size < 2 ^ 64 := fun j hj => by
    have hInfo := b.slot_info hj
    have hD : (b.dataPtr j).toNat = (b.slotPtr j).toNat + 88 :=
      u64_add_toNat_noWrap (by
        change _ + 88 < _
        omega)
    omega
  have hR := hData r hr
  have hK : (b.dataPtr r + UInt64.ofNat k).toNat = (b.dataPtr r).toNat + k := u64_add_ofNat_toNat_noWrap (by omega)
  by_cases hEq : r = q
  · subst hEq
    have hF : ∀ f ∈ fs, (b.dataPtr r + f.1).toNat = (b.dataPtr r).toNat + f.1.toNat := fun f hf =>
      u64_add_toNat_noWrap (by
        have := hFit f hf
        omega)
    refine DslStageCheckKit.writeWords_mem_outside _ _ _ _ (fun f hf => ?_) fun f hf hIn => ?_
    · have := hFit f hf
      have := hF f hf
      omega
    · have h8 : (8 : UInt64).toNat = 8 := rfl
      have := hOut rfl f hf
      have := hF f hf
      unfold inSpan at hIn
      omega
  · have hClean : r.val ∉ [q].map Fin.val := fun h => hEq (Fin.ext (by simpa using h))
    have hUnch := (b.slot_unchanged_of_memStackOr
      ((writeWords_memStackOr w hq hFit).weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots) hr hClean).2
    have hSz : (UInt64.ofNat (b.acct r).data.size).toNat = (b.acct r).data.size := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    exact (hUnch _ (by
      unfold inSpan
      omega)).symm

private theorem apart_out {i j : ι} {o n : Nat} {off : UInt64}
    (h : (j != i || decide (o + n ≤ off.toNat) || decide (off.toNat + 8 ≤ o)) = true) (hEq : j = i) {k : Nat}
    (h1 : o ≤ k) (h2 : k < o + n) : k < off.toNat ∨ off.toNat + 8 ≤ k := by
  subst hEq
  simp only [bne_self_eq_false, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at h
  omega

private theorem PdaSeedItem.bytes_writeWords (item : PdaSeedItem ι) (b : TxSlotBundle c ms sg ix pid ms.length)
    (index : ι → Fin ms.length) (hInj : ∀ i j, index i = index j → i = j)
    (full : ∀ i, b.nonDup (index i) = true) {i : ι} {fs : Contract.Words} (w : SvmState)
    (hFit : Contract.Fits (b.acct (index i)).data.size fs) (hFits : item.fits (Query.inputs c ms sg ix pid index))
    (hApart : ∀ f ∈ fs, item.apartFrom i f.1 = true) :
    item.bytes (midInputs b index (Contract.writeWords (b.dataPtr (index i)) w fs)) =
      item.bytes (midInputs b index w) := by
  have hSize : ∀ j, (UInt64.ofNat (b.acct (index j)).data.size).toNat ≤ (b.acct (index j)).data.size := fun j => by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_le _ _
  cases item with
  | none => rfl
  | u64Ix _ => rfl
  | u64Const _ => rfl
  | u64Field j o =>
    have hBnd : o.toNat + 8 ≤ (b.acct (index j)).data.size := Nat.le_trans hFits (hSize j)
    exact congrArg u64ToLeBytes (readU64_congr_bytes fun k h1 h2 =>
      midAcct_byte b (full i) (full j) w hFit (by omega) fun hEq f hf =>
        apart_out (hApart f hf) (hInj _ _ hEq) h1 h2)
  | key key =>
    cases key with
    | program => rfl
    | account _ => rfl
    | owner _ => rfl
    | field j o =>
      have hBnd : o.toNat + 32 ≤ (b.acct (index j)).data.size := Nat.le_trans hFits (hSize j)
      exact congrArg pubkeyToBytes (readPubkey_congr_bytes fun k h1 h2 =>
        midAcct_byte b (full i) (full j) w hFit (by omega) fun hEq f hf =>
          apart_out (hApart f hf) (hInj _ _ hEq) h1 h2)

/-- Writes that do not overlap a key in account data leave it unchanged. -/
theorem key_writeWords (key : Query.Key ι) (b : TxSlotBundle c ms sg ix pid ms.length)
    (index : ι → Fin ms.length) (hInj : ∀ i j, index i = index j → i = j)
    (full : ∀ i, b.nonDup (index i) = true) {i : ι} {fs : Contract.Words} (w : SvmState)
    (hFit : Contract.Fits (b.acct (index i)).data.size fs) (hFits : key.fits (Query.inputs c ms sg ix pid index))
    (hApart : (fs.map Prod.fst).all ((PdaSeedItem.key key).apartFrom i) = true) :
    key.get (midInputs b index (Contract.writeWords (b.dataPtr (index i)) w fs)) = key.get (midInputs b index w) :=
  pubkeyToBytes_injective ((PdaSeedItem.key key).bytes_writeWords b index hInj full w hFit hFits fun f hf =>
    List.all_eq_true.mp hApart f.1 (List.mem_map_of_mem hf))

/-- **Writes that do not overlap a seed leave the seeds unchanged.** `w` is any state, and `fs` are the words that
    the handler writes to account `i`. -/
theorem PdaSeeds.flatBytes_writeWords (seeds : PdaSeeds ι) (b : TxSlotBundle c ms sg ix pid ms.length)
    (index : ι → Fin ms.length) (hInj : ∀ i j, index i = index j → i = j)
    (full : ∀ i, b.nonDup (index i) = true) {i : ι} {fs : Contract.Words} (w : SvmState)
    (hFit : Contract.Fits (b.acct (index i)).data.size fs) (hFits : seeds.fits (Query.inputs c ms sg ix pid index))
    (hApart : seeds.apartFrom i (fs.map Prod.fst) = true) :
    seeds.flatBytes (midInputs b index (Contract.writeWords (b.dataPtr (index i)) w fs)) =
      seeds.flatBytes (midInputs b index w) := by
  have hAll : ∀ f ∈ fs, (seeds.seed1.apartFrom i f.1 = true ∧ seeds.seed2.apartFrom i f.1 = true) ∧
      seeds.seed3.apartFrom i f.1 = true := fun f hf => by
    have h := List.all_eq_true.mp hApart f.1 (List.mem_map_of_mem hf)
    simpa only [Bool.and_eq_true] using h
  unfold PdaSeeds.flatBytes
  rw [seeds.seed1.bytes_writeWords b index hInj full w hFit hFits.2.1 fun f hf => (hAll f hf).1.1,
    seeds.seed2.bytes_writeWords b index hInj full w hFit hFits.2.2.1 fun f hf => (hAll f hf).1.2,
    seeds.seed3.bytes_writeWords b index hInj full w hFit hFits.2.2.2 fun f hf => (hAll f hf).2]

omit [DecidableEq ι] in
/-- Before the first write to account data, the inputs are those of the transaction. -/
theorem midInputs_clean (b : TxSlotBundle c ms sg ix pid ms.length) (index : ι → Fin ms.length)
    (full : ∀ i, b.nonDup (index i) = true) {s : SvmState} (hFrame : MemStackOr b.sPre s (fun _ => False)) :
    midInputs b index s = Query.inputs c ms sg ix pid index := by
  have hAcct : ∀ i, midAcct b s (index i) = b.acct (index i) := fun i =>
    midAcct_unchanged_of_not_mem b (preDirty := []) (hFrame.weaken fun _ h => h.elim) (full i) List.not_mem_nil
  unfold midInputs
  simp only [hAcct]
  rfl

end LeanSVM.Verify.DslPdaExt

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslPdaExt."
