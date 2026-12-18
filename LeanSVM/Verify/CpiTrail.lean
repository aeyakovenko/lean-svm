import LeanSVM.Verify.TxCpiFrameAuto
import LeanSVM.Verify.LinkedCpiAuto
import LeanSVM.Verify.CpiInvokeAuto
import LeanSVM.Verify.Hygiene
import LeanSVM.Compiler.SourceSimulation
import LeanSVM.Verify.Specs

/-! Reorder a variable read-only tail of CPI account pairs into canonical meta and info batches.
    Only the account headers are read. All stores are confined to two disjoint stack slices. -/

open LeanSVM LeanSVM.Verify LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Compiler.SourceSimulation (stepState)
namespace LeanSVM.Verify.CpiTrail

private def putMeta (p v : Ptr) (st : SvmState) := stepState (CPI.writeMeta p v 0 0 st)
private def putInfo (q a : Ptr) (st : SvmState) := stepState (CPI.writeAccountInfo q a st)

private theorem meta_out {p : Ptr} (v : Ptr) (s : SvmState) (fit : p.toNat + 16 ≤ 2 ^ 64) :
    memEqOutside (putMeta p v s).mem s.mem (inSpanNat p 10) :=
  (writeMeta_ok_spec p v 0 0 s (putMeta p v s) fit rfl).2.2.2.2.2.2.2

private theorem info_out {q : Ptr} (a : Ptr) (s : SvmState) (fit : q.toNat + 56 ≤ 2 ^ 64) :
    memEqOutside (putInfo q a s).mem s.mem (inSpanNat q 51) :=
  (writeAccountInfo_ok_spec q a s (putInfo q a s) fit rfl).2.2.2.2.2.2.2.2.2.2.2

private theorem byte_congr {s t : SvmState} {p x : Ptr} {v : UInt8} (eq : s.mem x = t.mem x) :
    (s.writeU8 p v).mem x = (t.writeU8 p v).mem x := by
  simp only [SvmState.writeU8, eq]

private theorem word_congr {s t : SvmState} {p x : Ptr} {v : UInt64} (eq : s.mem x = t.mem x) :
    (s.writeU64 p v).mem x = (t.writeU64 p v).mem x := by
  simp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8, eq]

private theorem meta_eq {s t : SvmState} {x : Ptr} (p v : Ptr) (same : s.mem x = t.mem x) :
    (putMeta p v s).mem x = (putMeta p v t).mem x := by
  simp only [putMeta, stepState, CPI.writeMeta, storeU64, rawStoreU64, storeU8, rawStoreU8, Bind.bind,
    SolanaM.bind]
  exact byte_congr (byte_congr (word_congr same))

private theorem info_eq {s t : SvmState} {x a : Ptr} (q : Ptr) (same : s.mem x = t.mem x)
    (above : MemStackOr t s (fun _ => False)) (ha : inAccMem a 88) :
    (putInfo q a s).mem x = (putInfo q a t).mem x := by
  have byte (k : UInt64) (hk : k.toNat + 1 ≤ 88) : s.mem (a + k) = t.mem (a + k) :=
    stackOnly_preserves_readU8 above (inAccMem_sub ha hk)
  have len := stackOnly_preserves_readU64 above (inAccMem_sub ha (off := ABI.accDataLenOffset) (by decide))
  simp only [putInfo, stepState, CPI.writeAccountInfo, AccountView.dataLen, rawLoadU64, rawLoadU8,
    storeU64, rawStoreU64, storeU8, rawStoreU8, Bind.bind, SolanaM.bind, len, SvmState.readU8,
    byte ABI.accIsSignerOffset (by decide), byte ABI.accIsWritableOffset (by decide),
    byte ABI.accIsExecutableOffset (by decide)]
  iterate 3 apply byte_congr
  iterate 6 apply word_congr
  exact same

private theorem commute {p q a : Ptr} (v : Ptr) (s : SvmState)
    (sep : p.toNat + 16 ≤ q.toNat) (fit : q.toNat + 56 ≤ STACK_MEM_HI.toNat)
    (ha : inAccMem a 88) : putInfo q a (putMeta p v s) = putMeta p v (putInfo q a s) := by
  have high : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  suffices eq : (putInfo q a (putMeta p v s)).mem = (putMeta p v (putInfo q a s)).mem from
    congrArg (fun m => {s with mem := m}) eq
  funext x
  by_cases left : x.toNat < q.toNat
  · have outside : ¬inSpanNat q 51 x := fun h => Nat.not_le.mpr left h.1
    exact (info_out a _ (by omega) _ outside).trans (meta_eq p v (info_out a s (by omega) _ outside)).symm
  · have outside : ¬inSpanNat p 10 x := fun h => Nat.not_lt.mpr (by omega) h.2
    have above := stackOnly_of_memEqOutside (s := s) (s' := putMeta p v s) (fun y hy =>
      meta_out v s (by omega) y fun h => hy (Nat.lt_of_lt_of_le h.2 (by omega)))
    exact (info_eq q (meta_out v s (by omega) _ outside) above ha).trans (meta_out v _ (by omega) _ outside).symm

private theorem swap_one {p q a : Ptr} (v : Ptr)
    (sep : p.toNat + 16 ≤ q.toNat) (fit : q.toNat + 56 ≤ STACK_MEM_HI.toNat)
    (ha : inAccMem a 88) :
    (CPI.writeMeta p v 0 0 >>= fun _ => CPI.writeAccountInfo q a) =
      (CPI.writeAccountInfo q a >>= fun _ => CPI.writeMeta p v 0 0) :=
  funext fun s => congrArg (SvmStep.ok ()) (commute v s sep fit ha)

private theorem cross {p q : Ptr} {vs : List AccountView} (v : Ptr)
    (sep : p.toNat + 16 ≤ q.toNat) (fit : q.toNat + 56 * vs.length ≤ STACK_MEM_HI.toNat)
    (mems : ∀ a ∈ vs, inAccMem a 88) :
    (CPI.writeMeta p v 0 0 >>= fun _ => writeInfosList q vs) =
      (writeInfosList q vs >>= fun _ => CPI.writeMeta p v 0 0) := by
  induction vs generalizing q with
  | nil => simp [writeInfosList]
  | cons a vs ih =>
    simp only [List.length_cons, Nat.mul_succ] at fit
    have high : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have small : (56 : UInt64).toNat = 56 := rfl
    have off : (q + 56).toNat = q.toNat + 56 := u64_add_toNat_noWrap (by omega)
    rw [writeInfosList, ← bind_assoc, swap_one v sep (by omega) (mems a List.mem_cons_self), bind_assoc,
      ih (q := q + 56) (by omega) (by omega) (fun x h => mems x (List.mem_cons_of_mem _ h)), bind_assoc]

def afterInfos (q : Ptr) : List AccountView → Ptr
  | [] => q
  | _ :: vs => afterInfos (q + 56) vs

private theorem snoc (a : AccountView) (q : Ptr) (vs : List AccountView) :
    writeInfosList q (vs ++ [a]) = (writeInfosList q vs >>= fun _ => CPI.writeAccountInfo (afterInfos q vs) a) ∧
    afterInfos q (vs ++ [a]) = afterInfos q vs + 56 := by
  induction vs generalizing q with
  | nil => simp [afterInfos, writeInfosList]
  | cons _ vs ih =>
    simp only [List.cons_append, afterInfos, writeInfosList, (ih (q + 56)).1, (ih (q + 56)).2, bind_assoc, and_self]

/-- A tail of read-only accounts written in one traversal, alternating meta and info stores. -/
def pairs (p q : Ptr) : List AccountView → SolanaM Unit
  | [] => pure ()
  | a :: vs => do
    CPI.writeMeta p a 0 0
    CPI.writeAccountInfo q a
    pairs (p + 16) (q + 56) vs

/-- A fixed prefix of infos followed by a variable tail of interleaved pairs has the same effect
    as writing the entire meta list first. Meta bytes never alias infos or account headers. -/
theorem interleave {p q : Ptr} {front trail : List AccountView}
    (sep : p.toNat + 16 * trail.length ≤ q.toNat)
    (fit : q.toNat + 56 * (front ++ trail).length ≤ STACK_MEM_HI.toNat)
    (mems : ∀ a ∈ front ++ trail, inAccMem a 88) :
    (writeMetasList p (trail.map fun a => (a, 0, 0)) >>= fun _ => writeInfosList q (front ++ trail)) =
      (writeInfosList q front >>= fun _ => pairs p (afterInfos q front) trail) := by
  induction trail generalizing p front with
  | nil => simp [writeMetasList, pairs]
  | cons a vs ih =>
    have eq : front ++ a :: vs = (front ++ [a]) ++ vs := by simp
    have high : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have small : (16 : UInt64).toNat = 16 := rfl
    have size := fit
    simp only [List.length_append, List.length_cons, Nat.mul_succ] at sep size
    have off : (p + 16).toNat = p.toNat + 16 := u64_add_toNat_noWrap (by omega)
    have swap := cross (p := p) (q := q) (vs := front) a (by omega) (by omega)
      (fun x h => mems x (List.mem_append_left _ h))
    rw [eq] at fit mems ⊢
    rw [List.map_cons, writeMetasList, bind_assoc, ih (by omega) fit mems, (snoc a q front).1,
      (snoc a q front).2, bind_assoc, ← bind_assoc, swap, bind_assoc, pairs]

/-- Full account headers visited by a read-only traversal, in cursor order. -/
inductive Walk (s : SvmState) : Ptr → List AccountView → Prop where
  | done {a} : Walk s a []
  | step {a b vs} : inAccMem a 88 → s.mem a = ABI.nonDupMarker →
      AccountView.nextCursor a s = .ok b s → Walk s b vs → Walk s a (a :: vs)

private theorem pairFrame {p q : Ptr} (a : AccountView) (s : SvmState)
    (hp : p.toNat + 16 ≤ STACK_MEM_HI.toNat) (hq : q.toNat + 56 ≤ STACK_MEM_HI.toNat) :
    MemStackOr s (putInfo q a (putMeta p a s)) (fun _ => False) := by
  have high : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  refine stackOnly_of_memEqOutside fun x hx => ?_
  exact (info_out a _ (by omega) x fun h => hx (Nat.lt_of_lt_of_le h.2 (by omega))).trans
    (meta_out a _ (by omega) x fun h => hx (Nat.lt_of_lt_of_le h.2 (by omega)))

private theorem stepOff (p i k : UInt64) : p + (i + 1) * k = p + i * k + k := by
  rw [UInt64.add_mul, UInt64.one_mul, UInt64.add_assoc]

/-- Removing the successful header checks and cursor reads leaves exactly the paired writes. -/
theorem Walk.run {s u : SvmState} {a mp ip i n : Ptr} {vs : List AccountView}
    {req : AccountView → SolanaM Unit} {loop : AccountView → UInt64 → SolanaM Unit}
    (walk : Walk s a vs)
    (check : ∀ a (t : SvmState), t.mem a = ABI.nonDupMarker → req a t = .ok () t)
    (step : ∀ a j, j < n → loop a j = TxCpiFrameAuto.readonlyTrailStep req mp ip n loop a j)
    (count : i.toNat + vs.length = n.toNat)
    (mf : (mp + i * 16).toNat + 16 * vs.length ≤ STACK_MEM_HI.toNat)
    (inf : (ip + i * 56).toNat + 56 * vs.length ≤ STACK_MEM_HI.toNat)
    (above : MemStackOr s u (fun _ => False)) :
    (if i < n then loop a i else pure ()) u = pairs (mp + i * 16) (ip + i * 56) vs u := by
  induction walk generalizing i u with
  | done =>
    have stop : ¬ i < n := by
      rw [UInt64.lt_iff_toNat_lt]
      simp only [List.length_nil] at count
      omega
    rw [ite_eq_right stop, pairs]
  | @step a b vs ha nd next _ ih =>
    simp only [List.length_cons, Nat.mul_succ] at mf inf count
    have lt : i < n := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have bound := n.toNat_lt
    let p := mp + i * 16
    let q := ip + i * 56
    let t := putInfo q a (putMeta p a u)
    have hi : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have same : MemStackOr s t (fun _ => False) :=
      above.trans_same (pairFrame (p := mp + i * 16) (q := ip + i * 56) a u (by omega) (by omega))
    have hdr {w : SvmState} (h : MemStackOr s w (fun _ => False)) : w.mem a = s.mem a :=
      stackOnly_preserves_readU8 h (ha.mono (by decide))
    have nc := LinkedCpiAuto.nextCursor_of_hdr_agree (hdr same)
      (fun _ => stackOnly_preserves_readU64 same (inAccMem_sub ha (by decide))) next
    rw [ite_eq_left lt, step a i lt, TxCpiFrameAuto.readonlyTrailStep, pairs]
    have ok := check a u ((hdr above).trans nd)
    simp only [Bind.bind, SolanaM.bind, ok]
    change (if i + 1 < n then AccountView.nextCursor a >>= fun z => loop z (i + 1) else pure ()) t =
      pairs (p + 16) (q + 56) vs t
    have small : (1 : UInt64).toNat = 1 := rfl
    have inc : (i + 1).toNat = i.toNat + 1 := u64_add_toNat_noWrap (by omega)
    have s16 : (16 : UInt64).toNat = 16 := rfl
    have s56 : (56 : UInt64).toNat = 56 := rfl
    have tail := ih (i := i + 1) (by omega) (by
      rw [stepOff, u64_add_toNat_noWrap (by omega)]
      omega) (by
      rw [stepOff, u64_add_toNat_noWrap (by omega)]
      omega) same
    rw [stepOff, stepOff] at tail
    refine Eq.trans ?_ tail
    split
    · simp only [Bind.bind, SolanaM.bind, nc]
    · rfl

end LeanSVM.Verify.CpiTrail
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CpiTrail."
