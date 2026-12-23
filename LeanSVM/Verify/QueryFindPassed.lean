import LeanSVM.Verify.QueryTrailingDecode
import LeanSVM.Verify.HandlerMeets

/-!
# What `Query.findPassed` says of the passed accounts

- `findPassed_ok`: the query succeeded, so there is such an account, and the rest of the query read it.
- `findPassed_works`: if there is such an account and no repeated one stands before it, the lookup finds the first one.
- `Attempt.found_passed` and `Attempt.finds_passed` say both of `d.passed`. For a lookup inside another one use the
  first two. The passed accounts are the same there: `Attempt.passed_of_rest` and `rest_of_passed` give the account.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.Query
open LeanSVM LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.ConstructiveChainAuto

variable {ι α : Type} {l : Nat}

/-- The account `key`, as the chain holds it in `acct`, is `wanted`. -/
def Wanted.Is (wanted : Wanted ι) (x : Inputs ι) (key : Pubkey) (acct : ChainAcct) : Prop :=
  match wanted with
  | .key k => key = k.get x
  | .field owner off value minSize _ =>
    acct.owner = owner.get x ∧ minSize.toNat ≤ acct.data.size ∧ byteArrayReadPubkey acct.data off.toNat = value.get x

/-- The lookup alone, on the list of passed accounts. -/
def Wanted.find (wanted : Wanted ι) (x : Inputs ι) (missing dupErr : UInt64) : Except UInt64 TrailEntry :=
  match wanted with
  | .key k => findEval (k.get x) missing dupErr x.rest
  | .field owner off value minSize _ => findOwnedEval (owner.get x) (value.get x) off minSize missing dupErr x.rest

theorem findPassed_eval (wanted : Wanted ι) (missing dupErr : UInt64) (spec : AccountSpec (Option ι))
    (q : Query (Option ι) l α) (x : Inputs ι) :
    (findPassed wanted missing dupErr spec q).eval x =
      wanted.find x missing dupErr >>= fun e =>
        (spec.check none : Query (Option ι) l Unit).eval (x.extend e) >>= fun _ => q.eval (x.extend e) := by
  cases wanted with
  | key _ => rfl
  | field _ _ _ _ _ => rfl

private theorem ownedHit_true {o v : Pubkey} {off minSize : UInt64} {e : TrailEntry}
    (h : ownedHit o v off minSize e = true) :
    e.acct.owner = o ∧ minSize.toNat ≤ e.acct.data.size ∧ byteArrayReadPubkey e.acct.data off.toNat = v := by
  unfold ownedHit at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at h
  exact ⟨h.1, u64_le_ofNat_le (UInt64.not_lt.mp h.2.1), h.2.2⟩

private theorem ownedHit_of {o v : Pubkey} {off minSize : UInt64} {e : TrailEntry}
    (small : e.acct.data.size < 2 ^ 64)
    (h : e.acct.owner = o ∧ minSize.toNat ≤ e.acct.data.size ∧ byteArrayReadPubkey e.acct.data off.toNat = v) :
    ownedHit o v off minSize e = true := by
  unfold ownedHit
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  refine ⟨h.1, UInt64.not_lt.mpr (UInt64.le_iff_toNat_le.mpr ?_), h.2.2⟩
  rw [UInt64.toNat_ofNat_of_lt' small]
  exact h.2.1

private theorem findOwnedEval_ok {o v : Pubkey} {off minSize missing dupErr : UInt64} :
    ∀ {es : List TrailEntry} {e : TrailEntry}, findOwnedEval o v off minSize missing dupErr es = .ok e →
      e ∈ es ∧ ownedHit o v off minSize e = true
  | [], _, h => nomatch h
  | a :: es, e, h => by
    rw [findOwnedEval] at h
    split at h
    · cases h
    · split at h
      · next hit =>
        cases h
        exact ⟨.head _, hit⟩
      · exact ⟨.tail _ (findOwnedEval_ok h).1, (findOwnedEval_ok h).2⟩

theorem Wanted.find_ok {wanted : Wanted ι} {x : Inputs ι} {missing dupErr : UInt64} {e : TrailEntry}
    (h : wanted.find x missing dupErr = .ok e) : e ∈ x.rest ∧ wanted.Is x e.key e.acct := by
  cases wanted with
  | key k => exact ⟨(findEval_ok h).1, (findEval_ok h).2.1⟩
  | field _ _ _ _ _ => exact ⟨(findOwnedEval_ok h).1, ownedHit_true (findOwnedEval_ok h).2⟩

/-- **From success:** one of the passed accounts is the wanted one, it passed `spec`, and the rest of the query read it
as role `none`. -/
theorem findPassed_ok {wanted : Wanted ι} {missing dupErr : UInt64} {spec : AccountSpec (Option ι)}
    {q : Query (Option ι) l α} {x : Inputs ι} {v : α}
    (h : (findPassed wanted missing dupErr spec q).eval x = .ok v) :
    ∃ e ∈ x.rest, wanted.Is x e.key e.acct ∧ (spec.check none : Query (Option ι) l Unit).eval (x.extend e) = .ok () ∧
      q.eval (x.extend e) = .ok v := by
  rw [findPassed_eval] at h
  obtain ⟨e, found, h⟩ := succeeds_bind.mp h
  obtain ⟨⟨⟩, checked, h⟩ := succeeds_bind.mp h
  exact ⟨e, (Wanted.find_ok found).1, (Wanted.find_ok found).2, checked, h⟩

/-- The lookup skips accounts that are not wanted, and stops at the first one that is. -/
theorem Wanted.find_of {wanted : Wanted ι} {x : Inputs ι} (missing dupErr : UInt64) {before after : List TrailEntry}
    {e : TrailEntry} (list : x.rest = before ++ e :: after) (small : e.acct.data.size < 2 ^ 64)
    (is : wanted.Is x e.key e.acct) (fresh : ∀ b ∈ before ++ [e], b.dup = false)
    (others : ∀ b ∈ before, ¬ wanted.Is x b.key b.acct) :
    wanted.find x missing dupErr = .ok e := by
  unfold Wanted.find
  rw [list]
  clear list
  induction before with
  | nil =>
    have new := fresh e (.head _)
    cases wanted with
    | key k =>
      simp only [List.nil_append, findEval, new, Bool.false_eq_true, ite_false, show e.key = k.get x from is, ite_true]
    | field _ _ _ _ _ =>
      simp only [List.nil_append, findOwnedEval, new, Bool.false_eq_true, ite_false, ownedHit_of small is, ite_true]
  | cons b before ih =>
    have new := fresh b (.head _)
    have no := others b (.head _)
    have rest := ih (fun a m => fresh a (.tail _ m)) (fun a m => others a (.tail _ m))
    cases wanted with
    | key k =>
      simp only [List.cons_append, findEval, new, Bool.false_eq_true, ite_false, show ¬ b.key = k.get x from no]
      exact rest
    | field o off v m _ =>
      have skip : ownedHit (o.get x) (v.get x) off m b = false :=
        Bool.eq_false_iff.mpr fun hit => no (ownedHit_true hit)
      simp only [List.cons_append, findOwnedEval, new, Bool.false_eq_true, ite_false, skip]
      exact rest

/-- The first wanted account of a list that has one. -/
theorem first_wanted {wanted : Wanted ι} {x : Inputs ι} {before after : List TrailEntry} {e : TrailEntry}
    (is : wanted.Is x e.key e.acct) :
    ∃ (pre post : List TrailEntry) (e' : TrailEntry), before ++ e :: after = pre ++ e' :: post ∧
      (∀ b ∈ pre ++ [e'], b ∈ before ++ [e]) ∧ wanted.Is x e'.key e'.acct ∧ ∀ b ∈ pre, ¬ wanted.Is x b.key b.acct := by
  induction before with
  | nil => exact ⟨[], after, e, rfl, fun _ m => m, is, fun _ m => nomatch m⟩
  | cons b before ih =>
    by_cases hit : wanted.Is x b.key b.acct
    · refine ⟨[], before ++ e :: after, b, rfl, fun a m => ?_, hit, fun _ m => nomatch m⟩
      obtain rfl := List.mem_singleton.mp m
      exact .head _
    · obtain ⟨pre, post, e', eq, sub, is', others⟩ := ih
      refine ⟨b :: pre, post, e', by rw [List.cons_append, eq, List.cons_append], fun a m => ?_, is', fun a m => ?_⟩
      · rcases List.mem_cons.mp m with rfl | m
        · exact .head _
        · exact .tail _ (sub a m)
      · rcases List.mem_cons.mp m with rfl | m
        · exact hit
        · exact others a m

/-- **For success:** a wanted account `e` is passed, and neither it nor one before it is a repeated account. Then the
lookup finds an `e'` that is wanted too: the first one. It is `e` if only one is wanted. -/
theorem findPassed_works {wanted : Wanted ι} {x : Inputs ι} (missing dupErr : UInt64) {before after : List TrailEntry}
    {e : TrailEntry} (list : x.rest = before ++ e :: after) (small : ∀ b ∈ x.rest, b.acct.data.size < 2 ^ 64)
    (is : wanted.Is x e.key e.acct) (fresh : ∀ b ∈ before ++ [e], b.dup = false) :
    ∃ e' ∈ before ++ [e], wanted.Is x e'.key e'.acct ∧
      ∀ (spec : AccountSpec (Option ι)) (q : Query (Option ι) l α),
        (findPassed wanted missing dupErr spec q).eval x =
          (spec.check none : Query (Option ι) l Unit).eval (x.extend e') >>= fun _ => q.eval (x.extend e') := by
  obtain ⟨pre, post, e', eq, sub, is', others⟩ := first_wanted (before := before) (after := after) is
  refine ⟨e', sub e' (List.mem_append_right _ (.head _)), is', fun spec q => ?_⟩
  rw [findPassed_eval, Wanted.find_of missing dupErr (list.trans eq)
    (small e' (list.trans eq ▸ List.mem_append_right _ (.head _))) is' (fun b m => fresh b (sub b m)) others]
  rfl

end LeanSVM.Verify.Query

namespace LeanSVM.Verify.Attempt
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query

variable {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n)

/-- An account that a lookup found is one of `d.passed`. -/
theorem passed_of_rest {e : TrailEntry} (found : e ∈ d.inputs.rest) {R : Type} (read : ByteArray → R) :
    ∃ a ∈ d.passed read, a.key = e.key ∧ a.old = e.acct := by
  obtain ⟨j, after, rfl⟩ := mem_trailingEntries found
  refine ⟨d.accountAt d.metas[j] read, List.mem_map.mpr ⟨d.metas[j], ?_, rfl⟩, rfl, rfl⟩
  refine List.mem_iff_getElem.mpr ⟨j.val - n, ?_, ?_⟩
  · rw [List.length_drop]
    have := j.isLt
    omega
  · rw [List.getElem_drop]
    simp only [Nat.add_sub_cancel' after, Fin.getElem_fin]

/-- An account of `d.passed`, as the lookups see it. No account before it and not itself is a repeated one if all
accounts of the attempt are `Distinct`. -/
theorem rest_of_passed {R : Type} {read : ByteArray → R} {a : AttemptAccount R} (passed : a ∈ d.passed read) :
    ∃ before e after, d.inputs.rest = before ++ e :: after ∧ e.key = a.key ∧ e.acct = a.old ∧
      (d.Distinct → ∀ b ∈ before ++ [e], b.dup = false) := by
  obtain ⟨m, member, rfl⟩ := List.mem_map.mp passed
  obtain ⟨i, lt, rfl⟩ := List.mem_iff_getElem.mp member
  rw [List.length_drop] at lt
  have here : trailingEntry d.c d.metas d.sg ⟨n + i, by omega⟩ ∈ d.inputs.rest := by
    refine List.mem_map.mpr ⟨⟨n + i, by omega⟩, ?_, rfl⟩
    refine List.mem_iff_getElem.mpr ⟨i, ?_, ?_⟩
    · rw [List.length_drop, List.length_finRange]
      omega
    · rw [List.getElem_drop, List.getElem_finRange]
      rfl
  obtain ⟨before, after, split⟩ := List.append_of_mem here
  refine ⟨before, _, after, split, by simp only [trailingEntry, List.getElem_drop, Fin.getElem_fin, accountAt],
    by simp only [trailingEntry, List.getElem_drop, Fin.getElem_fin, accountAt], fun distinct b m => ?_⟩
  have listed : b ∈ d.inputs.rest := by
    rw [split]
    rcases List.mem_append.mp m with m | m
    · exact List.mem_append_left _ m
    · exact List.mem_append_right _ (List.mem_singleton.mp m ▸ .head _)
  obtain ⟨j, _, rfl⟩ := mem_trailingEntries listed
  refine decide_eq_false fun again => ?_
  obtain ⟨m', earlier, same⟩ := List.mem_map.mp again
  obtain ⟨k, lt', rfl⟩ := List.mem_iff_getElem.mp earlier
  rw [List.length_take] at lt'
  have len : (d.metas.map (·.key)).length = d.metas.length := List.length_map _
  have early : k < d.metas.length := by omega
  have eq := (List.Nodup.getElem_inj distinct (hi := Nat.lt_of_lt_of_eq early len.symm)
    (hj := Nat.lt_of_lt_of_eq j.isLt len.symm)).mp (by simpa [List.getElem_take] using same)
  omega

/-- The size condition of `findPassed_works`. -/
theorem rest_small {e : TrailEntry} (listed : e ∈ d.inputs.rest) : e.acct.data.size < 2 ^ 64 := by
  obtain ⟨j, _, rfl⟩ := mem_trailingEntries listed
  exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (d.fits.2.1 d.metas[j] (List.getElem_mem _))

/-- **From success, as a sentence of the attempt.** `e` is `a` as a query sees it. -/
theorem found_passed {wanted : Wanted (Fin n)} {missing dupErr : UInt64} {l : Nat} {α R : Type}
    {spec : VerifiedHandler.AccountSpec (Option (Fin n))} {q : Query (Option (Fin n)) l α} {v : α}
    (h : (findPassed wanted missing dupErr spec q).eval d.inputs = .ok v) (read : ByteArray → R) :
    ∃ a ∈ d.passed read, wanted.Is d.inputs a.key a.old ∧ ∃ e, e.key = a.key ∧ e.acct = a.old ∧
      (spec.check none : Query (Option (Fin n)) l Unit).eval (d.inputs.extend e) = .ok () ∧
      q.eval (d.inputs.extend e) = .ok v := by
  obtain ⟨e, listed, is, checked, rest⟩ := findPassed_ok h
  obtain ⟨a, passed, key, old⟩ := d.passed_of_rest listed read
  exact ⟨a, passed, (key ▸ old ▸ is : wanted.Is d.inputs a.key a.old), e, key.symm, old.symm, checked, rest⟩

/-- **For success, as a sentence of the attempt.** A wanted account is passed and no account is passed twice, so the
lookup finds a wanted account. If only one is wanted, it finds that one. -/
theorem finds_passed {wanted : Wanted (Fin n)} {R : Type} {read : ByteArray → R} {a : AttemptAccount R}
    (passed : a ∈ d.passed read) (is : wanted.Is d.inputs a.key a.old) (distinct : d.Distinct)
    (missing dupErr : UInt64) :
    ∃ a' ∈ d.passed read, wanted.Is d.inputs a'.key a'.old ∧ ∃ e, e.key = a'.key ∧ e.acct = a'.old ∧
      ∀ {l : Nat} {α : Type} (spec : VerifiedHandler.AccountSpec (Option (Fin n))) (q : Query (Option (Fin n)) l α),
        (findPassed wanted missing dupErr spec q).eval d.inputs =
          (spec.check none : Query (Option (Fin n)) l Unit).eval (d.inputs.extend e) >>= fun _ =>
            q.eval (d.inputs.extend e) := by
  obtain ⟨before, e, after, list, key, old, fresh⟩ := d.rest_of_passed passed
  obtain ⟨pre, post, e', split, sub, is', others⟩ := first_wanted (before := before) (after := after)
    (key ▸ old ▸ is : wanted.Is d.inputs e.key e.acct)
  have listed : e' ∈ d.inputs.rest := by
    rw [list, split]
    exact List.mem_append_right _ (.head _)
  obtain ⟨a', passed', key', old'⟩ := d.passed_of_rest listed read
  refine ⟨a', passed', (key' ▸ old' ▸ is' : wanted.Is d.inputs a'.key a'.old), e',
    key'.symm, old'.symm, fun spec q => ?_⟩
  rw [findPassed_eval, Wanted.find_of missing dupErr (list.trans split) (d.rest_small listed) is'
    (fun b m => fresh distinct b (sub b m)) others]
  rfl

end LeanSVM.Verify.Attempt

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.Query."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.Attempt."
