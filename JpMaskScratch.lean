import LeanSVM.Compiler.LowerCertificate
import LeanSVM.Compiler.OptimizeEndToEnd
namespace LeanSVM.Compiler.LowerCertificate
open LeanSVM.Compiler LeanSVM.Compiler.LowerSource LeanSVM.Compiler.OptimizeProofs

mutual
/-- Every register that `avoids` inspects in the representation has its bit in `R`. -/
def regsWithin (R : Nat) : VarRep → Bool
  | .joinedStep tag payload => R.testBit tag && R.testBit payload
  | .joinedPair tag v1 v2 => R.testBit tag && R.testBit v1 && R.testBit v2
  | .joinedStruct tag okRep errReg => R.testBit tag && R.testBit errReg && regsWithin R okRep
  | .reg s | .boolReg s => R.testBit s
  | .ctorTag _ fs => regsWithinFields R fs
  | _ => true
def regsWithinFields (R : Nat) : List VarRep → Bool
  | [] => true
  | f :: fs => regsWithin R f && regsWithinFields R fs
end

private theorem ne_of_bits {R r s : Nat} (h : R.testBit s = true) (hr : R.testBit r = false) :
    (r != s) = true := by
  simp only [bne_iff_ne, ne_eq]
  intro e
  rw [e, h] at hr
  exact Bool.noConfusion hr

mutual
private theorem avoids_of_within {R r : Nat} (hr : R.testBit r = false) :
    ∀ rep : VarRep, regsWithin R rep = true → avoids r rep = true
  | .joinedStep _ _, h => by
    simp only [regsWithin, Bool.and_eq_true] at h
    simp only [avoids, Bool.and_eq_true]
    exact ⟨ne_of_bits h.1 hr, ne_of_bits h.2 hr⟩
  | .joinedPair _ _ _, h => by
    simp only [regsWithin, Bool.and_eq_true] at h
    simp only [avoids, Bool.and_eq_true]
    exact ⟨⟨ne_of_bits h.1.1 hr, ne_of_bits h.1.2 hr⟩, ne_of_bits h.2 hr⟩
  | .joinedStruct _ okRep _, h => by
    simp only [regsWithin, Bool.and_eq_true] at h
    simp only [avoids, Bool.and_eq_true]
    exact ⟨⟨ne_of_bits h.1.1 hr, ne_of_bits h.1.2 hr⟩, avoids_of_within hr okRep h.2⟩
  | .reg _, h => by
    simp only [regsWithin] at h
    simp only [avoids]
    exact ne_of_bits h hr
  | .boolReg _, h => by
    simp only [regsWithin] at h
    simp only [avoids]
    exact ne_of_bits h hr
  | .ctorTag _ fs, h => by
    simp only [regsWithin] at h
    simp only [avoids]
    exact avoidsFields_of_within hr fs h
  | .constScalar _, _ => by simp only [avoids]
  | .constNat _, _ => by simp only [avoids]
  | .erased, _ => by simp only [avoids]
  | .unitAny, _ => by simp only [avoids]
private theorem avoidsFields_of_within {R r : Nat} (hr : R.testBit r = false) :
    ∀ fs : List VarRep, regsWithinFields R fs = true → avoidsFields r fs = true
  | [], _ => by simp only [avoidsFields]
  | f :: fs, h => by
    simp only [regsWithinFields, Bool.and_eq_true] at h
    simp only [avoidsFields, Bool.and_eq_true]
    exact ⟨avoids_of_within hr f h.1, avoidsFields_of_within hr fs h.2⟩
end

/-- One entry of a join table: the node exists, `R` has every register of its `varMap`, and `R`
    contains the entry of every join point that the node captures. -/
def maskNodeOk (nodes : NodeTable LowerNode) (t : NatTrie Nat) (i R : Nat) : Bool :=
  match nodes[i]? with
  | none => false
  | some n => n.varMap.all (fun p => regsWithin R p.2) &&
      n.jpMap.all (fun q => match t.get q.2 with
        | some R' => Nat.beq (Nat.lor R' R) R
        | none => false)

def checkJpMasks (nodes : NodeTable LowerNode) (t : NatTrie Nat) : Bool :=
  t.all (maskNodeOk nodes t) 0 1

/-- No mask of a root has register `r`. A root without a mask refuses. -/
def jpMasksClear (t : NatTrie Nat) (r : VReg) (roots : List (MonoVar × Nat)) : Bool :=
  roots.all (fun q => match t.get q.2 with
    | some R => !R.testBit r
    | none => false)

private theorem nodup_eraseDups : ∀ (k : Nat) (l : List Nat), l.length ≤ k → l.eraseDups.Nodup
  | _, [], _ => by simp
  | 0, _ :: _, h => by simp at h
  | k + 1, a :: l, h => by
    rw [List.eraseDups_cons, List.nodup_cons]
    have hl : (l.filter (fun b => !b == a)).length ≤ k :=
      Nat.le_trans (List.length_filter_le _ _) (by simpa using h)
    refine ⟨?_, nodup_eraseDups k _ hl⟩
    simp [List.mem_eraseDups]

private theorem unseen_add (N : Nat) : ∀ (added seen : List Nat), added.Nodup →
    (∀ a ∈ added, a < N ∧ a ∉ seen) →
    ((List.range N).filter (fun i => !(added ++ seen).contains i)).length + added.length ≤
      ((List.range N).filter (fun i => !seen.contains i)).length
  | [], _, _, _ => by simp
  | a :: added, seen, hn, h => by
    rw [List.nodup_cons] at hn
    have ih := unseen_add N added seen hn.2 (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have ha := h a List.mem_cons_self
    have hmem : a ∈ (List.range N).filter (fun i => !(added ++ seen).contains i) := by
      simp [ha.1, ha.2, hn.1]
    have hlt : (((List.range N).filter (fun i => !(added ++ seen).contains i)).filter
          (fun i => !i == a)).length <
        ((List.range N).filter (fun i => !(added ++ seen).contains i)).length :=
      List.length_filter_lt_length_iff_exists.2 ⟨a, hmem, by simp⟩
    have heq : (List.range N).filter (fun i => !(a :: added ++ seen).contains i) =
        ((List.range N).filter (fun i => !(added ++ seen).contains i)).filter (fun i => !i == a) := by
      rw [List.filter_filter]
      apply List.filter_congr
      intro x _
      simp only [List.cons_append, List.contains_cons, Bool.not_or]
    rw [heq, List.length_cons]
    omega

/-- A set of join points that is closed under capture, and whose members are nodes, holds
    everything that `jpClosureAux` reaches from it, and the result is closed. -/
private theorem jpClosureAux_closed (ctx : LowerCtx) (P : Nat → Prop)
    (hP : ∀ i, P i → ∃ n, ctx.cert.nodes[i]? = some n ∧ ∀ q ∈ n.jpMap, P q.2) :
    ∀ (fuel : Nat) (work seen : List Nat), (∀ i ∈ work, i ∈ seen) → (∀ i ∈ seen, P i) →
    (∀ i ∈ seen, i ∉ work → ∀ n, ctx.cert.nodes[i]? = some n → ∀ q ∈ n.jpMap, q.2 ∈ seen) →
    work.length + ((List.range ctx.cert.nodes.size).filter (fun i => !seen.contains i)).length ≤ fuel →
    (∀ i ∈ seen, i ∈ jpClosureAux ctx fuel work seen) ∧
    (∀ i ∈ jpClosureAux ctx fuel work seen, P i) ∧
    (∀ i ∈ jpClosureAux ctx fuel work seen, ∀ n, ctx.cert.nodes[i]? = some n →
      ∀ q ∈ n.jpMap, q.2 ∈ jpClosureAux ctx fuel work seen) := by
  intro fuel
  induction fuel with
  | zero =>
    intro work seen _ hs hc hf
    have hw : work = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hw
    simp only [jpClosureAux]
    exact ⟨fun _ h => h, hs, fun i hi => hc i hi (by simp)⟩
  | succ fuel ih =>
    intro work seen hw hs hc hf
    match work with
    | [] =>
      simp only [jpClosureAux]
      exact ⟨fun _ h => h, hs, fun i hi => hc i hi (by simp)⟩
    | i :: rest =>
      have hiP : P i := hs i (hw i List.mem_cons_self)
      obtain ⟨n, hn, hkids⟩ := hP i hiP
      have hstep : jpClosureAux ctx (fuel + 1) (i :: rest) seen =
          jpClosureAux ctx fuel
            (((n.jpMap.map Prod.snd).filter (fun j => !seen.contains j)).eraseDups ++ rest)
            (((n.jpMap.map Prod.snd).filter (fun j => !seen.contains j)).eraseDups ++ seen) := by
        simp only [jpClosureAux, hn]
      generalize had : ((n.jpMap.map Prod.snd).filter (fun j => !seen.contains j)).eraseDups = added
        at hstep
      have hmem : ∀ a, a ∈ added ↔ (∃ q ∈ n.jpMap, q.2 = a) ∧ a ∉ seen := by
        intro a
        rw [← had]
        simp [List.mem_eraseDups]
      have haP : ∀ a ∈ added, P a := by
        intro a ha
        obtain ⟨⟨q, hq, rfl⟩, _⟩ := (hmem a).1 ha
        exact hkids q hq
      have hmeas := unseen_add ctx.cert.nodes.size added seen
        (had ▸ nodup_eraseDups _ _ (Nat.le_refl _))
        (fun a ha => by
          obtain ⟨m, hm, _⟩ := hP a (haP a ha)
          exact ⟨NodeTable.lt_size_of_getElem? hm, ((hmem a).1 ha).2⟩)
      have hrec := ih (added ++ rest) (added ++ seen)
        (fun a ha => by
          rcases List.mem_append.1 ha with h | h
          · exact List.mem_append_left _ h
          · exact List.mem_append_right _ (hw a (List.mem_cons_of_mem _ h)))
        (fun a ha => by
          rcases List.mem_append.1 ha with h | h
          · exact haP a h
          · exact hs a h)
        (fun a ha hna m hm q hq => by
          rw [List.mem_append, not_or] at hna
          have has : a ∈ seen := by
            rcases List.mem_append.1 ha with h | h
            · exact absurd h hna.1
            · exact h
          by_cases hai : a = i
          · subst hai
            have hmn : m = n := Option.some.inj (hm.symm.trans hn)
            subst hmn
            by_cases hqs : q.2 ∈ seen
            · exact List.mem_append_right _ hqs
            · exact List.mem_append_left _ ((hmem q.2).2 ⟨⟨q, hq, rfl⟩, hqs⟩)
          · exact List.mem_append_right _ (hc a has
              (fun h => by
                rcases List.mem_cons.1 h with h | h
                · exact hai h
                · exact hna.2 h) m hm q hq))
        (by simp only [List.length_append, List.length_cons] at hf ⊢; omega)
      rw [hstep]
      exact ⟨fun a ha => hrec.1 a (List.mem_append_right _ ha), hrec.2.1, hrec.2.2⟩

theorem jpProtected_of_masks {ctx : LowerCtx} {t : NatTrie Nat} {r : VReg}
    {roots : List (MonoVar × Nat)} (hT : checkJpMasks ctx.cert.nodes t = true)
    (hC : jpMasksClear t r roots = true) : jpProtected ctx r roots := by
  let P : Nat → Prop := fun i => ∃ R, t.get i = some R ∧ R.testBit r = false
  have hentry : ∀ i, P i → ∃ n, ctx.cert.nodes[i]? = some n ∧
      (∀ p ∈ n.varMap, avoids r p.2 = true) ∧ ∀ q ∈ n.jpMap, P q.2 := by
    rintro i ⟨R, hR, hbit⟩
    have hok : maskNodeOk ctx.cert.nodes t (0 + 1 * i) R = true := NatTrie.all_get t 0 1 i R hT hR
    rw [Nat.zero_add, Nat.one_mul] at hok
    unfold maskNodeOk at hok
    cases hn : ctx.cert.nodes[i]? with
    | none => rw [hn] at hok; exact Bool.noConfusion hok
    | some n =>
      rw [hn] at hok
      simp only [Bool.and_eq_true, List.all_eq_true] at hok
      refine ⟨n, rfl, fun p hp => avoids_of_within hbit p.2 (hok.1 p hp), fun q hq => ?_⟩
      have h := hok.2 q hq
      cases hR' : t.get q.2 with
      | none => rw [hR'] at h; exact Bool.noConfusion h
      | some R' =>
        rw [hR'] at h
        have hor : R' ||| R = R := Nat.eq_of_beq_eq_true h
        refine ⟨R', hR', ?_⟩
        cases hb : R'.testBit r with
        | false => rfl
        | true =>
          have : (R' ||| R).testBit r = true := by rw [Nat.testBit_or, hb, Bool.true_or]
          rw [hor, hbit] at this
          exact Bool.noConfusion this
  have hroots : ∀ q ∈ roots, P q.2 := by
    intro q hq
    have h := List.all_eq_true.1 hC q hq
    cases hR : t.get q.2 with
    | none => rw [hR] at h; exact Bool.noConfusion h
    | some R => rw [hR] at h; exact ⟨R, hR, by simpa using h⟩
  have hclos : (∀ q ∈ roots, q.2 ∈ jpClosure ctx roots) ∧ (∀ i ∈ jpClosure ctx roots, P i) ∧
      ∀ i ∈ jpClosure ctx roots, ∀ n, ctx.cert.nodes[i]? = some n →
        ∀ q ∈ n.jpMap, q.2 ∈ jpClosure ctx roots := by
    cases hrs : roots with
    | nil => simp [jpClosure]
    | cons a as =>
      rw [← hrs]
      have hinit : ∀ i ∈ (roots.map Prod.snd).eraseDups, P i := by
        intro i hi
        rw [List.mem_eraseDups, List.mem_map] at hi
        obtain ⟨q, hq, rfl⟩ := hi
        exact hroots q hq
      have h := jpClosureAux_closed ctx P
        (fun i hi => let ⟨n, hn, _, hk⟩ := hentry i hi; ⟨n, hn, hk⟩)
        (ctx.cert.nodes.size + (roots.map Prod.snd).eraseDups.length)
        ((roots.map Prod.snd).eraseDups) ((roots.map Prod.snd).eraseDups)
        (fun _ h => h) hinit (fun _ h hn => absurd h hn)
        (by
          have := List.length_filter_le (fun i => !(roots.map Prod.snd).eraseDups.contains i)
            (List.range ctx.cert.nodes.size)
          rw [List.length_range] at this
          omega)
      have heq : jpClosure ctx roots = jpClosureAux ctx
          (ctx.cert.nodes.size + (roots.map Prod.snd).eraseDups.length)
          ((roots.map Prod.snd).eraseDups) ((roots.map Prod.snd).eraseDups) := by
        rw [hrs]; rfl
      rw [heq]
      refine ⟨fun q hq => h.1 _ ?_, h.2.1, h.2.2⟩
      rw [List.mem_eraseDups, List.mem_map]
      exact ⟨q, hq, rfl⟩
  refine ⟨hclos.1, fun i hi => ?_⟩
  obtain ⟨n, hn, hvar, _⟩ := hentry i (hclos.2.1 i hi)
  exact ⟨n, hn, hvar, hclos.2.2 i hi n hn⟩

end LeanSVM.Compiler.LowerCertificate
#print axioms LeanSVM.Compiler.LowerCertificate.jpProtected_of_masks
