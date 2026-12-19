import N17DumbbellReflection
import TriangleReorientation
import Mathlib.Data.List.Basic

namespace Thrackle
namespace DumbbellReflection

private def extend (bound : Nat) (f : Nat → Nat) (i : Nat) : Nat :=
  if i < bound then f i else i

private theorem extend_involutive (bound : Nat) (f : Nat → Nat)
    (h : ∀ i < bound, f i < bound ∧ f (f i) = i) : Function.Involutive (extend bound f) := by
  intro i
  by_cases hi : i < bound
  · simp [extend, hi, (h i hi).1, (h i hi).2]
  · simp [extend, hi]

private theorem extend_bound (bound : Nat) (f : Nat → Nat)
    (h : ∀ i < bound, f i < bound ∧ f (f i) = i) (i : Nat) :
    extend bound f i < bound ↔ i < bound := by
  by_cases hi : i < bound
  · simp [extend, hi, (h i hi).1]
  · simp [extend, hi]

private def flip (start : Nat) (i : Nat) : Bool := decide (start ≤ i ∧ i < 18)

private theorem tail_out (G : Inst) (e : Nat) (out : ¬ e < G.m) :
    G.tail e = 0 := by
  change ¬ e < G.edges.size at out
  simp [Inst.tail, Array.getD_eq_getD_getElem?, getElem?_neg, out]

private theorem head_out (G : Inst) (e : Nat) (out : ¬ e < G.m) :
    G.head e = 0 := by
  change ¬ e < G.edges.size at out
  simp [Inst.head, Array.getD_eq_getD_getElem?, getElem?_neg, out]

private theorem idxOf_map_eq (τ : Nat ≃ Nat) (l : List Nat) (i : Nat) :
    (l.map τ).idxOf (τ i) = l.idxOf i := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    have beq : (τ a == τ i) = (a == i) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq]
      exact τ.injective.eq_iff
    simp [List.idxOf_cons, beq, ih]

private theorem order_map (τ : Nat ≃ Nat) (l : List Nat) (a b c k : Nat) :
    inOrder ((l.map τ).drop k ++ (l.map τ).take k) (τ a) (τ b) (τ c) =
      inOrder (l.drop k ++ l.take k) a b c := by
  rw [← List.map_drop, ← List.map_take, ← List.map_append]
  simp only [inOrder, idxOf_map_eq, List.length_map]

private theorem order_members (l : List Nat) (a b c k : Nat)
    (h : inOrder (l.drop k ++ l.take k) a b c = true) :
    a ∈ l ∧ b ∈ l ∧ c ∈ l := by
  have indexes := h
  simp only [inOrder, Bool.and_eq_true, decide_eq_true_eq] at indexes
  have all (x : Nat) (hx : (l.drop k ++ l.take k).idxOf x < (l.drop k ++ l.take k).length) : x ∈ l := by
    have mem := List.idxOf_lt_length_iff.mp hx
    rw [List.mem_append] at mem
    exact mem.elim (List.mem_of_mem_drop) (List.mem_of_mem_take)
  exact ⟨all a (by omega), all b (by omega), all c indexes.2⟩

private theorem no_triple_of_short (l : List Nat) (a b c k : Nat) (len : l.length < 3)
    (h : inOrder (l.drop k ++ l.take k) a b c = true) : False := by
  simp only [inOrder, Bool.and_eq_true, decide_eq_true_eq, List.length_append,
    List.length_drop, List.length_take] at h
  omega

private theorem outside_rotation (H : Inst)
    (vertices : (H.rot.map Prod.fst).all (· < 17) = true)
    (ends : ∀ e < H.m, H.tail e < 17 ∧ H.head e < 17)
    (v : Nat) (outside : ¬ v < 17) : H.rotAt v = [] := by
  have empty : H.rot.lookup v = none := by
    apply List.lookup_eq_none_iff.mpr
    intro p hp
    have bound : p.1 < 17 := by
      have h := List.all_eq_true.mp vertices p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
      exact of_decide_eq_true h
    simp [bne_iff_ne]
    omega
  simp only [Inst.rotAt, empty, Option.getD_none, Inst.edgesAt]
  apply List.filter_eq_nil_iff.mpr
  intro e he
  have bound := ends e (List.mem_range.mp he)
  simp only [Inst.isAt, Bool.or_eq_true, beq_iff_eq]
  omega

private abbrev extraChecks (p q l : Nat) : Prop :=
  let G := dumbbellWithRotation p q l 0
  let H := dumbbellWithRotation p q l 1
  let start := p + l
  let σ := extend 17 (vertex start q)
  let τ := extend 18 (edge start q)
  G.n = 17 ∧ G.m = 18 ∧
  σ 0 = 0 ∧
  (∀ e < 18, G.tail e < 17 ∧ G.head e < 17 ∧ (start ≤ e → G.tail e ≠ G.head e)) ∧
  (∀ e < 18, H.tail e < 17 ∧ H.head e < 17) ∧
  (H.rot.map Prod.fst).all (· < 17) = true ∧
  (∀ v < 17, (H.rotAt (σ v)).length < 3 ∨
    (G.rotAt v).map τ = H.rotAt (σ v) ∧ (G.rotAt v).all (fun e => G.isAt e v) = true) ∧
  (∀ r < 18,
    (G.ccwFrom (G.tail r) r).map τ = H.ccwFrom (σ (G.tail r)) (τ r) ∧
    (G.ccwFrom (G.head r) r).map τ = H.ccwFrom (σ (G.head r)) (τ r))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem extra_checks : ∀ t ∈ lengths, extraChecks t.1 t.2.1 t.2.2 := by
  simp only [lengths, List.forall_mem_cons]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem transport_exists (p q l : Nat) (h : (p, q, l) ∈ lengths) :
    (∃ P : Pattern (dumbbellWithRotation p q l 0), Satisfies P) →
      ∃ Q : Pattern (dumbbellWithRotation p q l 1), Satisfies Q := by
  intro ⟨P, holds⟩
  let G := dumbbellWithRotation p q l 0
  let H := dumbbellWithRotation p q l 1
  let start := p + l
  have sourceShape := reflected_rotations (p, q, l) h
  dsimp only [reflectionChecks] at sourceShape
  obtain ⟨sameN, sameM, vertexProof, edgeProof, _⟩ := sourceShape
  have facts := extra_checks (p, q, l) h
  dsimp only [extraChecks] at facts
  obtain ⟨n, m, zero, sourceEnds, targetEnds, hubs, rotationAt, cutOrder⟩ := facts
  change G.n = 17 at n
  change G.m = 18 at m
  have targetN : H.n = 17 := sameN.symm.trans n
  have targetM : H.m = 18 := sameM.symm.trans m
  have vertexBounds : ∀ v < 17, vertex start q v < 17 ∧ vertex start q (vertex start q v) = v := by
    intro v hv
    have bound := vertexProof v (by rwa [n])
    rw [targetN] at bound
    exact bound
  have he : ∀ e < 18, edge start q e < 18 ∧ edge start q (edge start q e) = e := by
    intro e he
    have bound := edgeProof e (by rwa [m])
    rw [targetM] at bound
    exact ⟨bound.1, bound.2.1⟩
  let σ := (extend_involutive 17 (vertex start q) vertexBounds).toPerm _
  let τ := (extend_involutive 18 (edge start q) he).toPerm _
  have endpoint (e : Nat) :
      H.tail (τ e) = σ (if flip start e then G.head e else G.tail e) ∧
      H.head (τ e) = σ (if flip start e then G.tail e else G.head e) := by
    change H.tail (extend 18 (edge start q) e) = _ ∧ H.head (extend 18 (edge start q) e) = _
    by_cases hvalid : e < 18
    · have mapped := (edgeProof e (by rwa [m])).2.2.2
      obtain ⟨tailBound, headBound, _⟩ := sourceEnds e hvalid
      change H.tail (extend 18 (edge start q) e) =
          extend 17 (vertex start q) (if flip start e then G.head e else G.tail e) ∧
        H.head (extend 18 (edge start q) e) =
          extend 17 (vertex start q) (if flip start e then G.tail e else G.head e)
      by_cases rev : start ≤ e <;>
        simpa [G, H, start, flip, extend, hvalid, tailBound, headBound, rev] using mapped
    · have hG : ¬ e < G.m := by rwa [m]
      have hH : ¬ e < H.m := by rwa [targetM]
      change H.tail (extend 18 (edge start q) e) =
          extend 17 (vertex start q) (if flip start e then G.head e else G.tail e) ∧
        H.head (extend 18 (edge start q) e) =
          extend 17 (vertex start q) (if flip start e then G.tail e else G.head e)
      simp only [flip, hvalid, and_false, decide_false, Bool.false_eq_true, ite_false]
      rw [tail_out G e hG, head_out G e hG, zero]
      have fixed : extend 18 (edge start q) e = e := by simp [extend, hvalid]
      rw [fixed, tail_out H e hH, head_out H e hH]
      simp
  let R : PatternReorientation G H := {
    vertex := σ
    edge := τ
    reversed := flip start
    tail := fun e => (endpoint e).1
    head := fun e => (endpoint e).2
    nonloop := by
      intro e hf
      have ht : start ≤ e ∧ e < 18 := of_decide_eq_true hf
      exact (sourceEnds e ht.2).2.2 ht.1
  }
  have bounds (e : Nat) : R.edge e < H.m ↔ e < G.m := by
    rw [m, targetM]
    exact extend_bound 18 (edge start q) he e
  have rotations : R.RotationTriples := by
    intro v a b c k order
    change inOrder ((H.rotAt (σ v)).drop k ++ (H.rotAt (σ v)).take k) (τ a) (τ b) (τ c) = true at order
    by_cases hv : v < 17
    · rcases rotationAt v hv with short | ⟨map, incident⟩
      · exact (no_triple_of_short _ _ _ _ _ short order).elim
      · change (G.rotAt v).map τ = H.rotAt (σ v) at map
        rw [← map, order_map] at order
        have members := order_members _ _ _ _ _ order
        have ia := List.all_eq_true.mp incident a members.1
        have ib := List.all_eq_true.mp incident b members.2.1
        have ic := List.all_eq_true.mp incident c members.2.2
        exact ⟨⟨k, order⟩, ia, ib, ic⟩
    · have outside : ¬ σ v < 17 :=
        fun hv' => hv ((extend_bound 17 (vertex start q) vertexBounds v).mp hv')
      have empty := outside_rotation H hubs (fun e he => targetEnds e (by rwa [targetM] at he)) (σ v) outside
      rw [empty] at order
      exact (no_triple_of_short [] _ _ _ k (by decide) order).elim
  have corners : ∀ r, r < G.m → R.Corners r := by
    intro r valid v atEdge e
    have hvalid : r < 18 := by rwa [m] at valid
    have atEnd : G.tail r = v ∨ G.head r = v := by simpa [Inst.isAt] using atEdge
    obtain ⟨atTail, atHead⟩ := cutOrder r hvalid
    change (G.ccwFrom (G.tail r) r).map τ = H.ccwFrom (σ (G.tail r)) (τ r) at atTail
    change (G.ccwFrom (G.head r) r).map τ = H.ccwFrom (σ (G.head r)) (τ r) at atHead
    change (H.ccwFrom (σ v) (τ r)).idxOf (τ e) = (G.ccwFrom v r).idxOf e
    rcases atEnd with hv | hv
    · subst v
      rw [← atTail, idxOf_map_eq]
    · subst v
      rw [← atHead, idxOf_map_eq]
  exact ⟨R.pattern P, R.satisfies_map P holds bounds rotations corners⟩

/-- Testing rotation 1 suffices for both rotations of each residual
dumbbell in the author’s seventeen-vertex census. -/
theorem rot1_suffices (p q l : Nat) (h : (p, q, l) ∈ lengths)
    (exclude : ∀ P : Pattern (dumbbellWithRotation p q l 1), ¬ Satisfies P)
    (P : Pattern (dumbbellWithRotation p q l 0)) : ¬ Satisfies P := by
  intro holds
  obtain ⟨Q, satisfies⟩ := transport_exists p q l h ⟨P, holds⟩
  exact exclude Q satisfies

private def rotationRow (k : Nat) : Nat × Nat × Nat → String × Inst
  | (p, q, l) => (s!"dumbbell_{p}_{q}_{l}_rot{k}", dumbbellWithRotation p q l k)

private def rotationRows (k : Nat) : List (String × Inst) :=
  lengths.map (rotationRow k)

private def omitRot0 (name : String) : Bool :=
  ((rotationRows 0).map Prod.fst).contains name

def n17Representatives : List (String × Inst) :=
  n17RemainingAfterParity.filter fun row => !omitRot0 row.1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem rot0_filter :
    (n17RemainingAfterParity.filter fun row => omitRot0 row.1) = rotationRows 0 := by
  with_unfolding_all rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem rot1_filter :
    (n17Representatives.filter fun row => ((rotationRows 1).map Prod.fst).contains row.1) =
      rotationRows 1 := by
  with_unfolding_all rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem representative_count : n17Representatives.length = 49 := by
  with_unfolding_all rfl

/-- The full seventeen-vertex census is refuted by exactly this choice of
obligations after parity and the one-way transport of dumbbell patterns. -/
theorem n17_reduce_to_representatives :
    (∀ row ∈ instances 17, ∀ P : Pattern row.2, ¬ Satisfies P) ↔
      (∀ row ∈ n17Representatives, ∀ P : Pattern row.2, ¬ Satisfies P) := by
  rw [n17_reduce_to_remaining]
  constructor
  · intro all row included P
    exact all row (List.mem_filter.mp included).1 P
  · intro all row included P
    cases hd : omitRot0 row.1
    · exact all row (List.mem_filter.mpr ⟨included, by simp [hd]⟩) P
    · have selected : row ∈ n17RemainingAfterParity.filter (fun row => omitRot0 row.1) :=
        List.mem_filter.mpr ⟨included, hd⟩
      rw [rot0_filter] at selected
      obtain ⟨⟨p, q, l⟩, member, rfl⟩ := List.mem_map.mp selected
      let other := rotationRow 1 (p, q, l)
      have inRows : other ∈ rotationRows 1 := List.mem_map.mpr ⟨(p, q, l), member, rfl⟩
      have inFiltered := rot1_filter ▸ inRows
      exact rot1_suffices p q l member (all other (List.mem_filter.mp inFiltered).1) P

#print axioms rot1_suffices
#print axioms representative_count
#print axioms n17_reduce_to_representatives

end DumbbellReflection
end Thrackle
