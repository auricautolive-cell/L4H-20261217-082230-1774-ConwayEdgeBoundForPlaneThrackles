import CutPathEdgeCrossing

namespace Thrackle

open scoped BigOperators

namespace CutPath

private theorem sum_add (A : CutPath G r) (f g : Nat × Nat → Int) :
    A.sumAlongEdges (fun leg => f leg + g leg) = A.sumAlongEdges f + A.sumAlongEdges g := by
  simp only [sumAlongEdges, Finset.sum_add_distrib, add_assoc, add_left_comm]

private theorem sum_sum (A : CutPath G r) {α : Type} (s : Finset α)
    (f : α → Nat × Nat → Int) :
    A.sumAlongEdges (fun leg => ∑ j ∈ s, f j leg) = ∑ j ∈ s, A.sumAlongEdges (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sumAlongEdges]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha, sum_add, ih]

private theorem inner_does_not_touch (A : CutPath G r) (i : Nat) (hi : i < A.inner) :
    G.touches r (A.edge (i + 1)) = false := by
  have a := A.valid (i + 1) (by omega)
  have t := A.internal i (by omega)
  have h := A.internal (i + 1) (by omega)
  simp [Inst.touches, a.2.2.1, a.2.2.2, t.1, t.2, h.1, h.2]

private theorem inner_opposite_sides (p : Pattern G) (r e : Nat)
    (disjoint : G.touches r e = false) (nonloop : G.tail e ≠ G.head e) :
    (place p r e (G.tail e) = .left ∧ place p r e (G.head e) = .right) ∨
      (place p r e (G.tail e) = .right ∧ place p r e (G.head e) = .left) := by
  by_cases sign : p.sgn e r = 1 <;> simp [place, disjoint, nonloop.symm, sign]

private theorem before_of_places (p : Pattern G) (r : Nat) (a b : Nat × Nat)
    (earlier : (place p r a.1 a.2).item < (place p r b.1 b.2).item) :
    cutComparison p r a b = 1 := by
  simp [cutComparison, precedes, earlier, boundaryBit]

private theorem after_of_places (p : Pattern G) (r : Nat) (a b : Nat × Nat)
    (later : (place p r b.1 b.2).item < (place p r a.1 a.2).item) :
    cutComparison p r a b = 0 := by
  simp [cutComparison, precedes, later, Nat.not_lt_of_ge (Nat.le_of_lt later), boundaryBit]

private theorem comparisons_at_cornerX (A : CutPath G r) (p : Pattern G) (f : Nat × Nat)
    (corner : place p r f.1 f.2 = .cornerX)
    (last : place p r (A.outgoing (A.inner + 1)).1 (A.outgoing (A.inner + 1)).2 = .cornerY)
    (nonloop : ∀ i < A.inner, G.tail (A.edge (i + 1)) ≠ G.head (A.edge (i + 1))) :
    A.sumAlongEdges (fun a => cutComparison p r a f) =
      cutComparison p r (A.incoming 0) f + 1 + 2 * (A.inner : Int) := by
  have finish := before_of_places p r (A.outgoing (A.inner + 1)) f (by rw [last, corner]; decide)
  have inner (i : Nat) (hi : i < A.inner) :
      cutComparison p r (A.incoming (i + 1)) f + cutComparison p r (A.outgoing (i + 1)) f = 2 := by
    have edge := A.valid (i + 1) (by omega)
    have places := inner_opposite_sides p r (A.edge (i + 1))
      (inner_does_not_touch A i hi) (nonloop i hi)
    rw [edge.2.2.1, edge.2.2.2] at places
    rcases places with ⟨tail, head⟩ | ⟨tail, head⟩ <;>
      rw [before_of_places p r _ f (by simp only [incoming, head, corner]; decide),
          before_of_places p r _ f (by simp only [outgoing, tail, corner]; decide)] <;> decide
  simp only [sumAlongEdges, finish]
  rw [Finset.sum_congr (g := fun _ => (2 : Int)) rfl (fun i hi => inner i (Finset.mem_range.mp hi))]
  simp [mul_comm]

private theorem comparisons_at_cornerY (A : CutPath G r) (p : Pattern G) (f : Nat × Nat)
    (corner : place p r f.1 f.2 = .cornerY)
    (first : place p r (A.incoming 0).1 (A.incoming 0).2 = .cornerX)
    (nonloop : ∀ i < A.inner, G.tail (A.edge (i + 1)) ≠ G.head (A.edge (i + 1))) :
    A.sumAlongEdges (fun a => cutComparison p r a f) =
      cutComparison p r (A.outgoing (A.inner + 1)) f + (A.inner : Int) := by
  have start := after_of_places p r (A.incoming 0) f (by rw [first, corner]; decide)
  have inner (i : Nat) (hi : i < A.inner) :
      cutComparison p r (A.incoming (i + 1)) f + cutComparison p r (A.outgoing (i + 1)) f = 1 := by
    have edge := A.valid (i + 1) (by omega)
    have places := inner_opposite_sides p r (A.edge (i + 1))
      (inner_does_not_touch A i hi) (nonloop i hi)
    rw [edge.2.2.1, edge.2.2.2] at places
    rcases places with ⟨tail, head⟩ | ⟨tail, head⟩
    · rw [after_of_places p r _ f (by simp only [incoming, head, corner]; decide),
          before_of_places p r _ f (by simp only [outgoing, tail, corner]; decide)]
      decide
    · rw [before_of_places p r _ f (by simp only [incoming, head, corner]; decide),
          after_of_places p r _ f (by simp only [outgoing, tail, corner]; decide)]
      decide
  simp only [sumAlongEdges, start, zero_add]
  rw [Finset.sum_congr (g := fun _ => (1 : Int)) rfl (fun i hi => inner i (Finset.mem_range.mp hi))]
  simp

private theorem comparisons_at_inner_edge (A : CutPath G r) (p : Pattern G) (f : Nat)
    (rf : r ≠ f) (away : G.touches r f = false) (fNonloop : G.tail f ≠ G.head f)
    (different : ∀ i < A.inner, A.edge (i + 1) ≠ f)
    (nonloop : ∀ i < A.inner, G.tail (A.edge (i + 1)) ≠ G.head (A.edge (i + 1)))
    (first : place p r (A.incoming 0).1 (A.incoming 0).2 = .cornerX)
    (last : place p r (A.outgoing (A.inner + 1)).1 (A.outgoing (A.inner + 1)).2 = .cornerY) :
    A.sumAlongEdges (fun a => cut_boundary_weight p r a.1 a.2 f) = 1 + 2 * (A.inner : Int) := by
  have start : cut_boundary_weight p r (A.incoming 0).1 (A.incoming 0).2 f = 0 := by
    rw [cut_boundary_weight_eq _ _ _ _ _ away fNonloop, first]
  have finish : cut_boundary_weight p r (A.outgoing (A.inner + 1)).1
        (A.outgoing (A.inner + 1)).2 f = 1 := by
    rw [cut_boundary_weight_eq _ _ _ _ _ away fNonloop, last]
  have inner (i : Nat) (hi : i < A.inner) :
      cut_boundary_weight p r (A.incoming (i + 1)).1 (A.incoming (i + 1)).2 f +
        cut_boundary_weight p r (A.outgoing (i + 1)).1 (A.outgoing (i + 1)).2 f = 2 := by
    have a := A.valid (i + 1) (by omega)
    simp only [incoming, outgoing]
    rw [← a.2.2.1, ← a.2.2.2, add_comm]
    exact cut_boundary_weight_internal p r (A.edge (i + 1)) f a.2.1.symm rf
      (different i hi) (inner_does_not_touch A i hi) away (nonloop i hi) fNonloop
  simp only [sumAlongEdges, start, finish, zero_add]
  rw [Finset.sum_congr (g := fun _ => (2 : Int)) rfl (fun i hi => inner i (Finset.mem_range.mp hi))]
  simp [mul_comm]

private theorem comparisons_expand (B : CutPath G r) (p : Pattern G) (a : Nat × Nat) :
    B.sumAlongEdges (cutComparison p r a) =
      cutComparison p r a (B.incoming 0) + cutComparison p r a (B.outgoing (B.inner + 1)) +
        ∑ j ∈ Finset.range B.inner, cut_boundary_weight p r a.1 a.2 (B.edge (j + 1)) := by
  unfold sumAlongEdges
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have h := B.valid (j + 1) (by have h := Finset.mem_range.mp hj; omega)
  simp only [cutComparison, cut_boundary_weight, incoming, outgoing, h.2.2.1, h.2.2.2]
  ac_rfl

/-- The boundary sums for two paths that both go from the tail to the head of the cut edge. -/
theorem theta_boundary_parity (A B : CutPath G r) (p : Pattern G)
    (startA : place p r (A.incoming 0).1 (A.incoming 0).2 = .cornerX)
    (finishA : place p r (A.outgoing (A.inner + 1)).1 (A.outgoing (A.inner + 1)).2 = .cornerY)
    (startB : place p r (B.incoming 0).1 (B.incoming 0).2 = .cornerX)
    (finishB : place p r (B.outgoing (B.inner + 1)).1 (B.outgoing (B.inner + 1)).2 = .cornerY)
    (different : ∀ i < A.inner, ∀ j < B.inner, A.edge (i + 1) ≠ B.edge (j + 1))
    (nonloopA : ∀ i < A.inner, G.tail (A.edge (i + 1)) ≠ G.head (A.edge (i + 1)))
    (nonloopB : ∀ j < B.inner, G.tail (B.edge (j + 1)) ≠ G.head (B.edge (j + 1))) :
    A.sumAlongEdges (fun a => B.sumAlongEdges (cutComparison p r a)) ≡
      (A.inner : Int) + (B.inner : Int) + 1 +
        cutComparison p r (A.incoming 0) (B.incoming 0) +
        cutComparison p r (A.outgoing (A.inner + 1)) (B.outgoing (B.inner + 1)) [ZMOD 2] := by
  simp only [comparisons_expand, sum_add, sum_sum]
  rw [comparisons_at_cornerX A p _ startB finishA nonloopA,
    comparisons_at_cornerY A p _ finishB startA nonloopA]
  have middle : (∑ j ∈ Finset.range B.inner,
      A.sumAlongEdges (fun a => cut_boundary_weight p r a.1 a.2 (B.edge (j + 1)))) =
        ∑ _j ∈ Finset.range B.inner, (1 + 2 * (A.inner : Int)) := by
    apply Finset.sum_congr rfl
    intro j hj
    have h := Finset.mem_range.mp hj
    exact comparisons_at_inner_edge A p (B.edge (j + 1))
      (B.valid (j + 1) (by omega)).2.1.symm (inner_does_not_touch B j h) (nonloopB j h)
      (fun i hi => different i hi j h) nonloopA startA finishA
  rw [middle]
  have unit : 1 + 2 * (A.inner : Int) ≡ 1 [ZMOD 2] := by
    unfold Int.ModEq
    omega
  have count := unit.mul_left (B.inner : Int)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at count ⊢
  unfold Int.ModEq at count ⊢
  omega

end CutPath

end Thrackle

#print axioms Thrackle.CutPath.theta_boundary_parity
