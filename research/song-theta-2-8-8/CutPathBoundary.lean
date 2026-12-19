import CutPathEdgeCrossing

namespace Thrackle

open scoped BigOperators

namespace CutPath

private theorem sumAlongEdges_add (A : CutPath G r) (f g : Nat × Nat → Int) :
    A.sumAlongEdges (fun leg => f leg + g leg) = A.sumAlongEdges f + A.sumAlongEdges g := by
  simp only [sumAlongEdges, Finset.sum_add_distrib, add_assoc, add_left_comm]

private theorem sumAlongEdges_sum (A : CutPath G r) {α : Type} (s : Finset α)
    (f : α → Nat × Nat → Int) :
    A.sumAlongEdges (fun leg => ∑ j ∈ s, f j leg) = ∑ j ∈ s, A.sumAlongEdges (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sumAlongEdges]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha, sumAlongEdges_add, ih]

private theorem interior_ends (A : CutPath G r) (i : Nat) (hi : i < A.inner) :
    G.touches r (A.edge (i + 1)) = false := by
  have a := A.valid (i + 1) (by omega)
  have t := A.internal i (by omega)
  have h := A.internal (i + 1) (by omega)
  simp [Inst.touches, a.2.2.1, a.2.2.2, t.1, t.2, h.1, h.2]

private theorem comparison_cornerX (p : Pattern G) (r : Nat) (a b : Nat × Nat)
    (atX : place p r b.1 b.2 = .cornerX) (before : place p r a.1 a.2 ≠ .cornerX) :
    cutComparison p r a b = 1 := by
  cases ha : place p r a.1 a.2 <;>
    simp [cutComparison, precedes, Place.item, atX, ha, boundaryBit] at before ⊢

private theorem comparisons_with_cornerX (A : CutPath G r) (p : Pattern G) (b : Nat × Nat)
    (atX : place p r b.1 b.2 = .cornerX)
    (first : place p r (A.incoming 0).1 (A.incoming 0).2 = .cornerY) :
    A.sumAlongEdges (fun a => cutComparison p r a b) =
      1 + cutComparison p r (A.outgoing (A.inner + 1)) b + 2 * (A.inner : Int) := by
  have start := comparison_cornerX p r (A.incoming 0) b atX (by rw [first]; decide)
  have middle (i : Nat) (hi : i < A.inner) :
      cutComparison p r (A.incoming (i + 1)) b + cutComparison p r (A.outgoing (i + 1)) b = 2 := by
    have away (z : Nat) : place p r (A.edge (i + 1)) z ≠ .cornerX := by
      unfold place
      rw [ite_eq_right (by simp [interior_ends A i hi])]
      split <;> decide
    exact (congrArg₂ (· + ·)
      (comparison_cornerX p r _ b atX (away _))
      (comparison_cornerX p r _ b atX (away _))).trans (by decide)
  simp only [sumAlongEdges]
  rw [start]
  have sumMid : (∑ i ∈ Finset.range A.inner,
      (cutComparison p r (A.incoming (i + 1)) b + cutComparison p r (A.outgoing (i + 1)) b)) =
        ∑ _i ∈ Finset.range A.inner, (2 : Int) :=
    Finset.sum_congr rfl (fun i hi => middle i (Finset.mem_range.mp hi))
  rw [sumMid]
  simp [mul_comm]

private theorem comparisons_with_inner_edge (A : CutPath G r) (p : Pattern G) (b : Nat)
    (rb : r ≠ b) (db : G.touches r b = false) (nb : G.tail b ≠ G.head b)
    (different : ∀ i < A.inner, A.edge (i + 1) ≠ b)
    (nonloop : ∀ i < A.inner, G.tail (A.edge (i + 1)) ≠ G.head (A.edge (i + 1)))
    (first : place p r (A.incoming 0).1 (A.incoming 0).2 = .cornerY)
    (last : place p r (A.outgoing (A.inner + 1)).1 (A.outgoing (A.inner + 1)).2 = .cornerX) :
    A.sumAlongEdges (fun a => cut_boundary_weight p r a.1 a.2 b) = 1 + 2 * (A.inner : Int) := by
  have start : cut_boundary_weight p r (A.incoming 0).1 (A.incoming 0).2 b = 1 := by
    rw [cut_boundary_weight_eq _ _ _ _ _ db nb, first]
  have finish : cut_boundary_weight p r (A.outgoing (A.inner + 1)).1
        (A.outgoing (A.inner + 1)).2 b = 0 := by
    rw [cut_boundary_weight_eq _ _ _ _ _ db nb, last]
  have middle (i : Nat) (hi : i < A.inner) :
      cut_boundary_weight p r (A.incoming (i + 1)).1 (A.incoming (i + 1)).2 b +
        cut_boundary_weight p r (A.outgoing (i + 1)).1 (A.outgoing (i + 1)).2 b = 2 := by
    have a := A.valid (i + 1) (by omega)
    simp only [incoming, outgoing]
    rw [← a.2.2.1, ← a.2.2.2, add_comm]
    exact cut_boundary_weight_internal p r (A.edge (i + 1)) b a.2.1.symm rb
      (different i hi) (interior_ends A i hi) db (nonloop i hi) nb
  simp only [sumAlongEdges]
  rw [start, finish]
  have sumMid : (∑ i ∈ Finset.range A.inner,
      (cut_boundary_weight p r (A.incoming (i + 1)).1 (A.incoming (i + 1)).2 b +
        cut_boundary_weight p r (A.outgoing (i + 1)).1 (A.outgoing (i + 1)).2 b)) =
      ∑ _i ∈ Finset.range A.inner, (2 : Int) :=
    Finset.sum_congr rfl (fun i hi => middle i (Finset.mem_range.mp hi))
  rw [sumMid]
  simp [mul_comm]

private theorem unfold_second_path (B : CutPath G r) (p : Pattern G) (a : Nat × Nat) :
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

/-- For a cut at the common vertex of a figure-eight, both terminal legs
of the second path lie at the same corner. Each compares with the final leg
of the first path, while the internal edges give the length contribution. -/
theorem figure_eight_boundary_parity (A B : CutPath G r) (p : Pattern G)
    (firstA : place p r (A.incoming 0).1 (A.incoming 0).2 = .cornerY)
    (lastA : place p r (A.outgoing (A.inner + 1)).1 (A.outgoing (A.inner + 1)).2 = .cornerX)
    (firstB : place p r (B.incoming 0).1 (B.incoming 0).2 = .cornerX)
    (lastB : place p r (B.outgoing (B.inner + 1)).1 (B.outgoing (B.inner + 1)).2 = .cornerX)
    (distinct : ∀ i < A.inner, ∀ j < B.inner, A.edge (i + 1) ≠ B.edge (j + 1))
    (nonloopA : ∀ i < A.inner, G.tail (A.edge (i + 1)) ≠ G.head (A.edge (i + 1)))
    (nonloopB : ∀ j < B.inner, G.tail (B.edge (j + 1)) ≠ G.head (B.edge (j + 1))) :
    A.sumAlongEdges (fun a => B.sumAlongEdges (cutComparison p r a)) ≡
      (B.inner : Int) + cutComparison p r (A.outgoing (A.inner + 1)) (B.incoming 0) +
        cutComparison p r (A.outgoing (A.inner + 1)) (B.outgoing (B.inner + 1)) [ZMOD 2] := by
  simp only [unfold_second_path, sumAlongEdges_add, sumAlongEdges_sum]
  rw [comparisons_with_cornerX A p _ firstB firstA, comparisons_with_cornerX A p _ lastB firstA]
  have middle : (∑ j ∈ Finset.range B.inner,
      A.sumAlongEdges (fun a => cut_boundary_weight p r a.1 a.2 (B.edge (j + 1)))) =
        ∑ _j ∈ Finset.range B.inner, (1 + 2 * (A.inner : Int)) := by
    apply Finset.sum_congr rfl
    intro j hj
    have h := Finset.mem_range.mp hj
    exact comparisons_with_inner_edge A p (B.edge (j + 1))
      (B.valid (j + 1) (by omega)).2.1.symm (interior_ends B j h) (nonloopB j h)
      (fun i hi => distinct i hi j h) nonloopA firstA lastA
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

#print axioms Thrackle.CutPath.figure_eight_boundary_parity
