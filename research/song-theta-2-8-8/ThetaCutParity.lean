import ThetaCutBoundary

namespace Thrackle

open scoped BigOperators

namespace CutPath

private theorem count_entry (m n x y : Nat) (hx : x < m) (hy : y < n) :
    (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, (if i = x ∧ j = y then 1 else 0 : Int)) = 1 := by
  have inner (i : Nat) :
      (∑ j ∈ Finset.range n, (if i = x ∧ j = y then 1 else 0 : Int)) =
        if i = x then 1 else 0 := by
    by_cases eq : i = x <;> simp [eq, Finset.mem_range.mpr hy]
  simp [inner, Finset.mem_range.mpr hx]

private theorem theta_crossing_count (A B : CutPath G r) (p : Pattern G)
    (firstA : G.touches r (A.edge 0) = true) (lastA : G.touches r (A.edge (A.inner + 1)) = true)
    (firstB : G.touches r (B.edge 0) = true) (lastB : G.touches r (B.edge (B.inner + 1)) = true)
    (nonloopA : ∀ i < A.inner + 2, G.tail (A.edge i) ≠ G.head (A.edge i))
    (nonloopB : ∀ j < B.inner + 2, G.tail (B.edge j) ≠ G.head (B.edge j))
    (independent : ∀ i < A.inner + 2, ∀ j < B.inner + 2,
      G.indep (A.edge i) (B.edge j) = true ↔
        (i ≠ 0 ∨ j ≠ 0) ∧ (i ≠ A.inner + 1 ∨ j ≠ B.inner + 1)) :
    A.sumAlongEdges (fun a => B.sumAlongEdges (cutCrossing p r a)) =
      ((A.inner : Int) + 2) * ((B.inner : Int) + 2) - 2 := by
  rw [sumAlongEdges_crossings A B p firstA lastA firstB lastB nonloopA nonloopB]
  have weight (i j : Nat) (hi : i < A.inner + 2) (hj : j < B.inner + 2) :
      boundaryBit (G.indep (A.edge i) (B.edge j)) =
        1 - (if i = 0 ∧ j = 0 then 1 else 0 : Int) -
          (if i = A.inner + 1 ∧ j = B.inner + 1 then 1 else 0 : Int) := by
    by_cases first : i = 0 ∧ j = 0
    · have notLast : ¬(i = A.inner + 1 ∧ j = B.inner + 1) := by omega
      have no := Bool.eq_false_iff.mpr (fun eq => by
        have h := (independent i hi j hj).mp eq
        simp [first.1, first.2] at h)
      rw [no, ite_eq_left first, ite_eq_right notLast]
      decide
    · by_cases last : i = A.inner + 1 ∧ j = B.inner + 1
      · have no := Bool.eq_false_iff.mpr (fun eq => by
          have h := (independent i hi j hj).mp eq
          simp [last.1, last.2] at h)
        rw [no, ite_eq_right first, ite_eq_left last]
        decide
      · have yes := (independent i hi j hj).mpr ⟨by omega, by omega⟩
        simp [boundaryBit, yes, first, last]
  have sum_eq :
      (∑ i ∈ Finset.range (A.inner + 2), ∑ j ∈ Finset.range (B.inner + 2),
        boundaryBit (G.indep (A.edge i) (B.edge j))) =
      ∑ i ∈ Finset.range (A.inner + 2), ∑ j ∈ Finset.range (B.inner + 2),
        (1 - (if i = 0 ∧ j = 0 then 1 else 0 : Int) -
          (if i = A.inner + 1 ∧ j = B.inner + 1 then 1 else 0 : Int)) := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    exact weight i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
  rw [sum_eq]
  simp only [Finset.sum_sub_distrib]
  rw [count_entry _ _ 0 0 (by omega) (by omega),
    count_entry _ _ (A.inner + 1) (B.inner + 1) (by omega) (by omega)]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat, mul_one]
  ring

/-- The theta rotation relation when one branch-to-branch path is the cut edge. -/
theorem theta_single_edge_parity (A B : CutPath G r) (p : Pattern G) (holds : K2 p r)
    (separate : ∀ i < A.inner + 1, ∀ j < B.inner + 1, A.vertex (i + 1) ≠ B.vertex (j + 1))
    (reverseIn : ∀ i < A.inner + 1, ∀ j < B.inner + 1,
      precedes p r (B.edge j) (B.vertex (j + 1)) (A.edge (i + 1)) (A.vertex (i + 1)) =
        !precedes p r (A.edge (i + 1)) (A.vertex (i + 1)) (B.edge j) (B.vertex (j + 1)))
    (reverseOut : ∀ i < A.inner + 1, ∀ j < B.inner + 1,
      precedes p r (B.edge (j + 1)) (B.vertex (j + 1)) (A.edge (i + 1)) (A.vertex (i + 1)) =
        !precedes p r (A.edge (i + 1)) (A.vertex (i + 1)) (B.edge (j + 1)) (B.vertex (j + 1)))
    (firstA : G.touches r (A.edge 0) = true) (lastA : G.touches r (A.edge (A.inner + 1)) = true)
    (firstB : G.touches r (B.edge 0) = true) (lastB : G.touches r (B.edge (B.inner + 1)) = true)
    (cornerFirstA : place p r (A.incoming 0).1 (A.incoming 0).2 = .cornerX)
    (cornerLastA : place p r (A.outgoing (A.inner + 1)).1 (A.outgoing (A.inner + 1)).2 = .cornerY)
    (cornerFirstB : place p r (B.incoming 0).1 (B.incoming 0).2 = .cornerX)
    (cornerLastB : place p r (B.outgoing (B.inner + 1)).1 (B.outgoing (B.inner + 1)).2 = .cornerY)
    (different : ∀ i < A.inner, ∀ j < B.inner, A.edge (i + 1) ≠ B.edge (j + 1))
    (nonloopA : ∀ i < A.inner + 2, G.tail (A.edge i) ≠ G.head (A.edge i))
    (nonloopB : ∀ j < B.inner + 2, G.tail (B.edge j) ≠ G.head (B.edge j))
    (independent : ∀ i < A.inner + 2, ∀ j < B.inner + 2,
      G.indep (A.edge i) (B.edge j) = true ↔
        (i ≠ 0 ∨ j ≠ 0) ∧ (i ≠ A.inner + 1 ∨ j ≠ B.inner + 1)) :
    ((A.inner : Int) + 2) * ((B.inner : Int) + 2) + ((A.inner : Int) + 2) + ((B.inner : Int) + 2) ≡
      1 + cutComparison p r (A.incoming 0) (B.incoming 0) +
        cutComparison p r (A.outgoing (A.inner + 1)) (B.outgoing (B.inner + 1)) [ZMOD 2] := by
  have h := comparisons_congr_crossings A B p holds separate reverseIn reverseOut
  rw [theta_crossing_count A B p firstA lastA firstB lastB nonloopA nonloopB independent] at h
  have boundary := theta_boundary_parity A B p cornerFirstA cornerLastA cornerFirstB
    cornerLastB different (fun i hi => nonloopA (i + 1) (by omega))
    (fun j hj => nonloopB (j + 1) (by omega))
  have conclusion := h.trans boundary
  unfold Int.ModEq at conclusion ⊢
  omega

end CutPath

end Thrackle

#print axioms Thrackle.CutPath.theta_single_edge_parity
