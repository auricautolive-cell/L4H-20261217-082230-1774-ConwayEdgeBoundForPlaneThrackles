import CutPathBoundary

namespace Thrackle

open scoped BigOperators

namespace CutPath

private theorem crossing_count (A B : CutPath G r) (p : Pattern G)
    (firstA : G.touches r (A.edge 0) = true) (lastA : G.touches r (A.edge (A.inner + 1)) = true)
    (firstB : G.touches r (B.edge 0) = true) (lastB : G.touches r (B.edge (B.inner + 1)) = true)
    (nonloopA : ∀ i < A.inner + 2, G.tail (A.edge i) ≠ G.head (A.edge i))
    (nonloopB : ∀ j < B.inner + 2, G.tail (B.edge j) ≠ G.head (B.edge j))
    (independent : ∀ i < A.inner + 2, ∀ j < B.inner + 2,
      G.indep (A.edge i) (B.edge j) = true ↔
        i ≠ A.inner + 1 ∨ (j ≠ 0 ∧ j ≠ B.inner + 1)) :
    A.sumAlongEdges (fun a => B.sumAlongEdges (cutCrossing p r a)) =
      ((A.inner : Int) + 2) * ((B.inner : Int) + 2) - 2 := by
  rw [sumAlongEdges_crossings A B p firstA lastA firstB lastB nonloopA nonloopB]
  let entry (i j : Nat) := boundaryBit (G.indep (A.edge i) (B.edge j))
  change (∑ i ∈ Finset.range (A.inner + 2), ∑ j ∈ Finset.range (B.inner + 2), entry i j) = _
  have openRow (i : Nat) (hi : i < A.inner + 1) :
      ∑ j ∈ Finset.range (B.inner + 2), entry i j = (B.inner : Int) + 2 := by
    have h : (∑ j ∈ Finset.range (B.inner + 2), entry i j) =
        ∑ _j ∈ Finset.range (B.inner + 2), (1 : Int) := by
      apply Finset.sum_congr rfl
      intro j hj
      simp [entry, boundaryBit,
        (independent i (by omega) j (Finset.mem_range.mp hj)).mpr (Or.inl (by omega))]
    rw [h]
    simp
  let a := A.inner + 1
  let b := B.inner + 1
  have start : G.indep (A.edge a) (B.edge 0) = false := by
    apply Bool.eq_false_iff.mpr
    intro e
    have h := (independent a (by dsimp [a]; omega) 0 (by omega)).mp e
    simp [a] at h
  have finish : G.indep (A.edge a) (B.edge b) = false := by
    apply Bool.eq_false_iff.mpr
    intro e
    have h := (independent a (by dsimp [a]; omega) b (by dsimp [b]; omega)).mp e
    simp [a, b] at h
  have lastRow : ∑ j ∈ Finset.range (B.inner + 2), entry a j = (B.inner : Int) := by
    have mid : (∑ j ∈ Finset.range B.inner, entry a (j + 1)) =
        ∑ _j ∈ Finset.range B.inner, (1 : Int) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj := Finset.mem_range.mp hj
      have h := (independent a (by dsimp [a]; omega) (j + 1) (by omega)).mpr
        (Or.inr ⟨by omega, by omega⟩)
      simp [entry, boundaryBit, h]
    rw [Finset.sum_range_succ, Finset.sum_range_succ', mid]
    simp [entry, boundaryBit, start, b, finish]
  rw [Finset.sum_range_succ]
  change (∑ i ∈ Finset.range (A.inner + 1), ∑ j ∈ Finset.range (B.inner + 2), entry i j) +
    (∑ j ∈ Finset.range (B.inner + 2), entry a j) = _
  rw [lastRow]
  have h : (∑ i ∈ Finset.range (A.inner + 1), ∑ j ∈ Finset.range (B.inner + 2), entry i j) =
      ∑ _i ∈ Finset.range (A.inner + 1), ((B.inner : Int) + 2) := by
    exact Finset.sum_congr rfl (fun i hi => openRow i (Finset.mem_range.mp hi))
  rw [h]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  ring

/-- The parity of the product of the cycle lengths is the parity of the two
comparisons at the shared vertex of a figure-eight. -/
theorem figure_eight_rotation_parity (A B : CutPath G r) (p : Pattern G) (holds : K2 p r)
    (separate : ∀ i < A.inner + 1, ∀ j < B.inner + 1, A.vertex (i + 1) ≠ B.vertex (j + 1))
    (reverseIn : ∀ i < A.inner + 1, ∀ j < B.inner + 1,
      precedes p r (B.edge j) (B.vertex (j + 1)) (A.edge (i + 1)) (A.vertex (i + 1)) =
        !precedes p r (A.edge (i + 1)) (A.vertex (i + 1)) (B.edge j) (B.vertex (j + 1)))
    (reverseOut : ∀ i < A.inner + 1, ∀ j < B.inner + 1,
      precedes p r (B.edge (j + 1)) (B.vertex (j + 1)) (A.edge (i + 1)) (A.vertex (i + 1)) =
        !precedes p r (A.edge (i + 1)) (A.vertex (i + 1)) (B.edge (j + 1)) (B.vertex (j + 1)))
    (firstA : G.touches r (A.edge 0) = true) (lastA : G.touches r (A.edge (A.inner + 1)) = true)
    (firstB : G.touches r (B.edge 0) = true) (lastB : G.touches r (B.edge (B.inner + 1)) = true)
    (cornerFirstA : place p r (A.incoming 0).1 (A.incoming 0).2 = .cornerY)
    (cornerLastA : place p r (A.outgoing (A.inner + 1)).1 (A.outgoing (A.inner + 1)).2 = .cornerX)
    (cornerFirstB : place p r (B.incoming 0).1 (B.incoming 0).2 = .cornerX)
    (cornerLastB : place p r (B.outgoing (B.inner + 1)).1 (B.outgoing (B.inner + 1)).2 = .cornerX)
    (different : ∀ i < A.inner, ∀ j < B.inner, A.edge (i + 1) ≠ B.edge (j + 1))
    (nonloopA : ∀ i < A.inner + 2, G.tail (A.edge i) ≠ G.head (A.edge i))
    (nonloopB : ∀ j < B.inner + 2, G.tail (B.edge j) ≠ G.head (B.edge j))
    (independent : ∀ i < A.inner + 2, ∀ j < B.inner + 2,
      G.indep (A.edge i) (B.edge j) = true ↔
        i ≠ A.inner + 1 ∨ (j ≠ 0 ∧ j ≠ B.inner + 1)) :
    ((A.inner : Int) + 3) * ((B.inner : Int) + 2) ≡
      cutComparison p r (A.outgoing (A.inner + 1)) (B.incoming 0) +
        cutComparison p r (A.outgoing (A.inner + 1)) (B.outgoing (B.inner + 1)) [ZMOD 2] := by
  have h := comparisons_congr_crossings A B p holds separate reverseIn reverseOut
  rw [crossing_count A B p firstA lastA firstB lastB nonloopA nonloopB independent] at h
  have boundary := figure_eight_boundary_parity A B p cornerFirstA cornerLastA cornerFirstB
    cornerLastB different (fun i hi => nonloopA (i + 1) (by omega))
    (fun j hj => nonloopB (j + 1) (by omega))
  have connected := h.trans boundary
  have split : ((A.inner : Int) + 3) * ((B.inner : Int) + 2) =
      ((A.inner : Int) + 2) * ((B.inner : Int) + 2) + ((B.inner : Int) + 2) := by ring
  rw [split]
  unfold Int.ModEq at connected ⊢
  omega

end CutPath

end Thrackle

#print axioms Thrackle.CutPath.figure_eight_rotation_parity
