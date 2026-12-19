import ThetaCutEdges

namespace Thrackle

open scoped BigOperators

namespace CutArm

private theorem inside_cyclic_comparison (p : Pattern G) (r : Nat) (a b c : CutLeg)
    (ra : r ≠ a.1) (rb : r ≠ b.1) (rc : r ≠ c.1)
    (order : reverseOrder p r c a) (insideOrder : inside p r a c b = true) :
    comparison p r a b + comparison p r b c + comparison p r c a = 0 := by
  unfold reverseOrder at order
  unfold inside at insideOrder
  rw [order] at insideOrder
  cases ab : precedes p r a.1 a.2 b.1 b.2 <;>
    cases bc : precedes p r b.1 b.2 c.1 c.2 <;>
    cases ca : precedes p r c.1 c.2 a.1 a.2 <;>
    simp [comparison, cutComparison, boundaryBit, ab, bc, ca] at insideOrder ⊢
  all_goals first
  | decide
  | have h := cut_precedes_trans p r a.1 b.1 c.1 a.2 b.2 c.2 ra rb rc ab bc
    simp [order, ca] at h

private theorem hub_rotation (A B C : CutArm G r) (p : Pattern G) (holds : K1 p r)
    (hubAB : A.tip.2 = B.tip.2) (hubBC : B.tip.2 = C.tip.2)
    (orderAB : orderedArms p A B) (orderBC : orderedArms p B C) (orderCA : orderedArms p C A)
    (reversed : Bool) (rotation :
      (if reversed then inOrder (G.rotAt A.tip.2) A.tip.1 C.tip.1 B.tip.1
        else inOrder (G.rotAt A.tip.2) A.tip.1 B.tip.1 C.tip.1) = true) :
    comparison p r A.tip B.tip + comparison p r B.tip C.tip + comparison p r C.tip A.tip =
      if reversed then 1 else 0 := by
  have h := A.internal A.inner (by omega)
  have ra : r ≠ A.tip.1 := (A.valid A.inner (by omega)).2.1.symm
  have rb : r ≠ B.tip.1 := (B.valid B.inner (by omega)).2.1.symm
  have rc : r ≠ C.tip.1 := (C.valid C.inner (by omega)).2.1.symm
  have ab : reverseOrder p r A.tip B.tip := orderAB A.inner (by omega) B.inner (by omega) _ _
  have bc : reverseOrder p r B.tip C.tip := orderBC B.inner (by omega) C.inner (by omega) _ _
  have ca : reverseOrder p r C.tip A.tip := orderCA C.inner (by omega) A.inner (by omega) _ _
  cases reversed
  · have hi := holds A.tip.2 A.tip.1 B.tip.1 C.tip.1 0 h.1 h.2 (by simpa using rotation)
    have insideOrder : inside p r A.tip C.tip B.tip = true := by
      change inside p r (A.tip.1, A.tip.2) (C.tip.1, C.tip.2) (B.tip.1, B.tip.2) = true
      rwa [← hubBC, ← hubAB]
    exact inside_cyclic_comparison p r _ _ _ ra rb rc ca insideOrder
  · have hi := holds A.tip.2 A.tip.1 C.tip.1 B.tip.1 0 h.1 h.2 (by simpa using rotation)
    have insideOrder : inside p r A.tip B.tip C.tip = true := by
      change inside p r (A.tip.1, A.tip.2) (B.tip.1, B.tip.2) (C.tip.1, C.tip.2) = true
      rwa [← hubBC, ← hubAB]
    have ba := orderedArms_symm p A B orderAB B.inner (by omega) A.inner (by omega) B.tip.2 A.tip.2
    have sum := inside_cyclic_comparison p r A.tip C.tip B.tip ra rc rb ba insideOrder
    rw [comparison_reverse p r _ _ ca, comparison_reverse p r _ _ bc, comparison_reverse p r _ _ ab] at sum
    change _ = (1 : ZMod 2)
    linear_combination -sum + twice_zero 1

def crossingCount (A B : CutArm G r) : ZMod 2 :=
  ∑ i ∈ Finset.range (A.inner + 1), ∑ j ∈ Finset.range (B.inner + 1),
    (boundaryBit (G.indep (A.edge i) (B.edge j)) : ZMod 2)

/-- Necessary rotation parity after cutting the first edge of a subdivided theta graph. -/
theorem theta_cut_parity (A B C : CutArm G r) (p : Pattern G) (k1 : K1 p r) (k2 : K2 p r)
    (hubAB : A.tip.2 = B.tip.2) (hubBC : B.tip.2 = C.tip.2)
    (sepAB : separateVertices A B) (sepBC : separateVertices B C) (sepCA : separateVertices C A)
    (noAB : ∀ i ≤ A.inner, ∀ j ≤ B.inner, A.edge i ≠ B.edge j)
    (noBC : ∀ i ≤ B.inner, ∀ j ≤ C.inner, B.edge i ≠ C.edge j)
    (noCA : ∀ i ≤ C.inner, ∀ j ≤ A.inner, C.edge i ≠ A.edge j)
    (orderAB : orderedArms p A B) (orderBC : orderedArms p B C) (orderCA : orderedArms p C A)
    (startA : place p r (A.incoming 0).1 (A.incoming 0).2 = .cornerY)
    (startB : place p r (B.incoming 0).1 (B.incoming 0).2 = .cornerX)
    (startC : place p r (C.incoming 0).1 (C.incoming 0).2 = .cornerX)
    (startOrder : (G.ccwFrom (G.tail r) r).idxOf (B.edge 0) <
      (G.ccwFrom (G.tail r) r).idxOf (C.edge 0))
    (reversed : Bool) (rotation :
      (if reversed then inOrder (G.rotAt A.tip.2) A.tip.1 C.tip.1 B.tip.1
        else inOrder (G.rotAt A.tip.2) A.tip.1 B.tip.1 C.tip.1) = true) :
    1 + (B.inner : ZMod 2) + (C.inner : ZMod 2) -
        (crossingCount A B + crossingCount B C + crossingCount C A) =
      if reversed then 1 else 0 := by
  have h := cyclic_pair_difference A B C p k2 hubAB hubBC
    (noAB A.inner (by omega) B.inner (by omega)) (noBC B.inner (by omega) C.inner (by omega))
    (noCA C.inner (by omega) A.inner (by omega)) sepAB sepBC sepCA orderAB orderBC orderCA
  rw [hub_rotation A B C p k1 hubAB hubBC orderAB orderBC orderCA reversed rotation,
    difference_pair, difference_pair, difference_pair,
    pair_crossings, pair_crossings, pair_crossings,
    pair_comparisons A B p .cornerY .cornerX startA startB (Or.inr rfl) (Or.inl rfl) noAB
      (orderedArms_symm p A B orderAB),
    pair_comparisons B C p .cornerX .cornerX startB startC (Or.inl rfl) (Or.inl rfl) noBC
      (orderedArms_symm p B C orderBC),
    pair_comparisons C A p .cornerX .cornerY startC startA (Or.inl rfl) (Or.inr rfl) noCA
      (orderedArms_symm p C A orderCA)] at h
  have cornerAB : comparison p r (A.incoming 0) (B.incoming 0) = 1 := by
    simp [comparison, cutComparison, precedes, startA, startB, Place.item, boundaryBit]
  have cornerBC : comparison p r (B.incoming 0) (C.incoming 0) = 0 := by
    have order : ¬ (G.ccwFrom (G.tail r) r).idxOf (C.edge 0) <
      (G.ccwFrom (G.tail r) r).idxOf (B.edge 0) := Nat.not_lt_of_ge (Nat.le_of_lt startOrder)
    change place p r (B.edge 0) (B.vertex 1) = .cornerX at startB
    change place p r (C.edge 0) (C.vertex 1) = .cornerX at startC
    simp [comparison, cutComparison, precedes, incoming, startB, startC, Place.item, boundaryBit, order]
  have cornerCA : comparison p r (C.incoming 0) (A.incoming 0) = 0 := by
    simp [comparison, cutComparison, precedes, startA, startC, Place.item, boundaryBit]
  simp only [cornerAB, cornerBC, cornerCA, show cornerContribution .cornerX = 0 by decide,
    show cornerContribution .cornerY = 1 by decide, mul_zero, mul_one, add_zero, zero_add] at h
  unfold crossingCount
  linear_combination h

end CutArm

end Thrackle

#print axioms Thrackle.CutArm.theta_cut_parity
