import CutPathParity
import Mathlib.Tactic.Ring

namespace Thrackle

open scoped BigOperators

private theorem indep_iff_ends (G : Inst) (e f : Nat) :
    G.indep e f = true ↔ e ≠ f ∧ G.tail e ≠ G.tail f ∧ G.tail e ≠ G.head f ∧
      G.head e ≠ G.tail f ∧ G.head e ≠ G.head f := by
  simp [Inst.indep, Inst.isAt, and_assoc]
  intro _
  exact ⟨fun ⟨a, b, c, d⟩ => ⟨Ne.symm a, Ne.symm b, Ne.symm c, Ne.symm d⟩,
    fun ⟨a, b, c, d⟩ => ⟨Ne.symm a, Ne.symm b, Ne.symm c, Ne.symm d⟩⟩

namespace CutPath

def edgeWeight (A : CutPath G r) (f : Nat × Nat → Int) (i : Nat) : Int :=
  if i = 0 then f (A.incoming i)
  else if i = A.inner + 1 then f (A.outgoing i)
  else f (A.incoming i) + f (A.outgoing i)

theorem sumAlongEdges_eq_sum_weight (A : CutPath G r) (f : Nat × Nat → Int) :
    A.sumAlongEdges f = ∑ i ∈ Finset.range (A.inner + 2), A.edgeWeight f i := by
  have inner : (∑ i ∈ Finset.range A.inner, A.edgeWeight f (i + 1)) =
      ∑ i ∈ Finset.range A.inner, (f (A.incoming (i + 1)) + f (A.outgoing (i + 1))) := by
    apply Finset.sum_congr rfl
    intro i hi
    have h := Finset.mem_range.mp hi
    have ne : i ≠ A.inner := by omega
    simp [edgeWeight, ne]
  have first : A.edgeWeight f 0 = f (A.incoming 0) := by simp [edgeWeight]
  have last : A.edgeWeight f (A.inner + 1) = f (A.outgoing (A.inner + 1)) := by simp [edgeWeight]
  rw [Finset.sum_range_succ, Finset.sum_range_succ', first, last, inner]
  unfold sumAlongEdges
  ac_rfl

private theorem weight_add (A : CutPath G r) (f g : Nat × Nat → Int) (i : Nat) :
    A.edgeWeight (fun l => f l + g l) i = A.edgeWeight f i + A.edgeWeight g i := by
  by_cases zero : i = 0
  · simp [edgeWeight, zero]
  · by_cases last : i = A.inner + 1
    · simp [edgeWeight, last]
    · simp [edgeWeight, zero, last]
      ac_rfl

private theorem weight_sum (A : CutPath G r) {α : Type} (s : Finset α)
    (f : α → Nat × Nat → Int) (i : Nat) :
    A.edgeWeight (fun l => ∑ j ∈ s, f j l) i = ∑ j ∈ s, A.edgeWeight (f j) i := by
  classical
  induction s using Finset.induction_on with
  | empty => by_cases zero : i = 0 <;> by_cases last : i = A.inner + 1 <;>
      simp [edgeWeight, zero, last]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha, weight_add, ih]

theorem sumAlongEdges_product (A B : CutPath G r) (f : (Nat × Nat) → (Nat × Nat) → Int) :
    A.sumAlongEdges (fun a => B.sumAlongEdges (f a)) =
      ∑ i ∈ Finset.range (A.inner + 2), ∑ j ∈ Finset.range (B.inner + 2),
        A.edgeWeight (fun a => B.edgeWeight (f a) j) i := by
  simp only [sumAlongEdges_eq_sum_weight, weight_sum]

private theorem independent_flip (G : Inst) (e f : Nat) (h : G.indep e f = true) :
    G.indep f e = true := by
  rw [indep_iff_ends] at h ⊢
  exact ⟨h.1.symm, h.2.1.symm, h.2.2.2.1.symm, h.2.2.1.symm, h.2.2.2.2.symm⟩

private def legMeets (p : Pattern G) (r f : Nat) (leg : Nat × Nat) : Int :=
  boundaryBit (meetsLeg p r leg.1 leg.2 f)

private theorem edgeWeight_legMeets (A : CutPath G r) (p : Pattern G) (i f : Nat)
    (valid : i < A.inner + 2) (other : f ≠ r) (independent : G.indep (A.edge i) f = true)
    (first : G.touches r (A.edge 0) = true) (last : G.touches r (A.edge (A.inner + 1)) = true)
    (nonloop : G.tail (A.edge i) ≠ G.head (A.edge i)) :
    A.edgeWeight (legMeets p r f) i = 1 := by
  by_cases zero : i = 0
  · subst i
    simp [edgeWeight, legMeets, incoming, meetsLeg, first, boundaryBit]
  · by_cases endEdge : i = A.inner + 1
    · rw [endEdge]
      simp [edgeWeight, legMeets, outgoing, meetsLeg, last, boundaryBit]
    · have internalHead := A.internal i (by omega)
      have internalTail := A.internal (i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega] at internalTail
      have h := A.valid i valid
      have noTouch : G.touches r (A.edge i) = false := by
        simp [Inst.touches, h.2.2.1, h.2.2.2, internalTail.1, internalTail.2,
          internalHead.1, internalHead.2]
      have noCut : G.indep (A.edge i) r = true := by
        rw [indep_iff_ends, h.2.2.1, h.2.2.2]
        exact ⟨h.2.1, internalTail.1, internalTail.2, internalHead.1, internalHead.2⟩
      have rev := p.not_lt (A.edge i) f r independent noCut other
      have vertexNe : A.vertex (i + 1) ≠ A.vertex i := by
        rw [← h.2.2.1, ← h.2.2.2]
        exact nonloop.symm
      simp only [edgeWeight, ite_eq_right zero, ite_eq_right endEdge,
        legMeets, incoming, outgoing, meetsLeg, noTouch, Bool.false_or, h.2.2.1,
        vertexNe, ite_false, ite_true]
      rw [← rev]
      cases p.lt (A.edge i) f r <;> decide

private theorem cross_factor (p : Pattern G) (r e f x y : Nat) :
    cutCrossing p r (e, x) (f, y) =
      boundaryBit (G.indep e f) * legMeets p r f (e, x) * legMeets p r e (f, y) := by
  cases h : G.indep e f <;> cases a : meetsLeg p r e x f <;> cases b : meetsLeg p r f y e <;>
    simp [cutCrossing, legMeets, boundaryBit, h, a, b]

private theorem nested_weight_factor (A B : CutPath G r) (p : Pattern G) (i j : Nat) :
    A.edgeWeight (fun a => B.edgeWeight (cutCrossing p r a) j) i =
      boundaryBit (G.indep (A.edge i) (B.edge j)) *
        A.edgeWeight (legMeets p r (B.edge j)) i *
        B.edgeWeight (legMeets p r (A.edge i)) j := by
  by_cases ai0 : i = 0 <;> by_cases ai1 : i = A.inner + 1 <;>
  by_cases bj0 : j = 0 <;> by_cases bj1 : j = B.inner + 1 <;>
  simp [edgeWeight, ai0, ai1, bj0, bj1, incoming, outgoing, cross_factor] <;> ring

/-- Each independent pair contributes exactly one when summing unsigned crossings
along two cut paths whose endpoints meet the cut. -/
theorem sumAlongEdges_crossings (A B : CutPath G r) (p : Pattern G)
    (firstA : G.touches r (A.edge 0) = true) (lastA : G.touches r (A.edge (A.inner + 1)) = true)
    (firstB : G.touches r (B.edge 0) = true) (lastB : G.touches r (B.edge (B.inner + 1)) = true)
    (nonloopA : ∀ i < A.inner + 2, G.tail (A.edge i) ≠ G.head (A.edge i))
    (nonloopB : ∀ j < B.inner + 2, G.tail (B.edge j) ≠ G.head (B.edge j)) :
    A.sumAlongEdges (fun a => B.sumAlongEdges (cutCrossing p r a)) =
      ∑ i ∈ Finset.range (A.inner + 2), ∑ j ∈ Finset.range (B.inner + 2),
        boundaryBit (G.indep (A.edge i) (B.edge j)) := by
  rw [sumAlongEdges_product]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  have hi := Finset.mem_range.mp hi
  have hj := Finset.mem_range.mp hj
  rw [nested_weight_factor]
  by_cases h : G.indep (A.edge i) (B.edge j) = true
  · rw [edgeWeight_legMeets A p i (B.edge j) hi (B.valid j hj).2.1 h firstA lastA (nonloopA i hi),
      edgeWeight_legMeets B p j (A.edge i) hj (A.valid i hi).2.1 (independent_flip _ _ _ h)
        firstB lastB (nonloopB j hj)]
    simp
  · simp [boundaryBit, h]

end CutPath

end Thrackle

#print axioms Thrackle.CutPath.sumAlongEdges_crossings
