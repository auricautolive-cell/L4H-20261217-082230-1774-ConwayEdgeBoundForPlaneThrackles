import CutPairParity
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Thrackle

open scoped BigOperators

/-- A directed path with no internal vertex at the ends of the cut edge.
It has two terminal edges and `inner` edges between them. -/
structure CutPath (G : Inst) (r : Nat) where
  inner : Nat
  vertex : Nat → Nat
  edge : Nat → Nat
  valid : ∀ i < inner + 2, edge i < G.m ∧ edge i ≠ r ∧
    G.tail (edge i) = vertex i ∧ G.head (edge i) = vertex (i + 1)
  adjacent : ∀ i < inner + 1, edge i ≠ edge (i + 1)
  internal : ∀ i < inner + 1, vertex (i + 1) ≠ G.tail r ∧ vertex (i + 1) ≠ G.head r

namespace CutPath

def incoming (A : CutPath G r) (i : Nat) : Nat × Nat := (A.edge i, A.vertex (i + 1))

def outgoing (A : CutPath G r) (i : Nat) : Nat × Nat := (A.edge i, A.vertex i)

def sumAtVertices (A : CutPath G r) (f : Nat × Nat → Int) : Int :=
  ∑ i ∈ Finset.range (A.inner + 1), (f (A.incoming i) + f (A.outgoing (i + 1)))

def sumAlongEdges (A : CutPath G r) (f : Nat × Nat → Int) : Int :=
  f (A.incoming 0) + f (A.outgoing (A.inner + 1)) +
    ∑ i ∈ Finset.range A.inner, (f (A.incoming (i + 1)) + f (A.outgoing (i + 1)))

theorem sumAtVertices_eq (A : CutPath G r) (f : Nat × Nat → Int) :
    A.sumAtVertices f = A.sumAlongEdges f := by
  unfold sumAtVertices sumAlongEdges
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_range_succ' (fun i => f (A.incoming i)) A.inner,
    Finset.sum_range_succ (fun i => f (A.outgoing (i + 1))) A.inner]
  ac_rfl

private theorem sum_congruence {α : Type} (s : Finset α) (f g : α → Int)
    (h : ∀ x ∈ s, f x ≡ g x [ZMOD 2]) :
    (∑ x ∈ s, f x) ≡ (∑ x ∈ s, g x) [ZMOD 2] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

private theorem expand_double_sum (A B : CutPath G r) (f : (Nat × Nat) → (Nat × Nat) → Int) :
    A.sumAtVertices (fun a => B.sumAtVertices (f a)) =
      ∑ i ∈ Finset.range (A.inner + 1), ∑ j ∈ Finset.range (B.inner + 1),
        (f (A.incoming i) (B.incoming j) + f (A.incoming i) (B.outgoing (j + 1)) +
          f (A.outgoing (i + 1)) (B.incoming j) + f (A.outgoing (i + 1)) (B.outgoing (j + 1))) := by
  simp only [sumAtVertices, Finset.sum_add_distrib, add_assoc]

/-- Sum the cut equations over two paths with disjoint sets of internal vertices. -/
theorem comparisons_congr_crossings (A B : CutPath G r) (p : Pattern G) (holds : K2 p r)
    (separate : ∀ i < A.inner + 1, ∀ j < B.inner + 1, A.vertex (i + 1) ≠ B.vertex (j + 1))
    (reverseIn : ∀ i < A.inner + 1, ∀ j < B.inner + 1,
      precedes p r (B.edge j) (B.vertex (j + 1)) (A.edge (i + 1)) (A.vertex (i + 1)) =
        !precedes p r (A.edge (i + 1)) (A.vertex (i + 1)) (B.edge j) (B.vertex (j + 1)))
    (reverseOut : ∀ i < A.inner + 1, ∀ j < B.inner + 1,
      precedes p r (B.edge (j + 1)) (B.vertex (j + 1)) (A.edge (i + 1)) (A.vertex (i + 1)) =
        !precedes p r (A.edge (i + 1)) (A.vertex (i + 1)) (B.edge (j + 1)) (B.vertex (j + 1))) :
    A.sumAlongEdges (fun a => B.sumAlongEdges (cutCrossing p r a)) ≡
      A.sumAlongEdges (fun a => B.sumAlongEdges (cutComparison p r a)) [ZMOD 2] := by
  have h : A.sumAtVertices (fun a => B.sumAtVertices (cutCrossing p r a)) ≡
      A.sumAtVertices (fun a => B.sumAtVertices (cutComparison p r a)) [ZMOD 2] := by
    rw [expand_double_sum, expand_double_sum]
    apply sum_congruence
    intro i hi
    apply sum_congruence
    intro j hj
    have hi := Finset.mem_range.mp hi
    have hj := Finset.mem_range.mp hj
    have a := A.valid i (by omega)
    have b := A.valid (i + 1) (by omega)
    have f := B.valid j (by omega)
    have g := B.valid (j + 1) (by omega)
    have za : G.isAt (A.edge i) (A.vertex (i + 1)) = true := by simp [Inst.isAt, a.2.2.2]
    have zb : G.isAt (A.edge (i + 1)) (A.vertex (i + 1)) = true := by simp [Inst.isAt, b.2.2.1]
    have wf : G.isAt (B.edge j) (B.vertex (j + 1)) = true := by simp [Inst.isAt, f.2.2.2]
    have wg : G.isAt (B.edge (j + 1)) (B.vertex (j + 1)) = true := by simp [Inst.isAt, g.2.2.1]
    exact k2_comparisons_mod_two p r _ _ _ _ _ _ holds a.1 b.1 f.1 g.1
      (separate i hi j hj) (A.internal i hi).1 (A.internal i hi).2
      (B.internal j hj).1 (B.internal j hj).2 (A.adjacent i hi) (B.adjacent j hj)
      za zb wf wg a.2.1.symm b.2.1.symm f.2.1.symm g.2.1.symm
      (reverseIn i hi j hj) (reverseOut i hi j hj)
  simpa only [sumAtVertices_eq] using h

end CutPath

end Thrackle

#print axioms Thrackle.CutPath.sumAtVertices_eq
#print axioms Thrackle.CutPath.comparisons_congr_crossings
