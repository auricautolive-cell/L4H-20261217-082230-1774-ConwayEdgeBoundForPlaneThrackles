import ThetaCutVertices
import Mathlib.Tactic.Ring

namespace Thrackle

open scoped BigOperators

namespace CutArm

private theorem notTouch (A : CutArm G r) (i : Nat) (hi : i < A.inner) :
    G.touches r (A.edge (i + 1)) = false := by
  have e := A.valid (i + 1) (by omega)
  have tail := A.internal i (by omega)
  have head := A.internal (i + 1) (by omega)
  simp [Inst.touches, e.2.2.1, e.2.2.2.1, tail.1, tail.2, head.1, head.2]

def cornerContribution (s : Place) : ZMod 2 := if s = .cornerY then 1 else 0

private theorem corner_to_edge (p : Pattern G) (r : Nat) (a : CutLeg) (e : Nat) (s : Place)
    (atCorner : place p r a.1 a.2 = s) (corner : s = .cornerX ∨ s = .cornerY)
    (apart : G.touches r e = false) (nonloop : G.tail e ≠ G.head e) :
    comparison p r a (e, G.tail e) + comparison p r a (e, G.head e) =
      cornerContribution s := by
  have h := congrArg (fun n : Int => (n : ZMod 2))
    (cut_boundary_weight_eq p r a.1 a.2 e apart nonloop)
  rw [atCorner] at h
  rcases corner with rfl | rfl <;>
    simpa [cornerContribution, cut_boundary_weight, comparison, cutComparison] using h

private theorem edge_to_corner (p : Pattern G) (r : Nat) (a : CutLeg) (e : Nat) (s : Place)
    (atCorner : place p r a.1 a.2 = s) (corner : s = .cornerX ∨ s = .cornerY)
    (apart : G.touches r e = false) (nonloop : G.tail e ≠ G.head e)
    (revTail : reverseOrder p r a (e, G.tail e)) (revHead : reverseOrder p r a (e, G.head e)) :
    comparison p r (e, G.tail e) a + comparison p r (e, G.head e) a =
      cornerContribution s := by
  have h := corner_to_edge p r a e s atCorner corner apart nonloop
  rw [comparison_reverse p r _ _ revTail, comparison_reverse p r _ _ revHead]
  linear_combination twice_zero 1 - h - twice_zero (cornerContribution s)

private theorem edge_to_edge (p : Pattern G) (r e f : Nat)
    (re : r ≠ e) (rf : r ≠ f) (ef : e ≠ f)
    (de : G.touches r e = false) (df : G.touches r f = false)
    (ne : G.tail e ≠ G.head e) (nf : G.tail f ≠ G.head f) :
    (comparison p r (e, G.tail e) (f, G.tail f) + comparison p r (e, G.tail e) (f, G.head f)) +
    (comparison p r (e, G.head e) (f, G.tail f) + comparison p r (e, G.head e) (f, G.head f)) = 0 := by
  have h := congrArg (fun n : Int => (n : ZMod 2))
    (cut_boundary_weight_internal p r e f re rf ef de df ne nf)
  change ((_ + _ : Int) : ZMod 2) = ((2 : Int) : ZMod 2) at h
  simp only [Int.cast_add, Int.cast_ofNat] at h
  rw [show (2 : ZMod 2) = 0 by decide] at h
  simpa only [comparison, cutComparison, cut_boundary_weight, Int.cast_add] using h

theorem pair_comparisons (A B : CutArm G r) (p : Pattern G) (s t : Place)
    (startA : place p r (A.incoming 0).1 (A.incoming 0).2 = s)
    (startB : place p r (B.incoming 0).1 (B.incoming 0).2 = t)
    (cornerA : s = .cornerX ∨ s = .cornerY) (cornerB : t = .cornerX ∨ t = .cornerY)
    (different : ∀ i ≤ A.inner, ∀ j ≤ B.inner, A.edge i ≠ B.edge j)
    (order : orderedArms p B A) :
    pairSum A B (comparison p r) =
      comparison p r (A.incoming 0) (B.incoming 0) +
        (A.inner : ZMod 2) * cornerContribution t + (B.inner : ZMod 2) * cornerContribution s := by
  have start :
      B.sumLegs (comparison p r (A.incoming 0)) =
        comparison p r (A.incoming 0) (B.incoming 0) + (B.inner : ZMod 2) * cornerContribution s := by
    rw [sumLegs_eq]
    refine congrArg (_ + ·) ?_
    calc
      _ = ∑ j ∈ Finset.range B.inner, cornerContribution s := by
        apply Finset.sum_congr rfl
        intro j hj
        have hj := Finset.mem_range.mp hj
        have e := B.valid (j + 1) (by omega)
        rw [show B.incoming (j + 1) = (B.edge (j + 1), G.head (B.edge (j + 1))) by simp [incoming, e.2.2.2.1],
          show B.outgoing (j + 1) = (B.edge (j + 1), G.tail (B.edge (j + 1))) by simp [outgoing, e.2.2.1],
          add_comm]
        exact corner_to_edge p r _ _ s startA cornerA (B.notTouch j hj) e.2.2.2.2
      _ = _ := by simp [nsmul_eq_mul]
  have middle (i : Nat) (hi : i < A.inner) :
      B.sumLegs (comparison p r (A.incoming (i + 1))) +
        B.sumLegs (comparison p r (A.outgoing (i + 1))) = cornerContribution t := by
    have e := A.valid (i + 1) (by omega)
    rw [show A.incoming (i + 1) = (A.edge (i + 1), G.head (A.edge (i + 1))) by simp [incoming, e.2.2.2.1],
      show A.outgoing (i + 1) = (A.edge (i + 1), G.tail (A.edge (i + 1))) by simp [outgoing, e.2.2.1]]
    rw [sumLegs_eq, sumLegs_eq, add_add_add_comm, ← Finset.sum_add_distrib]
    have first := edge_to_corner p r (B.incoming 0) (A.edge (i + 1)) t startB cornerB (A.notTouch i hi)
      e.2.2.2.2 (order 0 (by omega) (i + 1) (by omega) _ _) (order 0 (by omega) (i + 1) (by omega) _ _)
    rw [add_comm (comparison p r (A.edge (i + 1), G.head (A.edge (i + 1))) (B.incoming 0)), first]
    conv_rhs => rw [← add_zero (cornerContribution t)]
    congr 1
    apply Finset.sum_eq_zero
    intro j hj
    have hj := Finset.mem_range.mp hj
    have f := B.valid (j + 1) (by omega)
    have h := edge_to_edge p r (A.edge (i + 1)) (B.edge (j + 1)) e.2.1.symm f.2.1.symm
      (different (i + 1) (by omega) (j + 1) (by omega)) (A.notTouch i hi) (B.notTouch j hj)
      e.2.2.2.2 f.2.2.2.2
    simp only [incoming, outgoing, ← f.2.2.2.1, ← f.2.2.1]
    convert h using 1
    ac_rfl
  unfold pairSum
  rw [sumLegs_eq, start,
    Finset.sum_congr (g := fun _ => cornerContribution t) rfl
      (fun i hi => middle i (Finset.mem_range.mp hi))]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

private def edgeWeight (A : CutArm G r) (f : CutLeg → ZMod 2) (i : Nat) : ZMod 2 :=
  if i = 0 then f (A.incoming 0) else f (A.incoming i) + f (A.outgoing i)

private theorem sumLegs_by_edge (A : CutArm G r) (f : CutLeg → ZMod 2) :
    A.sumLegs f = ∑ i ∈ Finset.range (A.inner + 1), A.edgeWeight f i := by
  rw [sumLegs_eq, Finset.sum_range_succ']
  simp [edgeWeight, add_comm]

private theorem edgeWeight_sum (A : CutArm G r) (i : Nat) (s : Finset Nat)
    (f : Nat → CutLeg → ZMod 2) :
    A.edgeWeight (fun a => ∑ j ∈ s, f j a) i = ∑ j ∈ s, A.edgeWeight (f j) i := by
  by_cases h : i = 0 <;> simp [edgeWeight, h, Finset.sum_add_distrib]

private def meets (p : Pattern G) (r f : Nat) (a : CutLeg) : ZMod 2 :=
  boundaryBit (meetsLeg p r a.1 a.2 f)

private theorem weight_meets (A : CutArm G r) (p : Pattern G) (i f : Nat)
    (hi : i ≤ A.inner) (fr : f ≠ r) (indep : G.indep (A.edge i) f = true) :
    A.edgeWeight (meets p r f) i = 1 := by
  rcases i with _ | i
  · simp [edgeWeight, meets, incoming, meetsLeg, A.touches, boundaryBit]
  · have e := A.valid (i + 1) hi
    have apart := A.notTouch i (by omega)
    have er : G.indep (A.edge (i + 1)) r = true := by
      have head := A.internal (i + 1) hi
      have tail := A.internal i (by omega)
      simp [Inst.indep, Inst.isAt, e.2.1, e.2.2.1, e.2.2.2.1, head.1, head.2, tail.1, tail.2,
        ne_comm (a := G.tail r), ne_comm (a := G.head r)]
    have h := p.not_lt (A.edge (i + 1)) f r indep er fr
    simp only [edgeWeight, Nat.succ_ne_zero, ite_false, meets, incoming, outgoing, meetsLeg, apart,
      Bool.false_or, ← e.2.2.1, ← e.2.2.2.1, ite_eq_right e.2.2.2.2.symm]
    rw [← h]
    cases p.lt (A.edge (i + 1)) f r <;> decide

private theorem factor_crossing (p : Pattern G) (r e f x y : Nat) :
    crossing p r (e, x) (f, y) =
      (boundaryBit (G.indep e f) : ZMod 2) * meets p r f (e, x) * meets p r e (f, y) := by
  cases i : G.indep e f <;> cases a : meetsLeg p r e x f <;> cases b : meetsLeg p r f y e <;>
    simp [crossing, cutCrossing, meets, i, a, b, boundaryBit]

private theorem weigh_crossing (A B : CutArm G r) (p : Pattern G) (i j : Nat) :
    A.edgeWeight (fun a => B.edgeWeight (crossing p r a) j) i =
      (boundaryBit (G.indep (A.edge i) (B.edge j)) : ZMod 2) *
        A.edgeWeight (meets p r (B.edge j)) i * B.edgeWeight (meets p r (A.edge i)) j := by
  rcases i with _ | i <;> rcases j with _ | j <;>
    simp only [edgeWeight, Nat.succ_ne_zero, ite_true, ite_false, incoming, outgoing, factor_crossing] <;> ring

theorem pair_crossings (A B : CutArm G r) (p : Pattern G) :
    pairSum A B (crossing p r) =
      ∑ i ∈ Finset.range (A.inner + 1), ∑ j ∈ Finset.range (B.inner + 1),
        (boundaryBit (G.indep (A.edge i) (B.edge j)) : ZMod 2) := by
  simp only [pairSum, sumLegs_by_edge, edgeWeight_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [weigh_crossing]
  by_cases indep : G.indep (A.edge i) (B.edge j) = true
  · have hi := Finset.mem_range.mp hi
    have hj := Finset.mem_range.mp hj
    rw [weight_meets A p i (B.edge j) (by omega) (B.valid j (by omega)).2.1 indep,
      weight_meets B p j (A.edge i) (by omega) (A.valid i (by omega)).2.1
        (by rwa [← indep_reverse]), mul_one, mul_one]
  · have no : G.indep (A.edge i) (B.edge j) = false := Bool.eq_false_iff.mpr indep
    simp [no, boundaryBit]

theorem difference_pair (A B : CutArm G r) (p : Pattern G) :
    pairSum A B (difference p r) = pairSum A B (comparison p r) - pairSum A B (crossing p r) := by
  simp only [pairSum, difference, sumLegs, sumAtVertices, sub_add_sub_comm, Finset.sum_sub_distrib]

end CutArm

end Thrackle
