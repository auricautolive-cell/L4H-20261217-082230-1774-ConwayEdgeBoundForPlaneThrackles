import CutPairParity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

namespace Thrackle

open scoped BigOperators

-- A leg is specified by its edge and its vertex in the cut interior.
abbrev CutLeg := Nat × Nat

structure CutArm (G : Inst) (r : Nat) where
  inner : Nat
  vertex : Nat → Nat
  edge : Nat → Nat
  valid : ∀ i ≤ inner, edge i < G.m ∧ edge i ≠ r ∧
    G.tail (edge i) = vertex i ∧ G.head (edge i) = vertex (i + 1) ∧
    G.tail (edge i) ≠ G.head (edge i)
  adjacent : ∀ i < inner, edge i ≠ edge (i + 1)
  internal : ∀ i ≤ inner, vertex (i + 1) ≠ G.tail r ∧ vertex (i + 1) ≠ G.head r
  touches : G.touches r (edge 0) = true

namespace CutArm

def incoming (A : CutArm G r) (i : Nat) : CutLeg := (A.edge i, A.vertex (i + 1))

def outgoing (A : CutArm G r) (i : Nat) : CutLeg := (A.edge i, A.vertex i)

def tip (A : CutArm G r) : CutLeg := A.incoming A.inner

def sumAtVertices {R : Type} [AddCommMonoid R] (A : CutArm G r) (f : CutLeg → R) : R :=
  ∑ i ∈ Finset.range A.inner, (f (A.incoming i) + f (A.outgoing (i + 1)))

def sumLegs {R : Type} [AddCommMonoid R] (A : CutArm G r) (f : CutLeg → R) : R :=
  A.sumAtVertices f + f A.tip

theorem sumLegs_eq {R : Type} [AddCommMonoid R] (A : CutArm G r) (f : CutLeg → R) :
    A.sumLegs f =
      f (A.incoming 0) + ∑ i ∈ Finset.range A.inner, (f (A.incoming (i + 1)) + f (A.outgoing (i + 1))) := by
  unfold sumLegs sumAtVertices tip
  rw [Finset.sum_add_distrib, add_right_comm,
    ← Finset.sum_range_succ (fun i => f (A.incoming i)) A.inner,
    Finset.sum_range_succ', Finset.sum_add_distrib]
  ac_rfl

def comparison (p : Pattern G) (r : Nat) (a b : CutLeg) : ZMod 2 :=
  cutComparison p r a b

def crossing (p : Pattern G) (r : Nat) (a b : CutLeg) : ZMod 2 :=
  cutCrossing p r a b

def difference (p : Pattern G) (r : Nat) (a b : CutLeg) : ZMod 2 :=
  comparison p r a b - crossing p r a b

theorem indep_reverse (G : Inst) (a b : Nat) : G.indep a b = G.indep b a := by
  apply Bool.eq_iff_iff.mpr
  simp only [Inst.indep, Inst.isAt, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_iff_ne, and_assoc]
  constructor
  · rintro ⟨ab, tt, th, ht, hh⟩
    exact ⟨Ne.symm ab, Ne.symm tt, Ne.symm ht, Ne.symm th, Ne.symm hh⟩
  · rintro ⟨ab, tt, th, ht, hh⟩
    exact ⟨Ne.symm ab, Ne.symm tt, Ne.symm ht, Ne.symm th, Ne.symm hh⟩

private theorem crossing_reverse (p : Pattern G) (r : Nat) (a b : CutLeg) :
    crossing p r a b = crossing p r b a := by
  unfold crossing cutCrossing
  rw [indep_reverse G a.1 b.1]
  congr 2
  ac_rfl

def reverseOrder (p : Pattern G) (r : Nat) (a b : CutLeg) : Prop :=
  precedes p r b.1 b.2 a.1 a.2 = !precedes p r a.1 a.2 b.1 b.2

theorem comparison_reverse (p : Pattern G) (r : Nat) (a b : CutLeg)
    (order : reverseOrder p r a b) : comparison p r b a = 1 - comparison p r a b := by
  unfold reverseOrder at order
  unfold comparison cutComparison
  rw [order]
  cases precedes p r a.1 a.2 b.1 b.2 <;> decide

theorem twice_zero (x : ZMod 2) : x + x = 0 := by
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

private theorem swap_with_pair (p : Pattern G) (r : Nat) (a b f : CutLeg)
    (ha : reverseOrder p r a f) (hb : reverseOrder p r b f) :
    difference p r f a + difference p r f b = difference p r a f + difference p r b f := by
  unfold difference
  rw [comparison_reverse p r a f ha, comparison_reverse p r b f hb,
    ← crossing_reverse p r a f, ← crossing_reverse p r b f]
  linear_combination twice_zero 1 - twice_zero (comparison p r a f) - twice_zero (comparison p r b f)

private theorem k2_difference (p : Pattern G) (r z w a b f g : Nat)
    (holds : K2 p r)
    (va : a < G.m) (vb : b < G.m) (vf : f < G.m) (vg : g < G.m)
    (zw : z ≠ w) (zt : z ≠ G.tail r) (zh : z ≠ G.head r)
    (wt : w ≠ G.tail r) (wh : w ≠ G.head r)
    (ab : a ≠ b) (fg : f ≠ g)
    (za : G.isAt a z = true) (zb : G.isAt b z = true)
    (wf : G.isAt f w = true) (wg : G.isAt g w = true)
    (ra : r ≠ a) (rb : r ≠ b) (rf : r ≠ f) (rg : r ≠ g)
    (revF : reverseOrder p r (b, z) (f, w)) (revG : reverseOrder p r (b, z) (g, w)) :
    difference p r (a, z) (f, w) + difference p r (a, z) (g, w) +
      difference p r (b, z) (f, w) + difference p r (b, z) (g, w) = 0 := by
  have h := k2_comparisons_mod_two p r z w a b f g holds va vb vf vg zw zt zh wt wh ab fg
    za zb wf wg ra rb rf rg revF revG
  have h := (ZMod.intCast_eq_intCast_iff _ _ 2).mpr h
  push_cast at h
  unfold difference comparison crossing
  linear_combination -h

private theorem sumAtVertices_add (A : CutArm G r) (f g : CutLeg → ZMod 2) :
    A.sumAtVertices (fun l => f l + g l) = A.sumAtVertices f + A.sumAtVertices g := by
  unfold sumAtVertices
  simp only [add_add_add_comm (f _) (g _) (f _) (g _), Finset.sum_add_distrib]

private theorem vertices_difference (A B : CutArm G r) (p : Pattern G) (holds : K2 p r)
    (separate : ∀ i < A.inner, ∀ j < B.inner, A.vertex (i + 1) ≠ B.vertex (j + 1))
    (order : ∀ i ≤ A.inner, ∀ j ≤ B.inner,
      (∀ x y, reverseOrder p r (A.edge i, x) (B.edge j, y))) :
    A.sumAtVertices (fun a => B.sumAtVertices (difference p r a)) = 0 := by
  unfold sumAtVertices
  apply Finset.sum_eq_zero
  intro i hi
  have hi := Finset.mem_range.mp hi
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro j hj
  have hj := Finset.mem_range.mp hj
  have a := A.valid i (by omega)
  have b := A.valid (i + 1) (by omega)
  have f := B.valid j (by omega)
  have g := B.valid (j + 1) (by omega)
  have term := k2_difference p r _ _ _ _ _ _ holds a.1 b.1 f.1 g.1
    (separate i hi j hj) (A.internal i (by omega)).1 (A.internal i (by omega)).2
    (B.internal j (by omega)).1 (B.internal j (by omega)).2 (A.adjacent i hi) (B.adjacent j hj)
    (by simp [Inst.isAt, a.2.2.2.1]) (by simp [Inst.isAt, b.2.2.1])
    (by simp [Inst.isAt, f.2.2.2.1]) (by simp [Inst.isAt, g.2.2.1])
    a.2.1.symm b.2.1.symm f.2.1.symm g.2.1.symm
    (order (i + 1) (by omega) j (by omega) _ _) (order (i + 1) (by omega) (j + 1) (by omega) _ _)
  simpa only [incoming, outgoing, ← add_assoc] using term

private theorem vertices_tips_difference (A B C : CutArm G r) (p : Pattern G) (holds : K2 p r)
    (hub : B.vertex (B.inner + 1) = C.vertex (C.inner + 1))
    (tipEdges : B.tip.1 ≠ C.tip.1)
    (separate : ∀ i < A.inner, A.vertex (i + 1) ≠ B.vertex (B.inner + 1))
    (orderB : ∀ i ≤ A.inner, ∀ x y, reverseOrder p r (A.edge i, x) (B.tip.1, y))
    (orderC : ∀ i ≤ A.inner, ∀ x y, reverseOrder p r (A.edge i, x) (C.tip.1, y)) :
    A.sumAtVertices (fun a => difference p r a B.tip) +
      A.sumAtVertices (fun a => difference p r a C.tip) = 0 := by
  rw [← sumAtVertices_add]
  unfold sumAtVertices
  apply Finset.sum_eq_zero
  intro i hi
  have hi := Finset.mem_range.mp hi
  have a := A.valid i (by omega)
  have b := A.valid (i + 1) (by omega)
  have f := B.valid B.inner (by omega)
  have g := C.valid C.inner (by omega)
  rw [← hub] at g
  have term := k2_difference p r _ _ _ _ _ _ holds a.1 b.1 f.1 g.1
    (separate i hi) (A.internal i (by omega)).1 (A.internal i (by omega)).2
    (B.internal B.inner (by omega)).1 (B.internal B.inner (by omega)).2
    (A.adjacent i hi) tipEdges
    (by simp [Inst.isAt, a.2.2.2.1]) (by simp [Inst.isAt, b.2.2.1])
    (by simp [Inst.isAt, f.2.2.2.1]) (by simp [Inst.isAt, g.2.2.2.1])
    a.2.1.symm b.2.1.symm f.2.1.symm g.2.1.symm
    (orderB (i + 1) (by omega) _ _) (orderC (i + 1) (by omega) _ _)
  simpa only [tip, incoming, outgoing, ← hub, ← add_assoc] using term

private theorem sum_tips_swap (A B : CutArm G r) (p : Pattern G)
    (order : ∀ i ≤ A.inner, ∀ x y, reverseOrder p r (A.edge i, x) (B.tip.1, y)) :
    A.sumAtVertices (difference p r B.tip) =
      A.sumAtVertices (fun a => difference p r a B.tip) := by
  unfold sumAtVertices
  apply Finset.sum_congr rfl
  intro i hi
  have hi := Finset.mem_range.mp hi
  exact swap_with_pair p r _ _ _ (order i (by omega) _ _) (order (i + 1) (by omega) _ _)

def separateVertices (A B : CutArm G r) : Prop :=
  ∀ i < A.inner, ∀ j ≤ B.inner, A.vertex (i + 1) ≠ B.vertex (j + 1)

def orderedArms (p : Pattern G) (A B : CutArm G r) : Prop :=
  ∀ i ≤ A.inner, ∀ j ≤ B.inner, ∀ x y, reverseOrder p r (A.edge i, x) (B.edge j, y)

theorem orderedArms_symm (p : Pattern G) (A B : CutArm G r) (h : orderedArms p A B) :
    orderedArms p B A := by
  intro j hj i hi y x
  have rule := h i hi j hj x y
  unfold reverseOrder at rule ⊢
  simpa using congrArg Bool.not rule.symm

def pairSum (A B : CutArm G r) (f : CutLeg → CutLeg → ZMod 2) : ZMod 2 :=
  A.sumLegs (fun a => B.sumLegs (f a))

private theorem pair_difference (A B : CutArm G r) (p : Pattern G) (holds : K2 p r)
    (sep : separateVertices A B) (order : orderedArms p A B) :
    pairSum A B (difference p r) =
      A.sumAtVertices (fun a => difference p r a B.tip) +
      B.sumAtVertices (fun b => difference p r b A.tip) + difference p r A.tip B.tip := by
  unfold pairSum sumLegs
  rw [sumAtVertices_add, vertices_difference A B p holds (fun i hi j hj => sep i hi j (by omega)) order,
    zero_add]
  dsimp only
  rw [sum_tips_swap B A p (fun j hj x y =>
      orderedArms_symm p A B order j hj A.inner (by omega) x y), add_assoc]

private theorem tip_crossing (A B : CutArm G r) (p : Pattern G)
    (hub : A.vertex (A.inner + 1) = B.vertex (B.inner + 1)) : crossing p r A.tip B.tip = 0 := by
  have a := (A.valid A.inner (by omega)).2.2.2.1
  have b := (B.valid B.inner (by omega)).2.2.2.1
  simp [crossing, cutCrossing, tip, incoming, Inst.indep, Inst.isAt, a, b, hub, boundaryBit]

/-- Add the three pairs of arms. At an interior vertex, the remaining two
legs at the hub constitute the second path in K2. -/
theorem cyclic_pair_difference (A B C : CutArm G r) (p : Pattern G) (holds : K2 p r)
    (hubAB : A.vertex (A.inner + 1) = B.vertex (B.inner + 1))
    (hubBC : B.vertex (B.inner + 1) = C.vertex (C.inner + 1))
    (ab : A.tip.1 ≠ B.tip.1) (bc : B.tip.1 ≠ C.tip.1) (ca : C.tip.1 ≠ A.tip.1)
    (sepAB : separateVertices A B) (sepBC : separateVertices B C) (sepCA : separateVertices C A)
    (orderAB : orderedArms p A B) (orderBC : orderedArms p B C) (orderCA : orderedArms p C A) :
    pairSum A B (difference p r) + pairSum B C (difference p r) + pairSum C A (difference p r) =
      comparison p r A.tip B.tip + comparison p r B.tip C.tip + comparison p r C.tip A.tip := by
  have orderAC := orderedArms_symm p C A orderCA
  have orderBA := orderedArms_symm p A B orderAB
  have orderCB := orderedArms_symm p B C orderBC
  have hA := vertices_tips_difference A B C p holds hubBC bc
    (fun i hi => sepAB i hi B.inner (by omega))
    (fun i hi => orderAB i hi B.inner (by omega))
    (fun i hi => orderAC i hi C.inner (by omega))
  have hB := vertices_tips_difference B C A p holds (hubAB.trans hubBC).symm ca
    (fun i hi => sepBC i hi C.inner (by omega))
    (fun i hi => orderBC i hi C.inner (by omega))
    (fun i hi => orderBA i hi A.inner (by omega))
  have hC := vertices_tips_difference C A B p holds hubAB ab
    (fun i hi => sepCA i hi A.inner (by omega))
    (fun i hi => orderCA i hi A.inner (by omega))
    (fun i hi => orderCB i hi B.inner (by omega))
  rw [pair_difference A B p holds sepAB orderAB, pair_difference B C p holds sepBC orderBC,
    pair_difference C A p holds sepCA orderCA]
  simp only [difference, tip_crossing A B p hubAB, tip_crossing B C p hubBC,
    tip_crossing C A p (hubAB.trans hubBC).symm, sub_zero] at ⊢ hA hB hC
  linear_combination hA + hB + hC

end CutArm

end Thrackle
