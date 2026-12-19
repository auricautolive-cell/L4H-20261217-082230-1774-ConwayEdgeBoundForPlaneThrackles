import CutBoundaryParity
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.ModEq

namespace Thrackle

open scoped BigOperators

private theorem sum_mod_eq_two {I : Type} (s : Finset I) (a b : I → Int)
    (h : ∀ i ∈ s, a i ≡ b i [ZMOD 2]) :
    (∑ i ∈ s, a i) ≡ (∑ i ∈ s, b i) [ZMOD 2] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem complement_leg (p : Pattern G) (r e f : Nat)
    (untouched : G.touches r f = false) (nonloop : G.tail f ≠ G.head f)
    (fToE : G.indep f e = true) (fToR : G.indep f r = true) (er : e ≠ r) :
    meetsLeg p r f (G.head f) e = !meetsLeg p r f (G.tail f) e := by
  simp [meetsLeg, untouched, nonloop.symm, p.not_lt f e r fToE fToR er]

private theorem k2term_pair_mod_two (p : Pattern G) (r e z f : Nat)
    (eToF : G.indep e f = true) (fToE : G.indep f e = true) (fToR : G.indep f r = true)
    (er : e ≠ r) (untouched : G.touches r f = false) (nonloop : G.tail f ≠ G.head f) :
    (k2term p r z (G.tail f) e 1 f 1 + k2term p r z (G.head f) e 1 f 1) ≡
      boundaryBit (meetsLeg p r e z f) [ZMOD 2] := by
  have rev := complement_leg p r e f untouched nonloop fToE fToR er
  rcases p.sgn_val e f eToF with hs | hs <;>
  cases he : meetsLeg p r e z f <;> cases hf : meetsLeg p r f (G.tail f) e <;>
    simp [k2term, rev, eToF, he, hs, hf, boundaryBit, Int.ModEq]

/-- Fold the cut equation at one vertex over an entire disjoint oriented cycle. -/
theorem k2_fold_cycle_parity {I : Type} [Fintype I]
    (p : Pattern G) (r z a b : Nat) (holds : K2 p r)
    (va : a < G.m) (vb : b < G.m) (ab : a ≠ b) (ar : a ≠ r) (br : b ≠ r)
    (zt : z ≠ G.tail r) (zh : z ≠ G.head r)
    (inA : G.head a = z) (outB : G.tail b = z) (nonloopA : G.tail a ≠ G.head a)
    (succ : Equiv.Perm I) (vertex edge : I → Nat)
    (cycle : ∀ i, edge i < G.m ∧ G.tail (edge i) = vertex i ∧
      G.head (edge i) = vertex (succ i) ∧ vertex i ≠ vertex (succ i) ∧
      edge (succ.symm i) ≠ edge i)
    (away : ∀ i, z ≠ vertex i ∧ vertex i ≠ G.tail r ∧ vertex i ≠ G.head r)
    (noTouch : ∀ i, G.touches r (edge i) = false)
    (independent : ∀ i, G.indep a (edge i) = true ∧ G.indep b (edge i) = true ∧
      G.indep (edge i) a = true ∧ G.indep (edge i) b = true ∧ G.indep (edge i) r = true) :
    (∑ i : I, (boundaryBit (meetsLeg p r a z (edge i)) + boundaryBit (meetsLeg p r b z (edge i)))) ≡
      (∑ i : I, (cut_boundary_weight p r a z (edge i) + cut_boundary_weight p r b z (edge i))) [ZMOD 2] := by
  classical
  have tailAt i : G.tail (edge i) = vertex i := (cycle i).2.1
  have headAt i : G.head (edge i) = vertex (succ i) := (cycle i).2.2.1
  have nonloop i : G.tail (edge i) ≠ G.head (edge i) := by
    rw [tailAt, headAt]
    exact (cycle i).2.2.2.1
  let tailTerm (e : Nat) (i : I) := k2term p r z (G.tail (edge i)) e 1 (edge i) 1
  let headTerm (e : Nat) (i : I) := k2term p r z (G.head (edge i)) e 1 (edge i) 1
  let tailMark (i : I) := boundaryBit (inside p r (a, z) (b, z) (edge i, G.tail (edge i)))
  let headMark (i : I) := boundaryBit (inside p r (a, z) (b, z) (edge i, G.head (edge i)))
  have eqAt (i : I) :
      headTerm a (succ.symm i) + tailTerm a i + headTerm b (succ.symm i) + tailTerm b i =
        headMark (succ.symm i) - tailMark i := by
    have hi : G.head (edge (succ.symm i)) = vertex i := by simp [headAt]
    have hftail : vertex i ≠ G.tail (edge (succ.symm i)) := fun eq =>
      nonloop (succ.symm i) (eq.symm.trans hi.symm)
    rw [tailAt] at hftail
    have hat : G.isAt a z = true := by simp [Inst.isAt, inA]
    have hbt : G.isAt b z = true := by simp [Inst.isAt, outB]
    have hft : G.isAt (edge (succ.symm i)) (vertex i) = true := by simp [Inst.isAt, hi]
    have hgt : G.isAt (edge i) (vertex i) = true := by simp [Inst.isAt, tailAt]
    have haz : z ≠ G.tail a := inA ▸ nonloopA.symm
    have eq := holds z (vertex i) a b (edge (succ.symm i)) (edge i)
      va vb (cycle _).1 (cycle _).1 (away i).1 zt zh (away i).2.1 (away i).2.2
      ab (cycle i).2.2.2.2 hat hbt hft hgt
    simpa only [tailTerm, headTerm, tailMark, headMark, boundaryBit,
      epsIn, epsOut, outB, tailAt, hi, ite_eq_right haz, ite_eq_right hftail, ite_true] using eq
  have summed := Finset.sum_congr (s₁ := (Finset.univ : Finset I)) rfl (fun i _ => eqAt i)
  have collected :
      (∑ i, ((tailTerm a i + headTerm a i) + (tailTerm b i + headTerm b i))) =
        (∑ i, headMark i) - (∑ i, tailMark i) := by
    simpa only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Equiv.sum_comp succ.symm (headTerm a), Equiv.sum_comp succ.symm (headTerm b),
      Equiv.sum_comp succ.symm headMark, add_assoc, add_left_comm, add_comm] using summed
  have left := sum_mod_eq_two Finset.univ
    (fun i => (tailTerm a i + headTerm a i) + (tailTerm b i + headTerm b i))
    (fun i => boundaryBit (meetsLeg p r a z (edge i)) + boundaryBit (meetsLeg p r b z (edge i)))
    (fun i _ =>
      (k2term_pair_mod_two p r a z (edge i) (independent i).1 (independent i).2.2.1
        (independent i).2.2.2.2 ar (noTouch i) (nonloop i)).add
      (k2term_pair_mod_two p r b z (edge i) (independent i).2.1 (independent i).2.2.2.1
        (independent i).2.2.2.2 br (noTouch i) (nonloop i)))
  have swap :
      (∑ i, headMark i) - (∑ i, tailMark i) ≡ (∑ i, (tailMark i + headMark i)) [ZMOD 2] := by
    rw [Finset.sum_add_distrib]
    unfold Int.ModEq
    omega
  have right := sum_mod_eq_two Finset.univ
    (fun i => tailMark i + headMark i)
    (fun i => cut_boundary_weight p r a z (edge i) + cut_boundary_weight p r b z (edge i))
    (fun i _ => cut_inside_ends_mod_two p r (a, z) (b, z) (edge i) ar.symm br.symm
      (by
        have h := (independent i).2.2.2.2
        simp [Inst.indep] at h
        exact fun eq => h.1.1 eq.symm)
      (by
        have h := (independent i).2.1
        simp [Inst.indep] at h
        exact h.1.1)
      (noTouch i) (nonloop i))
  rw [collected] at left
  exact left.symm.trans (swap.trans right)

private theorem sum_path_legs {A : Type} [AddCommMonoid A]
    (n : Nat) (incoming outgoing : Nat → A) :
    (∑ j ∈ Finset.range (n + 1), (incoming j + outgoing (j + 1))) =
      incoming 0 + outgoing (n + 1) +
        ∑ j ∈ Finset.range n, (incoming (j + 1) + outgoing (j + 1)) := by
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_range_succ' incoming n,
    Finset.sum_range_succ (fun j => outgoing (j + 1)) n]
  ac_rfl

/-- Sum the already folded vertex equations along the first cycle's path in the cut plane. -/
theorem k2_path_sum_parity {I : Type} [Fintype I] (n : Nat)
    (crossIn crossOut boundIn boundOut : Nat → I → Int)
    (atVertex : ∀ j < n + 1,
      (∑ i : I, (crossIn j i + crossOut (j + 1) i)) ≡
        (∑ i : I, (boundIn j i + boundOut (j + 1) i)) [ZMOD 2])
    (crossEnds : ∀ i, crossIn 0 i + crossOut (n + 1) i = 2)
    (boundEnds : ∀ i, boundIn 0 i + boundOut (n + 1) i = 1)
    (crossInternal : ∀ j < n, ∀ i, crossIn (j + 1) i + crossOut (j + 1) i = 1)
    (boundInternal : ∀ j < n, ∀ i, boundIn (j + 1) i + boundOut (j + 1) i = 2) :
    ((Fintype.card I : Int) * ((n : Int) + 2)) ≡
      ((Fintype.card I : Int) * (1 + 2 * (n : Int))) [ZMOD 2] := by
  classical
  have summed := sum_mod_eq_two (Finset.range (n + 1))
    (fun j => ∑ i : I, (crossIn j i + crossOut (j + 1) i))
    (fun j => ∑ i : I, (boundIn j i + boundOut (j + 1) i))
    (fun j h => atVertex j (Finset.mem_range.mp h))
  rw [Finset.sum_comm (s := Finset.range (n + 1)),
    Finset.sum_comm (s := Finset.range (n + 1))] at summed
  have crossing (i : I) :
      (∑ j ∈ Finset.range (n + 1), (crossIn j i + crossOut (j + 1) i)) = (n : Int) + 2 := by
    rw [sum_path_legs n (fun j => crossIn j i) (fun j => crossOut j i), crossEnds]
    have hs : (∑ j ∈ Finset.range n, (crossIn (j + 1) i + crossOut (j + 1) i)) =
        ∑ _j ∈ Finset.range n, (1 : Int) :=
      Finset.sum_congr rfl (fun j hj => crossInternal j (Finset.mem_range.mp hj) i)
    rw [hs]
    simp [add_comm]
  have boundary (i : I) :
      (∑ j ∈ Finset.range (n + 1), (boundIn j i + boundOut (j + 1) i)) = 1 + 2 * (n : Int) := by
    rw [sum_path_legs n (fun j => boundIn j i) (fun j => boundOut j i), boundEnds]
    have hs : (∑ j ∈ Finset.range n, (boundIn (j + 1) i + boundOut (j + 1) i)) =
        ∑ _j ∈ Finset.range n, (2 : Int) :=
      Finset.sum_congr rfl (fun j hj => boundInternal j (Finset.mem_range.mp hj) i)
    rw [hs]
    simp [mul_comm]
  simpa [crossing, boundary] using summed

private theorem independent_of_ends {G : Inst} (e f : Nat)
    (tt : G.tail e ≠ G.tail f) (th : G.tail e ≠ G.head f)
    (ht : G.head e ≠ G.tail f) (hh : G.head e ≠ G.head f) :
    G.indep e f = true ∧ G.indep f e = true := by
  have ne : e ≠ f := fun h => tt (congrArg G.tail h)
  simp [Inst.indep, Inst.isAt, ne, ne.symm, tt, tt.symm, th, th.symm, ht, ht.symm, hh, hh.symm]

/-- Two vertex-disjoint oriented odd cycles contradict the cut conditions.
The first cycle is given by the cut edge and the remaining oriented path. -/
theorem disjoint_odd_cycles_excluded {I : Type} [Fintype I]
    (p : Pattern G) (r n : Nat) (firstVertex firstEdge : Nat → Nat)
    (firstOdd : n % 2 = 0) (secondOdd : Fintype.card I % 2 = 1)
    (cutValid : r < G.m) (cutNonloop : G.tail r ≠ G.head r)
    (start : firstVertex 0 = G.head r) (finish : firstVertex (n + 2) = G.tail r)
    (path : ∀ j < n + 2, firstEdge j < G.m ∧ firstEdge j ≠ r ∧
      G.tail (firstEdge j) = firstVertex j ∧ G.head (firstEdge j) = firstVertex (j + 1) ∧
      firstVertex j ≠ firstVertex (j + 1))
    (nextEdge : ∀ j < n + 1, firstEdge j ≠ firstEdge (j + 1))
    (internal : ∀ j < n + 1, firstVertex (j + 1) ≠ G.tail r ∧
      firstVertex (j + 1) ≠ G.head r)
    (succ : Equiv.Perm I) (vertex edge : I → Nat)
    (cycle : ∀ i, edge i < G.m ∧ G.tail (edge i) = vertex i ∧
      G.head (edge i) = vertex (succ i) ∧ vertex i ≠ vertex (succ i) ∧
      edge (succ.symm i) ≠ edge i)
    (separate : ∀ j ≤ n + 2, ∀ i, firstVertex j ≠ vertex i) :
    ¬ Satisfies p := by
  intro holds
  have fTail i : G.tail (edge i) = vertex i := (cycle i).2.1
  have fHead i : G.head (edge i) = vertex (succ i) := (cycle i).2.2.1
  have fNonloop i : G.tail (edge i) ≠ G.head (edge i) := by
    rw [fTail, fHead]
    exact (cycle i).2.2.2.1
  have avoidTail i : vertex i ≠ G.tail r := by
    have h := separate (n + 2) (Nat.le_refl _) i
    rw [finish] at h
    exact h.symm
  have avoidHead i : vertex i ≠ G.head r := by
    have h := separate 0 (by omega) i
    rw [start] at h
    exact h.symm
  have fUntouched i : G.touches r (edge i) = false := by
    simp [Inst.touches, fTail, fHead, avoidTail, avoidHead]
  have fAway i : G.indep (edge i) r = true := by
    apply (independent_of_ends (edge i) r _ _ _ _).1
    · rw [fTail]; exact avoidTail i
    · rw [fTail]; exact avoidHead i
    · rw [fHead]; exact avoidTail (succ i)
    · rw [fHead]; exact avoidHead (succ i)
  have eF j (hj : j < n + 2) i :
      G.indep (firstEdge j) (edge i) = true ∧ G.indep (edge i) (firstEdge j) = true := by
    apply independent_of_ends
    · rw [(path j hj).2.2.1, fTail]; exact separate j (by omega) i
    · rw [(path j hj).2.2.1, fHead]; exact separate j (by omega) (succ i)
    · rw [(path j hj).2.2.2.1, fTail]; exact separate (j + 1) (by omega) i
    · rw [(path j hj).2.2.2.1, fHead]; exact separate (j + 1) (by omega) (succ i)
  let crossIn (j : Nat) (i : I) :=
    boundaryBit (meetsLeg p r (firstEdge j) (firstVertex (j + 1)) (edge i))
  let crossOut (j : Nat) (i : I) :=
    boundaryBit (meetsLeg p r (firstEdge j) (firstVertex j) (edge i))
  let boundIn (j : Nat) (i : I) :=
    cut_boundary_weight p r (firstEdge j) (firstVertex (j + 1)) (edge i)
  let boundOut (j : Nat) (i : I) :=
    cut_boundary_weight p r (firstEdge j) (firstVertex j) (edge i)
  have atVertex j (hj : j < n + 1) :
      (∑ i : I, (crossIn j i + crossOut (j + 1) i)) ≡
        (∑ i : I, (boundIn j i + boundOut (j + 1) i)) [ZMOD 2] := by
    have a := path j (by omega)
    have b := path (j + 1) (by omega)
    have ha : G.tail (firstEdge j) ≠ G.head (firstEdge j) := by
      rw [a.2.2.1, a.2.2.2.1]
      exact a.2.2.2.2
    exact k2_fold_cycle_parity p r (firstVertex (j + 1)) (firstEdge j) (firstEdge (j + 1))
      (holds.k2 r cutValid) a.1 b.1 (nextEdge j hj) a.2.1 b.2.1 (internal j hj).1 (internal j hj).2
      a.2.2.2.1 b.2.2.1 ha succ vertex edge cycle
      (fun i => ⟨separate (j + 1) (by omega) i, avoidTail i, avoidHead i⟩) fUntouched
      (fun i => ⟨(eF j (by omega) i).1, (eF (j + 1) (by omega) i).1,
        (eF j (by omega) i).2, (eF (j + 1) (by omega) i).2, fAway i⟩)
  have startTail : G.tail (firstEdge 0) = G.head r :=
    (path 0 (by omega)).2.2.1.trans start
  have endHead : G.head (firstEdge (n + 1)) = G.tail r :=
    (path (n + 1) (by omega)).2.2.2.1.trans finish
  have startTouch : G.touches r (firstEdge 0) = true := by
    simp [Inst.touches, startTail]
  have endTouch : G.touches r (firstEdge (n + 1)) = true := by
    simp [Inst.touches, endHead]
  have crossEnds i : crossIn 0 i + crossOut (n + 1) i = 2 := by
    simp [crossIn, crossOut, boundaryBit, meetsLeg, startTouch, endTouch]
  have startPlace : place p r (firstEdge 0) (firstVertex 1) = .cornerY := by
    simp [place, Inst.commonEnd, startTouch, startTail, cutNonloop.symm]
  have endPlace : place p r (firstEdge (n + 1)) (firstVertex (n + 1)) = .cornerX := by
    have t := (path (n + 1) (by omega)).2.2.1
    have away := internal n (by omega)
    simp [place, Inst.commonEnd, endTouch, t, endHead, away.1, away.2]
  have boundEnds i : boundIn 0 i + boundOut (n + 1) i = 1 := by
    simp [boundIn, boundOut, cut_boundary_weight_eq _ _ _ _ _ (fUntouched i) (fNonloop i),
      startPlace, endPlace]
  have eUntouched j (hj : j < n) : G.touches r (firstEdge (j + 1)) = false := by
    have a := path (j + 1) (by omega)
    have x := internal j (by omega)
    have y := internal (j + 1) (by omega)
    simp [Inst.touches, a.2.2.1, a.2.2.2.1, x.1, x.2, y.1, y.2]
  have eNonloop j (hj : j < n) :
      G.tail (firstEdge (j + 1)) ≠ G.head (firstEdge (j + 1)) := by
    have a := path (j + 1) (by omega)
    rw [a.2.2.1, a.2.2.2.1]
    exact a.2.2.2.2
  have crossInternal j (hj : j < n) i : crossIn (j + 1) i + crossOut (j + 1) i = 1 := by
    have a := path (j + 1) (by omega)
    have x := internal j (by omega)
    have y := internal (j + 1) (by omega)
    have aToR : G.indep (firstEdge (j + 1)) r = true :=
      (independent_of_ends (firstEdge (j + 1)) r
        (by rw [a.2.2.1]; exact x.1) (by rw [a.2.2.1]; exact x.2)
        (by rw [a.2.2.2.1]; exact y.1) (by rw [a.2.2.2.1]; exact y.2)).1
    have rev := complement_leg p r (edge i) (firstEdge (j + 1)) (eUntouched j hj) (eNonloop j hj)
      (eF (j + 1) (by omega) i).1 aToR
      (by
        have h := fAway i
        simp [Inst.indep] at h
        exact h.1.1)
    rw [a.2.2.1, a.2.2.2.1] at rev
    simp only [crossIn, crossOut, rev]
    cases meetsLeg p r (firstEdge (j + 1)) (firstVertex (j + 1)) (edge i) <;> decide
  have boundInternal j (hj : j < n) i : boundIn (j + 1) i + boundOut (j + 1) i = 2 := by
    have a := path (j + 1) (by omega)
    have fr : r ≠ edge i := by
      have h := fAway i
      simp [Inst.indep] at h
      exact fun eq => h.1.1 eq.symm
    have ef : firstEdge (j + 1) ≠ edge i := by
      have h := (eF (j + 1) (by omega) i).1
      simp [Inst.indep] at h
      exact h.1.1
    have eq := cut_boundary_weight_internal p r (firstEdge (j + 1)) (edge i)
      a.2.1.symm fr ef (eUntouched j hj) (fUntouched i) (eNonloop j hj) (fNonloop i)
    rw [a.2.2.1, a.2.2.2.1] at eq
    exact (add_comm _ _).trans eq
  have total := k2_path_sum_parity n crossIn crossOut boundIn boundOut
    atVertex crossEnds boundEnds crossInternal boundInternal
  have evenLeft : (n : Int) + 2 ≡ 0 [ZMOD 2] := by
    unfold Int.ModEq
    omega
  have oddRight : 1 + 2 * (n : Int) ≡ 1 [ZMOD 2] := by
    unfold Int.ModEq
    omega
  have parity := ((evenLeft.mul_left (Fintype.card I : Int)).symm.trans total).trans
    (oddRight.mul_left (Fintype.card I : Int))
  simp only [mul_zero, mul_one, Int.ModEq] at parity
  omega

end Thrackle

#print axioms Thrackle.k2_fold_cycle_parity
#print axioms Thrackle.k2_path_sum_parity
#print axioms Thrackle.disjoint_odd_cycles_excluded
