import SongThetaMirror
import BoundedTriangleReorientation

namespace Thrackle
namespace SongTheta

private theorem fixed_outside (e : Nat) (out : ¬ e < 18) :
    reversePathsEdge e = e := by
  unfold reversePathsEdge
  split
  · omega
  · split
    · omega
    · split <;> omega

private theorem edge_involution : Function.Involutive reversePathsEdge := by
  intro e
  by_cases valid : e < 18
  · exact (reversal_involutive.2 e valid).2
  · rw [fixed_outside e valid, fixed_outside e valid]

private theorem independent :
    ∀ e < 18, ∀ f < 18, graph.indep (reversePathsEdge e) (reversePathsEdge f) = graph.indep e f := by
  decide +kernel

def reverseReorientation : BoundedPatternReorientation reflectedGraph graph where
  edge := edge_involution.toPerm _
  reversed := fun _ => true
  valid := by
    intro e
    change reversePathsEdge e < graph.m ↔ e < graph.m
    rw [census_dimensions.2]
    by_cases h : e < 18
    · simp [h, (reversal_involutive.2 e h).1]
    · rw [fixed_outside e h]
  independent := by
    intro e f he hf
    change graph.indep (reversePathsEdge e) (reversePathsEdge f) = graph.indep e f
    exact independent e (census_dimensions.2 ▸ he) f (census_dimensions.2 ▸ hf)

def reversedReflectedPattern (P : Pattern graph) : Pattern graph :=
  reverseReorientation.pattern (reflection.pattern P)

theorem reversed_reflected_sign (P : Pattern graph) (e f : Nat) (he : e < 18) (hf : f < 18) :
    (reversedReflectedPattern P).sgn (reversePathsEdge e) (reversePathsEdge f) = -P.sgn e f := by
  have ve : e < reflectedGraph.m := census_dimensions.2.symm ▸ he
  have vf : f < reflectedGraph.m := census_dimensions.2.symm ▸ hf
  have h := reverseReorientation.sign_map (reflection.pattern P) e f ve vf
  simpa [reverseReorientation, reversedReflectedPattern, PatternMirror.pattern] using h

theorem reversed_reflected_order (P : Pattern graph) (e f g : Nat)
    (he : e < 18) (hf : f < 18) (hg : g < 18) :
    (reversedReflectedPattern P).lt (reversePathsEdge e) (reversePathsEdge f) (reversePathsEdge g) = P.lt e g f := by
  have ve : e < reflectedGraph.m := census_dimensions.2.symm ▸ he
  have vf : f < reflectedGraph.m := census_dimensions.2.symm ▸ hf
  have vg : g < reflectedGraph.m := census_dimensions.2.symm ▸ hg
  have h := reverseReorientation.order_map (reflection.pattern P) e f g ve vf vg
  simpa [reverseReorientation, reversedReflectedPattern, PatternMirror.pattern] using h

private theorem vertex_outside (v : Nat) (out : ¬ v < 17) :
    reversePathsVertex v = v := by
  unfold reversePathsVertex
  split
  · omega
  · split
    · omega
    · split <;> omega

private theorem vertex_involution : Function.Involutive reversePathsVertex := by
  intro v
  by_cases valid : v < 17
  · exact (reversal_involutive.1 v valid).2
  · rw [vertex_outside v valid, vertex_outside v valid]

private theorem no_loops : ∀ e < 18, graph.tail e ≠ graph.head e := by
  decide +kernel

def reverseGraphReorientation : BoundedGraphReorientation reflectedGraph graph where
  toBoundedPatternReorientation := reverseReorientation
  vertex := vertex_involution.toPerm _
  tail := by
    intro e valid
    change graph.tail (reversePathsEdge e) = reversePathsVertex (graph.head e)
    exact (endpoints e (census_dimensions.2 ▸ valid)).2.2.1
  head := by
    intro e valid
    change graph.head (reversePathsEdge e) = reversePathsVertex (graph.tail e)
    exact (endpoints e (census_dimensions.2 ▸ valid)).2.2.2
  nonloop := by
    intro e valid _
    exact no_loops e (census_dimensions.2 ▸ valid)

private theorem reverse_idx (l : List Nat) (e : Nat) :
    (l.map reversePathsEdge).idxOf (reversePathsEdge e) = l.idxOf e := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    have beq : (reversePathsEdge a == reversePathsEdge e) = (a == e) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq]
      exact edge_involution.injective.eq_iff
    simp [List.idxOf_cons, beq, ih]

private theorem reverse_rotation_checks : ∀ v < 17,
    (graph.rotAt (reversePathsVertex v)).length < 3 ∨
      (reflectedGraph.rotAt v).map reversePathsEdge = graph.rotAt (reversePathsVertex v) ∧
        ((reflectedGraph.rotAt v).all (fun e => decide (e < 18) && reflectedGraph.isAt e v)) = true := by
  decide +kernel

private theorem no_outside_rotation (v : Nat) (outside : ¬ v < 17) : graph.rotAt v = [] := by
  have none : graph.rot.lookup v = Option.none := by
    change [(0, [0, 2, 10]), (1, [1, 17, 9])].lookup v = Option.none
    simp [show v ≠ 0 by omega, show v ≠ 1 by omega]
  simp only [Inst.rotAt, none, Option.getD_none, Inst.edgesAt]
  apply List.filter_eq_nil_iff.mpr
  intro e he
  have ends : ∀ e < graph.m, graph.tail e < 17 ∧ graph.head e < 17 := by decide +kernel
  have bound := ends e (List.mem_range.mp he)
  simp only [Inst.isAt, Bool.or_eq_true, beq_iff_eq]
  omega

private theorem reverse_rotations : reverseGraphReorientation.RotationTriples := by
  intro v a b c k targetOrder
  change inOrder ((graph.rotAt (reversePathsVertex v)).drop k ++
    (graph.rotAt (reversePathsVertex v)).take k)
      (reversePathsEdge a) (reversePathsEdge b) (reversePathsEdge c) = true at targetOrder
  have shortFalse (l : List Nat) (ha : l.length < 3)
      (h : inOrder (l.drop k ++ l.take k) (reversePathsEdge a) (reversePathsEdge b) (reversePathsEdge c) = true) : False := by
    simp only [inOrder, Bool.and_eq_true, decide_eq_true_eq, List.length_append,
      List.length_drop, List.length_take] at h
    omega
  by_cases hv : v < 17
  · rcases reverse_rotation_checks v hv with short | ⟨atHub, incident⟩
    · exact (shortFalse _ short targetOrder).elim
    · rw [← atHub, ← List.map_drop, ← List.map_take, ← List.map_append] at targetOrder
      simp only [inOrder, List.length_map, reverse_idx] at targetOrder
      let l := reflectedGraph.rotAt v
      change inOrder (l.drop k ++ l.take k) a b c = true at targetOrder
      have indices := targetOrder
      simp only [inOrder, Bool.and_eq_true, decide_eq_true_eq] at indices
      have occurs (e : Nat) (he : (l.drop k ++ l.take k).idxOf e < (l.drop k ++ l.take k).length) : e ∈ l := by
        have member := List.idxOf_lt_length_iff.mp he
        rw [List.mem_append] at member
        exact member.elim List.mem_of_mem_drop List.mem_of_mem_take
      have get (e : Nat) (he : e ∈ l) : e < reflectedGraph.m ∧ reflectedGraph.isAt e v = true := by
        have result := List.all_eq_true.mp incident e he
        simp only [Bool.and_eq_true, decide_eq_true_eq] at result
        have hm : reflectedGraph.m = 18 := census_dimensions.2
        simpa only [hm] using result
      have va := get a (occurs a (by omega))
      have vb := get b (occurs b (by omega))
      have vc := get c (occurs c indices.2)
      exact ⟨⟨k, targetOrder⟩, va.1, vb.1, vc.1, va.2, vb.2, vc.2⟩
  · rw [vertex_outside v hv, no_outside_rotation v hv] at targetOrder
    exact (shortFalse [] (by decide) targetOrder).elim

private theorem reverse_corner_checks : ∀ r < 18,
    let v := reflectedGraph.tail r
    let w := reflectedGraph.head r
    (reflectedGraph.ccwFrom v r).map reversePathsEdge =
      graph.ccwFrom (reversePathsVertex v) (reversePathsEdge r) ∧
    (reflectedGraph.ccwFrom w r).map reversePathsEdge =
      graph.ccwFrom (reversePathsVertex w) (reversePathsEdge r) := by
  decide +kernel

private theorem reverse_corners : ∀ r, r < reflectedGraph.m → reverseGraphReorientation.Corners r := by
  intro r hr v contact e
  have valid : r < 18 := census_dimensions.2 ▸ hr
  have ends := reverse_corner_checks r valid
  have atEnd : reflectedGraph.tail r = v ∨ reflectedGraph.head r = v := by
    simpa [Inst.isAt] using contact
  change (graph.ccwFrom (reversePathsVertex v) (reversePathsEdge r)).idxOf (reversePathsEdge e) =
    (reflectedGraph.ccwFrom v r).idxOf e
  rcases atEnd with eq | eq
  · subst v
    rw [← ends.1, reverse_idx]
  · subst v
    rw [← ends.2, reverse_idx]

theorem reversed_reflected_satisfies (P : Pattern graph) (h : Satisfies P) :
    Satisfies (reversedReflectedPattern P) :=
  reverseGraphReorientation.satisfies_map _ (reflected_satisfies P h) reverse_rotations reverse_corners

#print axioms reversed_reflected_sign
#print axioms reversed_reflected_order
#print axioms reversed_reflected_satisfies

end SongTheta
end Thrackle
