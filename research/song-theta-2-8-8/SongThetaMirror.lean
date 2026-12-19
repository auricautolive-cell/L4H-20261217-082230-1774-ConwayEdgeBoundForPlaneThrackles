import SongThetaSymmetries
import PatternMirror
import TriangleReorientation
import Mathlib.Data.List.Basic

namespace Thrackle
namespace SongTheta

def reflectedGraph : Inst :=
  { graph with rot := [(0, [0, 10, 2]), (1, [1, 9, 17])] }

private theorem rotation_checks :
    ∀ v < 17,
      ((reflectedGraph.rotAt v).all fun e => decide (e < 18) && graph.isAt e v) = true ∧
      ((List.range ((reflectedGraph.rotAt v).length + 1)).all fun k =>
        (reflectedGraph.rotAt v).all fun a =>
          (reflectedGraph.rotAt v).all fun b =>
            (reflectedGraph.rotAt v).all fun c =>
              !(inOrder ((reflectedGraph.rotAt v).drop k ++ (reflectedGraph.rotAt v).take k) a b c) ||
                (List.range (graph.rotAt v).length).any fun j =>
                  inOrder ((graph.rotAt v).drop j ++ (graph.rotAt v).take j) c b a) = true := by
  decide +kernel

private theorem outside_rotation (v : Nat) (outside : ¬ v < 17) :
    reflectedGraph.rotAt v = [] := by
  have keys : reflectedGraph.rot.lookup v = none := by
    change [(0, [0, 10, 2]), (1, [1, 9, 17])].lookup v = none
    apply List.lookup_eq_none_iff.mpr
    intro entry member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> simp [bne_iff_ne] <;> omega
  simp only [Inst.rotAt, keys, Option.getD_none, Inst.edgesAt]
  apply List.filter_eq_nil_iff.mpr
  intro e he
  have ends : ∀ e < reflectedGraph.m, reflectedGraph.tail e < 17 ∧ reflectedGraph.head e < 17 := by
    decide +kernel
  have h := ends e (List.mem_range.mp he)
  simp only [Inst.isAt, Bool.or_eq_true, beq_iff_eq]
  omega

private theorem order_members (l : List Nat) (a b c k : Nat)
    (h : inOrder (l.drop k ++ l.take k) a b c = true) :
    a ∈ l ∧ b ∈ l ∧ c ∈ l := by
  simp only [inOrder, Bool.and_eq_true, decide_eq_true_eq] at h
  have all (x : Nat) (hx : (l.drop k ++ l.take k).idxOf x < (l.drop k ++ l.take k).length) : x ∈ l := by
    have mem := List.idxOf_lt_length_iff.mp hx
    rw [List.mem_append] at mem
    exact mem.elim List.mem_of_mem_drop List.mem_of_mem_take
  exact ⟨all a (by omega), all b (by omega), all c h.2⟩

private theorem rotations (z a b c k : Nat)
    (h : inOrder ((reflectedGraph.rotAt z).drop k ++ (reflectedGraph.rotAt z).take k) a b c = true) :
    (∃ j, inOrder ((graph.rotAt z).drop j ++ (graph.rotAt z).take j) c b a = true) ∧
      a < graph.m ∧ b < graph.m ∧ c < graph.m ∧
      graph.isAt a z = true ∧ graph.isAt b z = true ∧ graph.isAt c z = true := by
  by_cases vz : z < 17
  · let l := reflectedGraph.rotAt z
    change inOrder (l.drop k ++ l.take k) a b c = true at h
    have members := order_members l a b c k h
    have evidence := rotation_checks z vz
    have edgeA := List.all_eq_true.mp evidence.1 a members.1
    have edgeB := List.all_eq_true.mp evidence.1 b members.2.1
    have edgeC := List.all_eq_true.mp evidence.1 c members.2.2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at edgeA edgeB edgeC
    let i := if k ≤ l.length then k else l.length
    have iBound : i < l.length + 1 := by
      dsimp only [i]
      split <;> omega
    have iOrder : inOrder (l.drop i ++ l.take i) a b c = true := by
      by_cases hk : k ≤ l.length
      · simpa [i, hk] using h
      · have size := Nat.le_of_lt (Nat.lt_of_not_ge hk)
        simpa [i, hk, List.drop_eq_nil_of_le size, List.take_of_length_le size] using h
    have atCut := List.all_eq_true.mp evidence.2 i (List.mem_range.mpr iBound)
    have atA := List.all_eq_true.mp atCut a members.1
    have atB := List.all_eq_true.mp atA b members.2.1
    have atC := List.all_eq_true.mp atB c members.2.2
    change (!inOrder (l.drop i ++ l.take i) a b c || _) = true at atC
    rw [iOrder, Bool.not_true, Bool.false_or] at atC
    obtain ⟨j, _, reversed⟩ := List.any_eq_true.mp atC
    simp only [census_dimensions.2]
    exact ⟨⟨j, reversed⟩, edgeA.1, edgeB.1, edgeC.1, edgeA.2, edgeB.2, edgeC.2⟩
  · have member := (order_members _ _ _ _ _ h).1
    rw [outside_rotation z vz] at member
    exact (List.not_mem_nil member).elim

private theorem finite_corners :
    ∀ r a b : Fin 18, ∀ v ∈ [graph.tail r, graph.head r],
      a.val ≠ r.val → b.val ≠ r.val → graph.isAt a v = true → graph.isAt b v = true →
      ((reflectedGraph.ccwFrom v r).idxOf a.val < (reflectedGraph.ccwFrom v r).idxOf b.val ↔
        (graph.ccwFrom v r).idxOf b.val < (graph.ccwFrom v r).idxOf a.val) := by
  decide +kernel

theorem reflection : PatternMirror graph reflectedGraph where
  edges := rfl
  rotations := rotations
  corners := by
    intro r vr v incident a va b vb ar br ea eb
    rw [census_dimensions.2] at vr va vb
    have endPoint : v ∈ [graph.tail r, graph.head r] := by
      simp only [Inst.isAt, Bool.or_eq_true, beq_iff_eq] at incident
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact incident.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)
    exact finite_corners ⟨r, vr⟩ ⟨a, va⟩ ⟨b, vb⟩ v endPoint ar br ea eb

theorem reflected_satisfies (P : Pattern graph) (h : Satisfies P) :
    Satisfies (reflection.pattern P) :=
  reflection.satisfies_map P h

private theorem swap_vertex_involution : Function.Involutive swapPathsVertex := by
  intro v
  by_cases hv : v < 17
  · exact (swap_involutive.1 v hv).2
  · have eq : swapPathsVertex v = v := by
      unfold swapPathsVertex
      split <;> rename_i guard
      · omega
      · split <;> omega
    rw [eq, eq]

private theorem swap_edge_involution : Function.Involutive swapPathsEdge := by
  intro e
  by_cases he : e < 18
  · exact (swap_involutive.2 e he).2
  · have eq : swapPathsEdge e = e := by
      unfold swapPathsEdge
      split <;> rename_i guard
      · omega
      · split <;> omega
    rw [eq, eq]

def swapReorientation : PatternReorientation reflectedGraph graph where
  vertex := swap_vertex_involution.toPerm _
  edge := swap_edge_involution.toPerm _
  reversed := fun _ => false
  tail := by
    intro e
    change graph.tail (swapPathsEdge e) = swapPathsVertex (graph.tail e)
    by_cases he : e < 18
    · exact (endpoints e he).1
    · have ee : swapPathsEdge e = e := by
        unfold swapPathsEdge
        split <;> rename_i guard
        · omega
        · split <;> omega
      have out : ¬ e < graph.edges.size := by
        change ¬ e < graph.m
        rwa [census_dimensions.2]
      have zero : graph.tail e = 0 := by
        simp [Inst.tail, Array.getD_eq_getD_getElem?, getElem?_neg, out]
      rw [ee, zero]
      decide
  head := by
    intro e
    change graph.head (swapPathsEdge e) = swapPathsVertex (graph.head e)
    by_cases he : e < 18
    · exact (endpoints e he).2.1
    · have ee : swapPathsEdge e = e := by
        unfold swapPathsEdge
        split <;> rename_i guard
        · omega
        · split <;> omega
      have out : ¬ e < graph.edges.size := by
        change ¬ e < graph.m
        rwa [census_dimensions.2]
      have zero : graph.head e = 0 := by
        simp [Inst.head, Array.getD_eq_getD_getElem?, getElem?_neg, out]
      rw [ee, zero]
      decide
  nonloop := by simp

private theorem swap_bound (e : Nat) :
    swapReorientation.edge e < graph.m ↔ e < reflectedGraph.m := by
  have hm : reflectedGraph.m = 18 := census_dimensions.2
  rw [hm, census_dimensions.2]
  change swapPathsEdge e < 18 ↔ e < 18
  by_cases valid : e < 18
  · simp [valid, (swap_involutive.2 e valid).1]
  · unfold swapPathsEdge
    split <;> rename_i h
    · omega
    · split <;> omega

private theorem swap_idx (l : List Nat) (e : Nat) :
    (l.map swapPathsEdge).idxOf (swapPathsEdge e) = l.idxOf e := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    have beq : (swapPathsEdge a == swapPathsEdge e) = (a == e) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq]
      exact swap_edge_involution.injective.eq_iff
    simp [List.idxOf_cons, beq, ih]

private theorem swap_rotation_checks : ∀ v < 17,
    (graph.rotAt (swapPathsVertex v)).length < 3 ∨
      (reflectedGraph.rotAt v).map swapPathsEdge = graph.rotAt (swapPathsVertex v) ∧
        ((reflectedGraph.rotAt v).all (fun e => reflectedGraph.isAt e v)) = true := by
  decide +kernel

private theorem swap_rotations : swapReorientation.RotationTriples := by
  intro v a b c k targetOrder
  change inOrder ((graph.rotAt (swapPathsVertex v)).drop k ++
    (graph.rotAt (swapPathsVertex v)).take k)
      (swapPathsEdge a) (swapPathsEdge b) (swapPathsEdge c) = true at targetOrder
  have shortFalse (l : List Nat) (ha : l.length < 3)
      (h : inOrder (l.drop k ++ l.take k) (swapPathsEdge a) (swapPathsEdge b) (swapPathsEdge c) = true) : False := by
    simp only [inOrder, Bool.and_eq_true, decide_eq_true_eq, List.length_append,
      List.length_drop, List.length_take] at h
    omega
  by_cases hv : v < 17
  · rcases swap_rotation_checks v hv with short | ⟨atHub, incident⟩
    · exact (shortFalse _ short targetOrder).elim
    · rw [← atHub, ← List.map_drop, ← List.map_take, ← List.map_append] at targetOrder
      simp only [inOrder, List.length_map, swap_idx] at targetOrder
      change inOrder ((reflectedGraph.rotAt v).drop k ++ (reflectedGraph.rotAt v).take k) a b c = true at targetOrder
      obtain ⟨ma, mb, mc⟩ := order_members _ _ _ _ _ targetOrder
      have has := List.all_eq_true.mp incident
      exact ⟨⟨k, targetOrder⟩, has a ma, has b mb, has c mc⟩
  · have vv : swapPathsVertex v = v := by
      unfold swapPathsVertex
      split <;> rename_i guard
      · omega
      · split <;> omega
    have rot : graph.rotAt v = reflectedGraph.rotAt v := by
      have hg : graph.rot.lookup v = none := by
        change [(0, [0, 2, 10]), (1, [1, 17, 9])].lookup v = none
        simp [show v ≠ 0 by omega, show v ≠ 1 by omega]
      have hh : reflectedGraph.rot.lookup v = none := by
        change [(0, [0, 10, 2]), (1, [1, 9, 17])].lookup v = none
        simp [show v ≠ 0 by omega, show v ≠ 1 by omega]
      rw [Inst.rotAt, Inst.rotAt, hg, hh]
      rfl
    rw [vv, rot, outside_rotation v hv] at targetOrder
    exact (shortFalse [] (by decide) targetOrder).elim

private theorem swap_corner_checks : ∀ r < 18,
    let v := reflectedGraph.tail r
    let w := reflectedGraph.head r
    (reflectedGraph.ccwFrom v r).map swapPathsEdge =
      graph.ccwFrom (swapPathsVertex v) (swapPathsEdge r) ∧
    (reflectedGraph.ccwFrom w r).map swapPathsEdge =
      graph.ccwFrom (swapPathsVertex w) (swapPathsEdge r) := by
  decide +kernel

private theorem swap_corners : ∀ r, r < reflectedGraph.m → swapReorientation.Corners r := by
  intro r hr v incident e
  change r < graph.m at hr
  rw [census_dimensions.2] at hr
  have ends := swap_corner_checks r hr
  have atEnd : reflectedGraph.tail r = v ∨ reflectedGraph.head r = v := by
    simpa [Inst.isAt] using incident
  change (graph.ccwFrom (swapPathsVertex v) (swapPathsEdge r)).idxOf (swapPathsEdge e) =
    (reflectedGraph.ccwFrom v r).idxOf e
  rcases atEnd with eq | eq
  · subst v
    rw [← ends.1, swap_idx]
  · subst v
    rw [← ends.2, swap_idx]

/-- Exchanging the two long paths and reflecting the plane gives
a self-map on the admissible patterns of the exact Song instance. -/
theorem swap_and_reflect_satisfies (P : Pattern graph) (h : Satisfies P) :
    Satisfies (swapReorientation.pattern (reflection.pattern P)) :=
  swapReorientation.satisfies_map _ (reflected_satisfies P h) swap_bound swap_rotations swap_corners

#print axioms reflected_satisfies
#print axioms swap_and_reflect_satisfies

end SongTheta
end Thrackle
