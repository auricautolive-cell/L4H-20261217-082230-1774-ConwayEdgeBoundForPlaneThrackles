import SongThetaReverse
import Mathlib.Data.List.Lex
import Mathlib.Data.Set.Finite.Lemmas

namespace Thrackle
namespace SongTheta

abbrev Diagram := Pattern graph

def swapPattern (P : Diagram) : Diagram := swapReorientation.pattern (reflection.pattern P)

abbrev reversePattern := reversedReflectedPattern

private theorem swap_sign (P : Diagram) (e f : Nat) :
    (swapPattern P).sgn (swapPathsEdge e) (swapPathsEdge f) = -P.sgn e f := by
  exact (swapReorientation.pattern_sign (reflection.pattern P) e f).trans (by simp [swapReorientation,
    PatternReorientation.orientationSign, PatternMirror.pattern])

private theorem swap_order (P : Diagram) (e f g : Nat) :
    (swapPattern P).lt (swapPathsEdge e) (swapPathsEdge f) (swapPathsEdge g) = P.lt e f g := by
  exact swapReorientation.pattern_order (reflection.pattern P) e f g

/-- A pattern's data on the actual edge labels determine its encoded word. -/
def Agree (P Q : Diagram) : Prop :=
  (∀ e < 18, ∀ f < 18, P.sgn e f = Q.sgn e f) ∧
    (∀ e < 18, ∀ f < 18, ∀ g < 18, P.lt e f g = Q.lt e f g)

private theorem agree_refl (P : Diagram) : Agree P P := by
  constructor <;> intros <;> rfl

private theorem agree_trans {P Q S : Diagram} (h : Agree P Q) (k : Agree Q S) : Agree P S :=
  ⟨fun e ve f vf => (h.1 e ve f vf).trans (k.1 e ve f vf),
    fun e ve f vf g vg => (h.2 e ve f vf g vg).trans (k.2 e ve f vf g vg)⟩

private theorem swap_congr {P Q : Diagram} (h : Agree P Q) : Agree (swapPattern P) (swapPattern Q) := by
  constructor
  · intro e ve f vf
    have he := swap_involutive.2 e ve
    have hf := swap_involutive.2 f vf
    rw [← he.2, ← hf.2, swap_sign, swap_sign, h.1 _ he.1 _ hf.1]
  · intro e ve f vf g vg
    have he := swap_involutive.2 e ve
    have hf := swap_involutive.2 f vf
    have hg := swap_involutive.2 g vg
    rw [← he.2, ← hf.2, ← hg.2, swap_order, swap_order, h.2 _ he.1 _ hf.1 _ hg.1]

private theorem swap_twice (P : Diagram) : Agree (swapPattern (swapPattern P)) P := by
  constructor
  · intro e ve f vf
    have he := swap_involutive.2 e ve
    have hf := swap_involutive.2 f vf
    have h := swap_sign (swapPattern P) (swapPathsEdge e) (swapPathsEdge f)
    rw [he.2, hf.2, swap_sign, Int.neg_neg] at h
    exact h
  · intro e ve f vf g vg
    have he := swap_involutive.2 e ve
    have hf := swap_involutive.2 f vf
    have hg := swap_involutive.2 g vg
    have h := swap_order (swapPattern P) (swapPathsEdge e) (swapPathsEdge f) (swapPathsEdge g)
    rw [he.2, hf.2, hg.2, swap_order] at h
    exact h

private theorem reverse_twice (P : Diagram) : Agree (reversePattern (reversePattern P)) P := by
  constructor
  · intro e ve f vf
    have he := reversal_involutive.2 e ve
    have hf := reversal_involutive.2 f vf
    have h := reversed_reflected_sign (reversePattern P) (reversePathsEdge e) (reversePathsEdge f) he.1 hf.1
    rw [he.2, hf.2, reversed_reflected_sign P e f ve vf, Int.neg_neg] at h
    exact h
  · intro e ve f vf g vg
    have he := reversal_involutive.2 e ve
    have hf := reversal_involutive.2 f vf
    have hg := reversal_involutive.2 g vg
    have h := reversed_reflected_order (reversePattern P)
      (reversePathsEdge e) (reversePathsEdge f) (reversePathsEdge g) he.1 hf.1 hg.1
    rw [he.2, hf.2, hg.2, reversed_reflected_order P e g f ve vg vf] at h
    exact h

private theorem reverse_swap (P : Diagram) :
    Agree (reversePattern (swapPattern P)) (swapPattern (reversePattern P)) := by
  constructor
  · intro e ve f vf
    let a := swapPathsEdge (reversePathsEdge e)
    let b := swapPathsEdge (reversePathsEdge f)
    have ea := reversal_involutive.2 e ve
    have fb := reversal_involutive.2 f vf
    have va := (swap_involutive.2 _ ea.1).1
    have vb := (swap_involutive.2 _ fb.1).1
    have ea' : reversePathsEdge (swapPathsEdge a) = e := by
      dsimp [a]
      rw [(swap_involutive.2 _ ea.1).2, ea.2]
    have fb' : reversePathsEdge (swapPathsEdge b) = f := by
      dsimp [b]
      rw [(swap_involutive.2 _ fb.1).2, fb.2]
    have left := reversed_reflected_sign (swapPattern P) (swapPathsEdge a) (swapPathsEdge b)
      (swap_involutive.2 a va).1 (swap_involutive.2 b vb).1
    rw [ea', fb', swap_sign] at left
    have right := swap_sign (reversePattern P) (reversePathsEdge a) (reversePathsEdge b)
    rw [← operations_commute.2 a va, ← operations_commute.2 b vb, ea', fb',
      reversed_reflected_sign P a b va vb] at right
    exact left.trans right.symm
  · intro e ve f vf g vg
    let pre (i : Nat) := swapPathsEdge (reversePathsEdge i)
    have bounds (i : Nat) (hi : i < 18) : pre i < 18 :=
      (swap_involutive.2 _ (reversal_involutive.2 i hi).1).1
    have recover (i : Nat) (hi : i < 18) : reversePathsEdge (swapPathsEdge (pre i)) = i := by
      dsimp [pre]
      rw [(swap_involutive.2 _ (reversal_involutive.2 i hi).1).2, (reversal_involutive.2 i hi).2]
    have left := reversed_reflected_order (swapPattern P)
      (swapPathsEdge (pre e)) (swapPathsEdge (pre f)) (swapPathsEdge (pre g))
      ((swap_involutive.2 _ (bounds e ve)).1) ((swap_involutive.2 _ (bounds f vf)).1)
      ((swap_involutive.2 _ (bounds g vg)).1)
    rw [recover e ve, recover f vf, recover g vg, swap_order] at left
    have right := swap_order (reversePattern P) (reversePathsEdge (pre e))
      (reversePathsEdge (pre f)) (reversePathsEdge (pre g))
    rw [← operations_commute.2 _ (bounds e ve), ← operations_commute.2 _ (bounds f vf),
      ← operations_commute.2 _ (bounds g vg), recover e ve, recover f vf, recover g vg,
      reversed_reflected_order P _ _ _ (bounds e ve) (bounds f vf) (bounds g vg)] at right
    exact left.trans right.symm

def signPairs : List (Nat × Nat) :=
  (List.range graph.m).flatMap fun e =>
    ((List.range' (e + 1) (graph.m - (e + 1))).filter (graph.indep e)).map fun f => (e, f)

def orderTriples : List (Nat × Nat × Nat) :=
  (List.range graph.m).flatMap fun e =>
    (pairs (graph.part e)).map fun (f, h) => (e, f, h)

theorem word_shape : signPairs.length = 132 ∧ orderTriples.length = 1806 := by
  decide +kernel

def word (P : Diagram) : List Bool :=
  (signPairs.map fun (e, f) => decide (P.sgn e f = 1)) ++
    (orderTriples.map fun (e, f, g) => P.lt e f g)

private theorem sign_bounds : signPairs.all (fun (e, f) => decide (e < 18 ∧ f < 18)) = true := by
  decide +kernel

private theorem order_bounds : orderTriples.all (fun (e, f, g) => decide (e < 18 ∧ f < 18 ∧ g < 18)) = true := by
  decide +kernel

theorem agree_word {P Q : Diagram} (h : Agree P Q) : word P = word Q := by
  unfold word
  congr 1
  · apply List.map_congr_left
    rintro ⟨e, f⟩ member
    have bound : e < 18 ∧ f < 18 := of_decide_eq_true (List.all_eq_true.mp sign_bounds (e, f) member)
    change decide (P.sgn e f = 1) = decide (Q.sgn e f = 1)
    rw [h.1 e bound.1 f bound.2]
  · apply List.map_congr_left
    rintro ⟨e, f, g⟩ member
    have bound : e < 18 ∧ f < 18 ∧ g < 18 :=
      of_decide_eq_true (List.all_eq_true.mp order_bounds (e, f, g) member)
    exact h.2 e bound.1 f bound.2.1 g bound.2.2

private def orbit (P : Diagram) : Set Diagram := {P, swapPattern P, reversePattern P, swapPattern (reversePattern P)}

private theorem orbit_finite (P : Diagram) : (orbit P).Finite := by
  unfold orbit
  exact (((Set.finite_singleton _).insert _).insert _).insert _

private theorem orbit_satisfies (P Q : Diagram) (h : Satisfies P) (member : Q ∈ orbit P) : Satisfies Q := by
  unfold orbit at member
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact h
  · exact swap_and_reflect_satisfies P h
  · exact reversed_reflected_satisfies P h
  · exact swap_and_reflect_satisfies _ (reversed_reflected_satisfies P h)

private theorem swap_into_orbit (P Q : Diagram) (member : Q ∈ orbit P) :
    ∃ U ∈ orbit P, Agree (swapPattern Q) U := by
  unfold orbit at member ⊢
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at member ⊢
  rcases member with rfl | rfl | rfl | rfl
  · exact ⟨_, Or.inr (Or.inl rfl), agree_refl _⟩
  · exact ⟨_, Or.inl rfl, swap_twice _⟩
  · exact ⟨_, Or.inr (Or.inr (Or.inr rfl)), agree_refl _⟩
  · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), swap_twice _⟩

private theorem reverse_into_orbit (P Q : Diagram) (member : Q ∈ orbit P) :
    ∃ U ∈ orbit P, Agree (reversePattern Q) U := by
  unfold orbit at member ⊢
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at member ⊢
  rcases member with rfl | rfl | rfl | rfl
  · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), agree_refl _⟩
  · exact ⟨_, Or.inr (Or.inr (Or.inr rfl)), reverse_swap _⟩
  · exact ⟨_, Or.inl rfl, reverse_twice _⟩
  · exact ⟨_, Or.inr (Or.inl rfl), agree_trans (reverse_swap _) (swap_congr (reverse_twice _))⟩

/-- The lexicographically least element of the four-element orbit of a
realizable pattern satisfies all three symmetry-breaking comparisons. -/
theorem exists_lex_pattern (P : Diagram) (h : Satisfies P) :
    ∃ Q : Diagram, Satisfies Q ∧ word Q ≤ word (swapPattern Q) ∧
      word Q ≤ word (reversePattern Q) ∧ word Q ≤ word (swapPattern (reversePattern Q)) := by
  have nonempty : (orbit P).Nonempty := ⟨P, Set.mem_insert _ _⟩
  obtain ⟨Q, member, minimum⟩ := (orbit P).exists_min_image word (orbit_finite P) nonempty
  obtain ⟨U, hu, eqU⟩ := swap_into_orbit P Q member
  obtain ⟨V, hv, eqV⟩ := reverse_into_orbit P Q member
  obtain ⟨W, hw, eqW⟩ := swap_into_orbit P V hv
  refine ⟨Q, orbit_satisfies P Q h member, ?_, ?_, ?_⟩
  · rw [agree_word eqU]
    exact minimum U hu
  · rw [agree_word eqV]
    exact minimum V hv
  · rw [agree_word (agree_trans (swap_congr eqV) eqW)]
    exact minimum W hw

#print axioms word_shape
#print axioms exists_lex_pattern

end SongTheta
end Thrackle
