import CutReorientation

namespace Thrackle

open PatternReorientation

/-- A plane reflection preserves the directed edges and reverses their
cyclic order at each vertex. The corner condition is stated directly in
terms of the rotation lists used by the pattern checker. -/
structure PatternMirror (G H : Inst) where
  edges : H.edges = G.edges
  rotations : ∀ z a b c k : Nat,
    inOrder ((H.rotAt z).drop k ++ (H.rotAt z).take k) a b c = true →
    (∃ j, inOrder ((G.rotAt z).drop j ++ (G.rotAt z).take j) c b a = true) ∧
      a < G.m ∧ b < G.m ∧ c < G.m ∧
      G.isAt a z = true ∧ G.isAt b z = true ∧ G.isAt c z = true
  corners : ∀ r < G.m, ∀ v, G.isAt r v = true →
    ∀ a < G.m, ∀ b < G.m,
      a ≠ r → b ≠ r → G.isAt a v = true → G.isAt b v = true →
      ((H.ccwFrom v r).idxOf a < (H.ccwFrom v r).idxOf b ↔
        (G.ccwFrom v r).idxOf b < (G.ccwFrom v r).idxOf a)

namespace PatternMirror

variable {G H : Inst} (M : PatternMirror G H)

include M in
private theorem m : H.m = G.m := by simp [Inst.m, M.edges]
include M in
private theorem tail (e : Nat) : H.tail e = G.tail e := by simp [Inst.tail, M.edges]
include M in
private theorem head (e : Nat) : H.head e = G.head e := by simp [Inst.head, M.edges]
include M in
private theorem isAt (e z : Nat) : H.isAt e z = G.isAt e z := by simp [Inst.isAt, M.tail, M.head]
include M in
private theorem indep (e f : Nat) : H.indep e f = G.indep e f := by simp [Inst.indep, M.tail, M.head, M.isAt]
include M in
private theorem touches (r e : Nat) : H.touches r e = G.touches r e := by simp [Inst.touches, M.tail, M.head]
include M in
private theorem commonEnd (r e : Nat) : H.commonEnd r e = G.commonEnd r e := by simp [Inst.commonEnd, M.tail, M.head]

protected def pattern (M : PatternMirror G H) (P : Pattern G) : Pattern H where
  sgn := fun e f => -P.sgn e f
  lt := P.lt
  sgn_val := by
    intro e f h
    rw [M.indep] at h
    rcases P.sgn_val e f h with h | h <;> simp [h]
  sgn_anti := by
    intro e f h
    rw [M.indep] at h
    simp [P.sgn_anti e f h]
  lt_trans := by
    intro e f g h ef eg eh fg gh
    simp only [M.indep] at ef eg eh
    exact P.lt_trans e f g h ef eg eh fg gh
  lt_total := by
    intro e f g ef eg fg
    simp only [M.indep] at ef eg
    exact P.lt_total e f g ef eg fg
  lt_asymm := by
    intro e f g ef eg fg
    simp only [M.indep] at ef eg
    exact P.lt_asymm e f g ef eg fg

private theorem place_map (P : Pattern G) (r e z : Nat) :
    place (M.pattern P) r e z = (place P r e z).reflectCut := by
  by_cases touch : G.touches r e = true
  · simp only [place, M.touches, touch, ite_true, M.tail, M.commonEnd]
    split <;> rfl
  · have away := Bool.eq_false_iff.mpr touch
    have independent := PatternReorientation.independent_away G r e away
    rcases P.sgn_val e r independent with sign | sign <;>
      by_cases ht : z = G.tail e <;>
      simp [place, M.touches, M.tail, away, PatternMirror.pattern, sign, ht, Place.reflectCut]

private theorem touches_of_corner (P : Pattern G) (r e z : Nat)
    (p : place P r e z = .cornerX ∨ place P r e z = .cornerY) :
    G.touches r e = true := by
  cases ht : G.touches r e
  · simp only [place, ht, Bool.false_eq_true, ite_false] at p
    split at p <;> simp at p
  · rfl

private theorem common_end_incident (r a : Nat) : G.isAt a (G.commonEnd r a) = true := by
  unfold Inst.commonEnd
  split <;> simp [Inst.isAt]

private theorem leg_not_cut (r e z : Nat) (h : LegAt G r e z) : e ≠ r := by
  intro he
  subst e
  have ea := h.1
  simp [Inst.isAt, h.2.1.symm, h.2.2.symm] at ea

private theorem corner_incident (P : Pattern G) (r e z : Nat) :
    (place P r e z = .cornerX → G.isAt e (G.tail r) = true) ∧
      (place P r e z = .cornerY → G.isAt e (G.head r) = true) := by
  constructor
  · intro hp
    have touch := touches_of_corner P r e z (Or.inl hp)
    have vert : G.commonEnd r e = G.tail r := by
      simpa [place, touch] using hp
    rw [← vert, common_end_incident]
  · intro hp
    have touch := touches_of_corner P r e z (Or.inr hp)
    have different : G.commonEnd r e ≠ G.tail r := by
      simpa [place, touch] using hp
    have vert : G.commonEnd r e = G.head r := by
      simp only [Inst.commonEnd, Bool.or_eq_true, beq_iff_eq] at different ⊢
      simp only [Inst.touches, Bool.or_eq_true, beq_iff_eq] at touch
      by_cases ht : G.tail e = G.tail r ∨ G.tail e = G.head r
      · rw [ite_eq_left ht] at different ⊢
        tauto
      · rw [ite_eq_right ht] at different ⊢
        tauto
    rw [← vert, common_end_incident]

private theorem same_order_map (P : Pattern G) (r a b z w : Nat) (valid : r < G.m)
    (va : a < G.m) (vb : b < G.m) (la : LegAt G r a z) (lb : LegAt G r b w)
    (same : place P r a z = place P r b w) :
    samePlaceOrder (M.pattern P) r a b (place (M.pattern P) r a z) =
      samePlaceOrder P r b a (place P r b w) := by
  rw [M.place_map]
  cases loc : place P r a z
  · simp [← same, loc, Place.reflectCut, samePlaceOrder, PatternMirror.pattern]
  · have ea := (corner_incident P r a z).2 loc
    have eb := (corner_incident P r b w).2 (same.symm.trans loc)
    have hr : G.isAt r (G.head r) = true := by simp [Inst.isAt]
    simp [← same, loc, Place.reflectCut, samePlaceOrder, M.head,
      M.corners r valid (G.head r) hr b vb a va (leg_not_cut r b w lb) (leg_not_cut r a z la) eb ea]
  · simp [← same, loc, Place.reflectCut, samePlaceOrder, PatternMirror.pattern]
  · have ea := (corner_incident P r a z).1 loc
    have eb := (corner_incident P r b w).1 (same.symm.trans loc)
    have hr : G.isAt r (G.tail r) = true := by simp [Inst.isAt]
    simp [← same, loc, Place.reflectCut, samePlaceOrder, M.tail,
      M.corners r valid (G.tail r) hr b vb a va (leg_not_cut r b w lb) (leg_not_cut r a z la) eb ea]

private theorem inside_map (P : Pattern G) (r : Nat) (a b x : Nat × Nat) (valid : r < G.m)
    (va : a.1 < G.m) (vb : b.1 < G.m) (vx : x.1 < G.m)
    (la : LegAt G r a.1 a.2) (lb : LegAt G r b.1 b.2) (lx : LegAt G r x.1 x.2) :
    inside (M.pattern P) r a b x = inside P r b a x := by
  exact inside_reflect P (M.pattern P) r r a b x a b x
    (M.place_map P r _ _) (M.place_map P r _ _) (M.place_map P r _ _)
    (M.same_order_map P r _ _ _ _ valid va vb la lb)
    (M.same_order_map P r _ _ _ _ valid va vx la lx)
    (M.same_order_map P r _ _ _ _ valid vx vb lx lb)

private theorem k1_map (P : Pattern G) (r : Nat) (valid : r < G.m) (holds : K1 P r) :
    K1 (M.pattern P) r := by
  intro z a b c k awayTail awayHead inOrderH
  rw [M.tail] at awayTail
  rw [M.head] at awayHead
  obtain ⟨⟨j, rotated⟩, va, vb, vc, ea, eb, ec⟩ := M.rotations z a b c k inOrderH
  have localInside := M.inside_map P r (a, z) (c, z) (b, z) valid va vc vb
    ⟨ea, awayTail, awayHead⟩ ⟨ec, awayTail, awayHead⟩ ⟨eb, awayTail, awayHead⟩
  exact localInside.trans (holds z c b a j awayTail awayHead rotated)

private theorem term_map (P : Pattern G) (r z w e f : Nat) (ε δ : Int) :
    k2term (M.pattern P) r z w e ε f δ = k2term P r z w e (-ε) f δ := by
  simp only [k2term, meetsLeg, M.indep, M.touches, M.tail, PatternMirror.pattern]
  split <;> simp

private theorem k2_map (P : Pattern G) (r : Nat) (valid : r < G.m) (holds : K2 P r) :
    K2 (M.pattern P) r := by
  intro z w a b f g va vb vf vg zw zt zh wt wh ab fg za zb wf wg
  simp only [M.m] at va vb vf vg
  simp only [M.tail, M.head] at zt zh wt wh
  simp only [M.isAt] at za zb wf wg
  have fromK := holds z w b a f g vb va vf vg zw zt zh wt wh ab.symm fg zb za wf wg
  have mapF := M.inside_map P r (a, z) (b, z) (f, w) valid va vb vf
    ⟨za, zt, zh⟩ ⟨zb, zt, zh⟩ ⟨wf, wt, wh⟩
  have mapG := M.inside_map P r (a, z) (b, z) (g, w) valid va vb vg
    ⟨za, zt, zh⟩ ⟨zb, zt, zh⟩ ⟨wg, wt, wh⟩
  have inSign (e v : Nat) : epsIn H e v = epsIn G e v := by simp [epsIn, M.tail]
  have outSign (e v : Nat) : epsOut H e v = epsOut G e v := by simp [epsOut, M.tail]
  have negIn (e v : Nat) : -epsIn G e v = epsOut G e v := by
    simp [epsIn, epsOut]
    split <;> decide
  have negOut (e v : Nat) : -epsOut G e v = epsIn G e v := by
    simp [epsIn, epsOut]
    split <;> decide
  simp only [mapF, mapG, inSign, outSign, M.term_map, negIn, negOut]
  rw [← fromK]
  ac_rfl

private theorem t_map (P : Pattern G) (u a b r : Nat) (holds : T P u a b r) : T (M.pattern P) u a b r := by
  obtain ⟨colouring, h⟩ := holds
  refine ⟨colouring, ?_⟩
  intro e p q ve ea eb er vp vq ordered
  have valid (x : Pt) : isPt H u a b r e x = isPt G u a b r e x := by
    cases x <;> simp [isPt, M.tail, M.head, M.m, M.indep]
  have before : ptLt (M.pattern P) e p q = ptLt P e p q := by
    cases p <;> cases q <;> rfl
  have colour (x : Pt) : colouring.at H e x = colouring.at G e x := by
    cases x <;> simp [Colouring.at, M.tail, M.head]
  have side (s : Nat) : sideCounts (M.pattern P) u a b r e p q s = sideCounts P u a b r e p q s := by
    cases p <;> cases q <;> simp [sideCounts, meetsSide, sideBetween, M.indep, M.tail, PatternMirror.pattern]
  simp only [colour, side]
  exact h e p q (M.m ▸ ve) ea eb er ((valid p) ▸ vp) ((valid q) ▸ vq) (before ▸ ordered)

theorem satisfies_map (P : Pattern G) (holds : Satisfies P) : Satisfies (M.pattern P) := by
  constructor
  · intro r valid
    rw [M.m] at valid
    exact M.k1_map P r valid (holds.k1 r valid)
  · intro r valid
    rw [M.m] at valid
    exact M.k2_map P r valid (holds.k2 r valid)
  · intro u a b r triangle
    simp only [IsTriangle, M.m, M.isAt, M.indep] at triangle
    exact M.t_map P u a b r (holds.t u a b r triangle)

#print axioms satisfies_map

end PatternMirror
end Thrackle
