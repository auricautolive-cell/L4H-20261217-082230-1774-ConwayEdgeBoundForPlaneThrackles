import BoundedCutReorientation

namespace Thrackle

namespace BoundedGraphReorientation

variable {G H : Inst} (R : BoundedGraphReorientation G H)

private def point (R : BoundedGraphReorientation G H) (e : Nat) : Pt → Pt
  | .tail => if R.reversed e then .head else .tail
  | .head => if R.reversed e then .tail else .head
  | .cross f => .cross (R.edge f)

private theorem point_surjective (e : Nat) : Function.Surjective (R.point e) := by
  intro pt
  cases pt with
  | tail =>
    cases rev : R.reversed e
    · exact ⟨.tail, by simp [point, rev]⟩
    · exact ⟨.head, by simp [point, rev]⟩
  | head =>
    cases rev : R.reversed e
    · exact ⟨.head, by simp [point, rev]⟩
    · exact ⟨.tail, by simp [point, rev]⟩
  | cross f =>
    exact ⟨.cross (R.edge.symm f), by simp [point]⟩

private def colouring (R : BoundedGraphReorientation G H) (c : Colouring) : Colouring where
  v := c.v ∘ R.vertex.symm
  x := fun a b =>
    c.x (min (R.edge.symm a) (R.edge.symm b)) (max (R.edge.symm a) (R.edge.symm b))

private theorem colour_at_map (c : Colouring) (e : Nat) (a : Pt) (ve : e < G.m) :
    (R.colouring c).at H (R.edge e) (R.point e a) = c.at G e a := by
  cases a with
  | tail =>
    cases re : R.reversed e <;> simp [point, colouring, Colouring.at, R.tail e ve, R.head e ve, re]
  | head =>
    cases re : R.reversed e <;> simp [point, colouring, Colouring.at, R.tail e ve, R.head e ve, re]
  | cross f =>
    rcases Nat.le_total (R.edge e) (R.edge f) with h | h
    · simp [point, colouring, Colouring.at, min_eq_left h, max_eq_right h]
    · simp only [point, colouring, Colouring.at, min_eq_right h, max_eq_left h, Equiv.symm_apply_apply]
      rw [min_comm f e, max_comm f e]

private theorem nat_beq_map (σ : Nat ≃ Nat) (a b : Nat) :
    (σ a == σ b) = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  exact σ.injective.eq_iff

private theorem isPt_map (u a b r e : Nat) (p : Pt) (ve : e < G.m) :
    isPt H (R.vertex u) (R.edge a) (R.edge b) (R.edge r) (R.edge e) (R.point e p) =
      isPt G u a b r e p := by
  cases p with
  | tail =>
    cases re : R.reversed e <;> simp [point, isPt, R.tail e ve, R.head e ve, re, bne, nat_beq_map]
  | head =>
    cases re : R.reversed e <;> simp [point, isPt, R.tail e ve, R.head e ve, re, bne, nat_beq_map]
  | cross f =>
    by_cases vf : f < G.m
    · simp only [point, isPt, R.valid, R.independent e f ve vf, bne, nat_beq_map]
    · simp [point, isPt, R.valid, vf]

private def validPoint (G : Inst) : Pt → Prop
  | .cross f => f < G.m
  | _ => True

private theorem valid_of_isPt (u a b r e : Nat) (p : Pt) (h : isPt G u a b r e p = true) :
    validPoint G p := by
  cases p with
  | tail => trivial
  | head => trivial
  | cross f => simp [isPt] at h; exact h.1.1.1.1

private theorem traversal_map (P : Pattern G) (e : Nat) (p q : Pt)
    (ve : e < G.m) (vp : validPoint G p) (vq : validPoint G q) :
    ptLt (R.pattern P) (R.edge e) (R.point e p) (R.point e q) =
      if R.reversed e then ptLt P e q p else ptLt P e p q := by
  cases rev : R.reversed e <;> cases p <;> cases q <;>
    simp [point, ptLt, rev]
  all_goals
    rw [R.toBoundedPatternReorientation.order_map _ _ _ _ ve vp vq, rev]
    rfl

private theorem between_map (P : Pattern G) (e s : Nat) (p q : Pt)
    (ve : e < G.m) (vs : s < G.m) (vp : validPoint G p) (vq : validPoint G q) :
    sideBetween (R.pattern P) (R.edge e) (R.point e p) (R.edge s) (R.point e q) =
      if R.reversed e then sideBetween P e q s p else sideBetween P e p s q := by
  cases rev : R.reversed e <;> cases p <;> cases q <;>
    simp [point, sideBetween, rev]
  all_goals
    first
    | rw [R.toBoundedPatternReorientation.order_map _ _ _ _ ve vp vs, rev]
    | rw [R.toBoundedPatternReorientation.order_map _ _ _ _ ve vs vq, rev]
  all_goals
    first
    | rfl
    | rw [R.toBoundedPatternReorientation.order_map _ _ _ _ ve vs vq, rev]
      simp [Bool.and_comm]

private theorem meetsSide_map (P : Pattern G) (u a b r e s : Nat)
    (va : a < G.m) (vb : b < G.m) (vr : r < G.m) (ve : e < G.m) (vs : s < G.m)
    (hs : s ≠ r → G.isAt s u = true) :
    meetsSide (R.pattern P) (R.vertex u) (R.edge a) (R.edge b) (R.edge r) (R.edge e) (R.edge s) =
      meetsSide P u a b r e s := by
  by_cases eq : s = r
  · subst s
    simp only [meetsSide, ite_true,
      R.toBoundedPatternReorientation.order_map _ _ _ _ vr va ve,
      R.toBoundedPatternReorientation.order_map _ _ _ _ vr ve vb,
      R.toBoundedPatternReorientation.order_map _ _ _ _ vr vb ve,
      R.toBoundedPatternReorientation.order_map _ _ _ _ vr ve va]
    cases R.reversed r <;> simp [Bool.and_comm, Bool.or_comm]
  · have neq : R.edge s ≠ R.edge r := fun h => eq (R.edge.injective h)
    have ht : H.tail (R.edge s) = R.vertex u ↔
        if R.reversed s then u ≠ G.tail s else u = G.tail s :=
      ⟨fun h => (R.tail_test s u vs (hs eq)).mp h.symm, fun h => ((R.tail_test s u vs (hs eq)).mpr h).symm⟩
    simp only [meetsSide, neq, eq, ite_false, ht,
      R.toBoundedPatternReorientation.order_map _ _ _ _ vs ve vr,
      R.toBoundedPatternReorientation.order_map _ _ _ _ vs vr ve]
    cases R.reversed s <;> by_cases tailAt : u = G.tail s <;> simp [tailAt, eq_comm]

private theorem sideCount_map (P : Pattern G) (u a b r e s : Nat) (p q : Pt)
    (va : a < G.m) (vb : b < G.m) (vr : r < G.m) (ve : e < G.m) (vs : s < G.m)
    (vp : validPoint G p) (vq : validPoint G q) (hs : s ≠ r → G.isAt s u = true) :
    sideCounts (R.pattern P) (R.vertex u) (R.edge a) (R.edge b) (R.edge r) (R.edge e)
      (R.point e p) (R.point e q) (R.edge s) =
      if R.reversed e then sideCounts P u a b r e q p s else sideCounts P u a b r e p q s := by
  simp only [sideCounts, R.independent e s ve vs, R.meetsSide_map P u a b r e s va vb vr ve vs hs,
    R.between_map P e s p q ve vs vp vq]
  cases R.reversed e <;> rfl

theorem t_map (P : Pattern G) (u a b r : Nat)
    (source : IsTriangle G u a b r) (holds : T P u a b r) :
    T (R.pattern P) (R.vertex u) (R.edge a) (R.edge b) (R.edge r) := by
  obtain ⟨c, holds⟩ := holds
  refine ⟨R.colouring c, ?_⟩
  intro e p q he ha hb hr hp hq hlt
  obtain ⟨e, rfl⟩ := R.edge.surjective e
  obtain ⟨p, rfl⟩ := R.point_surjective e p
  obtain ⟨q, rfl⟩ := R.point_surjective e q
  have valid := (R.valid e).mp he
  rw [R.isPt_map u a b r e p valid] at hp
  rw [R.isPt_map u a b r e q valid] at hq
  have vp := valid_of_isPt u a b r e p hp
  have vq := valid_of_isPt u a b r e q hq
  rw [R.traversal_map P e p q valid vp vq] at hlt
  obtain ⟨va, vb, vr, _, ia, ib, _, _⟩ := source
  have neA : e ≠ a := fun h => ha (congrArg R.edge h)
  have neB : e ≠ b := fun h => hb (congrArg R.edge h)
  have neR : e ≠ r := fun h => hr (congrArg R.edge h)
  rw [R.colour_at_map c e p valid, R.colour_at_map c e q valid,
    R.sideCount_map P u a b r e a p q va vb vr valid va vp vq (fun _ => ia),
    R.sideCount_map P u a b r e b p q va vb vr valid vb vp vq (fun _ => ib),
    R.sideCount_map P u a b r e r p q va vb vr valid vr vp vq (fun h => (h rfl).elim)]
  cases rev : R.reversed e
  · exact holds e p q valid neA neB neR hp hq (by simpa [rev] using hlt)
  · have swapped := holds e q p valid neA neB neR hq hp (by simpa [rev] using hlt)
    change (c.at G e p != c.at G e q) = _
    rw [show (c.at G e p != c.at G e q) = (c.at G e q != c.at G e p) by
      cases c.at G e p <;> cases c.at G e q <;> rfl]
    exact swapped

theorem satisfies_map (P : Pattern G) (holds : Satisfies P)
    (rotations : R.RotationTriples) (corners : ∀ r, r < G.m → R.Corners r) : Satisfies (R.pattern P) := by
  constructor
  · intro r hr
    obtain ⟨r, rfl⟩ := R.edge.surjective r
    have valid := (R.valid r).mp hr
    exact R.k1_map P r valid (holds.k1 r valid) (corners r valid) rotations
  · intro r hr
    obtain ⟨r, rfl⟩ := R.edge.surjective r
    have valid := (R.valid r).mp hr
    exact R.k2_map P r valid (holds.k2 r valid) (corners r valid)
  · intro u a b r h
    obtain ⟨u, rfl⟩ := R.vertex.surjective u
    obtain ⟨a, rfl⟩ := R.edge.surjective a
    obtain ⟨b, rfl⟩ := R.edge.surjective b
    obtain ⟨r, rfl⟩ := R.edge.surjective r
    obtain ⟨vaH, vbH, vrH, ne, ia, ib, ra, rb⟩ := h
    have va := (R.valid a).mp vaH
    have vb := (R.valid b).mp vbH
    have vr := (R.valid r).mp vrH
    rw [R.isAt a u va] at ia
    rw [R.isAt b u vb] at ib
    rw [R.independent r a vr va] at ra
    rw [R.independent r b vr vb] at rb
    have tri : IsTriangle G u a b r := ⟨va, vb, vr, fun h => ne (congrArg R.edge h), ia, ib, ra, rb⟩
    exact R.t_map P u a b r tri (holds.t u a b r tri)

#print axioms satisfies_map

end BoundedGraphReorientation
end Thrackle
