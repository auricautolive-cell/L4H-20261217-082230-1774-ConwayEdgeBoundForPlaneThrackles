import CutBoundaryRotation
import PatternReorientation
import Mathlib.Tactic.Ring

namespace Thrackle

namespace PatternReorientation

variable {G H : Inst} (R : PatternReorientation G H)

private theorem touching_ends (J : Inst) (r e : Nat) :
    J.touches r e = (J.isAt r (J.tail e) || J.isAt r (J.head e)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Inst.touches, Inst.isAt, Bool.or_eq_true, beq_iff_eq, or_assoc]
  simp only [eq_comm (a := J.tail e), eq_comm (a := J.head e)]

theorem independent_away (J : Inst) (r e : Nat)
    (away : J.touches r e = false) : J.indep e r = true := by
  have distinct : e ≠ r := by
    intro eq
    subst e
    simp [Inst.touches] at away
  rw [touching_ends, Bool.or_eq_false_iff] at away
  simp [Inst.indep, distinct, away.1, away.2]

private theorem common_end (J : Inst) (r e : Nat) :
    J.commonEnd r e = if J.isAt r (J.tail e) then J.tail e else J.head e := by
  have order : (J.tail e == J.tail r || J.tail e == J.head r) =
      J.isAt r (J.tail e) := by
    apply Bool.eq_iff_iff.mpr
    simp [Inst.isAt, eq_comm (a := J.tail e)]
  simp only [Inst.commonEnd, order]

/-- A leg uses the endpoint of an edge that is in the cut interior. -/
def LegAt (G : Inst) (r e z : Nat) : Prop :=
  G.isAt e z = true ∧ z ≠ G.tail r ∧ z ≠ G.head r

private theorem head_iff_not_tail (e z : Nat)
    (atEdge : G.isAt e z = true) (distinct : G.tail e ≠ G.head e) :
    z = G.head e ↔ z ≠ G.tail e := by
  have ends : G.tail e = z ∨ G.head e = z := by simpa [Inst.isAt] using atEdge
  rcases ends with rfl | rfl
  · simp [distinct]
  · simp [distinct.symm]

theorem tail_test (e z : Nat) (atEdge : G.isAt e z = true) :
    R.vertex z = H.tail (R.edge e) ↔
      if R.reversed e then z ≠ G.tail e else z = G.tail e := by
  cases flip : R.reversed e
  · simp [R.tail, flip, R.vertex.injective.eq_iff]
  · simpa [R.tail, flip, R.vertex.injective.eq_iff] using
      head_iff_not_tail e z atEdge (R.nonloop e flip)

private theorem common_end_map (r e z : Nat) (leg : LegAt G r e z)
    (touch : G.touches r e = true) :
    H.commonEnd (R.edge r) (R.edge e) = R.vertex (G.commonEnd r e) := by
  have ends : G.tail e = z ∨ G.head e = z := by simpa [Inst.isAt] using leg.1
  have avoid : G.isAt r z = false := by
    simp [Inst.isAt, leg.2.1.symm, leg.2.2.symm]
  have one : (G.isAt r (G.tail e) || G.isAt r (G.head e)) = true :=
    (touching_ends G r e).symm.trans touch
  rw [common_end, common_end]
  cases rev : R.reversed e
  · simp only [R.tail, R.head, rev, Bool.false_eq_true, ite_false, R.isAt]
    split <;> rfl
  · rcases ends with tail | head
    · have atTail : G.isAt r (G.tail e) = false := tail ▸ avoid
      have atHead : G.isAt r (G.head e) = true := by simpa [atTail] using one
      simp [R.tail, rev, R.isAt, atHead, atTail]
    · have atHead : G.isAt r (G.head e) = false := head ▸ avoid
      have atTail : G.isAt r (G.tail e) = true := by simpa [atHead] using one
      simp [R.tail, R.head, rev, R.isAt, atHead, atTail]

theorem legAt_map (r e z : Nat) (leg : LegAt G r e z) :
    LegAt H (R.edge r) (R.edge e) (R.vertex z) := by
  refine ⟨(R.isAt e z).trans leg.1, ?_, ?_⟩
  · rw [R.tail]
    split
    · exact fun h => leg.2.2 (R.vertex.injective h)
    · exact fun h => leg.2.1 (R.vertex.injective h)
  · rw [R.head]
    split
    · exact fun h => leg.2.1 (R.vertex.injective h)
    · exact fun h => leg.2.2 (R.vertex.injective h)

theorem place_map (P : Pattern G) (r e z : Nat) (leg : LegAt G r e z) :
    place (R.pattern P) (R.edge r) (R.edge e) (R.vertex z) =
      if R.reversed r then (place P r e z).reverseCut else place P r e z := by
  by_cases contact : G.touches r e = true
  · have common := R.common_end_map r e z leg contact
    have atEnd : G.commonEnd r e = G.tail r ∨ G.commonEnd r e = G.head r := by
      unfold Inst.touches at contact
      unfold Inst.commonEnd
      simp only [Bool.or_eq_true, beq_iff_eq] at contact ⊢
      split <;> tauto
    cases flip : R.reversed r
    · simp [place, R.touches, contact, common, R.tail, flip, R.vertex.injective.eq_iff]
    · have different := R.nonloop r flip
      rcases atEnd with ht | hh
      · simp [place, R.touches, contact, common, R.tail, flip, R.vertex.injective.eq_iff,
          ht, different, Place.reverseCut]
      · simp [place, R.touches, contact, common, R.tail, flip,
          hh, different.symm, Place.reverseCut]
  · have away := Bool.eq_false_iff.mpr contact
    have crosses := independent_away G r e away
    simp only [place, R.touches, away, Bool.false_eq_true, ite_false, R.tail_test e z leg.1, pattern_sign]
    rcases P.sgn_val e r crosses with sign | sign
    all_goals
      cases re : R.reversed e <;> cases rr : R.reversed r <;>
        by_cases tailAt : z = G.tail e <;>
        simp [orientationSign, re, rr, sign, tailAt, Place.reverseCut]

/-- Rotation comparison at an endpoint of a cut. This is the datum a
concrete relabeling must supply for each valid cut edge. -/
def Corners (r : Nat) : Prop :=
  ∀ v, G.isAt r v = true → ∀ e,
    (H.ccwFrom (R.vertex v) (R.edge r)).idxOf (R.edge e) = (G.ccwFrom v r).idxOf e

private theorem within_place_map (P : Pattern G) (r a b : Nat) (s : Place)
    (corners : R.Corners r) :
    samePlaceOrder (R.pattern P) (R.edge r) (R.edge a) (R.edge b)
      (if R.reversed r then s.reverseCut else s) = samePlaceOrder P r a b s := by
  have ht : G.isAt r (G.tail r) = true := by simp [Inst.isAt]
  have hh : G.isAt r (G.head r) = true := by simp [Inst.isAt]
  cases flip : R.reversed r <;> cases s <;>
    simp [samePlaceOrder, Place.reverseCut, flip, R.tail, R.head, R.pattern_order,
      corners _ ht, corners _ hh]

private def mapLeg (R : PatternReorientation G H) (a : Nat × Nat) : Nat × Nat :=
  (R.edge a.1, R.vertex a.2)

theorem inside_map (P : Pattern G) (r : Nat) (a b x : Nat × Nat)
    (ha : LegAt G r a.1 a.2) (hb : LegAt G r b.1 b.2) (hx : LegAt G r x.1 x.2)
    (corners : R.Corners r) :
    inside (R.pattern P) (R.edge r) (R.mapLeg a) (R.mapLeg b) (R.mapLeg x) =
      inside P r a b x := by
  apply inside_transport P (R.pattern P) r (R.edge r) (R.reversed r) a b x
  · exact R.place_map P r _ _ ha
  · exact R.place_map P r _ _ hb
  · exact R.place_map P r _ _ hx
  · intro _
    change samePlaceOrder (R.pattern P) (R.edge r) (R.edge a.1) (R.edge b.1) _ = _
    rw [show place (R.pattern P) (R.edge r) (R.mapLeg a).1 (R.mapLeg a).2 = _ from R.place_map P r _ _ ha]
    exact R.within_place_map P r a.1 b.1 _ corners
  · intro _
    change samePlaceOrder (R.pattern P) (R.edge r) (R.edge a.1) (R.edge x.1) _ = _
    rw [show place (R.pattern P) (R.edge r) (R.mapLeg a).1 (R.mapLeg a).2 = _ from R.place_map P r _ _ ha]
    exact R.within_place_map P r a.1 x.1 _ corners
  · intro _
    change samePlaceOrder (R.pattern P) (R.edge r) (R.edge x.1) (R.edge b.1) _ = _
    rw [show place (R.pattern P) (R.edge r) (R.mapLeg x).1 (R.mapLeg x).2 = _ from R.place_map P r _ _ hx]
    exact R.within_place_map P r x.1 b.1 _ corners

theorem meetsLeg_map (P : Pattern G) (r e z f : Nat) (atEdge : G.isAt e z = true) :
    meetsLeg (R.pattern P) (R.edge r) (R.edge e) (R.vertex z) (R.edge f) =
      meetsLeg P r e z f := by
  simp only [meetsLeg, R.touches, R.pattern_order, R.tail_test e z atEdge]
  cases R.reversed e <;> by_cases t : z = G.tail e <;> simp [t]

private theorem epsIn_map (e z : Nat) (atEdge : G.isAt e z = true) :
    epsIn H (R.edge e) (R.vertex z) = R.orientationSign e * epsIn G e z := by
  simp only [epsIn, R.tail_test e z atEdge]
  cases rev : R.reversed e <;> by_cases t : z = G.tail e <;> simp [orientationSign, rev, t]

private theorem epsOut_map (e z : Nat) (atEdge : G.isAt e z = true) :
    epsOut H (R.edge e) (R.vertex z) = R.orientationSign e * epsOut G e z := by
  simp only [epsOut, R.tail_test e z atEdge]
  cases rev : R.reversed e <;> by_cases t : z = G.tail e <;> simp [orientationSign, rev, t]

private theorem term_map (P : Pattern G) (r z w e f : Nat) (ε δ : Int)
    (he : G.isAt e z = true) (hf : G.isAt f w = true) :
    k2term (R.pattern P) (R.edge r) (R.vertex z) (R.vertex w)
      (R.edge e) (R.orientationSign e * ε) (R.edge f) (R.orientationSign f * δ) =
      k2term P r z w e ε f δ := by
  simp only [k2term, R.indep, R.meetsLeg_map P r e z f he, R.meetsLeg_map P r f w e hf,
    pattern_sign]
  split
  · cases re : R.reversed e <;> cases rf : R.reversed f <;> simp [orientationSign, re, rf]
  · rfl

private theorem away_map (r z : Nat) :
    (R.vertex z ≠ H.tail (R.edge r) ∧ R.vertex z ≠ H.head (R.edge r)) ↔
      (z ≠ G.tail r ∧ z ≠ G.head r) := by
  have away (J : Inst) (e v : Nat) :
      (v ≠ J.tail e ∧ v ≠ J.head e) ↔ J.isAt e v = false := by
    simp [Inst.isAt, ne_comm]
  rw [away, away, R.isAt]

/-- Rotation triples of the relabeled instance lift to the original
cyclic order and use edges incident at the common vertex. -/
def RotationTriples : Prop :=
  ∀ z a b c k : Nat,
    inOrder ((H.rotAt (R.vertex z)).drop k ++ (H.rotAt (R.vertex z)).take k)
      (R.edge a) (R.edge b) (R.edge c) = true →
    (∃ j, inOrder ((G.rotAt z).drop j ++ (G.rotAt z).take j) a b c = true) ∧
      G.isAt a z = true ∧ G.isAt b z = true ∧ G.isAt c z = true

theorem k1_map (P : Pattern G) (r : Nat) (holds : K1 P r)
    (corners : R.Corners r) (rotations : R.RotationTriples) : K1 (R.pattern P) (R.edge r) := by
  intro z a b c k zt zh ordered
  obtain ⟨z, rfl⟩ := R.vertex.surjective z
  obtain ⟨a, rfl⟩ := R.edge.surjective a
  obtain ⟨b, rfl⟩ := R.edge.surjective b
  obtain ⟨c, rfl⟩ := R.edge.surjective c
  obtain ⟨avoidTail, avoidHead⟩ := (R.away_map r z).mp ⟨zt, zh⟩
  obtain ⟨⟨j, sourceOrder⟩, ea, eb, ec⟩ := rotations z a b c k ordered
  have sourceInside := holds z a b c j avoidTail avoidHead sourceOrder
  have map := R.inside_map P r (a, z) (c, z) (b, z)
    ⟨ea, avoidTail, avoidHead⟩ ⟨ec, avoidTail, avoidHead⟩ ⟨eb, avoidTail, avoidHead⟩ corners
  exact map.trans sourceInside

theorem k2_map (P : Pattern G) (r : Nat) (holds : K2 P r) (corners : R.Corners r)
    (edgeBound : ∀ e, R.edge e < H.m ↔ e < G.m) : K2 (R.pattern P) (R.edge r) := by
  intro z w a b f g va vb vf vg zw zt zh wt wh ab fg za zb wf wg
  obtain ⟨z, rfl⟩ := R.vertex.surjective z
  obtain ⟨w, rfl⟩ := R.vertex.surjective w
  obtain ⟨a, rfl⟩ := R.edge.surjective a
  obtain ⟨b, rfl⟩ := R.edge.surjective b
  obtain ⟨f, rfl⟩ := R.edge.surjective f
  obtain ⟨g, rfl⟩ := R.edge.surjective g
  obtain ⟨zt', zh'⟩ := (R.away_map r z).mp ⟨zt, zh⟩
  obtain ⟨wt', wh'⟩ := (R.away_map r w).mp ⟨wt, wh⟩
  simp only [R.isAt] at za zb wf wg
  have h := holds z w a b f g ((edgeBound a).mp va) ((edgeBound b).mp vb)
    ((edgeBound f).mp vf) ((edgeBound g).mp vg) (fun eq => zw (congrArg R.vertex eq))
    zt' zh' wt' wh' (fun eq => ab (congrArg R.edge eq)) (fun eq => fg (congrArg R.edge eq))
    za zb wf wg
  have mapF := R.inside_map P r (a, z) (b, z) (f, w) ⟨za, zt', zh'⟩ ⟨zb, zt', zh'⟩ ⟨wf, wt', wh'⟩ corners
  have mapG := R.inside_map P r (a, z) (b, z) (g, w) ⟨za, zt', zh'⟩ ⟨zb, zt', zh'⟩ ⟨wg, wt', wh'⟩ corners
  simp only [mapLeg] at mapF mapG
  rw [R.epsIn_map a z za, R.epsOut_map b z zb, R.epsIn_map f w wf, R.epsOut_map g w wg,
    R.term_map P r z w a f _ _ za wf, R.term_map P r z w a g _ _ za wg,
    R.term_map P r z w b f _ _ zb wf, R.term_map P r z w b g _ _ zb wg, mapF, mapG]
  exact h

#print axioms k1_map
#print axioms k2_map

end PatternReorientation

end Thrackle
