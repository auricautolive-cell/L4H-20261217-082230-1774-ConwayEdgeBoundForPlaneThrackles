import CutReorientation
import BoundedPatternReorientation

namespace Thrackle

/-- The endpoints and directions of a relabeling are data on actual edges.
In particular the default endpoint of an invalid edge need not be fixed. -/
structure BoundedGraphReorientation (G H : Inst) extends BoundedPatternReorientation G H where
  vertex : Nat ≃ Nat
  tail : ∀ e, e < G.m → H.tail (edge e) = vertex (if reversed e then G.head e else G.tail e)
  head : ∀ e, e < G.m → H.head (edge e) = vertex (if reversed e then G.tail e else G.head e)
  nonloop : ∀ e, e < G.m → reversed e = true → G.tail e ≠ G.head e

namespace BoundedGraphReorientation

open PatternReorientation (LegAt independent_away)

variable {G H : Inst} (R : BoundedGraphReorientation G H)

abbrev pattern (P : Pattern G) : Pattern H :=
  R.toBoundedPatternReorientation.pattern P

theorem isAt (e z : Nat) (valid : e < G.m) :
    H.isAt (R.edge e) (R.vertex z) = G.isAt e z := by
  have eq (x : Nat) : (R.vertex x == R.vertex z) = (x == z) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    exact R.vertex.injective.eq_iff
  cases h : R.reversed e <;>
    simp [Inst.isAt, R.tail e valid, R.head e valid, h, eq, Bool.or_comm]

private theorem touching_ends (J : Inst) (r e : Nat) :
    J.touches r e = (J.isAt r (J.tail e) || J.isAt r (J.head e)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Inst.touches, Inst.isAt, Bool.or_eq_true, beq_iff_eq, or_assoc]
  simp only [eq_comm (a := J.tail e), eq_comm (a := J.head e)]

private theorem touches (r e : Nat) (vr : r < G.m) (ve : e < G.m) :
    H.touches (R.edge r) (R.edge e) = G.touches r e := by
  rw [touching_ends, touching_ends]
  cases h : R.reversed e <;>
    simp [R.tail e ve, R.head e ve, h, R.isAt r _ vr, Bool.or_comm]

private theorem common_end (J : Inst) (r e : Nat) :
    J.commonEnd r e = if J.isAt r (J.tail e) then J.tail e else J.head e := by
  have order : (J.tail e == J.tail r || J.tail e == J.head r) =
      J.isAt r (J.tail e) := by
    apply Bool.eq_iff_iff.mpr
    simp [Inst.isAt, eq_comm (a := J.tail e)]
  simp only [Inst.commonEnd, order]

private theorem head_iff_not_tail (e z : Nat)
    (atEdge : G.isAt e z = true) (distinct : G.tail e ≠ G.head e) :
    z = G.head e ↔ z ≠ G.tail e := by
  have ends : G.tail e = z ∨ G.head e = z := by simpa [Inst.isAt] using atEdge
  rcases ends with rfl | rfl
  · simp [distinct]
  · simp [distinct.symm]

theorem tail_test (e z : Nat) (valid : e < G.m) (atEdge : G.isAt e z = true) :
    R.vertex z = H.tail (R.edge e) ↔
      if R.reversed e then z ≠ G.tail e else z = G.tail e := by
  cases flip : R.reversed e
  · simp [R.tail e valid, flip, R.vertex.injective.eq_iff]
  · simpa [R.tail e valid, flip, R.vertex.injective.eq_iff] using
      head_iff_not_tail e z atEdge (R.nonloop e valid flip)

private theorem common_end_map (r e z : Nat) (vr : r < G.m) (ve : e < G.m) (leg : LegAt G r e z)
    (touch : G.touches r e = true) :
    H.commonEnd (R.edge r) (R.edge e) = R.vertex (G.commonEnd r e) := by
  have ends : G.tail e = z ∨ G.head e = z := by simpa [Inst.isAt] using leg.1
  have avoid : G.isAt r z = false := by
    simp [Inst.isAt, leg.2.1.symm, leg.2.2.symm]
  have one : (G.isAt r (G.tail e) || G.isAt r (G.head e)) = true :=
    (touching_ends G r e).symm.trans touch
  rw [common_end, common_end]
  cases rev : R.reversed e
  · simp only [R.tail e ve, R.head e ve, rev, Bool.false_eq_true, ite_false, R.isAt r _ vr]
    split <;> rfl
  · rcases ends with tail | head
    · have atTail : G.isAt r (G.tail e) = false := tail ▸ avoid
      have atHead : G.isAt r (G.head e) = true := by simpa [atTail] using one
      simp [R.tail e ve, rev, R.isAt r _ vr, atHead, atTail]
    · have atHead : G.isAt r (G.head e) = false := head ▸ avoid
      have atTail : G.isAt r (G.tail e) = true := by simpa [atHead] using one
      simp [R.tail e ve, R.head e ve, rev, R.isAt r _ vr, atHead, atTail]

theorem place_map (P : Pattern G) (r e z : Nat) (vr : r < G.m) (ve : e < G.m)
    (leg : LegAt G r e z) :
    place (R.pattern P) (R.edge r) (R.edge e) (R.vertex z) =
      if R.reversed r then (place P r e z).reverseCut else place P r e z := by
  by_cases contact : G.touches r e = true
  · have common := R.common_end_map r e z vr ve leg contact
    have atEnd : G.commonEnd r e = G.tail r ∨ G.commonEnd r e = G.head r := by
      unfold Inst.touches at contact
      unfold Inst.commonEnd
      simp only [Bool.or_eq_true, beq_iff_eq] at contact ⊢
      split <;> tauto
    cases flip : R.reversed r
    · simp [place, R.touches r e vr ve, contact, common, R.tail r vr, flip, R.vertex.injective.eq_iff]
    · have different := R.nonloop r vr flip
      rcases atEnd with ht | hh
      · simp [place, R.touches r e vr ve, contact, common, R.tail r vr, flip, R.vertex.injective.eq_iff,
          ht, different, Place.reverseCut]
      · simp [place, R.touches r e vr ve, contact, common, R.tail r vr, flip, hh, different.symm, Place.reverseCut]
  · have away := Bool.eq_false_iff.mpr contact
    have crosses := independent_away G r e away
    simp only [place, R.touches r e vr ve, away, Bool.false_eq_true, ite_false, R.tail_test e z ve leg.1,
      R.toBoundedPatternReorientation.sign_map P e r ve vr]
    rcases P.sgn_val e r crosses with sign | sign
    all_goals
      cases R.reversed e <;> cases R.reversed r <;>
        by_cases tailAt : z = G.tail e <;> simp [sign, tailAt, Place.reverseCut]

def Corners (r : Nat) : Prop :=
  ∀ v, G.isAt r v = true → ∀ e,
    (H.ccwFrom (R.vertex v) (R.edge r)).idxOf (R.edge e) = (G.ccwFrom v r).idxOf e

private theorem within_place_map (P : Pattern G) (r a b : Nat) (s : Place)
    (vr : r < G.m) (va : a < G.m) (vb : b < G.m) (corners : R.Corners r) :
    samePlaceOrder (R.pattern P) (R.edge r) (R.edge a) (R.edge b)
      (if R.reversed r then s.reverseCut else s) = samePlaceOrder P r a b s := by
  have ht : G.isAt r (G.tail r) = true := by simp [Inst.isAt]
  have hh : G.isAt r (G.head r) = true := by simp [Inst.isAt]
  cases flip : R.reversed r <;> cases s <;>
    simp [samePlaceOrder, Place.reverseCut, flip, R.tail r vr, R.head r vr,
      R.toBoundedPatternReorientation.order_map _ _ _ _ vr va vb,
      R.toBoundedPatternReorientation.order_map _ _ _ _ vr vb va, corners _ ht, corners _ hh]

private def mapLeg (R : BoundedGraphReorientation G H) (a : Nat × Nat) : Nat × Nat :=
  (R.edge a.1, R.vertex a.2)

theorem inside_map (P : Pattern G) (r : Nat) (a b x : Nat × Nat)
    (vr : r < G.m) (va : a.1 < G.m) (vb : b.1 < G.m) (vx : x.1 < G.m)
    (ha : LegAt G r a.1 a.2) (hb : LegAt G r b.1 b.2) (hx : LegAt G r x.1 x.2) (corners : R.Corners r) :
    inside (R.pattern P) (R.edge r) (R.mapLeg a) (R.mapLeg b) (R.mapLeg x) = inside P r a b x := by
  have aPlace : place (R.pattern P) (R.edge r) (R.mapLeg a).1 (R.mapLeg a).2 = _ :=
    R.place_map P r _ _ vr va ha
  have bPlace : place (R.pattern P) (R.edge r) (R.mapLeg b).1 (R.mapLeg b).2 = _ :=
    R.place_map P r _ _ vr vb hb
  have xPlace : place (R.pattern P) (R.edge r) (R.mapLeg x).1 (R.mapLeg x).2 = _ :=
    R.place_map P r _ _ vr vx hx
  apply inside_transport P (R.pattern P) r (R.edge r) (R.reversed r) a b x _ _ _ aPlace bPlace xPlace
  · intro _
    rw [aPlace]
    exact R.within_place_map P r a.1 b.1 _ vr va vb corners
  · intro _
    rw [aPlace]
    exact R.within_place_map P r a.1 x.1 _ vr va vx corners
  · intro _
    rw [xPlace]
    exact R.within_place_map P r x.1 b.1 _ vr vx vb corners

theorem meetsLeg_map (P : Pattern G) (r e z f : Nat)
    (vr : r < G.m) (ve : e < G.m) (vf : f < G.m) (atEdge : G.isAt e z = true) :
    meetsLeg (R.pattern P) (R.edge r) (R.edge e) (R.vertex z) (R.edge f) = meetsLeg P r e z f := by
  simp only [meetsLeg, R.touches r e vr ve, R.tail_test e z ve atEdge,
    R.toBoundedPatternReorientation.order_map P e f r ve vf vr,
    R.toBoundedPatternReorientation.order_map P e r f ve vr vf]
  cases R.reversed e <;> by_cases t : z = G.tail e <;> simp [t]

private def orientationSign (R : BoundedGraphReorientation G H) (e : Nat) : Int :=
  if R.reversed e then -1 else 1

private theorem epsIn_map (e z : Nat) (ve : e < G.m) (atEdge : G.isAt e z = true) :
    epsIn H (R.edge e) (R.vertex z) = R.orientationSign e * epsIn G e z := by
  simp only [epsIn, R.tail_test e z ve atEdge]
  cases rev : R.reversed e <;> by_cases t : z = G.tail e <;> simp [orientationSign, rev, t]

private theorem epsOut_map (e z : Nat) (ve : e < G.m) (atEdge : G.isAt e z = true) :
    epsOut H (R.edge e) (R.vertex z) = R.orientationSign e * epsOut G e z := by
  simp only [epsOut, R.tail_test e z ve atEdge]
  cases rev : R.reversed e <;> by_cases t : z = G.tail e <;> simp [orientationSign, rev, t]

private theorem term_map (P : Pattern G) (r z w e f : Nat) (ε δ : Int)
    (vr : r < G.m) (ve : e < G.m) (vf : f < G.m) (he : G.isAt e z = true) (hf : G.isAt f w = true) :
    k2term (R.pattern P) (R.edge r) (R.vertex z) (R.vertex w)
      (R.edge e) (R.orientationSign e * ε) (R.edge f) (R.orientationSign f * δ) =
      k2term P r z w e ε f δ := by
  simp only [k2term, R.independent e f ve vf, R.meetsLeg_map P r e z f vr ve vf he,
    R.meetsLeg_map P r f w e vr vf ve hf, R.toBoundedPatternReorientation.sign_map P e f ve vf]
  split
  · cases re : R.reversed e <;> cases rf : R.reversed f <;> simp [orientationSign, re, rf]
  · rfl

private theorem away_map (r z : Nat) (vr : r < G.m) :
    (R.vertex z ≠ H.tail (R.edge r) ∧ R.vertex z ≠ H.head (R.edge r)) ↔
      (z ≠ G.tail r ∧ z ≠ G.head r) := by
  have away (J : Inst) (e v : Nat) :
      (v ≠ J.tail e ∧ v ≠ J.head e) ↔ J.isAt e v = false := by
    simp [Inst.isAt, ne_comm]
  rw [away, away, R.isAt r z vr]

def RotationTriples : Prop :=
  ∀ z a b c k : Nat,
    inOrder ((H.rotAt (R.vertex z)).drop k ++ (H.rotAt (R.vertex z)).take k)
      (R.edge a) (R.edge b) (R.edge c) = true →
    (∃ j, inOrder ((G.rotAt z).drop j ++ (G.rotAt z).take j) a b c = true) ∧
      a < G.m ∧ b < G.m ∧ c < G.m ∧
      G.isAt a z = true ∧ G.isAt b z = true ∧ G.isAt c z = true

theorem k1_map (P : Pattern G) (r : Nat) (vr : r < G.m) (holds : K1 P r)
    (corners : R.Corners r) (rotations : R.RotationTriples) : K1 (R.pattern P) (R.edge r) := by
  intro z a b c k zt zh ordered
  obtain ⟨z, rfl⟩ := R.vertex.surjective z
  obtain ⟨a, rfl⟩ := R.edge.surjective a
  obtain ⟨b, rfl⟩ := R.edge.surjective b
  obtain ⟨c, rfl⟩ := R.edge.surjective c
  obtain ⟨zt, zh⟩ := (R.away_map r z vr).mp ⟨zt, zh⟩
  obtain ⟨⟨j, sourceOrder⟩, va, vb, vc, ea, eb, ec⟩ := rotations z a b c k ordered
  have sourceInside := holds z a b c j zt zh sourceOrder
  have map := R.inside_map P r (a, z) (c, z) (b, z) vr va vc vb
    ⟨ea, zt, zh⟩ ⟨ec, zt, zh⟩ ⟨eb, zt, zh⟩ corners
  exact map.trans sourceInside

theorem k2_map (P : Pattern G) (r : Nat) (vr : r < G.m) (holds : K2 P r)
    (corners : R.Corners r) : K2 (R.pattern P) (R.edge r) := by
  intro z w a b f g va vb vf vg zw zt zh wt wh ab fg za zb wf wg
  obtain ⟨z, rfl⟩ := R.vertex.surjective z
  obtain ⟨w, rfl⟩ := R.vertex.surjective w
  obtain ⟨a, rfl⟩ := R.edge.surjective a
  obtain ⟨b, rfl⟩ := R.edge.surjective b
  obtain ⟨f, rfl⟩ := R.edge.surjective f
  obtain ⟨g, rfl⟩ := R.edge.surjective g
  have va := (R.valid a).mp va
  have vb := (R.valid b).mp vb
  have vf := (R.valid f).mp vf
  have vg := (R.valid g).mp vg
  obtain ⟨zt', zh'⟩ := (R.away_map r z vr).mp ⟨zt, zh⟩
  obtain ⟨wt', wh'⟩ := (R.away_map r w vr).mp ⟨wt, wh⟩
  rw [R.isAt a z va] at za
  rw [R.isAt b z vb] at zb
  rw [R.isAt f w vf] at wf
  rw [R.isAt g w vg] at wg
  have h := holds z w a b f g va vb vf vg (fun eq => zw (congrArg R.vertex eq))
    zt' zh' wt' wh' (fun eq => ab (congrArg R.edge eq)) (fun eq => fg (congrArg R.edge eq)) za zb wf wg
  have mapF := R.inside_map P r (a, z) (b, z) (f, w) vr va vb vf
    ⟨za, zt', zh'⟩ ⟨zb, zt', zh'⟩ ⟨wf, wt', wh'⟩ corners
  have mapG := R.inside_map P r (a, z) (b, z) (g, w) vr va vb vg
    ⟨za, zt', zh'⟩ ⟨zb, zt', zh'⟩ ⟨wg, wt', wh'⟩ corners
  simp only [mapLeg] at mapF mapG
  rw [R.epsIn_map a z va za, R.epsOut_map b z vb zb, R.epsIn_map f w vf wf, R.epsOut_map g w vg wg,
    R.term_map P r z w a f _ _ vr va vf za wf, R.term_map P r z w a g _ _ vr va vg za wg,
    R.term_map P r z w b f _ _ vr vb vf zb wf, R.term_map P r z w b g _ _ vr vb vg zb wg, mapF, mapG]
  exact h

#print axioms k1_map
#print axioms k2_map

end BoundedGraphReorientation
end Thrackle
