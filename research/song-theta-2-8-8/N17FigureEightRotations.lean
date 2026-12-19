import FigureEightCutParity

namespace Thrackle

def wedgeWithRotation (p q rotation : Nat) : Inst :=
  let (n, edges, rotations) := figureEight p q
  { n, edges, rot := rotations[rotation]! }

private def leftVertices (p i : Nat) := (i + 1) % p

private def rightVertices (p q i : Nat) :=
  let j := i % q
  if j = 0 then 0 else p + j - 1

private abbrev isPath (G : Inst) (r inner : Nat) (v e : Nat → Nat) : Prop :=
  (∀ i < inner + 2, e i < G.m ∧ e i ≠ r ∧ G.tail (e i) = v i ∧ G.head (e i) = v (i + 1)) ∧
  (∀ i < inner + 1, e i ≠ e (i + 1)) ∧
  (∀ i < inner + 1, v (i + 1) ≠ G.tail r ∧ v (i + 1) ≠ G.head r)

private def rank (G : Inst) (r e : Nat) : Nat := (G.ccwFrom (G.tail r) r).idxOf e

private abbrev orderedAtCut (G : Inst) (r a b : Nat) : Prop :=
  G.touches r a = true → G.touches r b = true →
    rank G r a ≠ rank G r b ∧ G.commonEnd r b = G.tail r

private abbrev wedgeChecks (p q rotation : Nat) : Prop :=
  let G := wedgeWithRotation p q rotation
  let A (i : Nat) := i + 1
  let B (j : Nat) := p + j
  let a := p - 3
  let b := q - 2
  0 < G.m ∧
  isPath G 0 a (leftVertices p) A ∧
  isPath G 0 b (rightVertices p q) B ∧
  (∀ i < a + 1, ∀ j < b + 1, leftVertices p (i + 1) ≠ rightVertices p q (j + 1)) ∧
  (∀ i < a + 1, ∀ j < b + 2, orderedAtCut G 0 (A (i + 1)) (B j)) ∧
  (∀ i < a + 1, ∀ j < b + 2, A (i + 1) ≠ B j) ∧
  G.touches 0 (A 0) = true ∧ G.touches 0 (A (a + 1)) = true ∧
  G.touches 0 (B 0) = true ∧ G.touches 0 (B (b + 1)) = true ∧
  G.commonEnd 0 (A 0) ≠ G.tail 0 ∧ G.commonEnd 0 (A (a + 1)) = G.tail 0 ∧
  G.commonEnd 0 (B 0) = G.tail 0 ∧ G.commonEnd 0 (B (b + 1)) = G.tail 0 ∧
  (∀ i < a + 2, G.tail (A i) ≠ G.head (A i)) ∧
  (∀ j < b + 2, G.tail (B j) ≠ G.head (B j)) ∧
  (∀ i < a + 2, ∀ j < b + 2,
    G.indep (A i) (B j) = true ↔ i ≠ a + 1 ∨ (j ≠ 0 ∧ j ≠ b + 1)) ∧
  ¬ (((a : Int) + 3) * ((b : Int) + 2) ≡
    boundaryBit (decide (rank G 0 (B 0) < rank G 0 (A (a + 1)))) +
      boundaryBit (decide (rank G 0 (B (b + 1)) < rank G 0 (A (a + 1)))) [ZMOD 2])

private theorem corner_requires_touch (pattern : Pattern G) (r e v : Nat)
    (atCorner : place pattern r e v = .cornerX ∨ place pattern r e v = .cornerY) :
    G.touches r e = true := by
  cases he : G.touches r e
  · simp [place, he] at atCorner
    split at atCorner <;> simp_all
  · rfl

private theorem reverse_of_ordered (pattern : Pattern G) (r a b x y : Nat)
    (ra : r ≠ a) (rb : r ≠ b) (ab : a ≠ b) (order : orderedAtCut G r a b) :
    precedes pattern r b y a x = !precedes pattern r a x b y := by
  apply cut_precedes_reverse pattern r a b x y ra rb ab
  · intro xCorner yCorner
    exact (order (corner_requires_touch pattern r a x (Or.inl xCorner))
      (corner_requires_touch pattern r b y (Or.inl yCorner))).1
  · intro xCorner yCorner
    have ta := corner_requires_touch pattern r a x (Or.inr xCorner)
    have tb := corner_requires_touch pattern r b y (Or.inr yCorner)
    have sameCorner := (order ta tb).2
    simp [place, tb, sameCorner] at yCorner

private theorem wedge_excluded_of_checks (p q rotation : Nat) (input : wedgeChecks p q rotation)
    (pattern : Pattern (wedgeWithRotation p q rotation)) : ¬ Satisfies pattern := by
  intro holds
  dsimp only [wedgeChecks] at input
  rcases input with ⟨cut, ha, hb, separate, ordered, disjointEdges,
    touchA0, touchA1, touchB0, touchB1, endA0, endA1, endB0, endB1,
    loopA, loopB, indep, wrong⟩
  let G := wedgeWithRotation p q rotation
  let A : CutPath G 0 := ⟨p - 3, leftVertices p, fun i => i + 1, ha.1, ha.2.1, ha.2.2⟩
  let B : CutPath G 0 := ⟨q - 2, rightVertices p q, fun j => p + j, hb.1, hb.2.1, hb.2.2⟩
  have reducedA : A.inner = p - 3 := rfl
  have reducedB : B.inner = q - 2 := rfl
  have beforeIn i (hi : i < A.inner + 1) j (hj : j < B.inner + 1) :
      precedes pattern 0 (B.edge j) (B.vertex (j + 1)) (A.edge (i + 1)) (A.vertex (i + 1)) =
        !precedes pattern 0 (A.edge (i + 1)) (A.vertex (i + 1)) (B.edge j) (B.vertex (j + 1)) := by
    have a := A.valid (i + 1) (by omega)
    have b := B.valid j (by omega)
    exact reverse_of_ordered pattern 0 _ _ _ _ a.2.1.symm b.2.1.symm
      (disjointEdges i hi j (by omega)) (ordered i hi j (by omega))
  have beforeOut i (hi : i < A.inner + 1) j (hj : j < B.inner + 1) :
      precedes pattern 0 (B.edge (j + 1)) (B.vertex (j + 1)) (A.edge (i + 1)) (A.vertex (i + 1)) =
        !precedes pattern 0 (A.edge (i + 1)) (A.vertex (i + 1)) (B.edge (j + 1)) (B.vertex (j + 1)) := by
    have a := A.valid (i + 1) (by omega)
    have b := B.valid (j + 1) (by omega)
    exact reverse_of_ordered pattern 0 _ _ _ _ a.2.1.symm b.2.1.symm
      (disjointEdges i hi (j + 1) (by omega)) (ordered i hi (j + 1) (by omega))
  have cornerA0 : place pattern 0 (A.incoming 0).1 (A.incoming 0).2 = .cornerY := by
    simp [place, CutPath.incoming, A, touchA0, endA0]
  have cornerA1 : place pattern 0 (A.outgoing (A.inner + 1)).1 (A.outgoing (A.inner + 1)).2 = .cornerX := by
    simp [place, CutPath.outgoing, A, touchA1, endA1]
  have cornerB0 : place pattern 0 (B.incoming 0).1 (B.incoming 0).2 = .cornerX := by
    change place pattern 0 (p + 0) _ = .cornerX
    simp only [place, ite_eq_left touchB0, ite_eq_left endB0]
  have cornerB1 : place pattern 0 (B.outgoing (B.inner + 1)).1 (B.outgoing (B.inner + 1)).2 = .cornerX := by
    simp [place, CutPath.outgoing, B, touchB1, endB1]
  have result := CutPath.figure_eight_rotation_parity A B pattern (holds.k2 0 cut)
    separate beforeIn beforeOut touchA0 touchA1 touchB0 touchB1 cornerA0 cornerA1 cornerB0 cornerB1
    (fun i hi j hj => disjointEdges i (by omega) (j + 1) (by omega)) loopA loopB indep
  simp only [cutComparison, precedes, cornerA1, cornerB0, cornerB1, Place.item, Nat.lt_irrefl] at result
  apply wrong
  exact result

private def forbiddenRotations : List (Nat × Nat × Nat) :=
  [(3, 15, 0), (5, 13, 0), (6, 12, 1), (7, 11, 0), (8, 10, 1), (9, 9, 0)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem n17_checks (p q rotation : Nat) (entry : (p, q, rotation) ∈ forbiddenRotations) :
    wedgeChecks p q rotation := by
  simp only [forbiddenRotations, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at entry
  rcases entry with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    (simp only [wedgeChecks, isPath, orderedAtCut]; repeat' apply And.intro) <;> decide +kernel

private def rows : List (String × Inst) :=
  forbiddenRotations.map fun (p, q, rotation) =>
    (s!"wedge_{p}_{q}_rot{rotation}", wedgeWithRotation p q rotation)

def n17ForbiddenWedgeRotations : List (String × Inst) :=
  let names := rows.map Prod.fst
  (instances 17).filter fun row => names.contains row.1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem n17_forbidden_wedge_rotations_rows : n17ForbiddenWedgeRotations = rows := by
  with_unfolding_all rfl

theorem n17_forbidden_wedge_rotations_count : n17ForbiddenWedgeRotations.length = 6 := by
  rw [n17_forbidden_wedge_rotations_rows]
  rfl

theorem n17_forbidden_wedge_rotations_excluded (row : String × Inst)
    (h : row ∈ n17ForbiddenWedgeRotations) (pattern : Pattern row.2) : ¬ Satisfies pattern := by
  rw [n17_forbidden_wedge_rotations_rows] at h
  obtain ⟨⟨p, q, rotation⟩, entry, rfl⟩ := List.mem_map.mp h
  exact wedge_excluded_of_checks p q rotation (n17_checks p q rotation entry) pattern

end Thrackle

#print axioms Thrackle.n17_forbidden_wedge_rotations_excluded
#print axioms Thrackle.n17_forbidden_wedge_rotations_count
