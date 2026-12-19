import ThetaCutParity

namespace Thrackle

def thetaWithRotation (a b c rotation : Nat) : Inst :=
  let (n, edges, rotations) := theta a b c
  { n, edges, rot := rotations[rotation]! }

private def vertices (base len index : Nat) : Nat :=
  if index = 0 then 0 else if index = len then 1 else base + index

private abbrev pathChecks (G : Inst) (inner : Nat) (v e : Nat → Nat) : Prop :=
  (∀ i < inner + 2, e i < G.m ∧ e i ≠ 0 ∧ G.tail (e i) = v i ∧ G.head (e i) = v (i + 1)) ∧
  (∀ i < inner + 1, e i ≠ e (i + 1)) ∧
  (∀ i < inner + 1, v (i + 1) ≠ G.tail 0 ∧ v (i + 1) ≠ G.head 0)

private def cornerIndex (G : Inst) (v e : Nat) := (G.ccwFrom v 0).idxOf e

private abbrev ordered (G : Inst) (a b : Nat) : Prop :=
  ((G.touches 0 a = true ∧ G.touches 0 b = true ∧
    G.commonEnd 0 a = G.tail 0 ∧ G.commonEnd 0 b = G.tail 0) →
      cornerIndex G (G.tail 0) a ≠ cornerIndex G (G.tail 0) b) ∧
  ((G.touches 0 a = true ∧ G.touches 0 b = true ∧
    G.commonEnd 0 a ≠ G.tail 0 ∧ G.commonEnd 0 b ≠ G.tail 0) →
      cornerIndex G (G.head 0) a ≠ cornerIndex G (G.head 0) b)

private abbrev thetaChecks (b c rotation : Nat) : Prop :=
  let G := thetaWithRotation 1 b c rotation
  let A (i : Nat) := i + 1
  let B (j : Nat) := 1 + b + j
  let a := b - 2
  let d := c - 2
  0 < G.m ∧
  pathChecks G a (vertices 1 b) A ∧
  pathChecks G d (vertices b c) B ∧
  (∀ i < a + 1, ∀ j < d + 1, vertices 1 b (i + 1) ≠ vertices b c (j + 1)) ∧
  (∀ i < a + 1, ∀ j < d + 2, ordered G (A (i + 1)) (B j)) ∧
  (∀ i < a + 1, ∀ j < d + 2, A (i + 1) ≠ B j) ∧
  G.touches 0 (A 0) = true ∧ G.touches 0 (A (a + 1)) = true ∧
  G.touches 0 (B 0) = true ∧ G.touches 0 (B (d + 1)) = true ∧
  G.commonEnd 0 (A 0) = G.tail 0 ∧ G.commonEnd 0 (A (a + 1)) ≠ G.tail 0 ∧
  G.commonEnd 0 (B 0) = G.tail 0 ∧ G.commonEnd 0 (B (d + 1)) ≠ G.tail 0 ∧
  (∀ i < a + 2, G.tail (A i) ≠ G.head (A i)) ∧
  (∀ j < d + 2, G.tail (B j) ≠ G.head (B j)) ∧
  (∀ i < a + 2, ∀ j < d + 2,
    G.indep (A i) (B j) = true ↔ (i ≠ 0 ∨ j ≠ 0) ∧ (i ≠ a + 1 ∨ j ≠ d + 1)) ∧
  ¬ (((a : Int) + 2) * ((d : Int) + 2) + ((a : Int) + 2) + ((d : Int) + 2) ≡
    1 + boundaryBit (decide (cornerIndex G (G.tail 0) (B 0) < cornerIndex G (G.tail 0) (A 0))) +
      boundaryBit (decide (cornerIndex G (G.head 0) (B (d + 1)) <
        cornerIndex G (G.head 0) (A (a + 1)))) [ZMOD 2])

private theorem place_at_corner_X (pattern : Pattern G) (e v : Nat)
    (h : place pattern 0 e v = .cornerX) :
    G.touches 0 e = true ∧ G.commonEnd 0 e = G.tail 0 := by
  unfold place at h
  split at h
  · rename_i touches
    split at h
    · rename_i atX
      exact ⟨touches, atX⟩
    · contradiction
  · split at h <;> contradiction

private theorem place_at_corner_Y (pattern : Pattern G) (e v : Nat)
    (h : place pattern 0 e v = .cornerY) :
    G.touches 0 e = true ∧ G.commonEnd 0 e ≠ G.tail 0 := by
  unfold place at h
  split at h
  · rename_i touches
    split at h
    · contradiction
    · rename_i atY
      exact ⟨touches, atY⟩
  · split at h <;> contradiction

private theorem reverse_order (pattern : Pattern G) (a b x y : Nat)
    (ra : 0 ≠ a) (rb : 0 ≠ b) (ab : a ≠ b) (order : ordered G a b) :
    precedes pattern 0 b y a x = !precedes pattern 0 a x b y := by
  apply cut_precedes_reverse pattern 0 a b x y ra rb ab
  · intro h k
    have h := place_at_corner_X pattern a x h
    have k := place_at_corner_X pattern b y k
    exact order.1 ⟨h.1, k.1, h.2, k.2⟩
  · intro h k
    have h := place_at_corner_Y pattern a x h
    have k := place_at_corner_Y pattern b y k
    exact order.2 ⟨h.1, k.1, h.2, k.2⟩

private theorem excluded_of_checks (b c rotation : Nat) (input : thetaChecks b c rotation)
    (pattern : Pattern (thetaWithRotation 1 b c rotation)) : ¬ Satisfies pattern := by
  intro holds
  dsimp only [thetaChecks] at input
  rcases input with ⟨cut, ha, hb, separate, order, disjointEdges,
    touchA0, touchA1, touchB0, touchB1, endA0, endA1, endB0, endB1,
    loopA, loopB, indep, wrong⟩
  let G := thetaWithRotation 1 b c rotation
  let A : CutPath G 0 := ⟨b - 2, vertices 1 b, fun i => i + 1, ha.1, ha.2.1, ha.2.2⟩
  let B : CutPath G 0 := ⟨c - 2, vertices b c, fun j => 1 + b + j, hb.1, hb.2.1, hb.2.2⟩
  have reduceA : A.inner = b - 2 := rfl
  have reduceB : B.inner = c - 2 := rfl
  have beforeIn i (hi : i < A.inner + 1) j (hj : j < B.inner + 1) :
      precedes pattern 0 (B.edge j) (B.vertex (j + 1)) (A.edge (i + 1)) (A.vertex (i + 1)) =
        !precedes pattern 0 (A.edge (i + 1)) (A.vertex (i + 1)) (B.edge j) (B.vertex (j + 1)) := by
    have a := A.valid (i + 1) (by omega)
    have f := B.valid j (by omega)
    exact reverse_order pattern _ _ _ _ a.2.1.symm f.2.1.symm
      (disjointEdges i hi j (by omega)) (order i hi j (by omega))
  have beforeOut i (hi : i < A.inner + 1) j (hj : j < B.inner + 1) :
      precedes pattern 0 (B.edge (j + 1)) (B.vertex (j + 1)) (A.edge (i + 1)) (A.vertex (i + 1)) =
        !precedes pattern 0 (A.edge (i + 1)) (A.vertex (i + 1)) (B.edge (j + 1)) (B.vertex (j + 1)) := by
    have a := A.valid (i + 1) (by omega)
    have f := B.valid (j + 1) (by omega)
    exact reverse_order pattern _ _ _ _ a.2.1.symm f.2.1.symm
      (disjointEdges i hi (j + 1) (by omega)) (order i hi (j + 1) (by omega))
  have cornerA0 : place pattern 0 (A.incoming 0).1 (A.incoming 0).2 = .cornerX := by
    change place pattern 0 (0 + 1) _ = _
    simp only [place, ite_eq_left touchA0, ite_eq_left endA0]
  have cornerA1 : place pattern 0 (A.outgoing (A.inner + 1)).1 (A.outgoing (A.inner + 1)).2 = .cornerY := by
    change place pattern 0 (b - 2 + 1 + 1) _ = _
    simp only [place, ite_eq_left touchA1, ite_eq_right endA1]
  have cornerB0 : place pattern 0 (B.incoming 0).1 (B.incoming 0).2 = .cornerX := by
    change place pattern 0 (1 + b + 0) _ = _
    simp only [place, ite_eq_left touchB0, ite_eq_left endB0]
  have cornerB1 : place pattern 0 (B.outgoing (B.inner + 1)).1 (B.outgoing (B.inner + 1)).2 = .cornerY := by
    change place pattern 0 (1 + b + (c - 2 + 1)) _ = _
    simp only [place, ite_eq_left touchB1, ite_eq_right endB1]
  have h := CutPath.theta_single_edge_parity A B pattern (holds.k2 0 cut) separate beforeIn beforeOut
    touchA0 touchA1 touchB0 touchB1 cornerA0 cornerA1 cornerB0 cornerB1
    (fun i hi j hj => disjointEdges i (by omega) (j + 1) (by omega)) loopA loopB indep
  simp only [cutComparison, precedes, cornerA0, cornerA1, cornerB0, cornerB1, Place.item, Nat.lt_irrefl] at h
  exact wrong h

private def lengths : List (Nat × Nat) := [(2, 15), (4, 13), (5, 12), (6, 11), (7, 10), (8, 9)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxSize 512 in
private theorem checked (b c : Nat) (h : (b, c) ∈ lengths) : thetaChecks b c 1 := by
  simp only [lengths, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    (simp only [thetaChecks, pathChecks, ordered]; repeat' apply And.intro) <;> decide +kernel

private def rows : List (String × Inst) :=
  lengths.map fun (b, c) => (s!"theta_1_{b}_{c}_rot1", thetaWithRotation 1 b c 1)

def n17ForbiddenShortThetaRotations : List (String × Inst) :=
  let names := rows.map Prod.fst
  (instances 17).filter fun row => names.contains row.1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem n17_short_theta_rows : n17ForbiddenShortThetaRotations = rows := by
  with_unfolding_all rfl

theorem n17_short_theta_count : n17ForbiddenShortThetaRotations.length = 6 := by
  rw [n17_short_theta_rows]
  rfl

theorem n17_short_theta_excluded (row : String × Inst)
    (h : row ∈ n17ForbiddenShortThetaRotations) (pattern : Pattern row.2) : ¬ Satisfies pattern := by
  rw [n17_short_theta_rows] at h
  obtain ⟨⟨b, c⟩, entry, rfl⟩ := List.mem_map.mp h
  exact excluded_of_checks b c 1 (checked b c entry) pattern

end Thrackle

#print axioms Thrackle.n17_short_theta_excluded
#print axioms Thrackle.n17_short_theta_count
