import ThetaCutRotation
import N17ThetaShortEdge

namespace Thrackle

open scoped BigOperators

namespace SubdividedTheta

private def armVertex (start offset len i : Nat) :=
  if i = 0 then start else if i = len then 1 else offset + i

private abbrev validArm (G : Inst) (inner : Nat) (vertex edge : Nat → Nat) : Prop :=
  (∀ i ≤ inner, edge i < G.m ∧ edge i ≠ 0 ∧
    G.tail (edge i) = vertex i ∧ G.head (edge i) = vertex (i + 1) ∧
    G.tail (edge i) ≠ G.head (edge i)) ∧
  (∀ i < inner, edge i ≠ edge (i + 1)) ∧
  (∀ i ≤ inner, vertex (i + 1) ≠ G.tail 0 ∧ vertex (i + 1) ≠ G.head 0) ∧
  G.touches 0 (edge 0) = true

private def toArm {G : Inst} {inner : Nat} {vertex edge : Nat → Nat}
    (h : validArm G inner vertex edge) : CutArm G 0 :=
  ⟨inner, vertex, edge, h.1, h.2.1, h.2.2.1, h.2.2.2⟩

private def cornerIndex (G : Inst) (v e : Nat) := (G.ccwFrom v 0).idxOf e

private abbrev orderCheck (G : Inst) (a b : Nat) : Prop :=
  (G.touches 0 a = true ∧ G.touches 0 b = true ∧
    G.commonEnd 0 a = G.tail 0 ∧ G.commonEnd 0 b = G.tail 0 →
      cornerIndex G (G.tail 0) a ≠ cornerIndex G (G.tail 0) b) ∧
  (G.touches 0 a = true ∧ G.touches 0 b = true ∧
    G.commonEnd 0 a ≠ G.tail 0 ∧ G.commonEnd 0 b ≠ G.tail 0 →
      cornerIndex G (G.head 0) a ≠ cornerIndex G (G.head 0) b)

private theorem corner_data (p : Pattern G) (e v : Nat)
    (corner : place p 0 e v = .cornerX ∨ place p 0 e v = .cornerY) :
    G.touches 0 e = true ∧
      (place p 0 e v = .cornerX ↔ G.commonEnd 0 e = G.tail 0) := by
  by_cases touch : G.touches 0 e = true
  · by_cases atX : G.commonEnd 0 e = G.tail 0 <;> simp [place, touch, atX]
  · simp only [place, ite_eq_right touch] at corner
    split at corner <;> simp at corner

private theorem orders_of_check (p : Pattern G) (A B : CutArm G 0)
    (distinct : ∀ i ≤ A.inner, ∀ j ≤ B.inner, A.edge i ≠ B.edge j)
    (checked : ∀ i ≤ A.inner, ∀ j ≤ B.inner, orderCheck G (A.edge i) (B.edge j)) :
    CutArm.orderedArms p A B := by
  intro i hi j hj x y
  apply cut_precedes_reverse p 0 (A.edge i) (B.edge j) x y
    (A.valid i hi).2.1.symm (B.valid j hj).2.1.symm (distinct i hi j hj)
  · intro a b
    have h := corner_data p (A.edge i) x (Or.inl a)
    have k := corner_data p (B.edge j) y (Or.inl b)
    exact (checked i hi j hj).1 ⟨h.1, k.1, h.2.mp a, k.2.mp b⟩
  · intro a b
    have h := corner_data p (A.edge i) x (Or.inr a)
    have k := corner_data p (B.edge j) y (Or.inr b)
    exact (checked i hi j hj).2 ⟨h.1, k.1, fun eq => by simpa [a] using h.2.mpr eq,
      fun eq => by simpa [b] using k.2.mpr eq⟩

private abbrev armPair (G : Inst) (a b : Nat) (v w e f : Nat → Nat) : Prop :=
  (∀ i < a, ∀ j ≤ b, v (i + 1) ≠ w (j + 1)) ∧
  (∀ i ≤ a, ∀ j ≤ b, e i ≠ f j) ∧
  ∀ i ≤ a, ∀ j ≤ b, orderCheck G (e i) (f j)

private def countPairs (G : Inst) (a b : Nat) (e f : Nat → Nat) : ZMod 2 :=
  ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
    (boundaryBit (G.indep (e i) (f j)) : ZMod 2)

private abbrev thetaChecks (a b c : Nat) (reversed : Bool) : Prop :=
  let G := thetaWithRotation a b c reversed.toNat
  let x := a - 2
  let y := b - 1
  let z := c - 1
  let u := armVertex 2 2 (a - 1)
  let v := armVertex 0 a b
  let w := armVertex 0 (a + b - 1) c
  let e := fun i => i + 1
  let f := fun i => a + i
  let g := fun i => a + b + i
  0 < G.m ∧
  validArm G x u e ∧ validArm G y v f ∧ validArm G z w g ∧
  u (x + 1) = v (y + 1) ∧ v (y + 1) = w (z + 1) ∧
  armPair G x y u v e f ∧ armPair G y z v w f g ∧ armPair G z x w u g e ∧
  G.commonEnd 0 (e 0) ≠ G.tail 0 ∧
  G.commonEnd 0 (f 0) = G.tail 0 ∧
  G.commonEnd 0 (g 0) = G.tail 0 ∧
  cornerIndex G (G.tail 0) (f 0) < cornerIndex G (G.tail 0) (g 0) ∧
  (if reversed then inOrder (G.rotAt (u (x + 1))) (e x) (g z) (f y)
    else inOrder (G.rotAt (u (x + 1))) (e x) (f y) (g z)) = true ∧
  1 + (y : ZMod 2) + (z : ZMod 2) -
    (countPairs G x y e f + countPairs G y z f g + countPairs G z x g e) ≠
    (if reversed then 1 else 0)

private theorem excluded_of_checks (a b c : Nat) (reversed : Bool)
    (input : thetaChecks a b c reversed)
    (p : Pattern (thetaWithRotation a b c reversed.toNat)) : ¬ Satisfies p := by
  intro holds
  dsimp only [thetaChecks] at input
  rcases input with ⟨cut, hA, hB, hC, hubAB, hubBC, ⟨sepAB, ab, idxAB⟩,
    ⟨sepBC, bc, idxBC⟩, ⟨sepCA, ca, idxCA⟩, atA, atB, atC, startOrder, rotation, wrong⟩
  let A := toArm hA
  let B := toArm hB
  let C := toArm hC
  have startA : place p 0 (A.incoming 0).1 (A.incoming 0).2 = .cornerY := by
    change place p 0 (0 + 1) _ = _
    simp only [place, ite_eq_left hA.2.2.2, ite_eq_right atA]
  have startB : place p 0 (B.incoming 0).1 (B.incoming 0).2 = .cornerX := by
    change place p 0 (a + 0) _ = _
    simp only [place, ite_eq_left hB.2.2.2, ite_eq_left atB]
  have startC : place p 0 (C.incoming 0).1 (C.incoming 0).2 = .cornerX := by
    change place p 0 (a + b + 0) _ = _
    simp only [place, ite_eq_left hC.2.2.2, ite_eq_left atC]
  exact wrong (CutArm.theta_cut_parity A B C p (holds.k1 0 cut) (holds.k2 0 cut)
    hubAB hubBC sepAB sepBC sepCA ab bc ca
    (orders_of_check p A B ab idxAB) (orders_of_check p B C bc idxBC) (orders_of_check p C A ca idxCA)
    startA startB startC startOrder reversed rotation)

private def lengths : List (Nat × Nat × Nat) :=
  [(2, 3, 13), (2, 4, 12), (2, 5, 11), (2, 6, 10), (2, 7, 9), (2, 8, 8),
   (3, 3, 12), (3, 4, 11), (3, 5, 10), (3, 6, 9), (3, 7, 8),
   (4, 4, 10), (4, 5, 9), (4, 6, 8), (4, 7, 7),
   (5, 5, 8), (5, 6, 7), (6, 6, 6)]

private def wrongRotation (a b c : Nat) : Bool := (a * b + b * c + c * a) % 2 == 1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
set_option synthInstance.maxSize 512 in
private theorem checked : ∀ t ∈ lengths, thetaChecks t.1 t.2.1 t.2.2 (wrongRotation t.1 t.2.1 t.2.2) := by
  simp only [lengths, List.forall_mem_cons]
  repeat' apply And.intro
  all_goals first | decide +kernel | exact fun _ h => (List.not_mem_nil h).elim

private def rows : List (String × Inst) :=
  lengths.map fun (a, b, c) =>
    let k := (wrongRotation a b c).toNat
    (s!"theta_{a}_{b}_{c}_rot{k}", thetaWithRotation a b c k)

def forbiddenRotations : List (String × Inst) :=
  let names := rows.map Prod.fst
  (instances 17).filter fun row => names.contains row.1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem forbidden_rows : forbiddenRotations = rows := by
  with_unfolding_all rfl

theorem forbidden_count : forbiddenRotations.length = 18 := by
  rw [forbidden_rows]
  rfl

theorem forbidden_excluded (row : String × Inst) (h : row ∈ forbiddenRotations)
    (p : Pattern row.2) : ¬ Satisfies p := by
  rw [forbidden_rows] at h
  obtain ⟨⟨a, b, c⟩, entry, rfl⟩ := List.mem_map.mp h
  exact excluded_of_checks a b c (wrongRotation a b c) (checked (a, b, c) entry) p

end SubdividedTheta

end Thrackle

#print axioms Thrackle.SubdividedTheta.forbidden_excluded
#print axioms Thrackle.SubdividedTheta.forbidden_count
