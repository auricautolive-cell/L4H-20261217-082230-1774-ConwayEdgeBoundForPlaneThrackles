import K2CycleParity
import Mathlib.Logic.Equiv.Fin.Rotate

namespace Thrackle

def dumbbellWithRotation (p q length rotation : Nat) : Inst :=
  let (n, edges, rotations) := dumbbell p q length
  { n, edges, rot := rotations[rotation]! }

private def leftRingEdges (p : Nat) : List (Nat × Nat) :=
  (List.range p).map fun i => (i, (i + 1) % p)

private def bridgeEdges (p length : Nat) : List (Nat × Nat) :=
  (List.range length).map fun j => (if j = 0 then 0 else p + j - 1, p + j)

private def rightRingVertices (p q length : Nat) : List Nat :=
  (if length = 0 then 0 else p + length - 1) :: List.range' (p + length) (q - 1)

private def rightRingEdges (p q length : Nat) : List (Nat × Nat) :=
  (List.range q).map fun i =>
    ((rightRingVertices p q length)[i]!, (rightRingVertices p q length)[(i + 1) % q]!)

private theorem dumbbell_edges (p q length rotation : Nat) :
    (dumbbellWithRotation p q length rotation).edges =
      ((leftRingEdges p ++ bridgeEdges p length) ++ rightRingEdges p q length).toArray := by
  simp only [dumbbellWithRotation, dumbbell, leftRingEdges, bridgeEdges,
    rightRingEdges, rightRingVertices, List.append_assoc]

private theorem right_vertex_at (p q length i : Nat) (connected : 0 < length) (valid : i < q) :
    (rightRingVertices p q length)[i]! = p + length - 1 + i := by
  cases i with
  | zero => simp [rightRingVertices, Nat.ne_of_gt connected]
  | succ i =>
    have hi : i < (List.range' (p + length) (q - 1)).length := by simp; omega
    have hs : i + 1 < (rightRingVertices p q length).length := by
      simpa [rightRingVertices] using hi
    rw [getElem!_pos (rightRingVertices p q length) (i + 1) hs]
    simp [rightRingVertices]
    omega

private theorem left_edge_at (p q length rotation i : Nat) (hi : i < p) :
    (dumbbellWithRotation p q length rotation).edges.getD i (0, 0) = (i, (i + 1) % p) := by
  rw [dumbbell_edges, Array.getD_eq_getD_getElem?, List.getElem?_toArray]
  have h : i < (leftRingEdges p).length := by simpa [leftRingEdges] using hi
  rw [List.append_assoc, List.getElem?_append_left h, getElem?_pos (leftRingEdges p) i h]
  simp [leftRingEdges]

private theorem right_edge_at (p q length rotation i : Nat) (connected : 0 < length) (hi : i < q) :
    (dumbbellWithRotation p q length rotation).edges.getD (p + length + i) (0, 0) =
      (p + length - 1 + i, p + length - 1 + (i + 1) % q) := by
  have prefixLength : (leftRingEdges p ++ bridgeEdges p length).length = p + length := by
    simp [leftRingEdges, bridgeEdges]
  have ringIndex : i < (rightRingEdges p q length).length := by
    simpa [rightRingEdges] using hi
  have succIndex : (i + 1) % q < q := Nat.mod_lt _ (by omega)
  rw [dumbbell_edges, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
    List.getElem?_append_right (by rw [prefixLength]; omega), prefixLength,
    show p + length + i - (p + length) = i by omega,
    getElem?_pos (rightRingEdges p q length) i ringIndex]
  simpa [rightRingEdges, List.getElem!_eq_getElem?_getD] using
    And.intro (right_vertex_at p q length i connected hi)
      (right_vertex_at p q length _ connected succIndex)

private theorem mod_succ_ne (order i : Nat) (orderMin : 2 ≤ order) (valid : i < order) :
    i ≠ (i + 1) % order := by
  by_cases notLast : i + 1 < order
  · rw [Nat.mod_eq_of_lt notLast]
    omega
  · rw [show i + 1 = order by omega, Nat.mod_self]
    omega

/-- Every author dumbbell instance with two odd rings and a nonempty bridge is excluded. -/
theorem dumbbell_odd_rings_excluded (p q length rotation : Nat)
    (hp : 3 ≤ p) (hq : 3 ≤ q) (connected : 0 < length)
    (oddP : p % 2 = 1) (oddQ : q % 2 = 1)
    (pattern : Pattern (dumbbellWithRotation p q length rotation)) : ¬ Satisfies pattern := by
  let G := dumbbellWithRotation p q length rotation
  have edgeCount : G.m = p + length + q := by
    simp [G, Inst.m, dumbbell_edges, leftRingEdges, bridgeEdges, rightRingEdges, Nat.add_assoc]
  have tailLeft (i : Nat) (hi : i < p) : G.tail i = i :=
    congrArg Prod.fst (left_edge_at p q length rotation i hi)
  have headLeft (i : Nat) (hi : i < p) : G.head i = (i + 1) % p :=
    congrArg Prod.snd (left_edge_at p q length rotation i hi)
  have zeroTail : G.tail 0 = 0 := tailLeft 0 (by omega)
  have zeroHead : G.head 0 = 1 := by rw [headLeft 0 (by omega), Nat.mod_eq_of_lt (by omega : 1 < p)]
  have rotated (i : Fin q) : (finRotate q i).val = (i.val + 1) % q := by
    let _ : NeZero q := i.neZero
    rw [finRotate_apply]
    simp [Fin.add_def, Nat.mod_eq_of_lt (by omega : 1 < q)]
  have rotateNe (i : Fin q) : i.val ≠ (finRotate q i).val := by
    rw [rotated]
    exact mod_succ_ne q i.val (by omega) i.isLt
  refine disjoint_odd_cycles_excluded pattern 0 (p - 3)
    (fun j => (j + 1) % p) (fun j => j + 1)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (finRotate q)
    (fun i => p + length - 1 + i.val) (fun i => p + length + i.val) ?_ ?_
  · omega
  · simpa using oddQ
  · change 0 < G.m
    rw [edgeCount]
    omega
  · change G.tail 0 ≠ G.head 0
    rw [zeroTail, zeroHead]
    decide
  · change (0 + 1) % p = G.head 0
    rw [zeroHead, Nat.mod_eq_of_lt (by omega : 1 < p)]
  · change (p - 3 + 2 + 1) % p = G.tail 0
    rw [zeroTail, show p - 3 + 2 + 1 = p by omega, Nat.mod_self]
  · intro j hj
    have index : j + 1 < p := by omega
    have first : (j + 1) % p = j + 1 := Nat.mod_eq_of_lt index
    change j + 1 < G.m ∧ j + 1 ≠ 0 ∧ G.tail (j + 1) = (j + 1) % p ∧
      G.head (j + 1) = (j + 1 + 1) % p ∧ (j + 1) % p ≠ (j + 1 + 1) % p
    rw [edgeCount, tailLeft _ index, headLeft _ index, first]
    exact ⟨by omega, by omega, rfl, rfl, mod_succ_ne p (j + 1) (by omega) index⟩
  · intro j _
    omega
  · intro j hj
    have index : j + 1 + 1 < p := by omega
    change (j + 1 + 1) % p ≠ G.tail 0 ∧ (j + 1 + 1) % p ≠ G.head 0
    rw [Nat.mod_eq_of_lt index, zeroTail, zeroHead]
    omega
  · intro i
    have pair := right_edge_at p q length rotation i.val connected i.isLt
    have ringTail : G.tail (p + length + i.val) = p + length - 1 + i.val :=
      congrArg Prod.fst pair
    have ringHead : G.head (p + length + i.val) = p + length - 1 + (i.val + 1) % q :=
      congrArg Prod.snd pair
    change p + length + i.val < G.m ∧ G.tail (p + length + i.val) = _ ∧
      G.head (p + length + i.val) = _ ∧ _ ∧ _
    rw [edgeCount, ringTail, ringHead, ← rotated i]
    have hi := i.isLt
    refine ⟨by omega, rfl, rfl, ?_, ?_⟩
    · have h := rotateNe i
      omega
    · have h := rotateNe ((finRotate q).symm i)
      rw [Equiv.apply_symm_apply] at h
      omega
  · intro j _ i
    have small : (j + 1) % p < p := Nat.mod_lt _ (by omega)
    change (j + 1) % p ≠ p + length - 1 + i.val
    omega

end Thrackle

#print axioms Thrackle.dumbbell_odd_rings_excluded
