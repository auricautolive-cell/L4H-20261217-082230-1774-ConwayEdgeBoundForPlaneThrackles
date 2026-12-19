import DumbbellOddRings

namespace Thrackle

private def ringLengths : List (Nat × Nat) :=
  [(3, 3), (3, 5), (3, 7), (3, 9), (3, 11), (3, 13),
   (5, 5), (5, 7), (5, 9), (5, 11), (7, 7), (7, 9)]

private theorem ringLengths_valid (p q : Nat) (h : (p, q) ∈ ringLengths) :
    3 ≤ p ∧ 3 ≤ q ∧ 0 < 18 - p - q ∧ p % 2 = 1 ∧ q % 2 = 1 := by
  simp only [ringLengths, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

private def rows : List (String × Inst) :=
  ringLengths.flatMap fun (p, q) =>
    [0, 1].map fun rotation =>
      let length := 18 - p - q
      (s!"dumbbell_{p}_{q}_{length}_rot{rotation}", dumbbellWithRotation p q length rotation)

def n17OddDumbbells : List (String × Inst) :=
  let names := rows.map Prod.fst
  (instances 17).filter fun row => names.contains row.1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem n17_odd_dumbbells_rows : n17OddDumbbells = rows := by
  with_unfolding_all rfl

theorem n17_odd_dumbbells_count : n17OddDumbbells.length = 24 := by
  rw [n17_odd_dumbbells_rows]
  rfl

theorem n17_odd_dumbbells_excluded (row : String × Inst) (h : row ∈ n17OddDumbbells)
    (pattern : Pattern row.2) : ¬ Satisfies pattern := by
  rw [n17_odd_dumbbells_rows] at h
  obtain ⟨⟨p, q⟩, hLengths, hRotation⟩ := List.mem_flatMap.mp h
  obtain ⟨rotation, _, rfl⟩ := List.mem_map.mp hRotation
  obtain ⟨hp, hq, hLength, oddP, oddQ⟩ := ringLengths_valid p q hLengths
  exact dumbbell_odd_rings_excluded p q (18 - p - q) rotation hp hq hLength oddP oddQ pattern

end Thrackle

#print axioms Thrackle.n17_odd_dumbbells_rows
#print axioms Thrackle.n17_odd_dumbbells_count
#print axioms Thrackle.n17_odd_dumbbells_excluded
