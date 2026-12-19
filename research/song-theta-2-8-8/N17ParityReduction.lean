import N17FigureEightRotations
import N17OddDumbbells
import N17ThetaParityCoverage

namespace Thrackle

def n17ParityExcluded : List (String × Inst) :=
  n17ForbiddenWedgeRotations ++ n17OddDumbbells ++ n17ThetaParityRows

private def excludedName (name : String) : Bool :=
  (n17ParityExcluded.map Prod.fst).contains name

def n17RemainingAfterParity : List (String × Inst) :=
  (instances 17).filter fun row => !excludedName row.1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem n17_parity_filter :
    ((instances 17).filter fun row => excludedName row.1) = n17ParityExcluded := by
  with_unfolding_all rfl

theorem n17_parity_excluded (row : String × Inst) (h : row ∈ n17ParityExcluded)
    (p : Pattern row.2) : ¬ Satisfies p := by
  simp only [n17ParityExcluded, List.mem_append] at h
  rcases h with (h | h) | h
  · exact n17_forbidden_wedge_rotations_excluded row h p
  · exact n17_odd_dumbbells_excluded row h p
  · exact n17_theta_parity_excluded row h p

theorem n17_parity_excluded_count : n17ParityExcluded.length = 54 := by
  rw [n17ParityExcluded, List.length_append, List.length_append,
    n17_forbidden_wedge_rotations_count, n17_odd_dumbbells_count, n17_theta_parity_count]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem n17_remaining_count : n17RemainingAfterParity.length = 68 := by
  with_unfolding_all rfl

/-- The explicit residual list covers exactly the census entries still
requiring an exclusion after applying these parity proofs. -/
theorem n17_reduce_to_remaining :
    (∀ row ∈ instances 17, ∀ p : Pattern row.2, ¬ Satisfies p) ↔
      (∀ row ∈ n17RemainingAfterParity, ∀ p : Pattern row.2, ¬ Satisfies p) := by
  constructor
  · intro all row hr p
    exact all row (List.mem_filter.mp hr).1 p
  · intro remaining row hr p
    cases parity : excludedName row.1
    · exact remaining row (List.mem_filter.mpr ⟨hr, by simp [parity]⟩) p
    · have found : row ∈ (instances 17).filter (fun entry => excludedName entry.1) :=
        List.mem_filter.mpr ⟨hr, parity⟩
      rw [n17_parity_filter] at found
      exact n17_parity_excluded row found p

#print axioms n17_reduce_to_remaining
#print axioms n17_parity_excluded_count
#print axioms n17_remaining_count

def printN17Remaining : IO Unit := do
  let rows := n17RemainingAfterParity.map Prod.fst
  let wedge := rows.filter (fun name => name.startsWith "wedge_")
  let dumbbell := rows.filter (fun name => name.startsWith "dumbbell_")
  let theta := rows.filter (fun name => name.startsWith "theta_")
  unless rows.eraseDups.length == 68 && (wedge.length, dumbbell.length, theta.length) == (6, 38, 24) do
    throw (IO.userError "Unexpected census counts after the parity exclusions")
  for row in rows do
    IO.println row

#eval printN17Remaining

end Thrackle
