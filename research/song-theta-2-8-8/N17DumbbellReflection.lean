import N17ParityReduction

namespace Thrackle

namespace DumbbellReflection

/-- Reflect the second cycle, fixing its hub and the first cycle and bridge. -/
def vertex (start q v : Nat) : Nat :=
  if v < start then v else start + (q - 2 - (v - start))

def edge (start q e : Nat) : Nat :=
  if e < start then e else start + (q - 1 - (e - start))

abbrev reflectionChecks (p q l : Nat) : Prop :=
  let source := dumbbellWithRotation p q l 0
  let target := dumbbellWithRotation p q l 1
  let start := p + l
  let σ := vertex start q
  let τ := edge start q
  source.n = target.n ∧ source.m = target.m ∧
    (∀ v < source.n, σ v < target.n ∧ σ (σ v) = v) ∧
    (∀ e < source.m, τ e < target.m ∧ τ (τ e) = e ∧ (start ≤ τ e ↔ start ≤ e) ∧
      (if start ≤ e then
        target.tail (τ e) = σ (source.head e) ∧ target.head (τ e) = σ (source.tail e)
      else
        target.tail (τ e) = σ (source.tail e) ∧ target.head (τ e) = σ (source.head e))) ∧
    source.rot.map (fun (v, es) => (σ v, es.map τ)) = target.rot

def lengths : List (Nat × Nat × Nat) :=
  [(3, 6, 9), (3, 8, 7), (3, 10, 5), (3, 12, 3), (3, 14, 1),
   (5, 6, 7), (5, 8, 5), (5, 10, 3), (5, 12, 1),
   (6, 6, 6), (6, 7, 5), (6, 8, 4), (6, 9, 3), (6, 10, 2), (6, 11, 1),
   (7, 8, 3), (7, 10, 1), (8, 8, 2), (8, 9, 1)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem reflected_rotations : ∀ t ∈ lengths, reflectionChecks t.1 t.2.1 t.2.2 := by
  simp only [lengths, List.forall_mem_cons]
  repeat' apply And.intro
  all_goals decide +kernel

def rows : List (String × Inst) :=
  lengths.flatMap fun (p, q, l) => [0, 1].map fun k =>
    (s!"dumbbell_{p}_{q}_{l}_rot{k}", dumbbellWithRotation p q l k)

private def isDumbbell (name : String) : Bool := name.startsWith "dumbbell_"

def checkReflectionCoverage : IO Unit := do
  let remaining := n17RemainingAfterParity.filter fun row => isDumbbell row.1
  let render (row : String × Inst) := (row.1, row.2.n, row.2.edges, row.2.rot)
  unless remaining.map render == rows.map render do
    throw (IO.userError "The reflection pairs do not cover the residual dumbbell rows")
  IO.println s!"Verified the reflection data for {lengths.length} pairs."

#print axioms reflected_rotations
#eval checkReflectionCoverage

end DumbbellReflection

end Thrackle
