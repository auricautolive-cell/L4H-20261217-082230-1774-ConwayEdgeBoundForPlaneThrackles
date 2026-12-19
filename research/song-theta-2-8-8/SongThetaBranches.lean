import SongThetaFormulaProof

namespace Thrackle
namespace SongTheta

open Std.Sat

inductive Branch where
  | b0 | b1a | b1b | b2a | b2b | b3a | b3b
  deriving DecidableEq

def Branch.label : Branch → String
  | .b0 => "0"
  | .b1a => "1a"
  | .b1b => "1b"
  | .b2a => "2a"
  | .b2b => "2b"
  | .b3a => "3a"
  | .b3b => "3b"

def Branch.units : Branch → List Int
  | .b0 => [1826, 2366]
  | .b1a => [1826, -2366, 2478]
  | .b1b => [1826, -2366, -2478]
  | .b2a => [-1826, 2366, 2478]
  | .b2b => [-1826, 2366, -2478]
  | .b3a => [-1826, -2366, 2478]
  | .b3b => [-1826, -2366, -2478]

def Branch.formula (branch : Branch) : Cnf :=
  constrainedCnf.addMany (branch.units.map fun unit => [unit])

private theorem split_cover (assignment : Nat → Bool) :
    ∃ branch : Branch, ∀ u ∈ branch.units, Cnf.litVal assignment u = true := by
  have values : (Cnf.litVal assignment (1826 : Int) = assignment 1826) ∧
      (Cnf.litVal assignment (2366 : Int) = assignment 2366) ∧
      (Cnf.litVal assignment (2478 : Int) = assignment 2478) ∧
      (Cnf.litVal assignment (-1826 : Int) = !assignment 1826) ∧
      (Cnf.litVal assignment (-2366 : Int) = !assignment 2366) ∧
      (Cnf.litVal assignment (-2478 : Int) = !assignment 2478) := by
    repeat' apply And.intro
    all_goals rfl
  obtain ⟨a, b, c, na, nb, nc⟩ := values
  cases x : assignment 1826 <;> cases y : assignment 2366 <;> cases z : assignment 2478
  · use .b3b
    simp [Branch.units, na, nb, nc, x, y, z]
  · use .b3a
    simp [Branch.units, na, nb, c, x, y, z]
  · use .b2b
    simp [Branch.units, na, b, nc, x, y, z]
  · use .b2a
    simp [Branch.units, na, b, c, x, y, z]
  · use .b1b
    simp [Branch.units, a, nb, nc, x, y, z]
  · use .b1a
    simp [Branch.units, a, nb, c, x, y, z]
  · use .b0
    simp [Branch.units, a, b, x, y]
  · use .b0
    simp [Branch.units, a, b, x, y]

private theorem branch_sat (branch : Branch) (assignment : Nat → Bool)
    (base : Cnf.Sat assignment constrainedCnf)
    (selected : ∀ u ∈ branch.units, Cnf.litVal assignment u = true) :
    Cnf.Sat assignment branch.formula := by
  intro clause member
  have whereFrom : clause ∈ constrainedCnf.clauses ∨ clause ∈ branch.units.map (fun u => [u]) := by
    simpa [Branch.formula, Cnf.addMany] using member
  rcases whereFrom with old | unit
  · exact base _ old
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp unit
    simpa [Cnf.clauseVal] using selected u hu

theorem branch_noZero (branch : Branch) : branch.formula.noZero = true := by
  have base := Cnf.ofStatements_noZero (constrainedStatements Table.initial).1
  have units : ∀ clause ∈ branch.units.map (fun u => [u]), ∀ x ∈ clause, x ≠ 0 := by
    intro clause member x hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp member
    have eq : x = u := by simpa using hx
    subst x
    cases branch <;> simp [Branch.units] at hu <;> omega
  have all := Cnf.noZero_addMany base units
  unfold Cnf.noZero
  rw [Array.all_eq_true_iff_forall_mem]
  intro clause hc
  rw [List.all_eq_true]
  intro x hx
  exact bne_iff_ne.mpr (all clause hc x hx)

theorem no_pattern_of_branch_unsat (unsat : ∀ branch : Branch, branch.formula.toStd.Unsat)
    (P : Diagram) : ¬ Satisfies P := by
  intro h
  obtain ⟨assignment, base⟩ := constrained_sat P h
  obtain ⟨branch, satisfiesUnits⟩ := split_cover assignment
  have witness := Cnf.toStd_sat branch.formula assignment (branch_noZero branch)
    (branch_sat branch assignment base satisfiesUnits)
  rw [unsat branch] at witness
  exact Bool.false_ne_true witness

#print axioms no_pattern_of_branch_unsat

end SongTheta
end Thrackle
