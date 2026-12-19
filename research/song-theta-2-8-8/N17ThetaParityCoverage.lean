import N17ThetaSubdivided

namespace Thrackle

def n17ThetaParityRows : List (String × Inst) :=
  n17ForbiddenShortThetaRotations ++ SubdividedTheta.forbiddenRotations

theorem n17_theta_parity_count : n17ThetaParityRows.length = 24 := by
  rw [n17ThetaParityRows, List.length_append, n17_short_theta_count, SubdividedTheta.forbidden_count]

theorem n17_theta_parity_excluded (row : String × Inst) (h : row ∈ n17ThetaParityRows)
    (p : Pattern row.2) : ¬ Satisfies p := by
  rw [n17ThetaParityRows, List.mem_append] at h
  exact h.elim (fun included => n17_short_theta_excluded row included p)
    (fun included => SubdividedTheta.forbidden_excluded row included p)

#print axioms n17_theta_parity_excluded
#print axioms n17_theta_parity_count

private def excludedThetaName (name : String) : Bool :=
  match name.splitOn "_" with
  | ["theta", a, b, c, k] =>
    match a.toNat?, b.toNat?, c.toNat? with
    | some a, some b, some c =>
      let excluded := if (a * b + b * c + c * a) % 2 = 0 then "rot0" else "rot1"
      k == excluded
    | _, _, _ => false
  | _ => false

private def rowData (row : String × Inst) :=
  (row.1, row.2.n, row.2.edges, row.2.rot)

def checkN17ThetaCoverage : IO Unit := do
  let scanned := (instances 17).filter fun row => excludedThetaName row.1
  let names := n17ThetaParityRows.map Prod.fst
  unless scanned.map rowData == n17ThetaParityRows.map rowData do
    throw (IO.userError "The theta rows differ from the independent name scan")
  unless names.eraseDups.length == 24 do
    throw (IO.userError "Expected 24 distinct names")
  IO.println names

#eval checkN17ThetaCoverage

end Thrackle
