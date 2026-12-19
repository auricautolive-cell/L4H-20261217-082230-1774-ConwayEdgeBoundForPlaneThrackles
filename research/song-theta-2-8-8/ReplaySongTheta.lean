import SongThetaBranches
import StreamCheck

namespace Thrackle
namespace SongTheta

private def fileStem (branch : Branch) : String :=
  s!"theta_2_8_8_rot1_sb_b{branch.label}"

private def replayOne (directory : System.FilePath) (branch : Branch) :
    IO (Verdict branch.formula.toStd.Unsat) := do
  let stem := fileStem branch
  let cnf := branch.formula
  let archived ← IO.FS.readFile (directory / (stem ++ ".cnf"))
  if archived != cnf.dimacs then
    return .notVerified s!"Generated CNF differs from {stem}.cnf"
  let stream ← IO.FS.Stream.ofHandle <$> IO.FS.Handle.mk (directory / (stem ++ ".lrat")) .read
  let ms ← IO.monoMsNow
  let clauses := cnf.clauses.size
  let (verdict, reader, counts) ← loop (Stream.State.init cnf.toStd) { stream := stream }
    .api clauses (clauses + 1) 0 1 {} {}
  let elapsed := (← IO.monoMsNow) - ms
  match verdict with
  | .verified unsat =>
    reader.drain
    IO.println s!"{branch.label} VERIFIED {clauses} clauses, {reader.bytes} certificate bytes read, {counts.added} additions, {elapsed} ms"
    (← IO.getStdout).flush
    return .verified unsat
  | .notVerified reason =>
    return .notVerified s!"{branch.label} {reason}"

private def replayList (directory : System.FilePath) :
    (branches : List Branch) → IO (Verdict (∀ branch ∈ branches, branch.formula.toStd.Unsat))
  | [] => pure (.verified (by simp))
  | first :: rest => do
    let verdict ← replayOne directory first
    match verdict with
    | .notVerified why => return .notVerified why
    | .verified headProof =>
      match ← replayList directory rest with
      | .notVerified why => return .notVerified why
      | .verified tailProof =>
        return .verified (by
          intro branch member
          rw [List.mem_cons] at member
          rcases member with rfl | included
          · exact headProof
          · exact tailProof branch included)

private def replay (directory : System.FilePath) :
    IO (Verdict (∀ P : Diagram, ¬ Satisfies P)) := do
  let parts : List Branch := [.b0, .b1a, .b1b, .b2a, .b2b, .b3a, .b3b]
  match ← replayList directory parts with
  | .notVerified why => return .notVerified why
  | .verified certificates =>
    have all (branch : Branch) : branch.formula.toStd.Unsat :=
      certificates branch (by cases branch <;> simp [parts])
    return .verified (no_pattern_of_branch_unsat all)

private def run : IO Unit := do
  let some dir ← IO.getEnv "SONG_CERTIFICATE_DIR" | throw (IO.userError "Missing certificate directory")
  match ← replay (System.FilePath.mk dir) with
  | .verified _ => IO.println "VERIFIED theta_2_8_8_rot1: no satisfying pattern"
  | .notVerified why => throw (IO.userError why)

#eval run

end SongTheta
end Thrackle
