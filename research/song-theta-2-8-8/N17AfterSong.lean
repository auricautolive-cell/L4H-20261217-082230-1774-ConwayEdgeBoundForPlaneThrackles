import N17DumbbellTransport
import SongThetaBranches

namespace Thrackle
namespace SongTheta

def n17AfterSong : List (String × Inst) :=
  DumbbellReflection.n17Representatives.filter fun row => row.1 != "theta_2_8_8_rot1"

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem exact_row :
    (DumbbellReflection.n17Representatives.filter fun row => row.1 == "theta_2_8_8_rot1") =
      [("theta_2_8_8_rot1", graph)] := by
  with_unfolding_all rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem after_song_count : n17AfterSong.length = 48 := by
  with_unfolding_all rfl

theorem reduce_to_after_song (exclude : ∀ P : Pattern graph, ¬ Satisfies P) :
    (∀ row ∈ instances 17, ∀ P : Pattern row.2, ¬ Satisfies P) ↔
      (∀ row ∈ n17AfterSong, ∀ P : Pattern row.2, ¬ Satisfies P) := by
  rw [DumbbellReflection.n17_reduce_to_representatives]
  constructor
  · intro all row member Pat
    exact all row (List.mem_filter.mp member).1 Pat
  · intro rest row member Pat
    by_cases same : row.1 = "theta_2_8_8_rot1"
    · have selected : row ∈ DumbbellReflection.n17Representatives.filter
          (fun row => row.1 == "theta_2_8_8_rot1") :=
        List.mem_filter.mpr ⟨member, beq_iff_eq.mpr same⟩
      rw [exact_row, List.mem_singleton] at selected
      subst row
      exact exclude Pat
    · have other : row ∈ n17AfterSong := List.mem_filter.mpr ⟨member, bne_iff_ne.mpr same⟩
      exact rest row other Pat

#print axioms after_song_count
#print axioms reduce_to_after_song

end SongTheta
end Thrackle
