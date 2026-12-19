import N17ThetaShortEdge

namespace Thrackle
namespace SongTheta

def graph : Inst := thetaWithRotation 2 8 8 1

def swapPathsVertex (v : Nat) : Nat :=
  if 3 ≤ v ∧ v < 10 then v + 7 else if 10 ≤ v ∧ v < 17 then v - 7 else v

def swapPathsEdge (e : Nat) : Nat :=
  if 2 ≤ e ∧ e < 10 then e + 8 else if 10 ≤ e ∧ e < 18 then e - 8 else e

def reversePathsVertex (v : Nat) : Nat :=
  if v < 2 then 1 - v
  else if 3 ≤ v ∧ v < 10 then 12 - v
  else if 10 ≤ v ∧ v < 17 then 26 - v
  else v

def reversePathsEdge (e : Nat) : Nat :=
  if e < 2 then 1 - e
  else if 2 ≤ e ∧ e < 10 then 11 - e
  else if 10 ≤ e ∧ e < 18 then 27 - e
  else e

theorem census_dimensions : graph.n = 17 ∧ graph.m = 18 := by decide +kernel

theorem swap_involutive :
    (∀ v < 17, swapPathsVertex v < 17 ∧ swapPathsVertex (swapPathsVertex v) = v) ∧
    (∀ e < 18, swapPathsEdge e < 18 ∧ swapPathsEdge (swapPathsEdge e) = e) := by
  decide +kernel

theorem reversal_involutive :
    (∀ v < 17, reversePathsVertex v < 17 ∧ reversePathsVertex (reversePathsVertex v) = v) ∧
    (∀ e < 18, reversePathsEdge e < 18 ∧ reversePathsEdge (reversePathsEdge e) = e) := by
  decide +kernel

theorem operations_commute :
    (∀ v < 17, reversePathsVertex (swapPathsVertex v) = swapPathsVertex (reversePathsVertex v)) ∧
    (∀ e < 18, reversePathsEdge (swapPathsEdge e) = swapPathsEdge (reversePathsEdge e)) := by
  decide +kernel

theorem endpoints :
    ∀ e < 18,
      graph.tail (swapPathsEdge e) = swapPathsVertex (graph.tail e) ∧
      graph.head (swapPathsEdge e) = swapPathsVertex (graph.head e) ∧
      graph.tail (reversePathsEdge e) = reversePathsVertex (graph.head e) ∧
      graph.head (reversePathsEdge e) = reversePathsVertex (graph.tail e) := by
  decide +kernel

/-- Reversing a 3-cycle in a cyclic rotation while keeping its first edge as anchor. -/
private def reverseAtHub : List Nat → List Nat
  | [a, b, c] => [a, c, b]
  | others => others.reverse

theorem hub_rotations :
    ∀ v < 2,
      (graph.rotAt v).map swapPathsEdge = reverseAtHub (graph.rotAt (swapPathsVertex v)) ∧
      (graph.rotAt v).map reversePathsEdge = reverseAtHub (graph.rotAt (reversePathsVertex v)) ∧
      (graph.rotAt v).map (reversePathsEdge ∘ swapPathsEdge) =
        graph.rotAt (reversePathsVertex (swapPathsVertex v)) := by
  decide +kernel

theorem distinct_operations :
    ([(0, 2), (swapPathsEdge 0, swapPathsEdge 2),
      (reversePathsEdge 0, reversePathsEdge 2),
      (reversePathsEdge (swapPathsEdge 0), reversePathsEdge (swapPathsEdge 2))] :
        List (Nat × Nat)).Nodup := by
  decide +kernel

/-- The end label returned for a missing edge is anchored at zero.
The hub exchange therefore needs a transport restricted to valid edges. -/
theorem reversal_does_not_map_default_endpoint :
    graph.tail (reversePathsEdge 18) ≠ reversePathsVertex (graph.head 18) := by
  decide +kernel

#print axioms endpoints
#print axioms hub_rotations
#print axioms distinct_operations

end SongTheta
end Thrackle
