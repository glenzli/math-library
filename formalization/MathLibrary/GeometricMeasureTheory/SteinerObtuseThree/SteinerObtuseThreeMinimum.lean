import MathLibrary.GeometricMeasureTheory.SteinerObtuseThree.SteinerObtuseThreeNetwork
import MathLibrary.GeometricMeasureTheory.SteinerNetworkCut.SteinerNetworkCut

namespace MathLibrary.GeometricMeasureTheory.SteinerObtuseThree

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Every finite connected graph realizing the prescribed terminals has length at least two.

Math Workspace anchor: h-17bed58eb740d056
-/
theorem connected_network_length_ge_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (placement : V → Plane) (terminal : Fin 3 → V)
    (hPositions : ∀ i, placement (terminal i) = points i) : 2 ≤ steiner_network_length G placement := by
  classical
  have hCal := steiner_network_cut_lower hG placement terminal forces forces_balance forces_cut_bound
  simpa only [hPositions, calibration_value] using hCal

/-- The same bound applies when the network length counts edges by finite indices. -/
theorem connected_indexed_network_length_ge_two {V : Type*} {J : Type*} [Fintype V] [Fintype J]
    {G : SimpleGraph V} (hG : G.Connected) (placement : V → Plane) (terminal : Fin 3 → V)
    (hPositions : ∀ i, placement (terminal i) = points i) (edges : J → Sym2 V)
    (covers : ∀ e ∈ G.edgeSet, ∃ j, edges j = e) : 2 ≤ ∑ j, steiner_edge_cost placement (edges j) := by
  classical
  have hCal := steiner_indexed_network_cut_lower hG placement terminal forces forces_balance
    forces_cut_bound edges covers
  simpa only [hPositions, calibration_value] using hCal

/-- The lower bound is attained by the connected two-edge graph on the actual terminals. -/
theorem two_edge_graph_attains_minimum :
    (originStar 2).Connected ∧ steiner_network_length (originStar 2) points = 2 :=
  ⟨originStar_connected 2, two_edge_network_length⟩

end MathLibrary.GeometricMeasureTheory.SteinerObtuseThree
