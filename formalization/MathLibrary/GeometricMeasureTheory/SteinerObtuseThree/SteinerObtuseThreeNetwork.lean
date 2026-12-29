import MathLibrary.GeometricMeasureTheory.SteinerObtuseThree.SteinerObtuseThreeGeometry
import MathLibrary.GeometricMeasureTheory.SteinerNetworkCut.SteinerNetworkLength
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace MathLibrary.GeometricMeasureTheory.SteinerObtuseThree

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private def hubEdge {n : ℕ} (i : Fin n) : Sym2 (Fin (n + 1)) := s(0, i.succ)

private theorem hubEdge_injective {n : ℕ} : Function.Injective (hubEdge (n := n)) := by
  intro i j h
  rcases Sym2.eq_iff.mp h with h | h
  · exact Fin.succ_inj.mp h.2
  · exact (Fin.succ_ne_zero _ h.1.symm).elim

/-- The genuine simple graph with hub at zero and one edge to each successor vertex. -/
def originStar (n : ℕ) : SimpleGraph (Fin (n + 1)) := SimpleGraph.fromEdgeSet (Set.range hubEdge)

private theorem originStar_edgeFinset (n : ℕ) :
    (by classical exact (originStar n).edgeFinset = Finset.univ.image hubEdge) := by
  classical
  ext e
  rw [SimpleGraph.mem_edgeFinset, originStar, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_diff,
    Set.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨⟨i, rfl⟩, _⟩
    exact ⟨i, Finset.mem_univ _, rfl⟩
  · rintro ⟨i, _, rfl⟩
    exact ⟨⟨i, rfl⟩, by simpa [hubEdge] using (Fin.succ_ne_zero i).symm⟩

theorem originStar_connected (n : ℕ) : (originStar n).Connected := by
  have hReach (v : Fin (n + 1)) : (originStar n).Reachable 0 v := by
    cases v using Fin.cases with
    | zero => exact SimpleGraph.Reachable.rfl
    | succ i =>
      apply SimpleGraph.Adj.reachable
      rw [originStar, SimpleGraph.fromEdgeSet_adj]
      exact ⟨⟨i, rfl⟩, (Fin.succ_ne_zero i).symm⟩
  exact ⟨fun u v => (hReach u).symm.trans (hReach v)⟩

theorem originStar_edge_count (n : ℕ) :
    (by classical exact (originStar n).edgeFinset.card = n) := by
  classical
  rw [originStar_edgeFinset, Finset.card_image_of_injective _ hubEdge_injective]
  simp

theorem originStar_length {n : ℕ} {E : Type*} [PseudoMetricSpace E] (placement : Fin (n + 1) → E) :
    steiner_network_length (originStar n) placement = ∑ i : Fin n, dist (placement 0) (placement i.succ) := by
  classical
  unfold steiner_network_length
  rw [originStar_edgeFinset, Finset.sum_image]
  · simp only [hubEdge, steiner_edge_cost_pair]
  · exact hubEdge_injective.injOn

/-- The connected graph on the three terminals has two real unit-length edges.

Math Workspace anchor: h-17bed58eb740d056
-/
theorem two_edge_network_length : steiner_network_length (originStar 2) points = 2 := by
  rw [originStar_length, Fin.sum_univ_two]
  change dist p₁ p₂ + dist p₁ p₃ = 2
  rw [p₁, dist_zero_left, dist_zero_left, norm_p₂, norm_p₃]
  norm_num

/-- The extra hub vertex may be placed at the same point as the first terminal. -/
theorem duplicate_hub_edge_zero : steiner_edge_cost (Fin.cons p₁ points) s(0, (1 : Fin 4)) = 0 := by
  rw [steiner_edge_cost_pair]
  change dist p₁ p₁ = 0
  exact dist_self _

/-- The three-edge star with the hub placed at the first terminal has the same length. -/
theorem three_edge_network_length : steiner_network_length (originStar 3) (Fin.cons p₁ points) = 2 := by
  rw [originStar_length, Fin.sum_univ_three]
  change dist p₁ p₁ + dist p₁ p₂ + dist p₁ p₃ = 2
  rw [dist_self, zero_add, p₁, dist_zero_left, dist_zero_left, norm_p₂, norm_p₃]
  norm_num

end MathLibrary.GeometricMeasureTheory.SteinerObtuseThree
