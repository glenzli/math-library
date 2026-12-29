import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite

namespace MathLibrary.GeometricMeasureTheory

variable {V E : Type*} [PseudoMetricSpace E]

/-- The genuine cost of an abstract undirected edge at a chosen placement. -/
noncomputable def steiner_edge_cost (placement : V → E) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun x y => dist (placement x) (placement y), fun x y => dist_comm (placement x) (placement y)⟩

@[simp] theorem steiner_edge_cost_pair (placement : V → E) (x y : V) :
    steiner_edge_cost placement s(x, y) = dist (placement x) (placement y) := rfl

theorem steiner_edge_cost_nonneg (placement : V → E) (edge : Sym2 V) :
    0 ≤ steiner_edge_cost placement edge := by
  induction edge using Sym2.ind with
  | h x y => exact dist_nonneg

/-- The sum counts one term for every abstract edge. Distinct graph edges
are counted separately even when their images overlap. -/
noncomputable def steiner_network_length [Fintype V] (G : SimpleGraph V) (placement : V → E) : ℝ := by
  classical
  exact ∑ edge ∈ G.edgeFinset, steiner_edge_cost placement edge

theorem steiner_network_length_mono [Fintype V] {G H : SimpleGraph V} (hle : G ≤ H)
    (placement : V → E) : steiner_network_length G placement ≤ steiner_network_length H placement := by
  classical
  exact Finset.sum_le_sum_of_subset_of_nonneg (SimpleGraph.edgeFinset_mono hle)
    (fun edge _ _ => steiner_edge_cost_nonneg placement edge)

end MathLibrary.GeometricMeasureTheory
