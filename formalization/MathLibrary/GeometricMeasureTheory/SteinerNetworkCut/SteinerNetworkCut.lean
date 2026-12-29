import MathLibrary.GeometricMeasureTheory.SteinerNetworkCut.SteinerNetworkLength
import MathLibrary.GeometricMeasureTheory.SteinerNetworkCut.SteinerRootPaths

open scoped InnerProductSpace

namespace MathLibrary.GeometricMeasureTheory

variable {V I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem terminal_payoff_le_parent_cost (placement : V → E) (terminal : I → V)
    (f : I → E) (root : V) (parent : V → V) (chains : I → Finset V) (vertices : Finset V)
    (hSubset : ∀ i, chains i ⊆ vertices)
    (hTelescopes : ∀ i, (∑ x ∈ chains i, (placement x - placement (parent x))) =
      placement (terminal i) - placement root)
    (hBalance : (∑ i, f i) = 0) (hCut : ∀ S : Finset I, ‖∑ i ∈ S, f i‖ ≤ 1) :
    (∑ i, ⟪f i, placement (terminal i)⟫_ℝ) ≤
      ∑ x ∈ vertices, dist (placement x) (placement (parent x)) := by
  classical
  let offset (x : V) := placement x - placement (parent x)
  let terminalsBelow (x : V) : Finset I := Finset.univ.filter fun i => x ∈ chains i
  have hFilter (i : I) : vertices.filter (fun x => x ∈ chains i) = chains i := by
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun hx => hx.2, fun hx => ⟨hSubset i hx, hx⟩⟩
  have hRoot : (∑ i, ⟪f i, placement root⟫_ℝ) = 0 := by
    rw [← sum_inner, hBalance, inner_zero_left]
  calc
    _ = ∑ i, ⟪f i, placement (terminal i) - placement root⟫_ℝ := by
      simp only [inner_sub_right, Finset.sum_sub_distrib, hRoot, sub_zero]
    _ = ∑ i, ∑ x ∈ vertices, if x ∈ chains i then ⟪f i, offset x⟫_ℝ else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hTelescopes i, inner_sum, ← Finset.sum_filter, hFilter]
    _ = ∑ x ∈ vertices, ⟪∑ i ∈ terminalsBelow x, f i, offset x⟫_ℝ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [sum_inner, terminalsBelow, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : x ∈ chains i <;> simp [h]
    _ ≤ _ := Finset.sum_le_sum fun x _ => by
      rw [dist_eq_norm]
      exact (real_inner_le_norm (∑ i ∈ terminalsBelow x, f i) (offset x)).trans
        ((mul_le_mul_of_nonneg_right (hCut _) (norm_nonneg _)).trans_eq (one_mul _))

omit [InnerProductSpace ℝ E] in
private theorem parent_cost_le_network_length [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (placement : V → E) (root : V) (parent : V → V)
    (hAdj : ∀ x, x ≠ root → G.Adj x (parent x))
    (hInj : Set.InjOn (fun x => s(x, parent x)) {x | x ≠ root}) :
    (∑ x ∈ Finset.univ.erase root, dist (placement x) (placement (parent x))) ≤
      steiner_network_length G placement := by
  classical
  let vertices := Finset.univ.erase root
  let edge (x : V) : Sym2 V := s(x, parent x)
  have hEdges : vertices.image edge ⊆ G.edgeFinset := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
    exact SimpleGraph.mem_edgeFinset.mpr (hAdj x (Finset.ne_of_mem_erase hx))
  calc
    _ = ∑ e ∈ vertices.image edge, steiner_edge_cost placement e := by
      rw [Finset.sum_image (fun _ hx _ hy hxy =>
        hInj (Finset.ne_of_mem_erase hx) (Finset.ne_of_mem_erase hy) hxy)]
      rfl
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hEdges (fun e _ _ => steiner_edge_cost_nonneg placement e)

/-- The cut inequalities yield a lower bound on the actual total edge length of
every finite connected network at its stated Euclidean vertex positions.

Math Workspace anchor: h-eaf2ddedb72990da
-/
theorem steiner_network_cut_lower [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    (placement : V → E) (terminal : I → V) (f : I → E)
    (hBalance : (∑ i, f i) = 0) (hCut : ∀ S : Finset I, ‖∑ i ∈ S, f i‖ ≤ 1) :
    (∑ i, ⟪f i, placement (terminal i)⟫_ℝ) ≤ steiner_network_length G placement := by
  classical
  let root := Classical.choice hG.nonempty
  let chains (i : I) := steinerPathVertices G hG root (terminal i)
  have hSub (i : I) : chains i ⊆ Finset.univ.erase root := by
    intro x hx
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ x⟩
    rintro rfl
    exact root_not_mem_steinerPathVertices G hG root (terminal i) hx
  exact (terminal_payoff_le_parent_cost placement terminal f root (steinerParent G hG root) chains
    (Finset.univ.erase root) hSub (fun i => steinerPathVertices_sum_sub G hG placement root (terminal i))
    hBalance hCut).trans (parent_cost_le_network_length G placement root (steinerParent G hG root)
      (fun _ => steinerParent_adj G hG) (steinerParent_edge_injOn G hG root))

/-- For indexed edges the same estimate remains valid when parallel edges or zero-cost
loops are retained as separate terms of the total. -/
theorem steiner_indexed_network_cut_lower {J : Type*} [Fintype J] [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) (placement : V → E) (terminal : I → V) (f : I → E)
    (hBalance : (∑ i, f i) = 0) (hCut : ∀ S : Finset I, ‖∑ i ∈ S, f i‖ ≤ 1)
    (edges : J → Sym2 V) (covers : ∀ e ∈ G.edgeSet, ∃ j, edges j = e) :
    (∑ i, ⟪f i, placement (terminal i)⟫_ℝ) ≤ ∑ j, steiner_edge_cost placement (edges j) := by
  classical
  have hEdges : G.edgeFinset ⊆ Finset.univ.image edges := by
    intro e he
    obtain ⟨j, hj⟩ := covers e (SimpleGraph.mem_edgeFinset.mp he)
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩
  calc
    _ ≤ steiner_network_length G placement := steiner_network_cut_lower hG placement terminal f hBalance hCut
    _ ≤ ∑ e ∈ Finset.univ.image edges, steiner_edge_cost placement e :=
      Finset.sum_le_sum_of_subset_of_nonneg hEdges (fun e _ _ => steiner_edge_cost_nonneg placement e)
    _ ≤ _ := Finset.sum_image_le_of_nonneg (fun e _ => steiner_edge_cost_nonneg placement e)

end MathLibrary.GeometricMeasureTheory
