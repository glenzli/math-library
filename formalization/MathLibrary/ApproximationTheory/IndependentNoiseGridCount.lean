import MathLibrary.ApproximationTheory.IndependentNoiseVarianceConvolution

namespace MathLibrary.ApproximationTheory.IndependentNoiseGridCount
open MathLibrary.ApproximationTheory.SmolyakGrid
open MathLibrary.ApproximationTheory.MinimalLayerCountSeries
open MathLibrary.ApproximationTheory.MinimalLayerNoiseConvolution
open MathLibrary.ApproximationTheory.IndependentNoiseVarianceConvolution
open scoped BigOperators Classical
noncomputable section

theorem entire_grid_count (d L : ℕ) :
    rN d L = ∑ q ∈ Finset.range (L+1), pCount d q := by
  unfold rN pCount
  rw [s_layer_union, Finset.card_biUnion (fun _ _ _ _ h => p_layers_disjoint h)]

theorem entire_grid_count_renorm (d L : ℕ) :
    (rN d L : ℝ) = ∑ q ∈ Finset.range (L+1), (2:ℝ)^q * pB d q := by
  rw [entire_grid_count, Nat.cast_sum]
  exact Finset.sum_congr rfl (fun q _ => x_count_renorm d q)

theorem entire_grid_count_reflect (d L : ℕ) :
    (rN d L : ℝ) = ∑ t ∈ Finset.range (L+1), (2:ℝ)^(L-t) * pB d (L-t) := by
  rw [entire_grid_count_renorm]
  refine Finset.sum_bij' (fun q _ => L-q) (fun t _ => L-t) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    rw [Finset.mem_range] at hq ⊢
    change L-q<L+1
    omega
  · intro t ht
    rw [Finset.mem_range] at ht ⊢
    change L-t<L+1
    omega
  · intro q hq
    rw [Finset.mem_range] at hq
    change L-(L-q)=q
    omega
  · intro t ht
    rw [Finset.mem_range] at ht
    change L-(L-t)=t
    omega
  · intro q hq
    rw [Finset.mem_range] at hq
    rw [show L-(L-q)=q by omega]

theorem pow_two_reflect {L t : ℕ} (ht : t ≤ L) :
    (2:ℝ)^(L-t) = (2:ℝ)^L * (1/2:ℝ)^t := by
  calc
    _ = (2:ℝ)^(L-t) * ((2:ℝ)^t * (1/2:ℝ)^t) := by rw [← mul_pow]; norm_num
    _ = (2:ℝ)^((L-t)+t) * (1/2:ℝ)^t := by rw [pow_add]; ring
    _ = _ := by rw [Nat.sub_add_cancel ht]

theorem entire_grid_count_scaled (d L : ℕ) :
    (rN d L : ℝ) = (2:ℝ)^L * ∑ t ∈ Finset.range (L+1), (1/2:ℝ)^t * pB d (L-t) := by
  rw [entire_grid_count_reflect, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [pow_two_reflect (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))]
  ring

/-- Math Workspace anchor: h-beefb38e2268aa3b
完整公共网格（包含合并权重为零的节点）的真实点数是最小层点数之和，给出两种准确有限和表达式。 -/
theorem entire_grid_count_complete (d L : ℕ) :
    rN d L = (rGrid d L).card ∧
    (rN d L : ℝ) = ∑ q ∈ Finset.range (L+1), (2:ℝ)^q * pB d q ∧
    (rN d L : ℝ) = (2:ℝ)^L * ∑ t ∈ Finset.range (L+1), (1/2:ℝ)^t * pB d (L-t) :=
  ⟨rfl, entire_grid_count_renorm d L, entire_grid_count_scaled d L⟩

end
end MathLibrary.ApproximationTheory.IndependentNoiseGridCount
