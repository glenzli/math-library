import MathLibrary.ApproximationTheory.IndependentNoiseVarianceConvolution

namespace MathLibrary.ApproximationTheory.OneDimensionalIndependentNoise
open MathLibrary.ApproximationTheory.SmolyakDyadicMode
open MathLibrary.ApproximationTheory.SmolyakTensorDifference
open MathLibrary.ApproximationTheory.SmolyakRectangle
open MathLibrary.ApproximationTheory.SmolyakGrid
open MathLibrary.ApproximationTheory.SparseMergedNoiseGain
open MathLibrary.ApproximationTheory.MinimalLayerMergedWeights
open MathLibrary.ApproximationTheory.MinimalLayerCoefficientSeries
open MathLibrary.ApproximationTheory.MinimalLayerCountSeries
open MathLibrary.ApproximationTheory.MinimalLayerNoiseConvolution
open MathLibrary.ApproximationTheory.IndependentNoiseMoments
open MathLibrary.ApproximationTheory.IndependentNoiseVarianceConvolution
open scoped BigOperators Classical
noncomputable section

theorem single_level (l : Fin 1 → ℕ) : mLevel l = l 0 := by
  simp [mLevel]

theorem single_grid (L : ℕ) : rGrid 1 L = mGrid (fun _ : Fin 1 => L) := by
  ext x
  rw [r_grid_mem]
  simp only [mGrid, Fintype.mem_piFinset]
  constructor
  · rintro ⟨l, hl, hx⟩ i
    have hi : i = 0 := Subsingleton.elim _ _
    have hle : l i ≤ L := by simpa [single_level, hi] using hl
    exact n_grid_mono hle (hx i)
  · intro hx
    exact ⟨fun _ : Fin 1 => L, by rw [single_level], hx⟩

theorem single_grid_count (L : ℕ) : rN 1 L = (2 : ℕ)^L := by
  rw [rN, single_grid, r_tensor_card, single_level]

theorem single_coefficient (t : ℕ) : kCoeff 1 t = (1/2 : ℝ)^t := by
  rw [m_finite_formula (by decide : 0 < (1 : ℕ))]
  simp [mTerm]

theorem single_weight (L : ℕ) {x : Fin 1 → ℝ} (hx : x ∈ rGrid 1 L) :
    bWeight L x = (1/2 : ℝ)^L := by
  rw [s_layer_union] at hx
  obtain ⟨q, hq, hqx⟩ := Finset.mem_biUnion.mp hx
  have hqL : q ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
  rw [x_layer_weight hqL hqx, single_coefficient, ← pow_add, Nat.add_sub_of_le hqL]

theorem single_variance (L : ℕ) : wS 1 L = (1/2 : ℝ)^L := by
  have hprod : (2 : ℝ)^L * (1/2 : ℝ)^L = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    _ = ∑ _ ∈ rGrid 1 L, ((1/2 : ℝ)^L)^2 :=
      Finset.sum_congr rfl (fun _ hx => by rw [single_weight L hx])
    _ = (2 : ℝ)^L * ((1/2 : ℝ)^L)^2 := by
      rw [Finset.sum_const, nsmul_eq_mul, ← rN, single_grid_count]
      norm_num only [Nat.cast_pow, Nat.cast_ofNat]
    _ = (1/2 : ℝ)^L := by
      rw [pow_two, ← mul_assoc, hprod, one_mul]

/-- Math Workspace anchor: h-bae0b2c00e500213
实际一维梯形公共网格恰含2^L节点，真实合并权重每点2⁻ᴸ，平方权重和恰为2⁻ᴸ。 -/
theorem single_trapezoid_noise_complete (L : ℕ) :
    rN 1 L = (2 : ℕ)^L ∧
    (∀ x ∈ rGrid 1 L, bWeight L x = (1/2 : ℝ)^L) ∧
    wS 1 L = (1/2 : ℝ)^L :=
  ⟨single_grid_count L, fun _ h => single_weight L h, single_variance L⟩

end
end MathLibrary.ApproximationTheory.OneDimensionalIndependentNoise
