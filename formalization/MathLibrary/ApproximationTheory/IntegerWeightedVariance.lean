import MathLibrary.ApproximationTheory.IntegerWeightedNoiseConvolution
import Mathlib.Probability.Moments.Variance

namespace MathLibrary.ApproximationTheory.IntegerWeightedVariance
open MathLibrary.ApproximationTheory.SmolyakTensorDifference
open MathLibrary.ApproximationTheory.SmolyakGrid
open MathLibrary.ApproximationTheory.IntegerWeightedSparseIndex
open MathLibrary.ApproximationTheory.IntegerWeightedMergedWeights
open MathLibrary.ApproximationTheory.IntegerWeightedNoiseConvolution
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ProbabilityTheory
noncomputable section

def iS {d : ℕ} (w : Fin d → ℕ) (L : ℕ) : ℝ :=
  ∑ x ∈ iGrid w L, (iWeight w L x)^2

def iSquareDensity {d : ℕ} (j : Fin d → ℕ) : ℝ :=
  ∏ i, (1/2 : ℝ)^(2*j i) * (rHn (j i) : ℝ)

def iVarianceRule {d : ℕ} (w : Fin d → ℕ) (L : ℕ) (f : (Fin d → ℝ) → ℝ) : ℝ :=
  ∑ x ∈ iGrid w L, iWeight w L x * f x

def iVarianceError {d : ℕ} {Ω : Type*} (w : Fin d → ℕ) (L : ℕ)
    (ξ : (Fin d → ℝ) → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ x ∈ iGrid w L, iWeight w L x * ξ x ω

def iVarianceObserved {d : ℕ} {Ω : Type*} (w : Fin d → ℕ) (L : ℕ)
    (f : (Fin d → ℝ) → ℝ) (ξ : (Fin d → ℝ) → Ω → ℝ) (ω : Ω) : ℝ :=
  iVarianceRule w L (fun x => f x + ξ x ω)

theorem i_variance_rule_actual {d : ℕ} (w : Fin d → ℕ) (L : ℕ) (f : (Fin d → ℝ) → ℝ) :
    (iVarianceRule w L f : ℂ) = iRule w L (fun x => (f x : ℂ)) := by
  rw [i_weight_merged_rule]
  simp only [iVarianceRule, Complex.ofReal_sum, Complex.ofReal_mul]

theorem i_variance_observation_identity {d : ℕ} {Ω : Type*} (w : Fin d → ℕ) (L : ℕ)
    (f : (Fin d → ℝ) → ℝ) (ξ : (Fin d → ℝ) → Ω → ℝ) (ω : Ω) :
    iVarianceObserved w L f ξ ω = iVarianceRule w L f + iVarianceError w L ξ ω := by
  simp only [iVarianceObserved, iVarianceRule, iVarianceError, mul_add, Finset.sum_add_distrib]

theorem i_S_nonneg {d : ℕ} (w : Fin d → ℕ) (L : ℕ) : 0 ≤ iS w L :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem i_square_density_nonneg {d : ℕ} (j : Fin d → ℕ) : 0 ≤ iSquareDensity j := by
  unfold iSquareDensity
  exact Finset.prod_nonneg (fun _ _ => by positivity)

theorem i_square_density_card {d : ℕ} (j : Fin d → ℕ) :
    iSquareDensity j = ((1/2 : ℝ)^mLevel j)^2 * ((rHGrid j).card : ℝ) := by
  have he : (∑ i, 2 * j i) = mLevel j * 2 := by
    rw [← Finset.mul_sum, mLevel, Nat.mul_comm]
  unfold iSquareDensity
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, r_HGrid_card, Nat.cast_prod,
    ← pow_mul, he]

theorem i_square_cell {d : ℕ} {w j : Fin d → ℕ} (hw : ∀ i, 0 < w i)
    (L : ℕ) (hj : iCost w j ≤ L) {x : Fin d → ℝ} (hx : x ∈ rHGrid j) :
    (iWeight w L x)^2 = ((1/2 : ℝ)^mLevel j)^2 * (iCoeff w (L - iCost w j))^2 := by
  rw [i_weight_actual hw L (Fintype.mem_piFinset.mp hx) hj, mul_pow]

theorem i_square_cell_sum {d : ℕ} {w j : Fin d → ℕ} (hw : ∀ i, 0 < w i)
    (L : ℕ) (hj : iCost w j ≤ L) :
    ∑ x ∈ rHGrid j, (iWeight w L x)^2 = iSquareDensity j * (iCoeff w (L - iCost w j))^2 := by
  calc
    _ = ∑ _ ∈ rHGrid j, ((1/2 : ℝ)^mLevel j)^2 * (iCoeff w (L - iCost w j))^2 :=
      Finset.sum_congr rfl (fun _ hx => i_square_cell hw L hj hx)
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, i_square_density_card]
      ring

/-- Math Workspace anchor: h-b3da8c3cc264bc4b -/
theorem i_S_index {d : ℕ} {w : Fin d → ℕ} (hw : ∀ i, 0 < w i) (L : ℕ) :
    iS w L = ∑ j ∈ iIndex w L, iSquareDensity j * (iCoeff w (L - iCost w j))^2 := by
  unfold iS
  rw [i_grid_exact_layers hw L, Finset.sum_biUnion (fun _ _ _ _ h => r_HGrid_disjoint h)]
  exact Finset.sum_congr rfl (fun j hj => i_square_cell_sum hw L ((i_index_mem hw L j).mp hj))

section Probability
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {d : ℕ} {w : Fin d → ℕ} {L : ℕ} {ξ : (Fin d → ℝ) → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
theorem i_error_memLp (hLp : ∀ x ∈ iGrid w L, MemLp (ξ x) 2 μ) :
    MemLp (iVarianceError w L ξ) 2 μ := by
  unfold iVarianceError
  exact memLp_finset_sum _ (fun x hx => (hLp x hx).const_mul (iWeight w L x))

theorem i_error_mean (hLp : ∀ x ∈ iGrid w L, MemLp (ξ x) 2 μ)
    (hc : ∀ x ∈ iGrid w L, (∫ ω, ξ x ω ∂μ) = 0) :
    (∫ ω, iVarianceError w L ξ ω ∂μ) = 0 := by
  unfold iVarianceError
  rw [integral_finset_sum _ (fun x hx => ((hLp x hx).const_mul _).integrable (by norm_num))]
  apply Finset.sum_eq_zero
  intro x hx
  rw [integral_const_mul, hc x hx, mul_zero]

/-- Math Workspace anchor: h-b3da8c3cc264bc4b -/
theorem i_error_variance (hLp : ∀ x ∈ iGrid w L, MemLp (ξ x) 2 μ)
    (hind : ∀ x ∈ iGrid w L, ∀ y ∈ iGrid w L, x ≠ y → IndepFun (ξ x) (ξ y) μ) :
    variance (iVarianceError w L ξ) μ = ∑ x ∈ iGrid w L, (iWeight w L x)^2 * variance (ξ x) μ := by
  unfold iVarianceError
  rw [variance_fun_sum' (X := fun x ω => iWeight w L x * ξ x ω)
    (fun x hx => (hLp x hx).const_mul (iWeight w L x))]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.sum_eq_single_of_mem x hx (fun y hy hyx => by
    rw [covariance_const_mul_left, covariance_const_mul_right,
      (hind x hx y hy hyx.symm).covariance_eq_zero (hLp x hx) (hLp y hy), mul_zero, mul_zero])]
  rw [covariance_self ((hLp x hx).const_mul _).aemeasurable, variance_const_mul]

/-- Math Workspace anchor: h-b3da8c3cc264bc4b -/
theorem i_observed_variance (f : (Fin d → ℝ) → ℝ) (σ : ℝ)
    (hLp : ∀ x ∈ iGrid w L, MemLp (ξ x) 2 μ)
    (hind : ∀ x ∈ iGrid w L, ∀ y ∈ iGrid w L, x ≠ y → IndepFun (ξ x) (ξ y) μ)
    (hv : ∀ x ∈ iGrid w L, variance (ξ x) μ = σ^2) :
    variance (iVarianceObserved w L f ξ) μ = σ^2 * iS w L := by
  have he : iVarianceObserved w L f ξ = (fun ω => iVarianceRule w L f + iVarianceError w L ξ ω) :=
    funext (i_variance_observation_identity w L f ξ)
  rw [he, variance_const_add (i_error_memLp hLp).aestronglyMeasurable, i_error_variance hLp hind,
    iS, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  rw [hv x hx, mul_comm]

theorem i_observed_mean (f : (Fin d → ℝ) → ℝ)
    (hLp : ∀ x ∈ iGrid w L, MemLp (ξ x) 2 μ)
    (hc : ∀ x ∈ iGrid w L, (∫ ω, ξ x ω ∂μ) = 0) :
    (∫ ω, iVarianceObserved w L f ξ ω ∂μ) = iVarianceRule w L f := by
  simp_rw [i_variance_observation_identity]
  rw [integral_add (integrable_const _) ((i_error_memLp hLp).integrable (by norm_num)),
    integral_const, probReal_univ, one_smul, i_error_mean hLp hc, add_zero]

/-- Math Workspace anchor: h-b3da8c3cc264bc4b -/
theorem i_integer_variance_complete (hw : ∀ i, 0 < w i) (f : (Fin d → ℝ) → ℝ) (σ : ℝ)
    (hLp : ∀ x ∈ iGrid w L, MemLp (ξ x) 2 μ)
    (hc : ∀ x ∈ iGrid w L, (∫ ω, ξ x ω ∂μ) = 0)
    (hind : ∀ x ∈ iGrid w L, ∀ y ∈ iGrid w L, x ≠ y → IndepFun (ξ x) (ξ y) μ)
    (hv : ∀ x ∈ iGrid w L, variance (ξ x) μ = σ^2) :
    (∀ ω, (iVarianceObserved w L f ξ ω : ℂ) = iRule w L (fun x => ((f x + ξ x ω : ℝ) : ℂ))) ∧
    (∫ ω, iVarianceObserved w L f ξ ω ∂μ) = iVarianceRule w L f ∧
    variance (iVarianceObserved w L f ξ) μ = σ^2 * iS w L ∧
    iS w L = (∑ j ∈ iIndex w L, (∏ i, (1/2 : ℝ)^(2*j i) * (rHn (j i) : ℝ)) *
      (iCoeff w (L - iCost w j))^2) :=
  ⟨fun _ => i_variance_rule_actual w L _, i_observed_mean f hLp hc, i_observed_variance f σ hLp hind hv,
    i_S_index hw L⟩

end Probability
end
end MathLibrary.ApproximationTheory.IntegerWeightedVariance
