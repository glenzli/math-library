import MathLibrary.Analysis.Gevrey.GevreyFlatCutoffDefinition
import MathLibrary.Analysis.Gevrey.GevreySharpnessComparison

namespace MathLibrary.Analysis

open Set

/-- The flat cutoff has no local Gevrey order below `1 + 1 / p`
on any open neighborhood of zero.

Math Workspace anchor: h-72947bd1eaae0e2e
-/
theorem gevreyFlatCutoff_not_gevreyOn {p σ : ℝ}
    (hp : 0 < p) (hσ : 1 ≤ σ) (hCritical : σ < 1 + p⁻¹)
    {U : Set ℝ} (hU : IsOpen U) (hOrigin : (0 : ℝ) ∈ U) :
    ¬ GevreyOn σ (gevreyFlatCutoff p) U := by
  have hLeft : EqOn (gevreyFlatCutoff p) (0 : ℝ → ℝ) (Iio 0) := by
    intro x hx
    have hx' : x < 0 := hx
    simp only [gevreyFlatCutoff, if_neg (not_lt_of_ge hx'.le), Pi.zero_apply]
  refine not_gevreyOn_of_zero_left_of_exp_lower_bound (c₁ := 1) (r := 1)
    hp hσ hCritical hLeft (by norm_num) (by norm_num) ?_ hU hOrigin
  intro x hx _
  simp only [gevreyFlatCutoff, if_pos hx, one_mul, le_refl]

end MathLibrary.Analysis
