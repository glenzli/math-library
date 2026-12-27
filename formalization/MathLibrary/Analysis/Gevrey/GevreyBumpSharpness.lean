import MathLibrary.Analysis.Gevrey.GevreyBumpDef
import MathLibrary.Analysis.Gevrey.GevreySharpnessComparison
import MathLibrary.Analysis.Gevrey.LocalClosure

namespace MathLibrary.Analysis

open Set

/-- The second cutoff factor is bounded below by its value at `1 / 2`
on the right half-neighborhood of zero. -/
theorem gevreyBump_lower_near_zero {p x : ℝ} (hp : 0 < p) (hx : 0 < x)
    (hxHalf : x ≤ 1 / 2) :
    Real.exp (-((1 / 2 : ℝ) ^ (-p))) * Real.exp (-(x ^ (-p))) ≤ gevreyBump p x := by
  have hAtLeastHalf : (1 / 2 : ℝ) ≤ 1 - x := by linarith
  have hPositive : 0 < 1 - x := lt_of_lt_of_le (by norm_num) hAtLeastHalf
  have hPower : (1 - x) ^ (-p) ≤ (1 / 2 : ℝ) ^ (-p) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hAtLeastHalf (neg_nonpos.mpr hp.le)
  simp only [gevreyBump, gevreyFlatCutoff, if_pos hx, if_pos hPositive]
  rw [mul_comm (Real.exp (-((1 / 2 : ℝ) ^ (-p))))]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hPower))
    (Real.exp_pos _).le

/-- The compactly supported bump has no lower Gevrey order near zero.

Math Workspace anchor: h-318533616a8b7624
-/
theorem gevreyBump_not_gevreyOn_zero {p σ : ℝ}
    (hp : 0 < p) (hσ : 1 ≤ σ) (hCritical : σ < 1 + p⁻¹)
    {U : Set ℝ} (hU : IsOpen U) (hOrigin : (0 : ℝ) ∈ U) :
    ¬ GevreyOn σ (gevreyBump p) U := by
  have hLeft : EqOn (gevreyBump p) (0 : ℝ → ℝ) (Iio 0) := by
    intro x hx
    have hx' : x < 0 := hx
    simp only [gevreyBump, gevreyFlatCutoff, if_neg (not_lt_of_ge hx'.le), zero_mul, Pi.zero_apply]
  refine not_gevreyOn_of_zero_left_of_exp_lower_bound
    (c₁ := Real.exp (-((1 / 2 : ℝ) ^ (-p)))) (r := 1 / 2) hp hσ hCritical hLeft
    (Real.exp_pos _) (by norm_num) ?_ hU hOrigin
  intro x hx hxHalf
  exact gevreyBump_lower_near_zero hp hx hxHalf

/-- Reflection about the midpoint transfers the lower-order obstruction to one.

Math Workspace anchor: h-318533616a8b7624
-/
theorem gevreyBump_not_gevreyOn_one {p σ : ℝ}
    (hp : 0 < p) (hσ : 1 ≤ σ) (hCritical : σ < 1 + p⁻¹)
    {U : Set ℝ} (hU : IsOpen U) (hEnd : (1 : ℝ) ∈ U) :
    ¬ GevreyOn σ (gevreyBump p) U := by
  intro hBump
  have hReflection : GevreyOn σ (fun x : ℝ => gevreyBump p (1 - x))
      ((fun x : ℝ => 1 - x) ⁻¹' U) := by
    simpa only [neg_mul, one_mul, neg_add_eq_sub] using
      hBump.affine hU (-1) 1 (by norm_num)
  have hSymm : (fun x : ℝ => gevreyBump p (1 - x)) = gevreyBump p := by
    funext x
    unfold gevreyBump
    rw [show 1 - (1 - x) = x by ring]
    exact mul_comm _ _
  rw [hSymm] at hReflection
  have hOpen : IsOpen ((fun x : ℝ => 1 - x) ⁻¹' U) :=
    hU.preimage (continuous_const.sub continuous_id)
  have hZero : (0 : ℝ) ∈ (fun x : ℝ => 1 - x) ⁻¹' U := by
    simpa using hEnd
  exact gevreyBump_not_gevreyOn_zero hp hσ hCritical hOpen hZero hReflection

end MathLibrary.Analysis
