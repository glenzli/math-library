import MathLibrary.GeometricMeasureTheory.SobolevDirectionalDifference.SobolevL1Translation
import MathLibrary.GeometricMeasureTheory.SobolevDirectionalDifference.SobolevWeakDirectionalIntegral
import MathLibrary.GeometricMeasureTheory.SobolevDirectionalDifference.BVIntervalDifferenceQuotient

/-! # Strong L¹ convergence of directional Sobolev difference quotients -/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

namespace MathLibrary.GeometricMeasureTheory

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

/-- The actual directional difference quotient is the average of the weak
derivative on the corresponding straight line segment.

Math Workspace anchor: h-6e4e3d9a47f01f49
-/
theorem ae_sobolev_difference_quotient_eq_average {n : ℕ} {u g : 𝔼[n] → ℝ} {v : 𝔼[n]} {r : ℝ}
    (hr : 0 < r) (hu : Integrable u volume) (hg : Integrable g volume) (hgMeas : Measurable g)
    (hWeak : HasWeakDirectionalDerivative u g v) :
    (fun x => (u (x + r • v) - u x) / r) =ᵐ[volume] fun x => ∫ t in Ioc (0 : ℝ) 1, g (x + t • (r • v)) := by
  filter_upwards [ae_sobolev_difference_eq_line_integral hr.le hu hg hgMeas hWeak] with x hx
  change u (x + r • v) - u x = ∫ t in Ioc 0 r, g (x + t • v) at hx
  have hChange := intervalIntegral.integral_comp_mul_right (fun t : ℝ => g (x + t • v))
    (a := 0) (b := 1) hr.ne'
  rw [zero_mul, one_mul, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le hr.le, smul_eq_mul] at hChange
  change (u (x + r • v) - u x) / r = _
  rw [hx, div_eq_mul_inv, mul_comm]
  simpa only [smul_smul] using hChange.symm

private theorem norm_sub_sobolev_average_le {n : ℕ} {g : 𝔼[n] → ℝ}
    (hg : Integrable g volume) (hMeas : Measurable g) (w : 𝔼[n]) :
    (∫ x, ‖(∫ t in Ioc (0 : ℝ) 1, g (x + t • w)) - g x‖) ≤
      ∫ t in Ioc (0 : ℝ) 1, ∫ x, ‖g (x + t • w) - g x‖ := by
  let ν := (volume : Measure ℝ).restrict (Ioc 0 1)
  have hProd := integrable_sobolev_translated_product hg hMeas w 1
  have hNormProd := (hProd.sub (hg.comp_fst ν)).norm
  have hBound (x : 𝔼[n]) (hx : Integrable (fun t : ℝ => g (x + t • w)) ν) :
      ‖(∫ t, g (x + t • w) ∂ν) - g x‖ ≤ ∫ t, ‖g (x + t • w) - g x‖ ∂ν := by
    have hConst : (∫ _ : ℝ, g x ∂ν) = g x := by
      rw [integral_const, MeasureTheory.measureReal_def]
      simp [ν, Real.volume_Ioc]
    calc
      _ = ‖∫ t, g (x + t • w) - g x ∂ν‖ := by rw [integral_sub hx (integrable_const _), hConst]
      _ ≤ _ := norm_integral_le_integral_norm _
  calc
    _ ≤ ∫ x : 𝔼[n], ∫ t, ‖g (x + t • w) - g x‖ ∂ν := by
      exact integral_mono_ae (hProd.integral_prod_left.sub hg).norm hNormProd.integral_prod_left
        (hProd.prod_right_ae.mono hBound)
    _ = _ := integral_integral_swap (f := fun x t => ‖g (x + t • w) - g x‖) hNormProd

/-- A genuine integrable weak directional derivative is the strong L¹ limit
of the forward difference quotient as the step decreases to zero.

Math Workspace anchor: h-b675ef070bc72996
-/
theorem tendsto_sobolev_directional_difference_quotient {n : ℕ} {u g : 𝔼[n] → ℝ} {v : 𝔼[n]}
    (hu : Integrable u volume) (hg : Integrable g volume)
    (hWeak : HasWeakDirectionalDerivative u g v) :
    Tendsto (fun r : ℝ => ∫ x, ‖(u (x + r • v) - u x) / r - g x‖) (𝓝[>] 0) (𝓝 0) := by
  let g₀ := hg.aestronglyMeasurable.mk g
  have hGeq : g =ᵐ[volume] g₀ := hg.aestronglyMeasurable.ae_eq_mk
  have hG : Integrable g₀ volume := hg.congr hGeq
  have hMeas : Measurable g₀ := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hWeak₀ : HasWeakDirectionalDerivative u g₀ v := by
    intro φ hφ hCompact
    rw [hWeak φ hφ hCompact, integral_congr_ae (hGeq.mono fun x hx => congrArg (φ x * ·) hx)]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hTranslation := Metric.tendsto_nhds.mp (tendsto_integral_norm_sub_translate hG)
    (ε / 2) (by positivity)
  obtain ⟨δ, hδ, hBall⟩ := Metric.mem_nhds_iff.mp hTranslation
  have hDenom : 0 < 1 + ‖v‖ := by positivity
  filter_upwards [Ioo_mem_nhdsGT (show 0 < δ / (1 + ‖v‖) by positivity)] with r hr
  have hRadius : r * (1 + ‖v‖) < δ := (lt_div_iff₀ hDenom).mp hr.2
  have hTranslateBound (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
      (∫ x : 𝔼[n], ‖g₀ (x + t • (r • v)) - g₀ x‖) ≤ ε / 2 := by
    have hShift : ‖t • (r • v)‖ < δ := by
      calc
        _ = t * (r * ‖v‖) := by rw [norm_smul, norm_smul,
          Real.norm_of_nonneg ht.1.le, Real.norm_of_nonneg hr.1.le]
        _ ≤ r * ‖v‖ := mul_le_of_le_one_left (mul_nonneg hr.1.le (norm_nonneg _)) ht.2
        _ < δ := by linarith only [hRadius, hr.1]
    have h : dist (∫ x : 𝔼[n], ‖g₀ (x + t • (r • v)) - g₀ x‖) 0 < ε / 2 :=
      hBall (show t • (r • v) ∈ ball (0 : 𝔼[n]) δ by simpa using hShift)
    exact (le_abs_self _).trans (by simpa only [Real.dist_eq, sub_zero] using h.le)
  have hAE := (ae_sobolev_difference_quotient_eq_average hr.1 hu hG hMeas hWeak₀).and hGeq
  have hEq : (∫ x, ‖(u (x + r • v) - u x) / r - g x‖) =
      ∫ x, ‖(∫ t in Ioc (0 : ℝ) 1, g₀ (x + t • (r • v))) - g₀ x‖ :=
    integral_congr_ae (hAE.mono fun x ⟨hAverage, hValue⟩ => by
      change (u (x + r • v) - u x) / r = ∫ t in Ioc (0 : ℝ) 1, g₀ (x + t • (r • v)) at hAverage
      change ‖(u (x + r • v) - u x) / r - g x‖ = ‖(∫ t in Ioc (0 : ℝ) 1, g₀ (x + t • (r • v))) - g₀ x‖
      rw [hAverage, hValue])
  let ν := (volume : Measure ℝ).restrict (Ioc 0 1)
  have hProduct := integrable_sobolev_translated_product hG hMeas (r • v) 1
  have hIntegrable := (hProduct.sub (hG.comp_fst ν)).norm.integral_prod_right
  have hConst : (∫ _ : ℝ, ε / 2 ∂ν) = ε / 2 := by
    rw [integral_const, MeasureTheory.measureReal_def]
    simp [ν, Real.volume_Ioc]
  have hBound : (∫ x, ‖(u (x + r • v) - u x) / r - g x‖) ≤ ε / 2 := by
    rw [hEq, ← hConst]
    exact (norm_sub_sobolev_average_le hG hMeas (r • v)).trans
      (integral_mono_ae hIntegrable (integrable_const _) <|
        (ae_restrict_mem measurableSet_Ioc).mono hTranslateBound)
  have hNonnegative : 0 ≤ ∫ x, ‖(u (x + r • v) - u x) / r - g x‖ :=
    integral_nonneg fun _ => norm_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hNonnegative]
  linarith only [hBound, hε]

end MathLibrary.GeometricMeasureTheory
