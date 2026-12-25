import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic

/-! # An everywhere differentiable map with no local inverse at the origin -/

open Filter Set
open scoped Topology

namespace MathLibrary.Analysis

/-- The zero extension of `t + 2 t² sin(1/t)`. The displayed formula also
gives zero at the origin in Lean's real field. -/
noncomputable def oscillatoryInverseMap (t : ℝ) : ℝ :=
  t + 2 * t ^ 2 * Real.sin t⁻¹

private theorem oscillatoryInverseMap_zero : oscillatoryInverseMap 0 = 0 := by
  simp [oscillatoryInverseMap]

private theorem oscillatoryInverseMap_hasDerivAt_zero : HasDerivAt oscillatoryInverseMap 1 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hbound : Tendsto (fun t : ℝ ↦ 2 * |t|) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.const_mul 2 |>.mono_left
      (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  have hterm : Tendsto (fun t : ℝ ↦ 2 * t * Real.sin t⁻¹) (𝓝[≠] 0) (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun t ↦ ?_) hbound
    rw [Real.dist_eq, sub_zero, abs_mul, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  have hlim : Tendsto (fun t : ℝ ↦ 1 + 2 * t * Real.sin t⁻¹) (𝓝[≠] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hterm
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  rw [slope_def_field, oscillatoryInverseMap_zero, sub_zero, sub_zero, oscillatoryInverseMap]
  field_simp [ht]

private theorem oscillatoryInverseMap_hasDerivAt_of_ne {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt oscillatoryInverseMap (1 + 4 * t * Real.sin t⁻¹ - 2 * Real.cos t⁻¹) t := by
  have hsin := (Real.hasDerivAt_sin t⁻¹).comp t (hasDerivAt_inv ht)
  have h := (hasDerivAt_id' t).add (((hasDerivAt_pow 2 t).const_mul 2).mul hsin)
  convert h using 1
  field_simp [ht]
  norm_num
  ring

/-- Positive phase points, indexed from the first positive integer. -/
noncomputable def oscillatoryDerivativeSample (n : ℕ) : ℝ :=
  ((↑(n + 1) : ℝ) * (2 * Real.pi))⁻¹

private theorem oscillatoryDerivativeSample_pos (n : ℕ) : 0 < oscillatoryDerivativeSample n := by
  have := Real.pi_pos
  unfold oscillatoryDerivativeSample
  positivity

private theorem oscillatoryDerivativeSample_tendsto :
    Tendsto oscillatoryDerivativeSample atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (2 * Real.pi)⁻¹
  change Tendsto (fun n : ℕ ↦ ((↑(n + 1) : ℝ) * (2 * Real.pi))⁻¹) atTop (𝓝 0)
  simpa only [Nat.cast_add, Nat.cast_one, mul_inv,
    one_div, zero_mul] using h

private theorem oscillatoryInverseMap_derivative_sample (n : ℕ) :
    HasDerivAt oscillatoryInverseMap (-1) (oscillatoryDerivativeSample n) := by
  have hn := oscillatoryDerivativeSample_pos n
  have hsin : Real.sin ((↑(n + 1) : ℝ) * (2 * Real.pi)) = 0 := by
    simpa only [zero_add, Real.sin_zero] using Real.sin_add_nat_mul_two_pi 0 (n + 1)
  simpa only [oscillatoryDerivativeSample, inv_inv, hsin, Real.cos_nat_mul_two_pi, mul_zero,
    mul_one, add_zero, show (1 : ℝ) - 2 = -1 by norm_num] using
    oscillatoryInverseMap_hasDerivAt_of_ne hn.ne'

private theorem oscillatoryInverseMap_pos {t : ℝ} (ht : 0 < t) (ht' : t < 1 / 2) :
    0 < oscillatoryInverseMap t := by
  have hl := mul_le_mul_of_nonneg_left (Real.neg_one_le_sin t⁻¹)
    (show (0 : ℝ) ≤ 2 * t ^ 2 by positivity)
  have hp := mul_pos ht (show 0 < 1 - 2 * t by linarith)
  dsimp [oscillatoryInverseMap]
  nlinarith

/-- The derivative at the origin is positive, while negative derivatives
arbitrarily near it force failures of injectivity in every neighborhood. -/
theorem oscillatory_inverse_map_properties :
    HasDerivAt oscillatoryInverseMap 1 0 ∧
    (∀ t : ℝ, t ≠ 0 → HasDerivAt oscillatoryInverseMap
      (1 + 4 * t * Real.sin t⁻¹ - 2 * Real.cos t⁻¹) t) ∧
    Differentiable ℝ oscillatoryInverseMap ∧
    Tendsto oscillatoryDerivativeSample atTop (𝓝 0) ∧
    (∀ n, 0 < oscillatoryDerivativeSample n ∧
      deriv oscillatoryInverseMap (oscillatoryDerivativeSample n) = -1) ∧
    (∀ s : Set ℝ, s ∈ 𝓝 0 → ¬ InjOn oscillatoryInverseMap s) ∧
    ¬ ContinuousAt (deriv oscillatoryInverseMap) 0 := by
  have h0 := oscillatoryInverseMap_hasDerivAt_zero
  have hd : Differentiable ℝ oscillatoryInverseMap := by
    intro t
    by_cases ht : t = 0
    · simpa only [ht] using h0.differentiableAt
    · exact (oscillatoryInverseMap_hasDerivAt_of_ne ht).differentiableAt
  have hphase (n : ℕ) := oscillatoryInverseMap_derivative_sample n
  have hlim := oscillatoryDerivativeSample_tendsto
  refine ⟨h0, fun _ ht ↦ oscillatoryInverseMap_hasDerivAt_of_ne ht, hd, hlim,
    fun n ↦ ⟨oscillatoryDerivativeSample_pos n, (hphase n).deriv⟩, ?_, ?_⟩
  · intro s hs hinj
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
    let δ : ℝ := min ε (1 / 2)
    have hδ : 0 < δ := lt_min hε (by norm_num)
    obtain ⟨n, hn⟩ := (hlim.eventually (Iio_mem_nhds hδ)).exists
    let t := oscillatoryDerivativeSample n
    have ht : 0 < t := oscillatoryDerivativeSample_pos n
    have htδ : t < δ := hn
    have hfilter : 𝓝[>] t ≤ 𝓝[≠] t :=
      nhdsWithin_mono _ (fun _ hx ↦ ne_of_gt hx)
    have hslope := (hphase n).tendsto_slope.mono_left hfilter
    have hevent : ∀ᶠ u in 𝓝[>] t, t < u ∧ u < δ ∧ slope oscillatoryInverseMap t u < 0 := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds htδ),
        hslope.eventually (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0))] with u htu hu hsl
      exact ⟨htu, hu, hsl⟩
    obtain ⟨u, htu, huδ, hsl⟩ := hevent.exists
    have hu : 0 < u := ht.trans htu
    have hdescending : oscillatoryInverseMap u < oscillatoryInverseMap t := by
      rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr htu), zero_mul, sub_neg] at hsl
      exact hsl
    have hpositive : oscillatoryInverseMap 0 < oscillatoryInverseMap u := by
      rw [oscillatoryInverseMap_zero]
      exact oscillatoryInverseMap_pos hu (huδ.trans_le (min_le_right _ _))
    obtain ⟨v, hv, heq⟩ := intermediate_value_Icc ht.le hd.continuous.continuousOn
      (show oscillatoryInverseMap u ∈ Icc (oscillatoryInverseMap 0) (oscillatoryInverseMap t)
        from ⟨hpositive.le, hdescending.le⟩)
    have hmem (x : ℝ) (hx : 0 ≤ x) (hxδ : x < δ) : x ∈ s := hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx]
      exact hxδ.trans_le (min_le_left _ _))
    exact (ne_of_lt (hv.2.trans_lt htu)) (hinj (hmem v hv.1 (hv.2.trans_lt htδ))
      (hmem u hu.le huδ) heq)
  · intro hc
    have hl := hc.tendsto.comp hlim
    have heq : (deriv oscillatoryInverseMap ∘ oscillatoryDerivativeSample) = fun _ ↦ (-1 : ℝ) :=
      funext fun n ↦ (hphase n).deriv
    rw [heq, h0.deriv] at hl
    have h : (1 : ℝ) = -1 := tendsto_nhds_unique hl tendsto_const_nhds
    norm_num at h

end MathLibrary.Analysis
