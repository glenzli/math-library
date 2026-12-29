import MathLibrary.GeometricMeasureTheory.RadialBarycenterFirstMode.RadialSphereAntipodal
import MathLibrary.GeometricMeasureTheory.RadialGraphPositionIntegral.RadialGraphPositionIntegral
import MathLibrary.GeometricMeasureTheory.RadialEqualVolumeTaylor.BinomialPowerTail

noncomputable section

open MeasureTheory Metric

namespace MathLibrary.GeometricMeasureTheory

local notation "𝔼[" m "]" => EuclideanSpace ℝ (Fin (m + 1))
local notation "𝕊[" m "]" => sphere (0 : 𝔼[m]) 1

/-- If the actual radial region has zero position integral, the first spherical
mode of its height is bounded by a dimension constant times the squared height integral.

Math Workspace anchor: h-99cc76787eff9994
-/
theorem radial_barycenter_first_mode_bound {m : ℕ} {u : 𝕊[m] → ℝ}
    (hu : Continuous u) (hBand : ∀ θ, |u θ| ≤ (1 / 2 : ℝ))
    (hCenter : (∫ x in radial_graph_domain (fun θ => 1 + u θ), x ∂(volume : Measure 𝔼[m])) = 0) :
    ‖∫ θ, u θ • (θ : 𝔼[m]) ∂radialSphereArea m‖ ≤
      ((2 : ℝ) ^ (m + 2) / ((m + 2 : ℕ) : ℝ)) * ∫ θ, u θ ^ 2 ∂radialSphereArea m := by
  let r (θ : 𝕊[m]) := 1 + u θ
  let μ := radialSphereArea m
  let n : ℝ := ((m + 2 : ℕ) : ℝ)
  let w (θ : 𝕊[m]) : 𝔼[m] := u θ • θ.val
  let tail (θ : 𝕊[m]) : 𝔼[m] := binomialPowerTail (m + 2) 2 (u θ) • θ.val
  have hn : 0 < n := by dsimp [n]; positivity
  have hr : Continuous r := continuous_const.add hu
  have hPositive (θ : 𝕊[m]) : 0 < r θ := by
    dsimp [r]
    linarith [(abs_le.mp (hBand θ)).1]
  have hMoment : (∫ θ, r θ ^ (m + 2) • (θ : 𝔼[m]) ∂μ) = 0 := by
    have h := integral_radial_graph_position hr hPositive
    change (∫ x in radial_graph_domain r, x ∂(volume : Measure 𝔼[m])) = 0 at hCenter
    rw [hCenter] at h
    exact (smul_eq_zero.mp h.symm).resolve_left (by positivity)
  have hVec : Integrable (fun θ : 𝕊[m] => (θ : 𝔼[m])) μ :=
    continuous_subtype_val.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hLin : Integrable w μ :=
    (hu.smul continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hTail : Integrable tail μ :=
    Continuous.integrable_of_hasCompactSupport
      (((continuous_binomialPowerTail (m + 2) 2).comp hu).smul continuous_subtype_val)
      (HasCompactSupport.of_compactSpace _)
  have hExpansion (θ : 𝕊[m]) : r θ ^ (m + 2) • (θ : 𝔼[m]) = θ.val + n • w θ + tail θ := by
    change (1 + u θ) ^ (m + 2) • (θ : 𝔼[m]) = _
    rw [one_add_pow_eq_linear_add_tail (by omega : 1 ≤ m + 2)]
    simp only [add_smul, one_smul, mul_smul, n, w, tail]
  have hSplit : (∫ θ, r θ ^ (m + 2) • (θ : 𝔼[m]) ∂μ) = n • (∫ θ, w θ ∂μ) + ∫ θ, tail θ ∂μ := by
    calc
      _ = ∫ θ, θ.val + n • w θ + tail θ ∂μ := integral_congr_ae (Filter.Eventually.of_forall hExpansion)
      _ = _ := by
        have hScaled : Integrable (fun θ => n • w θ) μ := hLin.smul n
        have hLeading : Integrable (fun θ => θ.val + n • w θ) μ := hVec.add hScaled
        have hZero : (∫ θ : 𝕊[m], (θ : 𝔼[m]) ∂μ) = 0 := radial_sphere_position_integral_zero m
        rw [integral_add hLeading hTail, integral_add hVec hScaled, integral_smul, hZero, zero_add]
  have hCancel : n • (∫ θ, w θ ∂μ) = -(∫ θ, tail θ ∂μ) :=
    eq_neg_iff_add_eq_zero.mpr (hSplit.symm.trans hMoment)
  have hBound (θ : 𝕊[m]) : ‖tail θ‖ ≤ (2 : ℝ) ^ (m + 2) * u θ ^ 2 := by
    dsimp [tail]
    rw [norm_smul, Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp θ.prop, mul_one]
    simpa using abs_binomialPowerTail_le (m + 2) 2 (by norm_num)
      ((hBand θ).trans (by norm_num : (1 / 2 : ℝ) ≤ 1)) (le_refl (1 : ℝ))
  have hIntBound : Integrable (fun θ => (2 : ℝ) ^ (m + 2) * u θ ^ 2) μ :=
    ((hu.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _
  have hEstimate : n * ‖∫ θ, w θ ∂μ‖ ≤ (2 : ℝ) ^ (m + 2) * ∫ θ, u θ ^ 2 ∂μ := by
    calc
      _ = ‖n • (∫ θ, w θ ∂μ)‖ := by rw [norm_smul, Real.norm_of_nonneg hn.le]
      _ = ‖∫ θ, tail θ ∂μ‖ := by rw [hCancel, norm_neg]
      _ ≤ ∫ θ, ‖tail θ‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ θ, (2 : ℝ) ^ (m + 2) * u θ ^ 2 ∂μ := integral_mono hTail.norm hIntBound hBound
      _ = _ := integral_const_mul _ _
  change ‖∫ θ, w θ ∂μ‖ ≤ ((2 : ℝ) ^ (m + 2) / n) * ∫ θ, u θ ^ 2 ∂μ
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hn).mpr (by simpa only [mul_comm] using hEstimate)

end MathLibrary.GeometricMeasureTheory
