import MathLibrary.MathematicalRelativity.StationaryClockRedshift
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Static lapse under coordinate relabeling and a weak-field expansion -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

open Set
open StationaryChartData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Differential of the change of chart label `t' = κ * t`.
Math Workspace anchor: h-f122ac1a24c90560 -/
def scaleStaticTime (κ : ℝ) (u : ℝ × E) : ℝ × E := (κ * u.1, u.2)

/-- The metric in the rescaled clock label has lapse `N / κ`.
Math Workspace anchor: h-f122ac1a24c90560 -/
theorem static_time_rescale_metric (c κ : ℝ) (hκ : 0 < κ) (N : E → ℝ)
    (h : E → E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (x : E) (u v : ℝ × E) :
    (static c (fun y => N y / κ) h).pairing x (scaleStaticTime κ u) (scaleStaticTime κ v) =
      (static c N h).pairing x u v := by
  simp [scaleStaticTime, StationaryChartData.static, StationaryChartData.pairing]
  field_simp

/-- Coordinate momentum scales as the coordinate generator does. In contrast,
actual proper duration and the actual normalized clock frequency are invariant.
Math Workspace anchor: h-f122ac1a24c90560 -/
theorem static_time_rescale_clock_readouts (c κ : ℝ) (hκ : 0 < κ) (N : E → ℝ)
    (h : E → E →ₗ[ℝ] E →ₗ[ℝ] ℝ) {x : E} (hN : 0 < N x) (k : ℝ × E) (dt : ℝ) :
    let old := static c N h
    let new := static c (fun y => N y / κ) h
    new.coordinateEnergy x (scaleStaticTime κ k) = old.coordinateEnergy x k / κ ∧
      (N x / κ) * (κ * dt) = N x * dt ∧
      new.clockFrequency x (scaleStaticTime κ k) = old.clockFrequency x k := by
  intro old new
  have hClock : scaleStaticTime κ (old.clockTangent x) = new.clockTangent x := by
    apply Prod.ext
    · change κ * (N x)⁻¹ = (N x / κ)⁻¹
      field_simp [hN.ne', hκ.ne']
    · rfl
  refine ⟨?_, ?_, ?_⟩
  · simp [old, new, coordinateEnergy, timeAxis, scaleStaticTime, pairing, StationaryChartData.static]
    field_simp
  · field_simp
  · change new.pairing x (scaleStaticTime κ k) (new.clockTangent x) =
      old.pairing x k (old.clockTangent x)
    rw [← hClock]
    exact static_time_rescale_metric c κ hκ N h x k (old.clockTangent x)

/-- Both endpoint readouts are preserved by the actual time-coordinate change,
so their frequency ratio is preserved as well.
Math Workspace anchor: h-f122ac1a24c90560 -/
theorem static_time_rescale_frequency_ratio (c κ : ℝ) (hκ : 0 < κ) (N : E → ℝ)
    (h : E → E →ₗ[ℝ] E →ₗ[ℝ] ℝ) {xₑ xᵣ : E} (he : 0 < N xₑ) (hr : 0 < N xᵣ)
    (kₑ kᵣ : ℝ × E) :
    let old := static c N h
    let new := static c (fun y => N y / κ) h
    new.clockFrequency xᵣ (scaleStaticTime κ kᵣ) /
      new.clockFrequency xₑ (scaleStaticTime κ kₑ) =
      old.clockFrequency xᵣ kᵣ / old.clockFrequency xₑ kₑ := by
  intro old new
  rw [(static_time_rescale_clock_readouts c κ hκ N h hr kᵣ 0).2.2,
    (static_time_rescale_clock_readouts c κ hκ N h he kₑ 0).2.2]

/-- The spatial time-time Christoffel component obtained by raising the
covector `½ d(g_tt)` using the Riemannian spatial form at the point.
Math Workspace anchor: h-0566d1aaf90d0b80 -/
def staticTimeTimeSpatial (c : ℝ) (N : E → ℝ) (H : E ≃ₗ[ℝ] (E →L[ℝ] ℝ)) (x : E) : E :=
  H.symm ((1 / 2 : ℝ) • fderiv ℝ (fun y => (c * N y) ^ 2) x)

/-- The spatial time-time coordinate formula is the static Koszul identity
with the actual metric time coefficient. The two time differentiations
vanish because the metric has no dependence on the time label.
Math Workspace anchor: h-0566d1aaf90d0b80 -/
theorem static_time_time_metric_identity (c : ℝ) (N : E → ℝ) (h : E → E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (H : E ≃ₗ[ℝ] (E →L[ℝ] ℝ)) (x : E) (hH : ∀ u w, h x u w = H u w) (w : E) :
    let G := static c N h
    2 * G.pairing x (0, staticTimeTimeSpatial c N H x) (0, w) =
      -fderiv ℝ (fun y => G.pairing y (timeAxis (E := E)) timeAxis) x w := by
  intro G
  have hMetric : (fun y => G.pairing y (timeAxis (E := E)) timeAxis) = fun y => (c * N y) ^ 2 := by
    funext y
    simp [G, StationaryChartData.static, StationaryChartData.pairing, timeAxis]
  rw [hMetric]
  simp only [G, StationaryChartData.static, StationaryChartData.pairing, zero_mul, mul_zero,
    zero_add, zero_sub, hH, staticTimeTimeSpatial, LinearEquiv.apply_symm_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

/-- A constant-position clock has `U^t = N⁻¹`; the spatial covariant
acceleration is the time-time Christoffel component multiplied by `(U^t)^2`.
Math Workspace anchor: h-0566d1aaf90d0b80 -/
def staticClockSpatialAcceleration (c : ℝ) (N : E → ℝ)
    (H : E ≃ₗ[ℝ] (E →L[ℝ] ℝ)) (x : E) : E :=
  ((N x) ^ 2)⁻¹ • staticTimeTimeSpatial c N H x

private theorem log_lapse_fderiv (N : E → ℝ) {x : E}
    (hN : 0 < N x) (hDiff : DifferentiableAt ℝ N x) :
    fderiv ℝ (fun y => Real.log (N y)) x = (N x)⁻¹ • fderiv ℝ N x :=
  ((Real.hasDerivAt_log hN.ne').comp_hasFDerivAt x hDiff.hasFDerivAt).fderiv

/-- Applying the static coordinate connection to a real constant-position
clock yields the actual spatial gradient formula (12.3).
Math Workspace anchor: h-0566d1aaf90d0b80 -/
theorem static_clock_acceleration_eq (c : ℝ) (N : E → ℝ)
    (H : E ≃ₗ[ℝ] (E →L[ℝ] ℝ)) {x : E} (hN : 0 < N x) (hDiff : DifferentiableAt ℝ N x) :
    staticClockSpatialAcceleration c N H x =
      c ^ 2 • H.symm (fderiv ℝ (fun y => Real.log (N y)) x) := by
  rw [log_lapse_fderiv N hN hDiff]
  have hG := ((hDiff.hasFDerivAt.const_mul c).pow 2).fderiv
  simp only [staticClockSpatialAcceleration, staticTimeTimeSpatial, hG, map_smul, smul_smul]
  congr 1
  norm_num [nsmul_eq_mul]
  field_simp

/-- The spatial derivative of the logarithmic lapse and the proper
acceleration vector are invariant under positive time-coordinate rescaling.
Math Workspace anchor: h-f122ac1a24c90560 -/
theorem static_time_rescale_acceleration (c κ : ℝ) (hκ : 0 < κ) (N : E → ℝ)
    (H : E ≃ₗ[ℝ] (E →L[ℝ] ℝ)) {x : E} (hN : 0 < N x) (hDiff : DifferentiableAt ℝ N x) :
    let N' := fun y => N y / κ
    H.symm (fderiv ℝ (fun y => Real.log (N' y)) x) =
      H.symm (fderiv ℝ (fun y => Real.log (N y)) x) ∧
    staticClockSpatialAcceleration c N' H x = staticClockSpatialAcceleration c N H x := by
  intro N'
  have hN' : 0 < N' x := div_pos hN hκ
  have hDeriv : HasFDerivAt N' (κ⁻¹ • fderiv ℝ N x) x := by
    simpa [N', div_eq_mul_inv, mul_comm] using hDiff.hasFDerivAt.const_mul κ⁻¹
  have hLog : fderiv ℝ (fun y => Real.log (N' y)) x =
      fderiv ℝ (fun y => Real.log (N y)) x := by
    rw [log_lapse_fderiv N' hN' hDeriv.differentiableAt, log_lapse_fderiv N hN hDiff,
      hDeriv.fderiv, smul_smul]
    congr 1
    change (N x / κ)⁻¹ * κ⁻¹ = (N x)⁻¹
    field_simp [hN.ne', hκ.ne']
  constructor
  · rw [hLog]
  · rw [static_clock_acceleration_eq c N' H hN' hDeriv.differentiableAt,
      static_clock_acceleration_eq c N H hN hDiff, hLog]

/-- The exact signed remainder and uniform bound for the weak-field frequency
ratio, with the same denominator and constant as in the source.
Math Workspace anchor: h-0566d1aaf90d0b80 -/
theorem static_weak_field_remainder {pₑ pᵣ ε : ℝ}
    (he : |pₑ| ≤ ε) (hr : |pᵣ| ≤ ε) (hε : ε < 1) :
    let rem := -(pᵣ * (pₑ - pᵣ)) / (1 + pᵣ)
    (1 + pₑ) / (1 + pᵣ) = 1 + (pₑ - pᵣ) + rem ∧
    |rem| ≤ 2 * ε ^ 2 / (1 - ε) := by
  intro rem
  have hε0 := (abs_nonneg pₑ).trans he
  have hPos : 0 < 1 - ε := sub_pos.mpr hε
  have hDen : 1 - ε ≤ 1 + pᵣ := by linarith [neg_abs_le pᵣ]
  have hDenPos := hPos.trans_le hDen
  have hDiff : |pₑ - pᵣ| ≤ 2 * ε := by
    calc
      _ ≤ |pₑ| + |pᵣ| := abs_sub _ _
      _ ≤ 2 * ε := by linarith
  refine ⟨?_, ?_⟩
  · dsimp only [rem]
    field_simp [hDenPos.ne']
    ring
  · calc
      |rem| = |pᵣ| * |pₑ - pᵣ| / (1 + pᵣ) := by
        simp [rem, abs_div, abs_mul, abs_of_pos hDenPos]
      _ ≤ ε * (2 * ε) / (1 + pᵣ) :=
        div_le_div_of_nonneg_right (mul_le_mul hr hDiff (abs_nonneg _) hε0) hDenPos.le
      _ ≤ ε * (2 * ε) / (1 - ε) := div_le_div_of_nonneg_left (by positivity) hPos hDen
      _ = _ := by ring

/-- The expansion and bound apply to the actual frequency ratio on the
affine null ray in the static metric with the stated weak-field lapse.
Math Workspace anchor: h-0566d1aaf90d0b80 -/
theorem weak_field_frequency_remainder (c : ℝ) (hc : 0 < c) (Φ : E → ℝ)
    (h : E → E →ₗ[ℝ] E →ₗ[ℝ] ℝ) {γ : ℝ → ℝ × E} {a b ε : ℝ} (hab : a ≤ b)
    (hGeo : (static c (fun y => 1 + Φ y / c ^ 2) h).IsAffineGeodesicOn γ a b)
    (hNull : ∀ s ∈ Icc a b, (static c (fun y => 1 + Φ y / c ^ 2) h).pairing (γ s).2 (deriv γ s) (deriv γ s) = 0)
    (hFuture : ∀ s ∈ Icc a b, 0 < (deriv γ s).1)
    (hN : ∀ s ∈ Icc a b, 0 < 1 + Φ (γ s).2 / c ^ 2)
    (hₑ : |Φ (γ a).2 / c ^ 2| ≤ ε) (hᵣ : |Φ (γ b).2 / c ^ 2| ≤ ε) (hε : ε < 1) :
    let G := static c (fun y => 1 + Φ y / c ^ 2) h
    let pₑ := Φ (γ a).2 / c ^ 2
    let pᵣ := Φ (γ b).2 / c ^ 2
    let rem := -(pᵣ * (pₑ - pᵣ)) / (1 + pᵣ)
    G.clockFrequency (γ b).2 (deriv γ b) / G.clockFrequency (γ a).2 (deriv γ a) =
      1 + (pₑ - pᵣ) + rem ∧ |rem| ≤ 2 * ε ^ 2 / (1 - ε) := by
  intro G pₑ pᵣ rem
  rw [(static_clock_redshift c _ h hc hab hGeo hNull hFuture hN).2.2.2]
  exact static_weak_field_remainder hₑ hᵣ hε

/-- For that same lapse, the true fixed-position spatial acceleration is the
spatial gradient of the potential divided by the lapse.
Math Workspace anchor: h-0566d1aaf90d0b80 -/
theorem weak_field_static_clock_acceleration (c : ℝ) (hc : 0 < c) (Φ : E → ℝ)
    (H : E ≃ₗ[ℝ] (E →L[ℝ] ℝ)) {x : E} (hΦ : DifferentiableAt ℝ Φ x)
    (hN : 0 < 1 + Φ x / c ^ 2) :
    let N := fun y => 1 + Φ y / c ^ 2
    staticClockSpatialAcceleration c N H x =
      (N x)⁻¹ • H.symm (fderiv ℝ Φ x) := by
  intro N
  have hD : HasFDerivAt N ((c ^ 2)⁻¹ • fderiv ℝ Φ x) x := by
    simpa [N, div_eq_mul_inv, mul_comm] using
      (hΦ.hasFDerivAt.const_mul (c ^ 2)⁻¹).const_add 1
  rw [static_clock_acceleration_eq c N H hN hD.differentiableAt,
    log_lapse_fderiv N hN hD.differentiableAt, hD.fderiv]
  simp only [map_smul, smul_smul]
  congr 1
  field_simp

end

end MathLibrary.MathematicalRelativity
