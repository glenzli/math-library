import MathLibrary.MathematicalRelativity.EddingtonFinkelsteinRadialGeodesics
import MathLibrary.MathematicalRelativity.StaticClockCoordinateChanges
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Static Schwarzschild lapse, physical acceleration and endpoint readouts -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

open Set StationaryChartData

/-- The actual static clock rate in the exterior chart.
Math Workspace anchor: h-4d8d74c0327ce7ad -/
def schwarzschildLapse (rₛ r : ℝ) : ℝ := Real.sqrt (schwarzschildF rₛ r)

private theorem schwarzschild_static_F_pos {rₛ r : ℝ} (hₛ : 0 < rₛ) (hr : rₛ < r) :
    0 < schwarzschildF rₛ r :=
  sub_pos.mpr ((div_lt_one (hₛ.trans hr)).2 hr)

/-- The inverse spatial metric in the radial coordinate, represented as a
linear equivalence with its covectors.
Math Workspace anchor: h-4d8d74c0327ce7ad -/
def schwarzschildRadialDual (F : ℝ) (hF : F ≠ 0) : ℝ ≃ₗ[ℝ] (ℝ →L[ℝ] ℝ) where
  toFun u := ContinuousLinearMap.toSpanSingleton ℝ (u / F)
  invFun h := F * h 1
  left_inv u := by
    change F * (1 * (u / F)) = u
    field_simp
  right_inv h := by
    apply ContinuousLinearMap.ext
    intro w
    change w * ((F * h 1) / F) = h w
    rw [show (F * h 1) / F = h 1 by field_simp]
    change w • h 1 = h w
    rw [← h.map_smul]
    simp [smul_eq_mul]
  map_add' u w := by
    apply ContinuousLinearMap.ext
    intro z
    change z * ((u + w) / F) = z * (u / F) + z * (w / F)
    ring
  map_smul' k u := by
    apply ContinuousLinearMap.ext
    intro z
    change z * ((k * u) / F) = k * (z * (u / F))
    ring

/-- Static chart data for the radial spacetime obtained by keeping the angular
coordinates fixed.
Math Workspace anchor: h-4d8d74c0327ce7ad -/
def schwarzschildRadialStaticChart (c rₛ : ℝ) : StationaryChartData ℝ :=
  static c (schwarzschildLapse rₛ) (fun r => (schwarzschildF rₛ r)⁻¹ • LinearMap.mul ℝ ℝ)

/-- Its pairing is exactly the radial restriction of the original metric.
Math Workspace anchor: h-4d8d74c0327ce7ad -/
theorem schwarzschild_radial_static_pairing {rₛ r : ℝ} (hₛ : 0 < rₛ) (hr : rₛ < r)
    (c : ℝ) (u w : ℝ × ℝ) :
    (schwarzschildRadialStaticChart c rₛ).pairing r u w =
      schwarzschildExteriorPairing c rₛ r (0 : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ)
        (u.1,u.2,0) (w.1,w.2,0) := by
  have hF := schwarzschild_static_F_pos hₛ hr
  simp [schwarzschildRadialStaticChart, StationaryChartData.static, StationaryChartData.pairing,
    schwarzschildExteriorPairing, schwarzschildLapse, mul_pow, Real.sq_sqrt hF.le]
  ring

/-- The closed form of the norm of the proper acceleration of an exterior
constant-radius clock.
Math Workspace anchor: h-4d8d74c0327ce7ad -/
def schwarzschildStaticAcceleration (c rₛ r : ℝ) : ℝ :=
  c ^ 2 * rₛ / (2 * r ^ 2 * schwarzschildLapse rₛ r)

/-- The formula is obtained by computing the actual gradient and its norm in
the radial metric, with the prescribed stationary clock normalization.
Math Workspace anchor: h-4d8d74c0327ce7ad -/
theorem schwarzschild_static_acceleration_from_metric {c rₛ r : ℝ}
    (hc : 0 < c) (hₛ : 0 < rₛ) (hr : rₛ < r) :
    let F := schwarzschildF rₛ r
    let hF := (schwarzschild_static_F_pos hₛ hr).ne'
    let H := schwarzschildRadialDual F hF
    let A := staticClockSpatialAcceleration c (schwarzschildLapse rₛ) H r
    A = c ^ 2 * rₛ / (2 * r ^ 2) ∧
      Real.sqrt (A ^ 2 / F) = schwarzschildStaticAcceleration c rₛ r := by
  intro F hF H A
  have hr0 := hₛ.trans hr
  have hPos : 0 < F := schwarzschild_static_F_pos hₛ hr
  have hLapse : 0 < schwarzschildLapse rₛ r := Real.sqrt_pos.mpr hPos
  have hDS : HasDerivAt (schwarzschildLapse rₛ) ((1 / (2 * Real.sqrt F)) * (rₛ / r ^ 2)) r :=
    (Real.hasDerivAt_sqrt hF).comp r (schwarzschildF_hasDerivAt rₛ hr0.ne')
  have hDer := (Real.hasDerivAt_log hLapse.ne').comp r hDS
  have hCoeff : (schwarzschildLapse rₛ r)⁻¹ * ((1 / (2 * Real.sqrt F)) * (rₛ / r ^ 2)) =
      rₛ / (2 * r ^ 2 * F) := by
    change (Real.sqrt F)⁻¹ * ((1 / (2 * Real.sqrt F)) * (rₛ / r ^ 2)) = _
    have hFroot : (Real.sqrt F) ^ 2 = F := Real.sq_sqrt hPos.le
    have hRoot := Real.sqrt_pos.mpr hPos
    field_simp [hF, hRoot.ne', hr0.ne']
    exact hFroot.symm
  have hLog : HasDerivAt (fun y => Real.log (schwarzschildLapse rₛ y)) (rₛ / (2 * r ^ 2 * F)) r := by
    rwa [← hCoeff]
  have hFDer := hLog.hasFDerivAt.fderiv
  have hA : A = c ^ 2 * rₛ / (2 * r ^ 2) := by
    dsimp only [A]
    rw [static_clock_acceleration_eq c _ H hLapse hDS.differentiableAt, hFDer]
    change c ^ 2 * (F * (1 * (rₛ / (2 * r ^ 2 * F)))) = _
    field_simp
  refine ⟨hA, ?_⟩
  rw [hA, Real.sqrt_div' _ hPos.le,
    Real.sqrt_sq (show 0 ≤ c ^ 2 * rₛ / (2 * r ^ 2) by positivity)]
  unfold schwarzschildStaticAcceleration
  change (c ^ 2 * rₛ / (2 * r ^ 2)) / Real.sqrt F = c ^ 2 * rₛ / (2 * r ^ 2 * Real.sqrt F)
  ring

private theorem schwarzschild_two_radius_F_values {rₛ : ℝ} (hₛ : 0 < rₛ) :
    schwarzschildF rₛ (2 * rₛ) = 1 / 2 ∧ schwarzschildF rₛ (4 * rₛ) = 3 / 4 := by
  unfold schwarzschildF
  constructor <;> field_simp [hₛ.ne'] <;> ring

/-- The measured ratio for the actual outward affine ray between the specified
static observers, with the endpoint lapse data fixed by their radii.
Math Workspace anchor: h-4d8d74c0327ce7ad -/
theorem schwarzschild_static_two_radius_redshift {c rₛ : ℝ} (hc : 0 < c) (hₛ : 0 < rₛ)
    {γ : ℝ → ℝ × ℝ} {a b : ℝ} (hab : a ≤ b)
    (hGeo : (schwarzschildRadialStaticChart c rₛ).IsAffineGeodesicOn γ a b)
    (hNull : ∀ s ∈ Icc a b, (schwarzschildRadialStaticChart c rₛ).pairing
      (γ s).2 (deriv γ s) (deriv γ s) = 0)
    (hFuture : ∀ s ∈ Icc a b, 0 < (deriv γ s).1)
    (hExt : ∀ s ∈ Icc a b, rₛ < (γ s).2) (ha : (γ a).2 = 2 * rₛ) (hb : (γ b).2 = 4 * rₛ) :
    (schwarzschildRadialStaticChart c rₛ).clockFrequency (γ b).2 (deriv γ b) /
      (schwarzschildRadialStaticChart c rₛ).clockFrequency (γ a).2 (deriv γ a) =
        Real.sqrt (2 / 3) := by
  have hN (s : ℝ) (hs : s ∈ Icc a b) : 0 < schwarzschildLapse rₛ (γ s).2 :=
    Real.sqrt_pos.mpr (schwarzschild_static_F_pos hₛ (hExt s hs))
  have h := (static_clock_redshift c (schwarzschildLapse rₛ)
    (fun r => (schwarzschildF rₛ r)⁻¹ • LinearMap.mul ℝ ℝ) hc hab hGeo hNull hFuture hN).2.2.2
  change (schwarzschildRadialStaticChart c rₛ).clockFrequency (γ b).2 (deriv γ b) /
    (schwarzschildRadialStaticChart c rₛ).clockFrequency (γ a).2 (deriv γ a) =
      schwarzschildLapse rₛ (γ a).2 / schwarzschildLapse rₛ (γ b).2 at h
  obtain ⟨h2, h4⟩ := schwarzschild_two_radius_F_values hₛ
  rw [h, ha, hb, schwarzschildLapse, schwarzschildLapse, h2, h4,
    ← Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  norm_num

/-- The acceleration readout ratio differs from the frequency ratio by the
actual radial derivative and metric length factor in the acceleration formula.
Math Workspace anchor: h-4d8d74c0327ce7ad -/
theorem schwarzschild_static_two_radius_acceleration {c rₛ : ℝ} (hc : 0 < c) (hₛ : 0 < rₛ) :
    schwarzschildStaticAcceleration c rₛ (2 * rₛ) /
      schwarzschildStaticAcceleration c rₛ (4 * rₛ) = 4 * Real.sqrt (3 / 2) := by
  obtain ⟨h2, h4⟩ := schwarzschild_two_radius_F_values hₛ
  have hRatio : Real.sqrt (3 / 4) / Real.sqrt (1 / 2) = Real.sqrt (3 / 2) := by
    rw [← Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    norm_num
  have h2pos : 0 < Real.sqrt (1 / 2) := by positivity
  have h4pos : 0 < Real.sqrt (3 / 4) := by positivity
  rw [← hRatio]
  simp only [schwarzschildStaticAcceleration, schwarzschildLapse, h2, h4]
  field_simp [hc.ne', hₛ.ne', h2pos.ne', h4pos.ne']
  ring

end

end MathLibrary.MathematicalRelativity
