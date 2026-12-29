import MathLibrary.MathematicalRelativity.FLRWAngularGeometry
import MathLibrary.MathematicalRelativity.ThinLensMassSheet

/-! The FLRW angular-distance contribution to the thin-lens time factor. -/

open scoped Interval

namespace MathLibrary.MathematicalRelativity

/-- Physical radial distance along a redshift interval in a fixed dimensionless history `E`.
Math Workspace anchor: h-fa7a6a1657d2bd5a -/
noncomputable def thinLensFLRWNullDistance (E : ℝ → ℝ) (c H za zb : ℝ) : ℝ :=
  ∫ z in za..zb, c / (H * E z)

/-- The radial coordinate in units of the curvature length `c * ell / H`.
Math Workspace anchor: h-fa7a6a1657d2bd5a -/
noncomputable def thinLensFLRWRadialCoordinate (E : ℝ → ℝ) (c H ell za zb : ℝ) : ℝ :=
  thinLensFLRWNullDistance E c H za zb / (c * ell / H)

/-- The physical screen radius at the receiving redshift, including the scale factor there.
Math Workspace anchor: h-fa7a6a1657d2bd5a -/
noncomputable def thinLensFLRWScreenRadius (E : ℝ → ℝ) (K : FLRWCurvatureSign)
    (c H ell za zb : ℝ) : ℝ :=
  (c * ell / H) / (1 + zb) * flrwSpatialRadius K (thinLensFLRWRadialCoordinate E c H ell za zb)

/-- The angular distance is the square root of the physical area per unit solid angle.
Math Workspace anchor: h-fa7a6a1657d2bd5a -/
noncomputable def thinLensFLRWAngularDistance (E : ℝ → ℝ) (K : FLRWCurvatureSign)
    (c H ell za zb : ℝ) (sky : OpticalScreenMatrix) : ℝ :=
  flrwAngularDiameterDistance (thinLensFLRWScreenRadius E K c H ell za zb) sky

/-- The time factor uses the observer–lens, observer–source and lens–source distances.
Math Workspace anchor: h-fa7a6a1657d2bd5a -/
noncomputable def thinLensFLRWTimeFactor (E : ℝ → ℝ) (K : FLRWCurvatureSign)
    (c H ell zd zs : ℝ) (skyD skyS skyDS : OpticalScreenMatrix) : ℝ :=
  (1 + zd) * thinLensFLRWAngularDistance E K c H ell 0 zd skyD *
    thinLensFLRWAngularDistance E K c H ell 0 zs skyS /
    (c * thinLensFLRWAngularDistance E K c H ell zd zs skyDS)

variable {c H H' ell za zb zd zs : ℝ}

/-- The fixed expansion integral factors out the single dimensional Hubble length.
Math Workspace anchor: h-fa7a6a1657d2bd5a -/
theorem thin_lens_flrw_null_distance_eq (E : ℝ → ℝ) (c H za zb : ℝ) :
    thinLensFLRWNullDistance E c H za zb = (c / H) * (∫ z in za..zb, (E z)⁻¹) := by
  have hIntegrand : (fun z : ℝ => c / (H * E z)) = fun z => (c / H) * (E z)⁻¹ := by
    funext z
    rw [div_mul_eq_div_div, div_eq_mul_inv (c / H)]
  unfold thinLensFLRWNullDistance
  rw [hIntegrand, intervalIntegral.integral_const_mul]

/-- Changing `H` alone leaves the curvature-normalized separation unchanged.
Math Workspace anchor: h-fa7a6a1657d2bd5a -/
theorem thin_lens_flrw_radial_coordinate_eq (E : ℝ → ℝ)
    (hc : c ≠ 0) (hH : H ≠ 0) (hEll : ell ≠ 0) :
    thinLensFLRWRadialCoordinate E c H ell za zb = (∫ z in za..zb, (E z)⁻¹) / ell := by
  unfold thinLensFLRWRadialCoordinate
  rw [thin_lens_flrw_null_distance_eq]
  field_simp

/-- At fixed redshifts the physical screen radius carries just one power of the Hubble length.
Math Workspace anchor: h-fa7a6a1657d2bd5a -/
theorem thin_lens_flrw_screen_radius_scale (E : ℝ → ℝ) (K : FLRWCurvatureSign)
    (hc : c ≠ 0) (hH : H ≠ 0) (hH' : H' ≠ 0) (hEll : ell ≠ 0) :
    thinLensFLRWScreenRadius E K c H' ell za zb =
      (H / H') * thinLensFLRWScreenRadius E K c H ell za zb := by
  unfold thinLensFLRWScreenRadius
  rw [thin_lens_flrw_radial_coordinate_eq E hc hH' hEll,
    thin_lens_flrw_radial_coordinate_eq E hc hH hEll]
  have hLength : c * ell / H' = (H / H') * (c * ell / H) := by
    field_simp
  rw [hLength, mul_div_assoc, mul_assoc]

/-- On the regular positive-radius branch, the actual angular-area distance has this scaling.
Math Workspace anchor: h-fa7a6a1657d2bd5a -/
theorem thin_lens_flrw_angular_distance_scale (E : ℝ → ℝ) (K : FLRWCurvatureSign)
    (hc : c ≠ 0) (hH : 0 < H) (hH' : 0 < H') (hEll : ell ≠ 0)
    {sky : OpticalScreenMatrix} (hSky : sky.det ≠ 0)
    (hRadius : 0 < thinLensFLRWScreenRadius E K c H ell za zb) :
    thinLensFLRWAngularDistance E K c H' ell za zb sky =
      (H / H') * thinLensFLRWAngularDistance E K c H ell za zb sky := by
  have hScale := thin_lens_flrw_screen_radius_scale (za := za) (zb := zb) E K hc hH.ne' hH'.ne' hEll
  have hRadius' : 0 < thinLensFLRWScreenRadius E K c H' ell za zb := by
    rw [hScale]
    exact mul_pos (div_pos hH hH') hRadius
  unfold thinLensFLRWAngularDistance
  rw [flrw_angular_diameter_distance_eq hRadius' hSky,
    flrw_angular_diameter_distance_eq hRadius hSky, hScale]

/-- In a fixed dimensionless FLRW history, the time factor at fixed redshifts scales as `1/H`.
Math Workspace anchor: h-fa7a6a1657d2bd5a -/
theorem thin_lens_flrw_time_factor_scale (E : ℝ → ℝ) (K : FLRWCurvatureSign)
    (hc : 0 < c) (hH : 0 < H) (hH' : 0 < H') (hEll : 0 < ell)
    {skyD skyS skyDS : OpticalScreenMatrix}
    (hSkyD : skyD.det ≠ 0) (hSkyS : skyS.det ≠ 0) (hSkyDS : skyDS.det ≠ 0)
    (hD : 0 < thinLensFLRWScreenRadius E K c H ell 0 zd)
    (hS : 0 < thinLensFLRWScreenRadius E K c H ell 0 zs)
    (hDS : 0 < thinLensFLRWScreenRadius E K c H ell zd zs) :
    thinLensFLRWTimeFactor E K c H' ell zd zs skyD skyS skyDS =
      (H / H') * thinLensFLRWTimeFactor E K c H ell zd zs skyD skyS skyDS := by
  have hDen : thinLensFLRWAngularDistance E K c H ell zd zs skyDS ≠ 0 := by
    unfold thinLensFLRWAngularDistance
    rw [flrw_angular_diameter_distance_eq hDS hSkyDS]
    exact hDS.ne'
  unfold thinLensFLRWTimeFactor
  rw [thin_lens_flrw_angular_distance_scale E K hc.ne' hH hH' hEll.ne' hSkyD hD,
    thin_lens_flrw_angular_distance_scale E K hc.ne' hH hH' hEll.ne' hSkyS hS,
    thin_lens_flrw_angular_distance_scale E K hc.ne' hH hH' hEll.ne' hSkyDS hDS]
  field_simp [hc.ne', hH.ne', hH'.ne', hDen]

/-- Replacing `H` by `factor * H` cancels the mass-sheet scaling of the dimensionless delay.
Math Workspace anchor: h-fa7a6a1657d2bd5a -/
theorem thin_lens_flrw_mass_sheet_compensation (E : ℝ → ℝ) (K : FLRWCurvatureSign)
    (hc : 0 < c) (hH : 0 < H) (hEll : 0 < ell) {factor : ℝ} (hFactor : 0 < factor)
    {skyD skyS skyDS : OpticalScreenMatrix}
    (hSkyD : skyD.det ≠ 0) (hSkyS : skyS.det ≠ 0) (hSkyDS : skyDS.det ≠ 0)
    (hD : 0 < thinLensFLRWScreenRadius E K c H ell 0 zd)
    (hS : 0 < thinLensFLRWScreenRadius E K c H ell 0 zs)
    (hDS : 0 < thinLensFLRWScreenRadius E K c H ell zd zs)
    (ψ : ThinLensScreen → ℝ) (β θ₁ θ₂ : ThinLensScreen) :
    thinLensFLRWTimeFactor E K c (factor * H) ell zd zs skyD skyS skyDS *
        thinLensFermatDifference (thinLensMassSheet factor ψ) (factor • β) θ₁ θ₂ =
      thinLensFLRWTimeFactor E K c H ell zd zs skyD skyS skyDS *
        thinLensFermatDifference ψ β θ₁ θ₂ := by
  rw [thin_lens_flrw_time_factor_scale E K hc hH (mul_pos hFactor hH) hEll hSkyD hSkyS hSkyDS
    hD hS hDS, thin_lens_mass_sheet_delay]
  field_simp [hH.ne', hFactor.ne']

end MathLibrary.MathematicalRelativity
