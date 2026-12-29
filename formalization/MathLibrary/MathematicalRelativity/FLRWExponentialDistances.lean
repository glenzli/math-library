import MathLibrary.MathematicalRelativity.FLRWOpticalEvolution
import MathLibrary.MathematicalRelativity.FLRWPhotonDistances
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic

/-! An actual normalized affine ray in the flat exponential FLRW chart and its distances. -/

open Filter Set
open scoped Topology

namespace MathLibrary.MathematicalRelativity

/-- The constant-Hubble flat scale factor, with value one at the receiving time.
Math Workspace anchor: h-56bb575e2579406f -/
noncomputable def flrwExponentialScale (H obs t : ℝ) : ℝ := Real.exp (H*(t-obs))

/-- A normalized, past-directed radial ray on the finite affine chart `u < 1/H`.
Math Workspace anchor: h-56bb575e2579406f -/
noncomputable def flrwExponentialRay (H obs u : ℝ) : ℝ × ℝ :=
  (obs + Real.log (1-H*u)/H, u/(1-H*u))

private theorem exponential_scale_derivative (H obs t : ℝ) :
    HasDerivAt (flrwExponentialScale H obs) (H*flrwExponentialScale H obs t) t := by
  have hd := (((hasDerivAt_id t).sub_const obs).const_mul H).exp
  simpa [flrwExponentialScale, mul_comm] using hd

private theorem affine_gap_derivative (H u : ℝ) :
    HasDerivAt (fun v : ℝ => 1-H*v) (-H) u := by
  simpa using ((hasDerivAt_id u).const_mul H).const_sub 1

private theorem affine_gap_pos {H u : ℝ} (hH : 0 < H) (hu : u < 1/H) :
    0 < 1-H*u := sub_pos.mpr
      (by simpa only [mul_comm] using (lt_div_iff₀ hH).mp hu)

private theorem exponential_scale_along_ray {H obs u : ℝ} (hH : 0 < H) (hu : u < 1/H) :
    flrwExponentialScale H obs (flrwExponentialRay H obs u).1 = 1-H*u := by
  change Real.exp (H*(obs+Real.log (1-H*u)/H-obs)) = 1-H*u
  convert Real.exp_log (affine_gap_pos hH hu) using 2
  field_simp [hH.ne']
  ring

private theorem exponential_ray_derivative {H obs u : ℝ} (hH : 0 < H) (hu : u < 1/H) :
    HasDerivAt (flrwExponentialRay H obs) (-(1-H*u)⁻¹, (1-H*u)⁻¹^2) u := by
  have hδ := affine_gap_pos hH hu
  have hg := affine_gap_derivative H u
  have hT : HasDerivAt (fun v : ℝ => obs + Real.log (1-H*v)/H) (-(1-H*u)⁻¹) u := by
    have h := (((Real.hasDerivAt_log hδ.ne').comp u hg).div_const H).const_add obs
    convert h using 1
    field_simp [hH.ne', hδ.ne']
  have hX : HasDerivAt (fun v : ℝ => v/(1-H*v)) ((1-H*u)⁻¹^2) u := by
    convert (hasDerivAt_id u).div hg hδ.ne' using 1
    change _ = (1*(1-H*u)-u*(-H))/(1-H*u)^2
    field_simp [hδ.ne']
    ring
  exact hT.prodMk hX

/-- The explicit ray is an affine null geodesic for the actual FLRW radial connection.
Math Workspace anchor: h-56bb575e2579406f -/
theorem flrw_exponential_ray_affine {H : ℝ} (hH : 0 < H) (obs : ℝ) :
    IsFLRWPastRadialNullOn (flrwExponentialScale H obs) (flrwExponentialRay H obs) (Iio (1/H)) := by
  intro u hu
  let γ := flrwExponentialRay H obs
  let a := flrwExponentialScale H obs
  have hδ := affine_gap_pos hH hu
  have hd := exponential_ray_derivative (obs := obs) hH hu
  have hs := exponential_scale_along_ray (obs := obs) hH hu
  have hv : deriv γ =ᶠ[𝓝 u] fun q => (-(1-H*q)⁻¹, (1-H*q)⁻¹^2) := by
    filter_upwards [Iio_mem_nhds hu] with q hq
    exact (exponential_ray_derivative (obs := obs) hH hq).deriv
  have hi := (affine_gap_derivative H u).inv hδ.ne'
  have hSecond := (hi.neg.prodMk (hi.pow 2)).congr_of_eventuallyEq hv
  refine ⟨hd.differentiableAt, ?_, ?_, ?_, ?_⟩
  · rw [hd.deriv]
    convert hSecond using 1
    have hda : deriv a (γ u).1 = H*a (γ u).1 := (exponential_scale_derivative H obs _).deriv
    change a (γ u).1 = 1-H*u at hs
    let δ : ℝ := 1-H*u
    have hδ0 : δ ≠ 0 := hδ.ne'
    apply Prod.ext
    · change -(a (γ u).1 * deriv a (γ u).1 * (δ⁻¹^2) * (δ⁻¹^2)) =
        -(-(-H)/δ^2)
      rw [hda, hs]
      change -(δ * (H*δ) * (δ⁻¹^2) * (δ⁻¹^2)) = _
      field_simp [hδ0]
    · change -(deriv a (γ u).1 / a (γ u).1 *
        ((-δ⁻¹)*(δ⁻¹^2)+(δ⁻¹^2)*(-δ⁻¹))) = 2*δ⁻¹^(2-1)*(-(-H)/δ^2)
      rw [hda, hs]
      change -(H*δ/δ * ((-δ⁻¹)*(δ⁻¹^2)+(δ⁻¹^2)*(-δ⁻¹))) = _
      simp only [Nat.reduceSub, pow_one]
      field_simp [hδ0]
      ring
  · rw [hd.deriv]
    simp only [flrwRadialPairing]
    change -(-(1-H*u)⁻¹) * (-(1-H*u)⁻¹) +
      flrwExponentialScale H obs (γ u).1 ^ 2 * ((1-H*u)⁻¹^2) * ((1-H*u)⁻¹^2) = 0
    rw [hs]
    field_simp [hδ.ne']
    ring
  · rw [hd.deriv]
    exact neg_lt_zero.mpr (inv_pos.mpr hδ)
  · rw [hd.deriv]
    exact sq_pos_of_pos (inv_pos.mpr hδ)

/-- Redshift inferred from the ray's actual endpoint frequencies in unit observation normalization.
Math Workspace anchor: h-56bb575e2579406f -/
theorem flrw_exponential_ray_redshift {H obs u : ℝ} (hH : 0 < H) (hu : u < 1/H) :
    1+flrwRadialRedshift (flrwExponentialRay H obs) u 0 = (1-H*u)⁻¹ := by
  have hZero : (0 : ℝ) < 1/H := one_div_pos.mpr hH
  have hObs : flrwRadialFrequency (flrwExponentialRay H obs) 0 = 1 := by
    rw [flrwRadialFrequency, (exponential_ray_derivative (obs := obs) hH hZero).deriv]
    norm_num
  have hEm : flrwRadialFrequency (flrwExponentialRay H obs) u = (1-H*u)⁻¹ := by
    rw [flrwRadialFrequency, (exponential_ray_derivative (obs := obs) hH hu).deriv]
    change |-(1-H*u)⁻¹| = (1-H*u)⁻¹
    rw [abs_neg, abs_of_pos (inv_pos.mpr (affine_gap_pos hH hu))]
  rw [flrwRadialRedshift, hEm, hObs, div_one]
  ring

/-- The normalized ray gives the real angular-area and total-flux distances as functions of
the redshift measured by its endpoints.
Math Workspace anchor: h-56bb575e2579406f -/
theorem flrw_exponential_ray_distances {H obs u energy interval : ℝ} (hH : 0 < H) (hu0 : 0 < u)
    (hu : u < 1/H) {sky : OpticalScreenMatrix} (hSky : sky.det ≠ 0)
    (hE : 0 < energy) (hInt : 0 < interval) :
    let γ := flrwExponentialRay H obs
    let z := flrwRadialRedshift γ u 0
    let χ := (γ u).2
    0 < z ∧ χ = z/H ∧
      flrwAngularDiameterDistance (flrwBeamRadius (flrwExponentialScale H obs) γ .zero u) sky =
        z/(H*(1+z)) ∧
      flrwLuminosityDistance χ energy interval (1+z)⁻¹ (1+z) = z*(1+z)/H := by
  let γ := flrwExponentialRay H obs
  let z := flrwRadialRedshift γ u 0
  let δ := 1-H*u
  let χ := (γ u).2
  have hδ : 0 < δ := affine_gap_pos hH hu
  have hδ1 : δ < 1 := by dsimp [δ]; linarith [mul_pos hH hu0]
  have hZ : 1+z = δ⁻¹ := flrw_exponential_ray_redshift hH hu
  have hz : 0 < z := by
    have h := one_div_lt_one_div_of_lt hδ hδ1
    rw [one_div_one, one_div, ← hZ] at h
    linarith
  have hχ : χ = z/H := by
    have hz' : z = δ⁻¹-1 := by linarith
    change u/δ = z/H
    rw [hz']
    field_simp [hδ.ne', hH.ne']
    dsimp [δ]
    ring
  have hScale : flrwExponentialScale H obs (γ u).1 = δ := exponential_scale_along_ray hH hu
  have hχ0 : 0 < χ := hχ.symm ▸ div_pos hz hH
  have hh := flrw_bolometric_distance_reciprocity
    (aEmit := δ) (aObs := 1) (profile := χ) hδ zero_lt_one hχ0 hE hInt hSky
  obtain ⟨hDA, _, hDL, _⟩ := hh
  change flrwAngularDiameterDistance (δ*χ) sky = δ*χ at hDA
  change flrwLuminosityDistance (1*χ) energy interval (1/δ)⁻¹ (1/δ) = (1/δ)*(1*χ) at hDL
  rw [one_mul, one_div, ← hZ] at hDL
  refine ⟨hz, hχ, ?_, hDL.trans ?_⟩
  · rw [flrwBeamRadius, (flrw_spatial_profiles _).2.1, hScale]
    change flrwAngularDiameterDistance (δ*χ) sky = z/(H*(1+z))
    rw [hDA, hχ, hZ]
    field_simp [hH.ne', hδ.ne']
  · rw [hχ]
    ring

/-- Directly applying the true FLRW optical evolution gives zero affine second derivative.
Math Workspace anchor: h-56bb575e2579406f -/
theorem flrw_exponential_affine_acceleration {H obs u : ℝ} (hH : 0 < H) (hu : u < 1/H) :
    deriv (deriv (flrwBeamRadius (flrwExponentialScale H obs) (flrwExponentialRay H obs) .zero)) u = 0 := by
  let a := flrwExponentialScale H obs
  let γ := flrwExponentialRay H obs
  have h1 : deriv a = fun t => H*a t := funext fun t => (exponential_scale_derivative H obs t).deriv
  have hAd : ∀ t, HasDerivAt a (H*a t) t := exponential_scale_derivative H obs
  have h2 (t : ℝ) : HasDerivAt (deriv a) (H*(H*a t)) t := by
    rw [h1]
    exact (hAd t).const_mul H
  have hA (q : ℝ) (_ : q ∈ Iio (1/H)) : 0 < a (γ q).1 ∧ DifferentiableAt ℝ a (γ q).1 ∧
      DifferentiableAt ℝ (deriv a) (γ q).1 :=
    ⟨Real.exp_pos _, (hAd _).differentiableAt, (h2 _).differentiableAt⟩
  have hAcc := (flrw_beam_radius_second_derivative .zero isOpen_Iio
    (flrw_exponential_ray_affine hH obs) hA hu).deriv
  have hc : flrwOpticalCurvatureCoefficient a γ .zero u = 0 := by
    rw [flrwOpticalCurvatureCoefficient, (h2 _).deriv, h1]
    simp only [flrwCurvatureValue, add_zero]
    field_simp [(hA u hu).1.ne']
    ring
  rw [hc, zero_mul] at hAcc
  exact hAcc

/-- Every positive redshift comes from a unique point of the normalized ray at a finite
affine parameter strictly below 1/H.
Math Workspace anchor: h-56bb575e2579406f -/
theorem flrw_exponential_affine_at_redshift {H obs z : ℝ} (hH : 0 < H) (hz : 0 < z) :
    let u := z/(H*(1+z))
    0 < u ∧ u < 1/H ∧ flrwRadialRedshift (flrwExponentialRay H obs) u 0 = z ∧
      ∀ v < 1/H, flrwRadialRedshift (flrwExponentialRay H obs) v 0 = z → v = u := by
  let u := z/(H*(1+z))
  have hs : 0 < 1+z := by linarith
  have hδ : 1-H*u = (1+z)⁻¹ := by
    dsimp [u]
    field_simp [hH.ne', hs.ne']
    ring
  have hu : u < 1/H := by
    apply (lt_div_iff₀ hH).mpr
    have hPos : 0 < 1-H*u := hδ.symm ▸ inv_pos.mpr hs
    linarith
  have hR := flrw_exponential_ray_redshift (obs := obs) hH hu
  rw [hδ, inv_inv] at hR
  refine ⟨div_pos hz (mul_pos hH hs), hu, by linarith, ?_⟩
  intro v hv hvZ
  have hV := flrw_exponential_ray_redshift (obs := obs) hH hv
  rw [hvZ] at hV
  have hVGap : 1-H*v = (1+z)⁻¹ := by rw [hV, inv_inv]
  exact mul_left_cancel₀ hH.ne' (by linarith only [hVGap, hδ] : H*v = H*u)

/-- At large measured redshift the angular distance tends to 1/H, and the luminosity
distance divided by z²/H tends to one.
Math Workspace anchor: h-56bb575e2579406f -/
theorem flrw_exponential_distance_limits {H : ℝ} (hH : 0 < H) :
    Tendsto (fun z : ℝ => z/(H*(1+z))) atTop (𝓝 (1/H)) ∧
      Tendsto (fun z : ℝ => (z*(1+z)/H)/(z^2/H)) atTop (𝓝 1) := by
  have hSh : Tendsto (fun z : ℝ => 1+z) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 tendsto_id
  have hShift : Tendsto (fun z : ℝ => (1+z)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hSh
  have hOne : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hLimA : Tendsto (fun z : ℝ => (1/H)*(1-(1+z)⁻¹)) atTop (𝓝 (1/H)) := by
    simpa only [sub_zero, mul_one] using (hOne.sub hShift).const_mul (1/H)
  have hLimL : Tendsto (fun z : ℝ => 1+z⁻¹) atTop (𝓝 1) := by
    simpa only [add_zero] using hOne.add (tendsto_inv_atTop_zero :
      Tendsto (fun z : ℝ => z⁻¹) atTop (𝓝 0))
  constructor
  · apply hLimA.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    have hZ : 0 < 1+z := by linarith
    field_simp [hH.ne', hZ.ne']
    ring
  · apply hLimL.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    field_simp [hH.ne', hz.ne']
    ring

end MathLibrary.MathematicalRelativity
