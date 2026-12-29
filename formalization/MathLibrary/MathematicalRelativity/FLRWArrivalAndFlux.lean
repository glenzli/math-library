import MathLibrary.MathematicalRelativity.FLRWAngularGeometry

/-! Arrival time dilation at fixed comoving separation and the bolometric area law. -/

open Filter Set MeasureTheory
open scoped Topology Interval

namespace MathLibrary.MathematicalRelativity

/-- Differentiate two nearby pulses following the same comoving radial distance. The endpoint
arrival derivative is calculated from the genuinely identical conformal-distance integrals.
Math Workspace anchor: h-84a16199c29a130f -/
theorem flrw_arrival_time_derivative {a receive : ℝ → ℝ} {D : Set ℝ} {em χ : ℝ}
    (hD : IsOpen D) (hDint : OrdConnected D) (ha : ContinuousOn a D) (hapos : ∀ q ∈ D, 0 < a q)
    (hEm : em ∈ D) (hObserve : receive em ∈ D) (hreceive : DifferentiableAt ℝ receive em)
    (hFix : (fun u => ∫ t in u..receive u, (a t)⁻¹) =ᶠ[𝓝 em] fun _ => χ) :
    HasDerivAt receive (a (receive em) / a em) em := by
  let w := fun t => (a t)⁻¹
  let F := fun t => ∫ u in em..t, w u
  have hw : ContinuousOn w D := ha.inv₀ (fun q hq => (hapos q hq).ne')
  have hInt (t : ℝ) (ht : t ∈ D) : IntervalIntegrable w volume em t :=
    (hw.mono (hDint.uIcc_subset hEm ht)).intervalIntegrable
  have hF (t : ℝ) (ht : t ∈ D) : HasDerivAt F (w t) t := by
    have hm : AEStronglyMeasurable w (volume.restrict D) := hw.aestronglyMeasurable hD.measurableSet
    exact intervalIntegral.integral_hasDerivAt_right (hInt t ht)
      (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hm (hD.mem_nhds ht))
      ((hw t ht).continuousAt (hD.mem_nhds ht))
  have hEq : (fun u => F (receive u) - F u) =ᶠ[𝓝 em] (fun u => ∫ t in u..receive u, (a t)⁻¹) := by
    filter_upwards [hD.mem_nhds hEm, hreceive.continuousAt.preimage_mem_nhds (hD.mem_nhds hObserve)] with u hu hv
    exact intervalIntegral.integral_interval_sub_left (hInt (receive u) hv) (hInt u hu)
  have hcalc := ((hF (receive em) hObserve).comp em hreceive.hasDerivAt).sub (hF em hEm)
  have hz : HasDerivAt (fun u => F (receive u) - F u) 0 em :=
    (hasDerivAt_const em χ).congr_of_eventuallyEq (hEq.trans hFix)
  have hcoef := hcalc.deriv.symm.trans hz.deriv
  have hderiv : deriv receive em = a (receive em) / a em := by
    change (a (receive em))⁻¹ * deriv receive em - (a em)⁻¹ = 0 at hcoef
    have heq := sub_eq_zero.mp hcoef
    apply (eq_div_iff (hapos em hEm).ne').mpr
    field_simp [hapos (receive em) hObserve |>.ne', (hapos em hEm).ne'] at heq
    linear_combination heq
  exact hderiv ▸ hreceive.hasDerivAt

/-- For a pulse from an isotropic source, average received energy over the actual spherical
area and the dilated receiving proper time.
Math Workspace anchor: h-84a16199c29a130f -/
noncomputable def flrwBolometricFlux (radius energy interval receivedEnergyRatio arrivalTimeRatio : ℝ) : ℝ :=
  (energy * receivedEnergyRatio) / (flrwSphericalWavefrontArea radius * (interval * arrivalTimeRatio))

/-- Luminosity distance from bolometric flux and the source's emitted energy per proper time.
Math Workspace anchor: h-84a16199c29a130f -/
noncomputable def flrwLuminosityDistance (radius energy interval receivedEnergyRatio arrivalTimeRatio : ℝ) : ℝ :=
  Real.sqrt ((energy / interval) /
    (4 * Real.pi * flrwBolometricFlux radius energy interval receivedEnergyRatio arrivalTimeRatio))

/-- One factor of redshift comes from energy, the other from arrival time. The two physical
readouts satisfy the luminosity law and distance reciprocity.
Math Workspace anchor: h-84a16199c29a130f -/
theorem flrw_bolometric_distance_reciprocity {aEmit aObs profile energy interval : ℝ}
    {sky : OpticalScreenMatrix} (he : 0 < aEmit) (ho : 0 < aObs) (hp : 0 < profile)
    (hE : 0 < energy) (hInt : 0 < interval) (hSky : sky.det ≠ 0) :
    let redshiftFactor := aObs / aEmit
    let receiveRadius := aObs * profile
    let sourceRadius := aEmit * profile
    let luminosity := energy / interval
    let flux := flrwBolometricFlux receiveRadius energy interval redshiftFactor⁻¹ redshiftFactor
    let DL := flrwLuminosityDistance receiveRadius energy interval redshiftFactor⁻¹ redshiftFactor
    let DA := flrwAngularDiameterDistance sourceRadius sky
    DA = sourceRadius ∧
    flux = luminosity / (4 * Real.pi * receiveRadius ^ 2 * redshiftFactor ^ 2) ∧
    DL = redshiftFactor * receiveRadius ∧ DL = redshiftFactor ^ 2 * DA := by
  dsimp only
  let η := aObs / aEmit
  let r := aObs * profile
  have hη : 0 < η := div_pos ho he
  have hr : 0 < r := mul_pos ho hp
  have hDA := flrw_angular_diameter_distance_eq (r := aEmit * profile) (mul_pos he hp) hSky
  have hFlux : flrwBolometricFlux r energy interval η⁻¹ η =
      (energy / interval) / (4 * Real.pi * r^2 * η^2) := by
    rw [flrwBolometricFlux, flrw_spherical_wavefront_area]
    field_simp [Real.pi_ne_zero, hr.ne', hInt.ne', hη.ne']
  have hDL : flrwLuminosityDistance r energy interval η⁻¹ η = η * r := by
    rw [flrwLuminosityDistance, hFlux]
    have hsq : (energy / interval) /
        (4 * Real.pi * ((energy / interval) / (4 * Real.pi * r^2 * η^2))) = (η*r)^2 := by
      field_simp [Real.pi_ne_zero, hr.ne', hE.ne', hInt.ne', hη.ne']
    rw [hsq, Real.sqrt_sq (mul_pos hη hr).le]
  refine ⟨hDA, hFlux, hDL, ?_⟩
  rw [hDA]
  change flrwLuminosityDistance r energy interval η⁻¹ η = η^2 * (aEmit*profile)
  rw [hDL]
  dsimp [η, r]
  field_simp [he.ne']

end MathLibrary.MathematicalRelativity
