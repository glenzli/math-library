import MathLibrary.MathematicalRelativity.FLRWRadialRedshift
import MathLibrary.MathematicalRelativity.FLRWArrivalAndFlux
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Actual angular-diameter and bolometric luminosity distances on an FLRW radial route. -/

open Filter Set MeasureTheory
open scoped Topology Interval

namespace MathLibrary.MathematicalRelativity

/-- The two FLRW distance readouts from nearby genuinely affine pulse routes and the physical
angular wavefront area. The same emission and receiving events determine the two redshift factors.
Math Workspace anchor: h-84a16199c29a130f -/
theorem flrw_radial_distance_duality {a receive : ℝ → ℝ} {γ : ℝ → ℝ × ℝ} {D : Set ℝ}
    {obs em : ℝ} {K : FLRWCurvatureSign} {energy interval : ℝ} {sky : OpticalScreenMatrix}
    (hD : IsOpen D) (hDint : OrdConnected D) (hoe : obs < em)
    (hγ : IsFLRWPastRadialNullOn a γ (Icc obs em))
    (hγD : MapsTo (fun q => (γ q).1) (Icc obs em) D)
    (hapos : ∀ t ∈ D, 0 < a t) (hadiff : ∀ t ∈ D, DifferentiableAt ℝ a t)
    (hχobs : (γ obs).2 = 0) (hBranch : K = .positive → (γ em).2 < Real.pi)
    (hReceive : receive (γ em).1 = (γ obs).1)
    (hReceiveDiff : DifferentiableAt ℝ receive (γ em).1)
    (hFamily : ∀ᶠ u in 𝓝 (γ em).1, ∃ (β : ℝ → ℝ × ℝ) (v w : ℝ),
      v < w ∧ IsFLRWPastRadialNullOn a β (Icc v w) ∧
      MapsTo (fun q => (β q).1) (Icc v w) D ∧
      (β w).1 = u ∧ (β v).1 = receive u ∧ (β w).2 = (γ em).2 ∧ (β v).2 = 0)
    (hE : 0 < energy) (hInt : 0 < interval) (hSky : sky.det ≠ 0) :
    let η := 1 + flrwRadialRedshift γ em obs
    let profile := flrwSpatialRadius K (γ em).2
    let ro := a (γ obs).1 * profile
    let rs := a (γ em).1 * profile
    let energyRatio := flrwRadialFrequency γ obs / flrwRadialFrequency γ em
    let timeRatio := deriv receive (γ em).1
    let DA := flrwAngularDiameterDistance rs sky
    let DL := flrwLuminosityDistance ro energy interval energyRatio timeRatio
    0 < η ∧ HasDerivAt receive η (γ em).1 ∧ energyRatio = η⁻¹ ∧
    DA = rs ∧ flrwBolometricFlux ro energy interval energyRatio timeRatio =
      (energy / interval) / (4 * Real.pi * ro^2 * η^2) ∧
    DL = η * ro ∧ DL = η^2 * DA := by
  let η := 1 + flrwRadialRedshift γ em obs
  let profile := flrwSpatialRadius K (γ em).2
  let ro := a (γ obs).1 * profile
  let rs := a (γ em).1 * profile
  have ho : obs ∈ Icc obs em := ⟨le_rfl, hoe.le⟩
  have he : em ∈ Icc obs em := ⟨hoe.le, le_rfl⟩
  have hao := hapos (γ obs).1 (hγD ho)
  have hae := hapos (γ em).1 (hγD he)
  have hη : η = a (γ obs).1 / a (γ em).1 := (flrw_radial_comoving_redshift hoe hγ hγD hapos hadiff).2.2.1
  have hηpos : 0 < η := hη.symm ▸ div_pos hao hae
  have hχD (u : ℝ) (hu : u ∈ Icc obs em) : HasDerivAt (fun q => (γ q).2)
      (flrwRadialFrequency γ u / a (γ u).1) u :=
    (flrw_radial_frequency_equations hγ hu (hapos (γ u).1 (hγD hu))).2.2.1
  have hχMono := strictMonoOn_of_deriv_pos (convex_Icc obs em)
    (fun u hu => (hχD u hu).continuousAt.continuousWithinAt) (fun u hu => by
      rw [(hχD u (interior_subset hu)).deriv]
      exact div_pos (flrw_radial_frequency_equations hγ (interior_subset hu) (hapos (γ u).1 (hγD (interior_subset hu)))).1
        (hapos (γ u).1 (hγD (interior_subset hu))))
  have hχpos : 0 < (γ em).2 := by rw [← hχobs]; exact hχMono ho he hoe
  have hProfile : 0 < profile := flrw_spatial_radius_pos hχpos hBranch
  have hDistanceFixed : (fun u => ∫ t in u..receive u, (a t)⁻¹) =ᶠ[𝓝 (γ em).1] (fun _ => (γ em).2) := by
    filter_upwards [hFamily] with u hu
    obtain ⟨β, v, w, hvw, hβ, hβD, htimeEm, htimeObs, hχEm, hχObs⟩ := hu
    have hh := (flrw_radial_comoving_redshift hvw hβ hβD hapos hadiff).2.2.2
    rw [htimeEm, htimeObs, hχEm, hχObs, sub_zero] at hh
    exact hh.symm
  have hCont : ContinuousOn a D := fun t ht => (hadiff t ht).continuousAt.continuousWithinAt
  have hDer := flrw_arrival_time_derivative hD hDint hCont hapos (hγD he)
    (show receive (γ em).1 ∈ D by rw [hReceive]; exact hγD ho) hReceiveDiff hDistanceFixed
  rw [hReceive, ← hη] at hDer
  have hEnergy : flrwRadialFrequency γ obs / flrwRadialFrequency γ em = η⁻¹ := by
    have hDef : η = flrwRadialFrequency γ em / flrwRadialFrequency γ obs := by
      simp [η, flrwRadialRedshift]
    rw [hDef, inv_div]
  have hLaw' := flrw_bolometric_distance_reciprocity (sky := sky) hae hao hProfile hE hInt hSky
  change 0 < η ∧ HasDerivAt receive η (γ em).1 ∧
    flrwRadialFrequency γ obs / flrwRadialFrequency γ em = η⁻¹ ∧ _
  rw [hEnergy, hDer.deriv]
  refine ⟨hηpos, hDer, rfl, ?_⟩
  have hη' : 1 + flrwRadialRedshift γ em obs = a (γ obs).1 / a (γ em).1 := hη
  simpa only [hη, hη', ro, rs, profile] using hLaw'

end MathLibrary.MathematicalRelativity
