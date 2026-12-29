import MathLibrary.MathematicalRelativity.FLRWOpticalEvolution
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The actual Milne redshift and angular distance, and the vanishing of optical focusing. -/

open Set MeasureTheory
open scoped Interval

namespace MathLibrary.MathematicalRelativity

/-- In the Milne scale (a(t)=t), the same past-directed affine ray has positive comoving
redshift, a logarithmic radial coordinate and the stated area-defined angular distance.
Math Workspace anchor: h-af31616cc9afdfba -/
theorem flrw_milne_radial_observables {γ : ℝ → ℝ × ℝ} {obs em : ℝ}
    (hoe : obs < em) (hγ : IsFLRWPastRadialNullOn id γ (Icc obs em))
    (hpos : ∀ u ∈ Icc obs em, 0 < (γ u).1) (hcenter : (γ obs).2 = 0)
    {sky : OpticalScreenMatrix} (hSky : sky.det ≠ 0) :
    let z := flrwRadialRedshift γ em obs
    0 < z ∧ 1+z = (γ obs).1 / (γ em).1 ∧
      (γ em).2 = Real.log (1+z) ∧ 0 < flrwBeamRadius id γ .negative em ∧
      flrwAngularDiameterDistance (flrwBeamRadius id γ .negative em) sky =
        (γ obs).1 / 2 * (1 - (1+z)⁻¹ ^ 2) := by
  let z := flrwRadialRedshift γ em obs
  let ts := (γ em).1
  let tobs := (γ obs).1
  have hts : 0 < ts := hpos em ⟨hoe.le, le_rfl⟩
  have hto : 0 < tobs := hpos obs ⟨le_rfl, hoe.le⟩
  have hMap : MapsTo (fun u => (γ u).1) (Icc obs em) (Ioi 0) := fun u hu => hpos u hu
  obtain ⟨hOrder, _, hZ, hRad⟩ := flrw_radial_comoving_redshift hoe hγ hMap
    (fun _ hq => hq) (fun _ _ => differentiableAt_id)
  change ts < tobs at hOrder
  change 1+z = tobs/ts at hZ
  rw [hcenter, sub_zero] at hRad
  change (γ em).2 = ∫ t in ts..tobs, t⁻¹ at hRad
  have hNonzero : (0 : ℝ) ∉ [[ts, tobs]] := by
    rw [uIcc_of_le hOrder.le]
    intro he
    exact hts.not_ge he.1
  have hLog : (γ em).2 = Real.log (1+z) := by
    rw [hRad, integral_inv hNonzero, hZ]
  have hz : 0 < z := by
    have hRatio : 1 < tobs/ts := (one_lt_div hts).mpr hOrder
    linarith
  have hLogPos : 0 < Real.log (1+z) := Real.log_pos (by linarith)
  have hBeam : flrwBeamRadius id γ .negative em = ts * Real.sinh (Real.log (1+z)) := by
    rw [flrwBeamRadius, (flrw_spatial_profiles _).2.2, hLog]
    rfl
  have hBeamPos : 0 < flrwBeamRadius id γ .negative em := by
    rw [hBeam]
    exact mul_pos hts (Real.sinh_pos_iff.mpr hLogPos)
  refine ⟨hz, hZ, hLog, hBeamPos, ?_⟩
  rw [flrw_angular_diameter_distance_eq hBeamPos hSky, hBeam,
    Real.sinh_log (by linarith : 0 < 1+z), hZ]
  field_simp [hts.ne', hto.ne']
  ring

/-- The Milne scale and negative spatial curvature cancel exactly in the optical coefficient.
Math Workspace anchor: h-af31616cc9afdfba -/
theorem flrw_milne_optical_coefficient_zero (γ : ℝ → ℝ × ℝ) (u : ℝ) :
    flrwOpticalCurvatureCoefficient id γ .negative u = 0 := by
  have h1 : deriv (id : ℝ → ℝ) = fun _ => 1 := funext (fun t => (hasDerivAt_id t).deriv)
  simp [flrwOpticalCurvatureCoefficient, flrwCurvatureValue, h1]

/-- For the actual affine Milne screen the radius acceleration and the regular optical
Ricci trace both vanish. The same rays may have strictly positive comoving redshift.
Math Workspace anchor: h-af31616cc9afdfba -/
theorem flrw_milne_affine_no_focusing {γ : ℝ → ℝ × ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hγ : IsFLRWPastRadialNullOn id γ I) (hA : ∀ q ∈ I, 0 < (γ q).1)
    {u : ℝ} (hu : u ∈ I) :
    deriv (deriv (flrwBeamRadius id γ .negative)) u = 0 ∧
      ∀ R : ℝ → OpticalScreenMatrix,
        IsOpticalJacobiOn (fun q => flrwBeamRadius id γ .negative q • (1 : OpticalScreenMatrix)) R I →
        flrwBeamRadius id γ .negative u ≠ 0 → (R u).trace = 0 := by
  have h1 : deriv (id : ℝ → ℝ) = fun _ => 1 := funext (fun t => (hasDerivAt_id t).deriv)
  have ha (q : ℝ) (hq : q ∈ I) :
      0 < id (γ q).1 ∧ DifferentiableAt ℝ id (γ q).1 ∧ DifferentiableAt ℝ (deriv id) (γ q).1 := by
    refine ⟨hA q hq, differentiableAt_id, ?_⟩
    rw [h1]
    exact differentiableAt_const _
  have hAcc := (flrw_beam_radius_second_derivative .negative hI hγ ha hu).deriv
  rw [flrw_milne_optical_coefficient_zero, zero_mul] at hAcc
  refine ⟨hAcc, ?_⟩
  intro R hJac hReg
  rw [flrw_isotropic_jacobi_ricci_trace .negative hI hγ ha hJac hu hReg,
    flrw_milne_optical_coefficient_zero, mul_zero]

end MathLibrary.MathematicalRelativity
