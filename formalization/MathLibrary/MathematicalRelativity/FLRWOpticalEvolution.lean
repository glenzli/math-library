import MathLibrary.MathematicalRelativity.FLRWRadialRedshift
import MathLibrary.MathematicalRelativity.FLRWAngularGeometry

/-! Actual FLRW radial screen size, its affine derivatives and the Ricci trace. -/

open Filter Matrix Set
open scoped Matrix.Norms.Frobenius Topology

namespace MathLibrary.MathematicalRelativity

/-- The normalized radial beam's true proper screen length scale.
Math Workspace anchor: h-df143d42ad6f8989 -/
noncomputable def flrwBeamRadius (a : ℝ → ℝ) (γ : ℝ → ℝ × ℝ) (K : FLRWCurvatureSign) (u : ℝ) : ℝ :=
  a (γ u).1 * flrwSpatialRadius K (γ u).2

/-- The scalar coefficient for the affine radial size acceleration.
Math Workspace anchor: h-df143d42ad6f8989 -/
noncomputable def flrwOpticalCurvatureCoefficient (a : ℝ → ℝ) (γ : ℝ → ℝ × ℝ)
    (K : FLRWCurvatureSign) (u : ℝ) : ℝ :=
  flrwRadialFrequency γ u ^ 2 * (deriv (deriv a) (γ u).1 / a (γ u).1 -
    ((deriv a (γ u).1)^2 + flrwCurvatureValue K) / (a (γ u).1)^2)

/-- The first derivative is the actual affine derivative of the proper transverse size.
Math Workspace anchor: h-df143d42ad6f8989 -/
theorem flrw_beam_radius_derivative {a : ℝ → ℝ} {γ : ℝ → ℝ × ℝ} {I : Set ℝ} {u : ℝ}
    (K : FLRWCurvatureSign) (hγ : IsFLRWPastRadialNullOn a γ I) (hu : u ∈ I)
    (ha : 0 < a (γ u).1) (haDiff : DifferentiableAt ℝ a (γ u).1) :
    HasDerivAt (flrwBeamRadius a γ K)
      (flrwRadialFrequency γ u * (opticalCurvatureCosine (flrwCurvatureValue K) (γ u).2 -
        deriv a (γ u).1 * flrwSpatialRadius K (γ u).2)) u := by
  obtain ⟨_, htime, hχ, _⟩ := flrw_radial_frequency_equations hγ hu ha
  have hA := haDiff.hasDerivAt.comp u htime
  have hS := (optical_curvature_profile_derivatives (flrwCurvatureValue K) (γ u).2).1.comp u hχ
  convert hA.mul hS using 1
  simp only [flrwSpatialRadius, Function.comp_apply]
  field_simp [ha.ne']
  ring

/-- The two first-order profile terms cancel in the actual second affine derivative.
Math Workspace anchor: h-df143d42ad6f8989 -/
theorem flrw_beam_radius_second_derivative {a : ℝ → ℝ} {γ : ℝ → ℝ × ℝ} {I : Set ℝ}
    (K : FLRWCurvatureSign) (hI : IsOpen I) (hγ : IsFLRWPastRadialNullOn a γ I)
    (hA : ∀ u ∈ I, 0 < a (γ u).1 ∧ DifferentiableAt ℝ a (γ u).1 ∧ DifferentiableAt ℝ (deriv a) (γ u).1)
    {u : ℝ} (hu : u ∈ I) :
    HasDerivAt (deriv (flrwBeamRadius a γ K))
      (flrwOpticalCurvatureCoefficient a γ K u * flrwBeamRadius a γ K u) u := by
  obtain ⟨ha, haD, haDD⟩ := hA u hu
  obtain ⟨_, htime, hχ, homega⟩ := flrw_radial_frequency_equations hγ hu ha
  have hd := haDD.hasDerivAt.comp u htime
  have hS := (optical_curvature_profile_derivatives (flrwCurvatureValue K) (γ u).2).1.comp u hχ
  have hC := (optical_curvature_profile_derivatives (flrwCurvatureValue K) (γ u).2).2.comp u hχ
  have hNear : deriv (flrwBeamRadius a γ K) =ᶠ[𝓝 u] (fun q => flrwRadialFrequency γ q *
      (opticalCurvatureCosine (flrwCurvatureValue K) (γ q).2 - deriv a (γ q).1 * flrwSpatialRadius K (γ q).2)) := by
    filter_upwards [hI.mem_nhds hu] with q hq
    exact (flrw_beam_radius_derivative K hγ hq (hA q hq).1 (hA q hq).2.1).deriv
  have hdResult := (homega.mul (hC.sub (hd.mul hS))).congr_of_eventuallyEq hNear
  convert hdResult using 1
  simp only [flrwOpticalCurvatureCoefficient, flrwBeamRadius, flrwSpatialRadius, Function.comp_apply, Pi.sub_apply, Pi.mul_apply]
  field_simp [ha.ne']
  ring

/-- The derivative at the observation vertex equals the actual affine frequency there.
Math Workspace anchor: h-df143d42ad6f8989 -/
theorem flrw_beam_radius_vertex {a : ℝ → ℝ} {γ : ℝ → ℝ × ℝ} {I : Set ℝ} {obs : ℝ}
    (K : FLRWCurvatureSign) (hγ : IsFLRWPastRadialNullOn a γ I) (ho : obs ∈ I)
    (ha : 0 < a (γ obs).1) (haDiff : DifferentiableAt ℝ a (γ obs).1) (hχ : (γ obs).2 = 0) :
    HasDerivAt (flrwBeamRadius a γ K) (flrwRadialFrequency γ obs) obs := by
  have hSin : flrwSpatialRadius K 0 = 0 := by
    cases K <;> norm_num [flrwSpatialRadius, flrwCurvatureValue, opticalCurvatureSine]
  have hCos : opticalCurvatureCosine (flrwCurvatureValue K) 0 = 1 := by
    cases K <;> norm_num [flrwCurvatureValue, opticalCurvatureCosine]
  simpa [hχ, hSin, hCos] using flrw_beam_radius_derivative K hγ ho ha haDiff

/-- The `D''/D` quotient at a regular screen is the stated curvature coefficient.
Math Workspace anchor: h-df143d42ad6f8989 -/
theorem flrw_beam_radius_acceleration_ratio {a : ℝ → ℝ} {γ : ℝ → ℝ × ℝ} {I : Set ℝ}
    (K : FLRWCurvatureSign) (hI : IsOpen I) (hγ : IsFLRWPastRadialNullOn a γ I)
    (hA : ∀ u ∈ I, 0 < a (γ u).1 ∧ DifferentiableAt ℝ a (γ u).1 ∧ DifferentiableAt ℝ (deriv a) (γ u).1)
    {u : ℝ} (hu : u ∈ I) (hReg : flrwBeamRadius a γ K u ≠ 0) :
    deriv (deriv (flrwBeamRadius a γ K)) u / flrwBeamRadius a γ K u =
      flrwOpticalCurvatureCoefficient a γ K u := by
  rw [(flrw_beam_radius_second_derivative K hI hγ hA hu).deriv, mul_div_cancel_right₀ _ hReg]

/-- Isotropy of the actual radial Jacobi matrix gives vanishing twist and shear wherever regular.
Math Workspace anchor: h-df143d42ad6f8989 -/
theorem flrw_isotropic_no_twist_or_shear {a : ℝ → ℝ} {γ : ℝ → ℝ × ℝ} {I : Set ℝ}
    (K : FLRWCurvatureSign) (hγ : IsFLRWPastRadialNullOn a γ I) {u : ℝ} (hu : u ∈ I)
    (ha : 0 < a (γ u).1) (haD : DifferentiableAt ℝ a (γ u).1) (hReg : flrwBeamRadius a γ K u ≠ 0) :
    let A : ℝ → OpticalScreenMatrix := fun q => flrwBeamRadius a γ K q • 1
    opticalWronskian A u = 0 ∧ opticalShear (opticalDeformation A u) = 0 := by
  let D := flrwBeamRadius a γ K
  let A : ℝ → OpticalScreenMatrix := fun q => D q • 1
  have hVel : deriv A u = deriv D u • (1 : OpticalScreenMatrix) := by
    have hD := (flrw_beam_radius_derivative K hγ hu ha haD).differentiableAt
    exact (hD.hasDerivAt.smul_const (1 : OpticalScreenMatrix)).deriv
  have hInv : (A u)⁻¹ = (D u)⁻¹ • (1 : OpticalScreenMatrix) := by
    simpa only [A, Units.val_mk0, Units.val_inv_eq_inv_val, inv_one] using
      Matrix.inv_smul' (1 : OpticalScreenMatrix) (Units.mk0 (D u) hReg) (by simp)
  have hB : opticalDeformation A u = (deriv D u * (D u)⁻¹) • (1 : OpticalScreenMatrix) := by
    rw [opticalDeformation, hVel, hInv, Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul]
  change opticalWronskian A u = 0 ∧ opticalShear (opticalDeformation A u) = 0
  constructor
  · rw [opticalWronskian, hVel]
    simp [A, smul_smul, mul_comm]
  · rw [hB, opticalShear, Matrix.trace_smul]
    simp [smul_eq_mul]

/-- The same coefficient gives the Ricci trace of the actual isotropic Jacobi screen, once its
true curvature operator is in that parallel screen.
Math Workspace anchor: h-df143d42ad6f8989 -/
theorem flrw_isotropic_jacobi_ricci_trace {a : ℝ → ℝ} {γ : ℝ → ℝ × ℝ} {I : Set ℝ}
    (K : FLRWCurvatureSign) (hI : IsOpen I) (hγ : IsFLRWPastRadialNullOn a γ I)
    (hA : ∀ u ∈ I, 0 < a (γ u).1 ∧ DifferentiableAt ℝ a (γ u).1 ∧ DifferentiableAt ℝ (deriv a) (γ u).1)
    {R : ℝ → OpticalScreenMatrix}
    (hJac : IsOpticalJacobiOn (fun q => flrwBeamRadius a γ K q • (1 : OpticalScreenMatrix)) R I)
    {u : ℝ} (hu : u ∈ I) (hReg : flrwBeamRadius a γ K u ≠ 0) :
    (R u).trace = -2 * flrwOpticalCurvatureCoefficient a γ K u := by
  let D := flrwBeamRadius a γ K
  have hv : deriv (fun q => D q • (1 : OpticalScreenMatrix)) =ᶠ[𝓝 u]
      (fun q => deriv D q • (1 : OpticalScreenMatrix)) := by
    filter_upwards [hI.mem_nhds hu] with q hq
    exact ((flrw_beam_radius_derivative K hγ hq (hA q hq).1 (hA q hq).2.1).smul_const
      (1 : OpticalScreenMatrix)).deriv.trans (by rw [(flrw_beam_radius_derivative K hγ hq
        (hA q hq).1 (hA q hq).2.1).deriv])
  have hD2 := ((flrw_beam_radius_second_derivative K hI hγ hA hu).smul_const
    (1 : OpticalScreenMatrix)).congr_of_eventuallyEq hv
  have hEq := (hJac u hu).2.deriv.symm.trans hD2.deriv
  have hTr := congrArg Matrix.trace hEq
  simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul,
    Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat] at hTr
  have hc : (R u).trace * flrwBeamRadius a γ K u =
      (-2 * flrwOpticalCurvatureCoefficient a γ K u) * flrwBeamRadius a γ K u := by
    linear_combination -hTr
  exact mul_right_cancel₀ hReg hc

end MathLibrary.MathematicalRelativity
