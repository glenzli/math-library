import MathLibrary.MathematicalRelativity.OpticalJacobiDynamics
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The logarithmic screen area and its exact twist-free evolution. -/

open Filter Matrix Set
open scoped Matrix.Norms.Frobenius Topology

namespace MathLibrary.MathematicalRelativity

/-- The traceless shear of a screen deformation.
Math Workspace anchor: h-88ec90c18ce4263a -/
noncomputable def opticalShear (B : OpticalScreenMatrix) : OpticalScreenMatrix :=
  B - (B.trace / 2) • (1 : OpticalScreenMatrix)

private theorem optical_entry_derivative {A : ℝ → OpticalScreenMatrix}
    {V : OpticalScreenMatrix} {t : ℝ} (hA : HasDerivAt A V t) (i j : Fin 2) :
    HasDerivAt (fun u => A u i j) (V i j) t := by
  let L := (Matrix.entryLinearMap ℝ ℝ i j : OpticalScreenMatrix →ₗ[ℝ] ℝ).toContinuousLinearMap
  simpa only [Function.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
    (L.hasFDerivAt.comp t hA.hasFDerivAt).hasDerivAt

private theorem optical_trace_derivative {A : ℝ → OpticalScreenMatrix}
    {V : OpticalScreenMatrix} {t : ℝ} (hA : HasDerivAt A V t) :
    HasDerivAt (fun u => (A u).trace) V.trace t := by
  let L := (Matrix.traceLinearMap (Fin 2) ℝ ℝ).toContinuousLinearMap
  simpa only [Function.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
    (L.hasFDerivAt.comp t hA.hasFDerivAt).hasDerivAt

/-- Differentiating the actual determinant gives the logarithmic expansion times the determinant.
Math Workspace anchor: h-88ec90c18ce4263a -/
theorem optical_determinant_derivative {A : ℝ → OpticalScreenMatrix} {t : ℝ}
    (hA : DifferentiableAt ℝ A t) (hdet : (A t).det ≠ 0) :
    HasDerivAt (fun u => (A u).det) (opticalExpansion A t * (A t).det) t := by
  have hentry := optical_entry_derivative hA.hasDerivAt
  have hd := ((hentry 0 0).mul (hentry 1 1)).sub ((hentry 0 1).mul (hentry 1 0))
  have hvel : opticalDeformation A t * A t = deriv A t :=
    Matrix.nonsing_inv_mul_cancel_right (A t) (deriv A t) hdet.isUnit
  convert hd using 1
  · funext u
    exact Matrix.det_fin_two (A u)
  · unfold opticalExpansion
    rw [← hvel, Matrix.trace_fin_two, Matrix.det_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    ring

/-- Area is measured by the absolute determinant, including past an orientation reversal.
Math Workspace anchor: h-88ec90c18ce4263a -/
theorem optical_log_area_derivative {A : ℝ → OpticalScreenMatrix} {t : ℝ}
    (hA : DifferentiableAt ℝ A t) (hdet : (A t).det ≠ 0) :
    HasDerivAt (fun u => Real.log |(A u).det|) (opticalExpansion A t) t := by
  have hd := optical_determinant_derivative hA hdet
  convert (Real.hasDerivAt_log hdet).comp t hd using 1
  · funext u
    exact Real.log_abs _
  · field_simp

/-- For `D = sqrt |det A|`, `D'` equals half of the expansion times `D`.
Math Workspace anchor: h-88ec90c18ce4263a -/
theorem optical_radius_derivative {A : ℝ → OpticalScreenMatrix} {t : ℝ}
    (hA : DifferentiableAt ℝ A t) (hdet : (A t).det ≠ 0) :
    HasDerivAt (opticalAreaRadius A) (opticalExpansion A t / 2 * opticalAreaRadius A t) t := by
  have hd := optical_determinant_derivative hA hdet
  have hAbs : HasDerivAt (fun u => |(A u).det|) (opticalExpansion A t * |(A t).det|) t := by
    rcases hdet.lt_or_gt with hn | hp
    · simpa only [abs_of_neg hn, mul_neg, neg_one_mul, Function.comp_apply] using
        (hasDerivAt_abs_neg hn).comp t hd
    · simpa only [abs_of_pos hp, one_mul, Function.comp_apply] using
        (hasDerivAt_abs_pos hp).comp t hd
  have hpos := abs_pos.mpr hdet
  have hz : opticalAreaRadius A t ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hsq : opticalAreaRadius A t ^ 2 = |(A t).det| := Real.sq_sqrt hpos.le
  convert (Real.hasDerivAt_sqrt hpos.ne').comp t hAbs using 1
  change opticalExpansion A t / 2 * opticalAreaRadius A t =
    1 / (2 * opticalAreaRadius A t) * (opticalExpansion A t * |(A t).det|)
  rw [← hsq]
  field_simp

private theorem optical_frobenius_square (B : OpticalScreenMatrix) :
    ‖B‖ ^ 2 = ∑ i, ∑ j, B i j ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  · positivity

/-- The trace-square decomposition uses the actual Frobenius norm of the symmetric shear.
Math Workspace anchor: h-88ec90c18ce4263a -/
theorem optical_trace_square_decomposition (B : OpticalScreenMatrix) (hB : Bᵀ = B) :
    (B * B).trace = B.trace ^ 2 / 2 + ‖opticalShear B‖ ^ 2 := by
  have hb : B 1 0 = B 0 1 := congrArg (fun M : OpticalScreenMatrix => M 0 1) hB
  rw [optical_frobenius_square]
  simp [opticalShear, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.one_apply, hb]
  ring

/-- The Raychaudhuri equation for zero Wronskian and the Ricci trace of the screen curvature.
Math Workspace anchor: h-88ec90c18ce4263a -/
theorem optical_expansion_derivative {A curvature : ℝ → OpticalScreenMatrix} {s : Set ℝ}
    (hA : IsOpticalJacobiOn A curvature s) {t : ℝ} (ht : t ∈ s)
    (hdet : (A t).det ≠ 0) (hW : opticalWronskian A t = 0) :
    HasDerivAt (opticalExpansion A)
      (-(opticalExpansion A t ^ 2) / 2 - ‖opticalShear (opticalDeformation A t)‖^2 - (curvature t).trace) t := by
  have hd := optical_trace_derivative (optical_deformation_riccati hA ht hdet)
  have hB := optical_deformation_symmetric hdet hW
  convert hd using 1
  rw [Matrix.trace_sub, Matrix.trace_neg, optical_trace_square_decomposition _ hB]
  unfold opticalExpansion
  ring

/-- The affine second derivative of the true area radius separates shear from Ricci curvature.
Math Workspace anchor: h-88ec90c18ce4263a -/
theorem optical_twist_free_area_equation {A curvature : ℝ → OpticalScreenMatrix} {s : Set ℝ}
    (hs : IsOpen s) (hA : IsOpticalJacobiOn A curvature s)
    (hreg : ∀ u ∈ s, (A u).det ≠ 0) (hW : ∀ u ∈ s, opticalWronskian A u = 0)
    {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (deriv (opticalAreaRadius A))
      (-((‖opticalShear (opticalDeformation A t)‖^2 + (curvature t).trace) / 2) *
        opticalAreaRadius A t) t := by
  have hθ := optical_expansion_derivative hA ht (hreg t ht) (hW t ht)
  have hD := optical_radius_derivative (hA t ht).1 (hreg t ht)
  have heq : deriv (opticalAreaRadius A) =ᶠ[𝓝 t]
      (fun u => opticalExpansion A u / 2 * opticalAreaRadius A u) := by
    filter_upwards [hs.mem_nhds ht] with u hu
    exact (optical_radius_derivative (hA u hu).1 (hreg u hu)).deriv
  have hd := (HasDerivAt.div_const hθ 2).mul hD
  convert hd.congr_of_eventuallyEq heq using 1
  ring

end MathLibrary.MathematicalRelativity
