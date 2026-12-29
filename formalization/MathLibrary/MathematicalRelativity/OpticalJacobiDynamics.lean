import MathLibrary.MathematicalRelativity.OpticalJacobiAffineParameter
import Mathlib.Analysis.Calculus.MeanValue

/-! Riccati evolution and loss of twist for a real optical Jacobi matrix. -/

open Matrix Set
open scoped Matrix.Norms.Frobenius

namespace MathLibrary.MathematicalRelativity

/-- The conserved Wronskian of the two screen Jacobi columns.
Math Workspace anchor: h-88ec90c18ce4263a -/
noncomputable def opticalWronskian (A : ℝ → OpticalScreenMatrix) (t : ℝ) :
    OpticalScreenMatrix := (A t)ᵀ * deriv A t - (deriv A t)ᵀ * A t

private theorem optical_transpose_derivative {A : ℝ → OpticalScreenMatrix}
    {V : OpticalScreenMatrix} {t : ℝ} (hA : HasDerivAt A V t) :
    HasDerivAt (fun u => (A u)ᵀ) Vᵀ t := by
  let L := (Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℝ ℝ).toContinuousLinearEquiv
  simpa only [Function.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
    (L.toContinuousLinearMap.hasFDerivAt.comp t hA.hasFDerivAt).hasDerivAt

private theorem optical_inverse_derivative {A : ℝ → OpticalScreenMatrix}
    {V : OpticalScreenMatrix} {t : ℝ} (hA : HasDerivAt A V t) (hdet : (A t).det ≠ 0) :
    HasDerivAt (fun u => (A u)⁻¹) (-((A t)⁻¹ * V * (A t)⁻¹)) t := by
  obtain ⟨U, hU⟩ := (Matrix.isUnit_iff_isUnit_det (A t)).mpr hdet.isUnit
  have hinv := hasFDerivAt_ringInverse (𝕜 := ℝ) U
  rw [hU] at hinv
  have h := (hinv.comp t hA.hasFDerivAt).hasDerivAt
  simpa only [Function.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.mulLeftRight_apply, Matrix.coe_units_inv, hU, Matrix.nonsing_inv_eq_ringInverse]
    using h

/-- With `A'' = -R*A`, the true deformation matrix obeys the Riccati equation.
Math Workspace anchor: h-88ec90c18ce4263a -/
theorem optical_deformation_riccati {A curvature : ℝ → OpticalScreenMatrix} {s : Set ℝ}
    (hA : IsOpticalJacobiOn A curvature s) {t : ℝ} (ht : t ∈ s) (hdet : (A t).det ≠ 0) :
    HasDerivAt (opticalDeformation A)
      (-(curvature t) - opticalDeformation A t * opticalDeformation A t) t := by
  have hinv := optical_inverse_derivative (hA t ht).1.hasDerivAt hdet
  have hd := (hA t ht).2.mul hinv
  convert hd using 1
  unfold opticalDeformation
  rw [neg_mul, Matrix.mul_assoc (curvature t), Matrix.mul_nonsing_inv _ hdet.isUnit, mul_one]
  noncomm_ring

/-- A symmetric optical curvature gives zero derivative of the Wronskian, even at a vertex.
Math Workspace anchor: h-88ec90c18ce4263a -/
theorem optical_wronskian_derivative {A curvature : ℝ → OpticalScreenMatrix} {s : Set ℝ}
    (hA : IsOpticalJacobiOn A curvature s) {t : ℝ} (ht : t ∈ s)
    (hR : (curvature t)ᵀ = curvature t) : HasDerivAt (opticalWronskian A) 0 t := by
  have hfirst := (hA t ht).1.hasDerivAt
  have hsecond := (hA t ht).2
  have hd := ((optical_transpose_derivative hfirst).mul hsecond).sub
    ((optical_transpose_derivative hsecond).mul hfirst)
  convert hd using 1
  rw [Matrix.transpose_neg, Matrix.transpose_mul, hR]
  noncomm_ring

/-- The Wronskian is constant throughout a Jacobi interval.
Math Workspace anchor: h-88ec90c18ce4263a -/
theorem optical_wronskian_constant {A curvature : ℝ → OpticalScreenMatrix} {s : Set ℝ}
    (hs : Convex ℝ s) (hA : IsOpticalJacobiOn A curvature s)
    (hR : ∀ u ∈ s, (curvature u)ᵀ = curvature u) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    opticalWronskian A y = opticalWronskian A x := by
  have hzero : ∀ u ∈ s, HasDerivAt (opticalWronskian A) 0 u :=
    fun u hu => optical_wronskian_derivative hA hu (hR u hu)
  have hnorm := hs.norm_image_sub_le_of_norm_deriv_le (C := 0)
    (fun u hu => (hzero u hu).differentiableAt) (fun u hu => by simp [(hzero u hu).deriv]) hx hy
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hnorm))

/-- A common vertex makes the conserved Wronskian zero everywhere on its Jacobi interval.
Math Workspace anchor: h-88ec90c18ce4263a -/
theorem optical_wronskian_zero_of_vertex {A curvature : ℝ → OpticalScreenMatrix} {s : Set ℝ}
    (hs : Convex ℝ s) (hA : IsOpticalJacobiOn A curvature s)
    (hR : ∀ u ∈ s, (curvature u)ᵀ = curvature u) {x y : ℝ}
    (hx : x ∈ s) (hy : y ∈ s) (hvertex : A x = 0) : opticalWronskian A y = 0 := by
  rw [optical_wronskian_constant hs hA hR hx hy]
  simp [opticalWronskian, hvertex]

/-- At a nonsingular screen, the Wronskian measures the antisymmetric part of `B`.
Math Workspace anchor: h-88ec90c18ce4263a -/
theorem optical_wronskian_deformation {A : ℝ → OpticalScreenMatrix} {t : ℝ}
    (hdet : (A t).det ≠ 0) :
    opticalWronskian A t = (A t)ᵀ * (opticalDeformation A t - (opticalDeformation A t)ᵀ) * A t := by
  have hvel : opticalDeformation A t * A t = deriv A t :=
    Matrix.nonsing_inv_mul_cancel_right (A t) (deriv A t) hdet.isUnit
  have htvel : (A t)ᵀ * (opticalDeformation A t)ᵀ = (deriv A t)ᵀ := by
    rw [← Matrix.transpose_mul, hvel]
  unfold opticalWronskian
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hvel, htvel]

/-- A nonsingular twist-free optical beam has a symmetric deformation matrix.
Math Workspace anchor: h-88ec90c18ce4263a -/
theorem optical_deformation_symmetric {A : ℝ → OpticalScreenMatrix} {t : ℝ}
    (hdet : (A t).det ≠ 0) (hW : opticalWronskian A t = 0) :
    (opticalDeformation A t)ᵀ = opticalDeformation A t := by
  rw [optical_wronskian_deformation hdet] at hW
  have hdetT : (A t)ᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  have hleft := congrArg (fun Q => (A t)ᵀ⁻¹ * Q) hW
  simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdetT.isUnit, one_mul, mul_zero] at hleft
  have hright := congrArg (fun Q => Q * (A t)⁻¹) hleft
  simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet.isUnit, mul_one, zero_mul] at hright
  exact (sub_eq_zero.mp hright).symm

end MathLibrary.MathematicalRelativity
