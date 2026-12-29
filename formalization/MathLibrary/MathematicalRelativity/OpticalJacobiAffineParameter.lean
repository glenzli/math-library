import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace

/-! An affine change of parameter for the two-dimensional optical Jacobi equation. -/

open Filter Set
open scoped Matrix.Norms.Frobenius Topology

namespace MathLibrary.MathematicalRelativity

abbrev OpticalScreenMatrix := Matrix (Fin 2) (Fin 2) ℝ

/-- The optical deformation matrix and its scalar expansion in an orthonormal screen.
Math Workspace anchor: h-ad342c4a86174619 -/
noncomputable def opticalDeformation (A : ℝ → OpticalScreenMatrix) (t : ℝ) :
    OpticalScreenMatrix := deriv A t * (A t)⁻¹

/-- Math Workspace anchor: h-ad342c4a86174619 -/
noncomputable def opticalExpansion (A : ℝ → OpticalScreenMatrix) (t : ℝ) : ℝ :=
  (opticalDeformation A t).trace

/-- Radius of a disk having the same relative area as the Jacobi area element.
Math Workspace anchor: h-ad342c4a86174619 -/
noncomputable def opticalAreaRadius (A : ℝ → OpticalScreenMatrix) (t : ℝ) : ℝ :=
  Real.sqrt |(A t).det|

/-- The screen Jacobi equation, with real derivatives of the actual matrix-valued path.
Math Workspace anchor: h-ad342c4a86174619 -/
def IsOpticalJacobiOn (A curvature : ℝ → OpticalScreenMatrix) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, DifferentiableAt ℝ A t ∧ HasDerivAt (deriv A) (-(curvature t * A t)) t

/-- The very same Jacobi displacements, read in the parameter `u = c*t + b`.
Math Workspace anchor: h-ad342c4a86174619 -/
noncomputable def opticalAffineReadout (A : ℝ → OpticalScreenMatrix) (c b u : ℝ) :
    OpticalScreenMatrix := A ((u - b) / c)

/-- Math Workspace anchor: h-ad342c4a86174619 -/
noncomputable def opticalFocusingDeadline (t theta : ℝ) : ℝ := t + 2 / |theta|

private theorem optical_affine_inverse {c : ℝ} (hc : c ≠ 0) (b t : ℝ) :
    (c * t + b - b) / c = t := by
  field_simp
  ring

private theorem optical_affine_derivative (c b u : ℝ) :
    HasDerivAt (fun v : ℝ => (v - b) / c) c⁻¹ u := by
  have h : HasDerivAt (fun v : ℝ => v - b) 1 u := (hasDerivAt_id u).sub_const b
  simpa [div_eq_mul_inv] using h.mul_const c⁻¹

private theorem optical_affine_velocity {A : ℝ → OpticalScreenMatrix} {c b u : ℝ}
    (h : DifferentiableAt ℝ A ((u - b) / c)) :
    deriv (opticalAffineReadout A c b) u = c⁻¹ • deriv A ((u - b) / c) := by
  exact (h.hasDerivAt.scomp u (optical_affine_derivative c b u)).deriv

/-- The explicit chain rule for the deformation matrix, its trace, and the original caustics.
Math Workspace anchor: h-ad342c4a86174619 -/
theorem optical_affine_expansion_and_caustic {A : ℝ → OpticalScreenMatrix} {c : ℝ}
    (hc : 0 < c) (b t : ℝ) (hA : DifferentiableAt ℝ A t) :
    opticalDeformation (opticalAffineReadout A c b) (c * t + b) =
        c⁻¹ • opticalDeformation A t ∧
    opticalExpansion (opticalAffineReadout A c b) (c * t + b) = opticalExpansion A t / c ∧
    (opticalAffineReadout A c b (c * t + b)).det = (A t).det ∧
    opticalAreaRadius (opticalAffineReadout A c b) (c * t + b) = opticalAreaRadius A t := by
  have hcoord := optical_affine_inverse hc.ne' b t
  have hval : opticalAffineReadout A c b (c * t + b) = A t := congrArg A hcoord
  have hvelocity : deriv (opticalAffineReadout A c b) (c * t + b) = c⁻¹ • deriv A t := by
    simpa only [hcoord] using (optical_affine_velocity (A := A) (c := c) (b := b)
      (u := c * t + b) (by rwa [hcoord]))
  have hB : opticalDeformation (opticalAffineReadout A c b) (c * t + b) =
      c⁻¹ • opticalDeformation A t := by
    simp only [opticalDeformation, hvelocity, hval, Matrix.smul_mul]
  have hdet := congrArg Matrix.det hval
  refine ⟨hB, ?_, hdet, ?_⟩
  swap
  · exact congrArg (fun d : ℝ => Real.sqrt |d|) hdet
  rw [opticalExpansion, opticalExpansion, hB, Matrix.trace_smul, smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- Curvature evaluated on two copies of the geodesic tangent scales by the inverse square.
Math Workspace anchor: h-ad342c4a86174619 -/
theorem optical_curvature_affine_scaling {V : Type*} [AddCommGroup V] [Module ℝ V]
    (curvature : V →ₗ[ℝ] V →ₗ[ℝ] OpticalScreenMatrix) (k : V) (c : ℝ) :
    curvature (c⁻¹ • k) (c⁻¹ • k) = (c ^ 2)⁻¹ • curvature k k := by
  simp only [map_smul, LinearMap.smul_apply, smul_smul, ← inv_pow, ← pow_two]

/-- The transformed curve satisfies its Jacobi equation with the scaled curvature.
Math Workspace anchor: h-ad342c4a86174619 -/
theorem optical_jacobi_affine_rescale {A curvature : ℝ → OpticalScreenMatrix} {s : Set ℝ}
    (hs : IsOpen s) (hA : IsOpticalJacobiOn A curvature s) (c b : ℝ) :
    IsOpticalJacobiOn (opticalAffineReadout A c b)
      (fun u => (c ^ 2)⁻¹ • curvature ((u - b) / c)) ((fun u => (u - b) / c) ⁻¹' s) := by
  intro u hu
  let t : ℝ → ℝ := fun v => (v - b) / c
  have ht : t u ∈ s := hu
  have hparam := optical_affine_derivative c b u
  refine ⟨((hA _ ht).1.hasDerivAt.scomp u hparam).differentiableAt, ?_⟩
  have hev : deriv (opticalAffineReadout A c b) =ᶠ[𝓝 u] (fun v => c⁻¹ • deriv A (t v)) := by
    filter_upwards [hparam.continuousAt.preimage_mem_nhds (hs.mem_nhds ht)] with v hv
    exact optical_affine_velocity (hA _ hv).1
  have hderiv := (((hA _ ht).2.scomp u hparam).const_smul c⁻¹).congr_of_eventuallyEq hev
  simpa only [t, Function.comp_apply, smul_smul, ← inv_pow, ← pow_two, opticalAffineReadout,
    Matrix.smul_mul, smul_neg] using hderiv

/-- The focusing deadline labels the same point after an increasing affine reparametrization.
Math Workspace anchor: h-ad342c4a86174619 -/
theorem optical_affine_focusing_deadline {c : ℝ} (hc : 0 < c) (b t theta : ℝ)
    (hTheta : theta ≠ 0) :
    opticalFocusingDeadline (c * t + b) (theta / c) =
      c * opticalFocusingDeadline t theta + b := by
  unfold opticalFocusingDeadline
  rw [abs_div, abs_of_pos hc]
  field_simp [hc.ne', abs_ne_zero.mpr hTheta]
  ring

end MathLibrary.MathematicalRelativity
