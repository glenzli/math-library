import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus

namespace MathLibrary.Analysis

open InnerProductSpace
open scoped RealInnerProductSpace

variable {X P : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]

/-- In real inner-product coordinates, the gradient of half the squared distance to `b`
after applying `φ` is the adjoint derivative applied to the displacement. -/
theorem hasGradientAt_half_sq_norm_sub_comp {φ : X → P} {x : X}
    (hφ : DifferentiableAt ℝ φ x) (b : P) :
    HasGradientAt (fun y ↦ (1 / 2 : ℝ) * ‖φ y - b‖ ^ 2)
      ((fderiv ℝ φ x).adjoint (φ x - b)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (((hφ.hasFDerivAt.sub_const b).norm_sq).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, toDual_apply_apply,
    innerSL_apply_apply, ContinuousLinearMap.adjoint_inner_left, smul_eq_mul]
  ring

/-- At fixed `x`, differentiating the actual gradient with respect to the distance
parameter gives minus the adjoint of the spatial derivative. -/
theorem hasFDerivAt_parameter_gradient_half_sq_norm_sub {φ : X → P} {x : X}
    (hφ : DifferentiableAt ℝ φ x) (b : P) :
    HasFDerivAt (fun p ↦ gradient (fun y ↦ (1 / 2 : ℝ) * ‖φ y - p‖ ^ 2) x)
      (-(fderiv ℝ φ x).adjoint) b := by
  have hFormula : (fun p ↦ gradient (fun y ↦ (1 / 2 : ℝ) * ‖φ y - p‖ ^ 2) x) =
      fun p : P ↦ (fderiv ℝ φ x).adjoint (φ x - p) :=
    funext fun p ↦ (hasGradientAt_half_sq_norm_sub_comp hφ p).gradient
  rw [hFormula]
  refine ((fderiv ℝ φ x).adjoint.hasFDerivAt.comp b
    ((hasFDerivAt_id b).const_sub (φ x))).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  simp

/-- An injective spatial derivative makes the distance-gradient parameter derivative
surjective, including the case of a smaller source space. -/
theorem surjective_fderiv_parameter_gradient_half_sq_norm_sub [FiniteDimensional ℝ X]
    {φ : X → P} {x : X} (hφ : DifferentiableAt ℝ φ x)
    (hImm : Function.Injective (fderiv ℝ φ x)) (b : P) :
    Function.Surjective
      (fderiv ℝ (fun p ↦ gradient (fun y ↦ (1 / 2 : ℝ) * ‖φ y - p‖ ^ 2) x) b) := by
  let A := fderiv ℝ φ x
  have hInjective : Function.Injective (A.adjoint.comp A) :=
    A.adjoint_comp_self_injective_iff.2 hImm
  have hSurjective : Function.Surjective (A.adjoint.comp A) :=
    (LinearMap.injective_iff_surjective (f := (A.adjoint.comp A).toLinearMap)).1 hInjective
  rw [(hasFDerivAt_parameter_gradient_half_sq_norm_sub hφ b).fderiv]
  intro y
  obtain ⟨v, hv⟩ := hSurjective (-y)
  refine ⟨A v, ?_⟩
  change -A.adjoint (A v) = y
  rw [show A.adjoint (A v) = -y from hv, neg_neg]

end MathLibrary.Analysis
