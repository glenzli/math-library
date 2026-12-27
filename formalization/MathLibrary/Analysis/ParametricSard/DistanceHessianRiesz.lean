import MathLibrary.Analysis.ParametricSard.DistanceGradientJoint

namespace MathLibrary.Analysis

open InnerProductSpace Set
open scoped ContDiff RealInnerProductSpace

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- The second Fréchet derivative of a real function is the bilinear Hessian obtained
from the derivative of its gradient by the Riesz map. -/
theorem iteratedFDeriv_two_eq_inner_fderiv_gradient {f : X → ℝ} {x : X}
    (hGradient : DifferentiableAt ℝ (gradient f) x) (v : Fin 2 → X) :
    iteratedFDeriv ℝ 2 f x v = ⟪fderiv ℝ (gradient f) x (v 0), v 1⟫_ℝ := by
  let R : X →L[ℝ] (X →L[ℝ] ℝ) := (toDual ℝ X).toContinuousLinearEquiv.toContinuousLinearMap
  have hRiesz : fderiv ℝ f = R ∘ gradient f :=
    funext fun y ↦ ((toDual ℝ X).apply_symm_apply (fderiv ℝ f y)).symm
  have hSecond : fderiv ℝ (fderiv ℝ f) x = R.comp (fderiv ℝ (gradient f) x) := by
    rw [hRiesz]
    exact (R.hasFDerivAt.comp x hGradient.hasFDerivAt).fderiv
  rw [iteratedFDeriv_two_apply, hSecond]
  rfl

/-- At a point of a smooth chart, surjectivity of the derivative of the fixed-parameter
distance gradient supplies an invertible operator representing the actual Hessian. -/
theorem exists_continuousLinearEquiv_distance_hessian_of_surjective [FiniteDimensional ℝ X]
    {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]
    {φ : X → P} {V : Set X} (hV : IsOpen V) (hφ : ContDiffOn ℝ ∞ φ V)
    {x : X} (hx : x ∈ V) (b : P)
    (hSurj : Function.Surjective
      (fderiv ℝ (gradient (fun y ↦ (1 / 2 : ℝ) * ‖φ y - b‖ ^ 2)) x)) :
    ∃ H : X ≃L[ℝ] X,
      H.toContinuousLinearMap = fderiv ℝ (gradient (fun y ↦ (1 / 2 : ℝ) * ‖φ y - b‖ ^ 2)) x ∧
      ∀ v : Fin 2 → X,
        iteratedFDeriv ℝ 2 (fun y ↦ (1 / 2 : ℝ) * ‖φ y - b‖ ^ 2) x v = ⟪H (v 0), v 1⟫_ℝ := by
  let f : X → ℝ := fun y ↦ (1 / 2 : ℝ) * ‖φ y - b‖ ^ 2
  let A := fderiv ℝ (gradient f) x
  let G := fun q : X × P ↦ gradient (fun y ↦ (1 / 2 : ℝ) * ‖φ y - q.2‖ ^ 2) q.1
  have hJoint : ContDiffOn ℝ ∞ G (V ×ˢ (univ : Set P)) :=
    contDiffOn_joint_distance_gradient hV hφ
  have hJointAt : DifferentiableAt ℝ G (x, b) :=
    (hJoint.contDiffAt ((hV.prod isOpen_univ).mem_nhds ⟨hx, mem_univ b⟩)).differentiableAt (by simp)
  have hGradAt : DifferentiableAt ℝ (gradient f) x := by
    change DifferentiableAt ℝ (G ∘ fun y : X ↦ (y, b)) x
    exact hJointAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x b).differentiableAt
  have hBij : Function.Bijective A :=
    ⟨(LinearMap.injective_iff_surjective (f := A.toLinearMap)).2 hSurj, hSurj⟩
  let H := (LinearEquiv.ofBijective A.toLinearMap hBij).toContinuousLinearEquiv
  refine ⟨H, rfl, fun v ↦ ?_⟩
  exact iteratedFDeriv_two_eq_inner_fderiv_gradient hGradAt v

end MathLibrary.Analysis
