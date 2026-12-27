import MathLibrary.Analysis.ParametricSard.ParametricSardTheorem
import MathLibrary.Analysis.ParametricSard.DistanceHessianRiesz

namespace MathLibrary.Analysis.ParametricSard

open Set MeasureTheory
open scoped ContDiff Topology

local notation "Space[" n "]" => EuclideanSpace ℝ (Fin n)

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [FiniteDimensional ℝ X]

/-- For almost every ambient parameter, each critical distance in an immersed
open patch has a surjective gradient derivative. -/
theorem ae_distance_gradient_surjective_on_immersed_patch {p : ℕ} (hp : 0 < p)
    {V : Set X} {φ : X → Space[p]} (hV : IsOpen V) (hφ : ContDiffOn ℝ ∞ φ V)
    (hImm : ∀ x ∈ V, Function.Injective (fderiv ℝ φ x)) :
    ∀ᵐ b : Space[p], ∀ x ∈ V,
      gradient (fun y => (1 / 2 : ℝ) * ‖φ y - b‖ ^ 2) x = 0 →
        Function.Surjective (fderiv ℝ (gradient (fun y => (1 / 2 : ℝ) * ‖φ y - b‖ ^ 2)) x) := by
  have hRegular := ae_parametric_zero_regular hp hV isOpen_univ
    (contDiffOn_joint_distance_gradient hV hφ) (fun q hq _ =>
      surjective_fderiv_joint_distance_gradient hV hφ hq.1 (hImm q.1 hq.1))
  simpa only [Measure.restrict_univ] using hRegular

/-- Invertibility of the actual chart Hessian isolates the critical point. -/
theorem exists_open_unique_distance_gradient_zero {p : ℕ} {V : Set X} {φ : X → Space[p]}
    (hV : IsOpen V) (hφ : ContDiffOn ℝ ∞ φ V) {x : X} (hx : x ∈ V) {b : Space[p]}
    (hZero : gradient (fun y => (1 / 2 : ℝ) * ‖φ y - b‖ ^ 2) x = 0)
    (hSurj : Function.Surjective (fderiv ℝ (gradient (fun y => (1 / 2 : ℝ) * ‖φ y - b‖ ^ 2)) x)) :
    ∃ W : Set X, IsOpen W ∧ x ∈ W ∧
      ∀ y ∈ W, gradient (fun z => (1 / 2 : ℝ) * ‖φ z - b‖ ^ 2) y = 0 → y = x := by
  let g := gradient (fun y => (1 / 2 : ℝ) * ‖φ y - b‖ ^ 2)
  let G := fun q : X × Space[p] => gradient (fun y => (1 / 2 : ℝ) * ‖φ y - q.2‖ ^ 2) q.1
  have hG : ContDiffOn ℝ ∞ G (V ×ˢ (univ : Set Space[p])) :=
    contDiffOn_joint_distance_gradient hV hφ
  have hGrad : ContDiffOn ℝ ∞ g V := by
    change ContDiffOn ℝ ∞ (G ∘ fun y : X => (y, b)) V
    exact hG.comp (contDiff_prodMk_left b).contDiffOn (fun _ hy => ⟨hy, mem_univ b⟩)
  have hAt := hGrad.contDiffAt (hV.mem_nhds hx)
  obtain ⟨A, hA, -⟩ := exists_continuousLinearEquiv_distance_hessian_of_surjective hV hφ hx b hSurj
  have hDeriv : HasFDerivAt g (A : X →L[ℝ] X) x := by
    rw [show (A : X →L[ℝ] X) = fderiv ℝ g x from hA]
    exact (hAt.differentiableAt (by simp)).hasFDerivAt
  let e := hAt.toOpenPartialHomeomorph g hDeriv (by simp)
  have hxSource : x ∈ e.source := hAt.mem_toOpenPartialHomeomorph_source hDeriv (by simp)
  refine ⟨e.source, e.open_source, hxSource, fun y hy hyZero => e.injOn hy hxSource ?_⟩
  change g y = g x
  exact hyZero.trans hZero.symm

end MathLibrary.Analysis.ParametricSard
