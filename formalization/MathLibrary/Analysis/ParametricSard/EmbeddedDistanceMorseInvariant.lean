import MathLibrary.Analysis.ParametricSard.EmbeddedDistanceMorse
import MathLibrary.Analysis.ParametricSard.SardEmbeddedHessianOverlap

namespace MathLibrary.Analysis.ParametricSard

open InnerProductSpace Set MeasureTheory
open scoped ContDiff RealInnerProductSpace Topology

local notation "Space[" n "]" => EuclideanSpace ℝ (Fin n)

variable {p : ℕ} {D B : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D] [NormedAddCommGroup B] [NormedSpace ℝ B]
  {M : Set Space[p]}

private theorem exists_inner_pullback_equiv [FiniteDimensional ℝ D] (L H : D ≃L[ℝ] D) :
    ∃ K : D ≃L[ℝ] D, ∀ u v, inner ℝ (K u) v = inner ℝ (H (L u)) (L v) := by
  let A := L.toContinuousLinearMap
  have hInj : Function.Injective A.adjoint := by
    intro x y h
    apply ext_inner_right ℝ
    intro z
    obtain ⟨w, rfl⟩ := L.surjective z
    change inner ℝ x (A w) = inner ℝ y (A w)
    rw [← A.adjoint_inner_left w x, ← A.adjoint_inner_left w y, h]
  have hBij : Function.Bijective A.adjoint :=
    ⟨hInj, (LinearMap.injective_iff_surjective (f := A.adjoint.toLinearMap)).mp hInj⟩
  let Astar := (LinearEquiv.ofBijective A.adjoint.toLinearMap hBij).toContinuousLinearEquiv
  refine ⟨(L.trans H).trans Astar, fun u v => ?_⟩
  exact A.adjoint_inner_left v (H (L u))

private theorem fderiv_eq_zero_iff_gradient_eq_zero (f : D → ℝ) (x : D) :
    fderiv ℝ f x = 0 ↔ gradient f x = 0 := by
  change fderiv ℝ f x = 0 ↔ (toDual ℝ D).symm (fderiv ℝ f x) = 0
  rw [← (toDual ℝ D).symm.map_zero]
  exact (toDual ℝ D).symm.injective.eq_iff.symm

private theorem contDiff_half_sq_dist (b : Space[p]) :
    ContDiff ℝ 2 (fun x : Space[p] => (1 / 2 : ℝ) * ‖x - b‖ ^ 2) :=
  contDiff_const.mul ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))

/-- The intrinsic critical set can be computed in any chart containing the point.

Math Workspace anchor: h-fab1646e064e2bad
-/
theorem mem_embeddedDistanceCriticalSet_iff_chart_gradient {b : Space[p]} {q : M}
    (C : SmoothEmbeddedChart M D B) (hq : q.val ∈ C.coordinates.source) :
    q ∈ embeddedDistanceCriticalSet M D B b ↔
      gradient (fun y => (1 / 2 : ℝ) * ‖C.parametrization y - b‖ ^ 2) (C.parameters q) = 0 := by
  constructor
  · intro h
    exact h C hq
  · intro h C' hq'
    let g := fun x : Space[p] => (1 / 2 : ℝ) * ‖x - b‖ ^ 2
    change gradient (g ∘ C'.parametrization) (C'.parameters q) = 0
    apply (fderiv_eq_zero_iff_gradient_eq_zero _ _).mp
    apply (C.critical_iff_of_chart_overlap C' ⟨q.property, hq⟩ ⟨q.property, hq'⟩
      ((contDiff_half_sq_dist b).differentiable (by decide) q.val)).mp
    exact (fderiv_eq_zero_iff_gradient_eq_zero (g ∘ C.parametrization) (C.parameters q)).mpr h

/-- On a compact smooth embedded set, for almost every ambient parameter the
distance has finitely many critical points and an invertible Hessian in every
chart containing any of those points.

Math Workspace anchor: h-fab1646e064e2bad
-/
theorem ae_embeddedDistance_finite_and_nondegenerate [FiniteDimensional ℝ D] (hp : 0 < p) (hM : IsCompact M)
    (hAtlas : ∀ q : M, ∃ C : SmoothEmbeddedChart M D B, q.val ∈ C.coordinates.source) :
    ∀ᵐ b : Space[p],
      (embeddedDistanceCriticalSet M D B b).Finite ∧
      ∀ q ∈ embeddedDistanceCriticalSet M D B b,
        ∀ C : SmoothEmbeddedChart M D B, q.val ∈ C.coordinates.source →
          ∃ H : D ≃L[ℝ] D, ∀ v : Fin 2 → D,
            iteratedFDeriv ℝ 2 (fun y => (1 / 2 : ℝ) * ‖C.parametrization y - b‖ ^ 2)
              (C.parameters q) v = inner ℝ (H (v 0)) (v 1) := by
  filter_upwards [ae_embeddedDistance_finite_and_local_nondegenerate hp hM hAtlas] with b hb
  refine ⟨hb.1, ?_⟩
  intro q hq C hC
  obtain ⟨C', hC', H, hH⟩ := hb.2 q hq
  let g := fun x : Space[p] => (1 / 2 : ℝ) * ‖x - b‖ ^ 2
  let T := fderiv ℝ (C'.parameters ∘ C.parametrization) (C.parameters q)
  have hBij : Function.Bijective T :=
    C.bijective_fderiv_transition C' ⟨q.property, hC⟩ ⟨q.property, hC'⟩
  let L := (LinearEquiv.ofBijective T.toLinearMap hBij).toContinuousLinearEquiv
  obtain ⟨K, hK⟩ := exists_inner_pullback_equiv L H
  have hCrit : fderiv ℝ (g ∘ C'.parametrization) (C'.parameters q) = 0 :=
    (fderiv_eq_zero_iff_gradient_eq_zero _ _).mpr (hq C' hC')
  refine ⟨K, fun v => ?_⟩
  change iteratedFDeriv ℝ 2 (g ∘ C.parametrization) (C.parameters q) v = _
  rw [C.iteratedFDeriv_two_parametrized_comp_of_overlap C' ⟨q.property, hC⟩
    ⟨q.property, hC'⟩ ((contDiff_half_sq_dist b).contDiffAt) hCrit v]
  change iteratedFDeriv ℝ 2 (g ∘ C'.parametrization) (C'.parameters q) (fun i => L (v i)) = _
  exact (hH (fun i => L (v i))).trans (hK (v 0) (v 1)).symm

end MathLibrary.Analysis.ParametricSard
