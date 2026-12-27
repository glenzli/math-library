import MathLibrary.Analysis.ParametricSard.DistanceGradientParameter
import MathLibrary.Analysis.ParametricSard.ParametricKernelProjection
import Mathlib.Analysis.Calculus.ContDiff.Operations

namespace MathLibrary.Analysis

open Set
open scoped ContDiff ENat

variable {X P : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]

/-- The actual distance-gradient map is smooth jointly in the local coordinate and the
ambient distance parameter on the open chart domain times the entire parameter space. -/
theorem contDiffOn_joint_distance_gradient {φ : X → P} {V : Set X}
    (hV : IsOpen V) (hφ : ContDiffOn ℝ ∞ φ V) :
    ContDiffOn ℝ ∞
      (fun q : X × P ↦ gradient (fun y ↦ (1 / 2 : ℝ) * ‖φ y - q.2‖ ^ 2) q.1)
      (V ×ˢ (univ : Set P)) := by
  let adj : (X →L[ℝ] P) →L[ℝ] (P →L[ℝ] X) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := X) (F := P)).toContinuousLinearEquiv.toContinuousLinearMap
  have hSpatial : ContDiffOn ℝ ∞ (fderiv ℝ φ) V := by
    intro x hx
    refine ((hφ.contDiffAt (hV.mem_nhds hx)).fderiv_right (m := ∞) ?_).contDiffWithinAt
    change ((⊤ : ℕ∞) : WithTop ℕ∞) + ((1 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
    rw [← WithTop.coe_add, top_add]
  have hAdj : ContDiffOn ℝ ∞
      (fun q : X × P ↦ (fderiv ℝ φ q.1).adjoint) (V ×ˢ (univ : Set P)) := by
    exact (adj.contDiff.comp_contDiffOn hSpatial).comp contDiff_fst.contDiffOn (fun _ hq ↦ hq.1)
  have hSub : ContDiffOn ℝ ∞ (fun q : X × P ↦ φ q.1 - q.2) (V ×ˢ (univ : Set P)) :=
    (hφ.comp contDiff_fst.contDiffOn (fun _ hq ↦ hq.1)).sub contDiff_snd.contDiffOn
  refine (hAdj.clm_apply hSub).congr ?_
  intro q hq
  exact (hasGradientAt_half_sq_norm_sub_comp
    ((hφ.contDiffAt (hV.mem_nhds hq.1)).differentiableAt (by simp)) q.2).gradient

/-- At an immersion point the actual total derivative of the distance-gradient map
is surjective, with the parameter derivative furnishing a preimage.

Math Workspace anchor: h-fab1646e064e2bad
-/
theorem surjective_fderiv_joint_distance_gradient [FiniteDimensional ℝ X]
    {φ : X → P} {V : Set X} (hV : IsOpen V) (hφ : ContDiffOn ℝ ∞ φ V)
    {q : X × P} (hq : q.1 ∈ V) (hImm : Function.Injective (fderiv ℝ φ q.1)) :
    Function.Surjective
      (fderiv ℝ (fun r : X × P ↦ gradient (fun y ↦ (1 / 2 : ℝ) * ‖φ y - r.2‖ ^ 2) r.1) q) := by
  let G := fun r : X × P ↦ gradient (fun y ↦ (1 / 2 : ℝ) * ‖φ y - r.2‖ ^ 2) r.1
  have hG : DifferentiableAt ℝ G q :=
    ((contDiffOn_joint_distance_gradient hV hφ).contDiffAt
      ((hV.prod isOpen_univ).mem_nhds ⟨hq, mem_univ q.2⟩)).differentiableAt (by simp)
  have hφAt : DifferentiableAt ℝ φ q.1 :=
    (hφ.contDiffAt (hV.mem_nhds hq)).differentiableAt (by simp)
  have hParam : Function.Surjective (fderiv ℝ (fun b : P ↦ G (q.1, b)) q.2) :=
    surjective_fderiv_parameter_gradient_half_sq_norm_sub hφAt hImm q.2
  change Function.Surjective (fderiv ℝ G q)
  rw [fderiv_prod_eq_coprod_slices hG]
  intro y
  obtain ⟨b, hb⟩ := hParam y
  refine ⟨(0, b), ?_⟩
  simpa using hb

end MathLibrary.Analysis
