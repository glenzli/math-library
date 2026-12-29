import MathLibrary.GeometricMeasureTheory.CompactTransportPlanFlatBounds.CompactTransportMeasureCurrents
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # Total signed mass is a lower bound for the scaled flat norm -/

open Filter MeasureTheory Metric Set
open scoped Distributions ENNReal Topology

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {s : Set E}

/-- Every admissible filling has zero boundary pairing with a cutoff that
is identically one near its compact carrier. This makes the absolute
signed mass a lower bound for the ambient scaled flat norm. -/
theorem ofReal_abs_compact_transport_mass_difference_le_scaled_flat_norm
    (hs : IsCompact s) (μ ν : Measure s) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (scale : ℝ) :
    ENNReal.ofReal |μ.real univ - ν.real univ| ≤
      euclideanScaledFlatNorm scale
        (compactTransportMeasureCurrent μ - compactTransportMeasureCurrent ν) := by
  unfold euclideanScaledFlatNorm
  refine le_iInf fun d => ?_
  obtain ⟨K, hK, hSupport⟩ := d.filling_normal.1.1
  obtain ⟨radius, hRadius⟩ := (hs.union hK).isBounded.exists_norm_le
  let r := max radius 0 + 1
  have hr : 0 < r := add_pos_of_nonneg_of_pos (le_max_right _ _) one_pos
  have hInside : s ∪ K ⊆ ball (0 : E) r := by
    intro x hx
    rw [mem_ball, dist_zero_right]
    exact ((hRadius x hx).trans (le_max_left _ _)).trans_lt
      (lt_add_of_pos_right _ one_pos)
  let bump : ContDiffBump (0 : E) := ⟨r, r + 1, hr, lt_add_of_pos_right _ one_pos⟩
  let φ : EuclideanZeroTest E := ⟨bump, bump.contDiff, bump.hasCompactSupport, subset_univ _⟩
  let ψ : EuclideanOneTest E := TestFunction.fderivCLM ℝ ⊤ ⊤ φ
  have hOne {x : E} (hx : x ∈ ball 0 r) : φ x = 1 :=
    bump.one_of_mem_closedBall (ball_subset_closedBall hx)
  have hZero (x : E) (hx : x ∈ ball 0 r) : ψ x = 0 := by
    have hConstant : (φ : E → ℝ) =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      exact hOne hy
    change (TestFunction.fderivCLM ℝ ⊤ ⊤ φ : EuclideanOneTest E) x = 0
    rw [euclideanTest_fderiv_apply, hConstant.fderiv_eq, fderiv_const_apply]
  have hSupportSubset : tsupport (ψ : E → E →L[ℝ] ℝ) ⊆ (ball 0 r)ᶜ := by
    apply closure_minimal _ isOpen_ball.isClosed_compl
    intro x hx hBall
    exact hx (hZero x hBall)
  have hDisjoint : Disjoint (tsupport (ψ : E → E →L[ℝ] ℝ)) K :=
    Set.disjoint_left.mpr fun x hx hKx => hSupportSubset hx (hInside (Or.inr hKx))
  have hBoundary : euclideanCurrentBoundary d.filling φ = 0 := hSupport ψ hDisjoint
  have hCarrierOne (x : s) : φ (x : E) = 1 := hOne (hInside (Or.inl x.property))
  have hOriginal :
      (compactTransportMeasureCurrent μ - compactTransportMeasureCurrent ν) φ =
        μ.real univ - ν.real univ := by
    simp only [ContinuousLinearMap.sub_apply, compact_transport_measure_current_apply,
      hCarrierOne, integral_const, smul_eq_mul, mul_one]
  have hResidual : d.residual φ = μ.real univ - ν.real univ := by
    have hDecomp := congrArg (fun T : EuclideanZeroCurrent E => T φ) d.eq_decomposition
    change (compactTransportMeasureCurrent μ - compactTransportMeasureCurrent ν) φ =
      (d.residual + euclideanCurrentBoundary d.filling) φ at hDecomp
    rw [ContinuousLinearMap.add_apply, hBoundary, add_zero, hOriginal] at hDecomp
    exact hDecomp.symm
  have hNorm (x : E) : ‖φ x‖ ≤ 1 := by
    change ‖bump x‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg bump.nonneg]
    exact bump.le_one
  calc
    _ = ENNReal.ofReal |d.residual φ| := by rw [hResidual]
    _ ≤ euclideanCurrentMass d.residual := euclidean_current_test_le_mass d.residual φ hNorm
    _ ≤ _ := le_add_of_nonneg_right (zero_le _)

end MathLibrary.GeometricMeasureTheory
