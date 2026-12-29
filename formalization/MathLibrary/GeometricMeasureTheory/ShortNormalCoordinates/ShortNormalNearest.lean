import MathLibrary.GeometricMeasureTheory.NormalTubeDilation.NormalTubeDilationShape
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # A nearest point lies on its normal line -/

open Filter Metric Set
open scoped InnerProductSpace Topology

namespace MathLibrary.GeometricMeasureTheory

/-- At a nearest point with a regular local hypersurface chart, differentiating
the squared distance in every chart direction makes the displacement normal.
The unit normal expresses the signed displacement with absolute value equal
to the actual distance. -/
theorem short_normal_nearest_point {m : ℕ} {M : Set (NormalTubeEuclidean (m + 1))}
    {y : NormalTubeEuclidean (m + 1)} (x : M)
    {f : NormalTubeEuclidean m → NormalTubeEuclidean (m + 1)}
    {p : NormalTubeEuclidean m} {n : NormalTubeEuclidean (m + 1)}
    (hNearest : ∀ z : M, dist y (x : NormalTubeEuclidean (m + 1)) ≤ dist y (z : _))
    (hAt : f p = (x : NormalTubeEuclidean (m + 1))) (hDiff : DifferentiableAt ℝ f p)
    (hInjective : Function.Injective (fderiv ℝ f p)) (hLocal : ∀ᶠ q in 𝓝 p, f q ∈ M)
    (hUnit : ‖n‖ = 1) (hOrth : ∀ u, ⟪fderiv ℝ f p u, n⟫_ℝ = 0) :
    ∃ t : ℝ, y = (x : NormalTubeEuclidean (m + 1)) + t • n ∧ |t| = dist y (x : _) := by
  have hMin : IsLocalMin (fun q => ‖y - f q‖ ^ 2) p := by
    filter_upwards [hLocal] with q hq
    rw [hAt]
    have hDist : dist y (x : NormalTubeEuclidean (m + 1)) ≤ dist y (f q) := hNearest ⟨f q, hq⟩
    simp only [dist_eq_norm] at hDist
    exact pow_le_pow_left₀ (norm_nonneg _) hDist 2
  have hDerivative := (hDiff.hasFDerivAt.const_sub y).norm_sq
  have hStationary (u : NormalTubeEuclidean m) :
      ⟪y - (x : NormalTubeEuclidean (m + 1)), fderiv ℝ f p u⟫_ℝ = 0 := by
    have h := congrArg (fun L : NormalTubeEuclidean m →L[ℝ] ℝ => L u)
      (hDerivative.fderiv.symm.trans hMin.fderiv_eq_zero)
    simp only [two_nsmul, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.neg_apply, ContinuousLinearMap.zero_apply, innerSL_apply_apply,
      inner_neg_right, hAt] at h
    linarith
  have hDisplacement : y - (x : NormalTubeEuclidean (m + 1)) ∈ (normalTubeChartTangent f p)ᗮ := by
    apply (Submodule.mem_orthogonal' _ _).2
    rintro _ ⟨u, rfl⟩
    exact hStationary u
  have hNonzero : n ≠ 0 := norm_ne_zero_iff.mp (hUnit.trans_ne one_ne_zero)
  have hNormal (u : NormalTubeEuclidean m) : ⟪n, fderiv ℝ f p u⟫_ℝ = 0 :=
    (real_inner_comm _ _).trans (hOrth u)
  rw [normal_tube_chart_tangent_eq_orthogonal (n := fun _ => n) hInjective hNonzero hNormal,
    Submodule.orthogonal_orthogonal] at hDisplacement
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hDisplacement
  refine ⟨t, (sub_eq_iff_eq_add.mp ht.symm).trans (add_comm _ _), ?_⟩
  rw [dist_eq_norm, ← ht, norm_smul, Real.norm_eq_abs, hUnit, mul_one]

end MathLibrary.GeometricMeasureTheory
