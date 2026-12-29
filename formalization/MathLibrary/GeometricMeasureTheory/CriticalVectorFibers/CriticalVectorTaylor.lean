import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Thickening

namespace MathLibrary.GeometricMeasureTheory

open Function Metric Set
open scoped Topology

local notation "𝔼[" d "]" => EuclideanSpace ℝ (Fin d)

/-- The critical part of the original open Euclidean domain. -/
def vectorCriticalPoints {d k : ℕ} (f : 𝔼[d] → 𝔼[k]) (U : Set 𝔼[d]) : Set 𝔼[d] :=
  {x ∈ U | ¬ Surjective (fderiv ℝ f x)}

private theorem open_surjective_euclidean_derivative (d k : ℕ) :
    IsOpen {A : 𝔼[d] →L[ℝ] 𝔼[k] | Surjective A} := by
  rw [isOpen_iff_mem_nhds]
  intro A hA
  obtain ⟨B, hB⟩ := A.exists_right_inverse_of_surjective (LinearMap.range_eq_top.mpr hA)
  let post : (𝔼[d] →L[ℝ] 𝔼[k]) → (𝔼[k] →L[ℝ] 𝔼[k]) := fun L => L.comp B
  have hCont : Continuous post :=
    ((ContinuousLinearMap.compL ℝ 𝔼[k] 𝔼[d] 𝔼[k]).flip B).continuous
  let G := Set.range ((↑) : (𝔼[k] ≃L[ℝ] 𝔼[k]) → (𝔼[k] →L[ℝ] 𝔼[k]))
  have hG : IsOpen (post ⁻¹' G) := ContinuousLinearEquiv.isOpen.preimage hCont
  have hIn : A ∈ post ⁻¹' G :=
    ⟨ContinuousLinearEquiv.refl ℝ 𝔼[k], hB.symm⟩
  refine Filter.mem_of_superset (hG.mem_nhds hIn) ?_
  rintro L ⟨e, he⟩ y
  obtain ⟨z, rfl⟩ := e.surjective y
  exact ⟨B z, (congrArg (fun T : 𝔼[k] →L[ℝ] 𝔼[k] => T z) he).symm⟩

/-- The true rank-deficient part has a compact exhaustion in the open domain.
The full-rank locus is open because a right inverse persists under small
perturbations on the finite-dimensional target.

Math Workspace anchor: h-297ae29bdb8cd8d1
-/
theorem vectorCriticalPoints_isSigmaCompact {d k : ℕ} {f : 𝔼[d] → 𝔼[k]} {U : Set 𝔼[d]}
    (hU : IsOpen U) (hF : ContDiffOn ℝ 1 f U) : IsSigmaCompact (vectorCriticalPoints f U) := by
  letI : LocallyCompactSpace U := hU.locallyCompactSpace
  let D : Set U := {x | ¬ Surjective (fderiv ℝ f x)}
  have hComplement : IsClosed ({A : 𝔼[d] →L[ℝ] 𝔼[k] | Surjective A}ᶜ) :=
    (open_surjective_euclidean_derivative d k).isClosed_compl
  have hD : IsClosed D := hComplement.preimage
    (continuousOn_iff_continuous_restrict.1 (hF.continuousOn_fderiv_of_isOpen hU le_rfl))
  have hCompact : IsSigmaCompact D := isSigmaCompact_univ.of_isClosed_subset hD (subset_univ D)
  have hImage : Subtype.val '' D = vectorCriticalPoints f U := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, hy⟩
    · intro hx
      exact ⟨⟨x, hx.1⟩, hx.2, rfl⟩
  exact hImage ▸ hCompact.image continuous_subtype_val

/-- The local C¹ estimate is uniform on any compact subset of the original
open domain, with the true Fréchet derivative centered at each base point.

Math Workspace anchor: h-297ae29bdb8cd8d1
-/
theorem compact_uniform_vectorTaylor {d k : ℕ} {f : 𝔼[d] → 𝔼[k]} {U K : Set 𝔼[d]}
    (hU : IsOpen U) (hF : ContDiffOn ℝ 1 f U) (hK : IsCompact K) (hKU : K ⊆ U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ K, ∀ y : 𝔼[d], dist y x < ρ →
      ‖f y - f x - (fderiv ℝ f x) (y - x)‖ ≤ ε * dist y x := by
  obtain ⟨a, ha, haU⟩ := hK.exists_cthickening_subset_open hU hKU
  let J := cthickening a K
  have hJ : IsCompact J := IsCompact.cthickening hK
  have hJU : J ⊆ U := haU
  have hJL : K ⊆ J := self_subset_cthickening K
  have hContinuous := (hF.continuousOn_fderiv_of_isOpen hU le_rfl).mono hJU
  obtain ⟨b, hb, hClose⟩ := Metric.uniformContinuousOn_iff.1
    (hJ.uniformContinuousOn_of_continuous hContinuous) ε hε
  let ρ := min a b
  have hρ : 0 < ρ := lt_min ha hb
  refine ⟨ρ, hρ, ?_⟩
  intro x hx y hy
  let A := fderiv ℝ f x
  have hBall : ball x ρ ⊆ J :=
    (ball_subset_thickening hx ρ).trans (thickening_subset_cthickening_of_le (min_le_left a b) K)
  have hDerivative (z : 𝔼[d]) (hz : z ∈ ball x ρ) :
      HasFDerivWithinAt (fun u => f u - A u) (fderiv ℝ f z - A) (ball x ρ) z := by
    have hzU := hJU (hBall hz)
    exact (((hF.differentiableOn (by simp : (1 : WithTop ℕ∞) ≠ 0) z hzU
      |>.differentiableAt (hU.mem_nhds hzU)).hasFDerivAt).sub A.hasFDerivAt).hasFDerivWithinAt
  have hBound (z : 𝔼[d]) (hz : z ∈ ball x ρ) : ‖fderiv ℝ f z - A‖ ≤ ε := by
    have hz' : dist z x < b := (mem_ball.1 hz).trans_le (min_le_right a b)
    exact (by simpa only [dist_eq_norm, A] using hClose z (hBall hz) x (hJL hx) hz' : _ < ε).le
  have hDiff := (convex_ball x ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hDerivative hBound (mem_ball_self hρ) (mem_ball.2 hy)
  simpa only [sub_sub_sub_comm, map_sub, dist_eq_norm, A] using hDiff

end MathLibrary.GeometricMeasureTheory
