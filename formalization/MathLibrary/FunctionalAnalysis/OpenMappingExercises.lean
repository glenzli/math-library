import MathLibrary.FunctionalAnalysis.QuantitativeOpenMappingAndInverses
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Closed ranges and the full open-mapping radius

The lower bound on the norm of an operator is an anti-Lipschitz bound after
inverting the constant. For the ball estimate, one correction uses radius
`a`. Scaling the geometric construction from Lemma 8.3 allocates
`(1 - a) / 2` to the remaining corrections.
-/

open Function Set
open scoped NNReal

namespace MathLibrary.FunctionalAnalysis

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

noncomputable local instance (T : X →L[𝕜] Y) : NormedAddCommGroup (T.range →L[𝕜] X) :=
  @ContinuousLinearMap.toNormedAddCommGroup 𝕜 𝕜 T.range X
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    (RingHom.id 𝕜) inferInstance

/-- With a complete domain, a positive lower bound on the operator implies closed range. -/
theorem isClosed_range_of_normLowerBound [CompleteSpace X] (T : X →L[𝕜] Y) {m : ℝ} (hm : 0 < m)
    (hbound : ∀ x, m * ‖x‖ ≤ ‖T x‖) : IsClosed (range T) := by
  let K : ℝ≥0 := ⟨m⁻¹, inv_nonneg.mpr hm.le⟩
  have hanti : AntilipschitzWith K T := T.antilipschitz_of_bound fun x => by
    change ‖x‖ ≤ m⁻¹ * ‖T x‖
    rw [inv_mul_eq_div, le_div_iff₀ hm, mul_comm]
    exact hbound x
  exact hanti.isClosed_range T.uniformContinuous

/-- The inverse of the range restriction gives the paired answer's strictly positive constant.

Math Workspace anchor: h-099241f43a53f7dc
-/
theorem normLowerBound_of_isClosed_range [CompleteSpace X] [CompleteSpace Y]
    (T : X →L[𝕜] Y) (hT : Injective T) (hclosed : IsClosed (range T)) :
    let S : T.range →L[𝕜] X := (T.equivRange hT hclosed).symm
    0 < (1 + ‖S‖)⁻¹ ∧ ∀ x, (1 + ‖S‖)⁻¹ * ‖x‖ ≤ ‖T x‖ := by
  let S : T.range →L[𝕜] X := (T.equivRange hT hclosed).symm
  have hpos : 0 < 1 + ‖S‖ := by positivity
  change 0 < (1 + ‖S‖)⁻¹ ∧ ∀ x, (1 + ‖S‖)⁻¹ * ‖x‖ ≤ ‖T x‖
  refine ⟨inv_pos.mpr hpos, fun x => ?_⟩
  have hS : S (T.rangeRestrict x) = x := (T.equivRange hT hclosed).symm_apply_apply x
  rw [inv_mul_eq_div, div_le_iff₀ hpos]
  calc
    ‖x‖ = ‖S (T.rangeRestrict x)‖ := congrArg (fun z : X => ‖z‖) hS.symm
    _ ≤ ‖S‖ * ‖T x‖ := S.le_opNorm (T.rangeRestrict x)
    _ = ‖T x‖ * ‖S‖ := mul_comm _ _
    _ ≤ ‖T x‖ * (1 + ‖S‖) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)

/-- Exercise 8.3: the exact norm formulation of the closed range criterion.

Math Workspace anchor: h-93a04632c70014b9
-/
theorem isClosed_range_iff_normLowerBound [CompleteSpace X] [CompleteSpace Y]
    (T : X →L[𝕜] Y) (hT : Injective T) :
    IsClosed (range T) ↔ ∃ m : ℝ, 0 < m ∧ ∀ x, m * ‖x‖ ≤ ‖T x‖ := by
  constructor
  · intro hclosed
    exact ⟨(1 + ‖((T.equivRange hT hclosed).symm : T.range →L[𝕜] X)‖)⁻¹,
      normLowerBound_of_isClosed_range T hT hclosed⟩
  · rintro ⟨m, hm, hbound⟩
    exact isClosed_range_of_normLowerBound T hm hbound

/-- Exercise 8.4: remove the closure with the same target radius.

Math Workspace anchor: h-0133395606c17f8b
-/
theorem ball_subset_image_unitBall_of_subset_closure [CompleteSpace X]
    (T : X →L[𝕜] Y) {ρ : ℝ} (hρ : 0 < ρ)
    (h : Metric.ball (0 : Y) ρ ⊆ closure (T '' Metric.ball (0 : X) 1)) :
    Metric.ball (0 : Y) ρ ⊆ T '' Metric.ball (0 : X) 1 := by
  intro y hy
  have hynorm : ‖y‖ < ρ := by simpa only [Metric.mem_ball, dist_zero_right] using hy
  have hratio : ‖y‖ / ρ < 1 := (div_lt_iff₀ hρ).2 (by simpa only [one_mul] using hynorm)
  obtain ⟨a, ha, ha₁⟩ := exists_between hratio
  have ha₀ : 0 < a := (div_nonneg (norm_nonneg y) hρ.le).trans_lt ha
  have htailpos : 0 < (1 - a) / 2 := by linarith
  have hscaled := ball_subset_closure_image_ball_scale T.toLinearMap ha₀ h
  have hy' : y ∈ Metric.ball (0 : Y) (a * ρ) := by
    rw [Metric.mem_ball, dist_zero_right]
    exact (div_lt_iff₀ hρ).1 ha
  have hclosure : y ∈ closure (T '' Metric.ball (0 : X) a) := by
    simpa only [mul_one] using hscaled hy'
  obtain ⟨_, ⟨x, hx, rfl⟩, herr⟩ := Metric.mem_closure_iff.mp hclosure _
    (mul_pos (half_pos hρ) htailpos)
  have htail : Metric.ball (0 : Y) (ρ / 2 * ((1 - a) / 2)) ⊆ T '' Metric.ball (0 : X) ((1 - a) / 2) := by
    simpa only [map_zero] using
      ball_subset_linearMap_image_ball T.toLinearMap
        (ball_half_subset_image_unitBall_of_subset_closure T hρ h) 0 htailpos
  have herrmem : y - T x ∈ Metric.ball (0 : Y) (ρ / 2 * ((1 - a) / 2)) := by
    rw [Metric.mem_ball, dist_zero_right]
    simpa only [dist_eq_norm] using herr
  obtain ⟨z, hz, hzimage⟩ := htail herrmem
  refine ⟨x + z, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right] at hx hz ⊢
    exact (norm_add_le x z).trans_lt (by linarith)
  · change T z = y - T x at hzimage
    rw [map_add, hzimage]
    abel

/-- The real identity with radius one gives the closed-ball counterexample in the answer.

Math Workspace anchor: h-3812331a8033fd20
-/
theorem realIdentity_open_ball_boundary :
    let T := ContinuousLinearMap.id ℝ ℝ
    Metric.ball (0 : ℝ) 1 ⊆ closure (T '' Metric.ball (0 : ℝ) 1) ∧
    (1 : ℝ) ∈ Metric.closedBall (0 : ℝ) 1 ∧ (1 : ℝ) ∉ T '' Metric.ball (0 : ℝ) 1 := by
  change Metric.ball (0 : ℝ) 1 ⊆ closure (id '' Metric.ball (0 : ℝ) 1) ∧
    (1 : ℝ) ∈ Metric.closedBall (0 : ℝ) 1 ∧ (1 : ℝ) ∉ id '' Metric.ball (0 : ℝ) 1
  rw [image_id, closure_ball (0 : ℝ) one_ne_zero]
  refine ⟨Metric.ball_subset_closedBall, ?_, ?_⟩
  · norm_num [Metric.mem_closedBall, Real.dist_eq]
  · norm_num [Metric.mem_ball, Real.dist_eq]

end MathLibrary.FunctionalAnalysis
