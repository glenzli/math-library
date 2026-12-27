import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.MetricSpace.ProperSpace

namespace MathLibrary.Analysis

open Set Metric
open scoped NNReal

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The points in the domain whose positive-order derivatives through order `k` vanish. -/
def sardFlatSet (F : E → G) (U : Set E) (k : ℕ) : Set E :=
  {x ∈ U | ∀ j : ℕ, 0 < j → j ≤ k → iteratedFDeriv ℝ j F x = 0}

private theorem norm_sard_iteratedFDeriv_sub_le
    {F : E → G} {U : Set E} {j N : ℕ} {x y : E} {M : ℝ}
    (hU : IsOpen U) (hF : ContDiffOn ℝ (N : WithTop ℕ∞) F U)
    (hj : j < N) (hsegment : segment ℝ x y ⊆ U)
    (hNext : ∀ z ∈ segment ℝ x y, ‖iteratedFDeriv ℝ (j + 1) F z‖ ≤ M) :
    ‖iteratedFDeriv ℝ j F y - iteratedFDeriv ℝ j F x‖ ≤ M * ‖y - x‖ := by
  apply Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := segment ℝ x y)
  · intro z hz
    exact (hF.contDiffAt (hU.mem_nhds (hsegment hz))).differentiableAt_iteratedFDeriv (by
      exact_mod_cast hj)
  · intro z hz
    rw [fderiv_iteratedFDeriv, Function.comp_apply, LinearIsometryEquiv.norm_map]
    exact hNext z hz
  · exact convex_segment (𝕜 := ℝ) x y
  · exact left_mem_segment ℝ x y
  · exact right_mem_segment ℝ x y

/-- Taylor's power bound at a point where every derivative from order 1 to order `k` vanishes.
The norm bound on the next derivative is uniform on the convex set of the estimate. -/
theorem norm_image_sub_le_of_sard_flat_jet
    {F : E → G} {U K : Set E} {k : ℕ} {x y : E} {C : ℝ}
    (hU : IsOpen U) (hF : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) F U)
    (hK : Convex ℝ K) (hKU : K ⊆ U) (hx : x ∈ K) (hy : y ∈ K)
    (hxFlat : x ∈ sardFlatSet F U k) (hC : 0 ≤ C)
    (hTop : ∀ z ∈ K, ‖iteratedFDeriv ℝ (k + 1) F z‖ ≤ C) :
    ‖F y - F x‖ ≤ C * ‖y - x‖ ^ (k + 1) := by
  have bound : ∀ d j : ℕ, 0 < j → j + d = k + 1 → ∀ z ∈ K,
      ‖iteratedFDeriv ℝ j F z‖ ≤ C * ‖z - x‖ ^ d := by
    intro d
    induction d with
    | zero =>
      intro j _ hj z hz
      rw [Nat.add_zero] at hj
      rw [hj, pow_zero, mul_one]
      exact hTop z hz
    | succ d ih =>
      intro j hj hsum z hz
      have hSegment : segment ℝ x z ⊆ K := hK.segment_subset hx hz
      have hNext : ∀ w ∈ segment ℝ x z,
          ‖iteratedFDeriv ℝ (j + 1) F w‖ ≤ C * ‖z - x‖ ^ d := by
        intro w hw
        exact (ih (j + 1) (by omega) (by omega) w (hSegment hw)).trans
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_of_mem_segment hw) _) hC)
      have h := norm_sard_iteratedFDeriv_sub_le hU hF (show j < k + 1 by omega)
        (hSegment.trans hKU) hNext
      rw [hxFlat.2 j hj (by omega), sub_zero] at h
      simpa [pow_succ, mul_assoc] using h
  have hSegment : segment ℝ x y ⊆ K := hK.segment_subset hx hy
  have hNext : ∀ z ∈ segment ℝ x y, ‖fderiv ℝ F z‖ ≤ C * ‖y - x‖ ^ k := by
    intro z hz
    rw [← norm_iteratedFDeriv_one F]
    exact (bound k 1 Nat.one_pos (by omega) z (hSegment hz)).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_of_mem_segment hz) _) hC)
  have hDiff : ∀ z ∈ segment ℝ x y, DifferentiableAt ℝ F z := by
    intro z hz
    exact (hF.contDiffAt (hU.mem_nhds (hKU (hSegment hz)))).differentiableAt (by positivity)
  have h := (convex_segment (𝕜 := ℝ) x y).norm_image_sub_le_of_norm_fderiv_le hDiff hNext
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  simpa [pow_succ, mul_assoc] using h

/-- On an actual compact closed ball in the open domain, a single Taylor constant works for
every center in the flat set on the ball and every other point of the ball. -/
theorem sard_flat_taylor_local [ProperSpace E]
    {F : E → G} {U : Set E} {k : ℕ} {c : E}
    (hU : IsOpen U) (hF : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) F U) (hc : c ∈ U) :
    ∃ r > 0, closedBall c r ⊆ U ∧ ∃ C : ℝ≥0,
      ∀ x ∈ sardFlatSet F U k ∩ closedBall c r, ∀ y ∈ closedBall c r,
        dist (F y) (F x) ≤ C * dist y x ^ (k + 1) := by
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds hc)
  have hBall : closedBall c (ε / 2) ⊆ U :=
    fun _ hx ↦ hεU (lt_of_le_of_lt hx (half_lt_self hε))
  have hD := (ContinuousOn.continuousOn_iteratedFDeriv hF hU
    (show ((k + 1 : ℕ) : WithTop ℕ∞) ≤ ((k + 1 : ℕ) : WithTop ℕ∞) from le_rfl)).norm
  obtain ⟨M, hM⟩ := (isCompact_closedBall c (ε / 2)).bddAbove_image (hD.mono hBall)
  let C : ℝ≥0 := ⟨max 0 M, le_max_left _ _⟩
  refine ⟨ε / 2, half_pos hε, hBall, C, ?_⟩
  intro x hx y hy
  rw [dist_eq_norm_sub, dist_eq_norm_sub]
  exact norm_image_sub_le_of_sard_flat_jet hU hF (convex_closedBall c (ε / 2))
    hBall hx.2 hy hx.1 C.2 (fun z hz ↦ (hM (mem_image_of_mem _ hz)).trans (le_max_right _ _))

/-- A portion of the flat set inside a cell of diameter at most `δ` maps into a ball of radius
`C * δ^(k+1)` centered at the image of any point of the portion. -/
theorem sard_flat_image_inter_subset_closedBall
    {F : E → G} {U K Q : Set E} {k : ℕ} {C : ℝ≥0} {δ : ℝ}
    (hQ : Q ⊆ K)
    (hTaylor : ∀ x ∈ sardFlatSet F U k ∩ K, ∀ y ∈ K,
      dist (F y) (F x) ≤ C * dist y x ^ (k + 1))
    {x : E} (hx : x ∈ Q ∩ sardFlatSet F U k)
    (hdiam : ∀ y ∈ Q, dist y x ≤ δ) :
    F '' (Q ∩ sardFlatSet F U k) ⊆ closedBall (F x) (C * δ ^ (k + 1)) := by
  rintro _ ⟨y, hy, rfl⟩
  exact (hTaylor x ⟨hx.2, hQ hx.1⟩ y (hQ hy.1)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (hdiam y hy.1) _) C.2)

end MathLibrary.Analysis
