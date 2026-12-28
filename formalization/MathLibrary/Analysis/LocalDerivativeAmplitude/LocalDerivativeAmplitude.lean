import MathLibrary.Analysis.RationalDerivativeOscillations.DenseDerivativeOscillation
import Mathlib.Topology.MetricSpace.Bounded

namespace MathLibrary.Analysis

open Bornology Filter Set
open scoped Topology

theorem abs_deriv_oscillatoryKernel_le_one_add (t : ℝ) :
    |deriv oscillatoryKernel t| ≤ 1 + 2 * |t| := by
  rcases eq_or_ne t 0 with rfl | hne
  · rw [hasDerivAt_oscillatoryKernel_zero.deriv, abs_zero]
    norm_num
  · rw [(hasDerivAt_oscillatoryKernel_of_ne_zero hne).deriv]
    have hSin : |2 * t * Real.sin t⁻¹| ≤ 2 * |t| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
    calc
      |2 * t * Real.sin t⁻¹ - Real.cos t⁻¹| ≤ |2 * t * Real.sin t⁻¹| + |Real.cos t⁻¹| :=
        abs_sub _ _
      _ ≤ 2 * |t| + 1 := add_le_add hSin (Real.abs_cos_le_one _)
      _ = 1 + 2 * |t| := add_comm _ _

/-- The ordinary derivative image on the open unit interval is bounded, so
its real-valued metric diameter is the actual finite diameter. -/
theorem isBounded_oscillatorySeries_deriv_image {a c : ℕ → ℝ}
    (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1) (hc : Summable fun n => |c n|) :
    IsBounded (deriv (fun x => ∑' n, c n * oscillatoryKernel (x - a n)) '' Ioo 0 1) := by
  refine (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).2 ⟨3 * ∑' n, |c n|, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, (hasDerivAt_oscillatorySeries ha hc hx).deriv]
  exact norm_oscillatorySeries_deriv_terms_le ha hc (Ioo_subset_Icc_self hx)

/-- Both opposite derivative limits can be read inside every positive-radius
neighborhood, giving a lower bound for the actual local diameter.

Math Workspace anchor: h-addf1df3e85b04a5
-/
theorem two_mul_le_oscillatorySeries_deriv_ball_diam {a c : ℕ → ℝ}
    (ha : ∀ n, a n ∈ Ioo (0 : ℝ) 1) (hc : Summable fun n => |c n|)
    (hinj : Function.Injective a) (j : ℕ) (hj : 0 ≤ c j) {r : ℝ} (hr : 0 < r) :
    2 * c j ≤ Metric.diam
      (deriv (fun x => ∑' n, c n * oscillatoryKernel (x - a n)) '' (Ioo 0 1 ∩ Metric.ball (a j) r)) := by
  let F := deriv (fun x => ∑' n, c n * oscillatoryKernel (x - a n))
  let W := Ioo 0 1 ∩ Metric.ball (a j) r
  have hW : W ∈ 𝓝 (a j) := inter_mem (Ioo_mem_nhds (ha j).1 (ha j).2) (Metric.ball_mem_nhds _ hr)
  have hBound : IsBounded (F '' W) :=
    (isBounded_oscillatorySeries_deriv_image (fun n => Ioo_subset_Icc_self (ha n)) hc).subset
      (image_mono inter_subset_left)
  have hOdd : Tendsto (fun n => a j + oddOscillationNode n) atTop (𝓝 (a j)) := by
    simpa only [add_zero] using tendsto_const_nhds.add tendsto_oddOscillationNode_zero
  have hEven : Tendsto (fun n => a j + evenOscillationNode n) atTop (𝓝 (a j)) := by
    simpa only [add_zero] using tendsto_const_nhds.add tendsto_evenOscillationNode_zero
  obtain ⟨hOddF, hEvenF⟩ := oscillatorySeries_deriv_center_limits ha hc hinj j
  have hDistance :
      dist (c j + oscDerivativeTail a c j (a j)) (-c j + oscDerivativeTail a c j (a j)) = 2 * c j := by
    rw [Real.dist_eq, show c j + oscDerivativeTail a c j (a j) -
      (-c j + oscDerivativeTail a c j (a j)) = 2 * c j by ring,
      abs_of_nonneg (mul_nonneg zero_le_two hj)]
  have hLimit : Tendsto (fun n => dist (F (a j + oddOscillationNode n)) (F (a j + evenOscillationNode n)))
      atTop (𝓝 (2 * c j)) := by
    simpa only [hDistance] using hOddF.dist hEvenF
  change 2 * c j ≤ Metric.diam (F '' W)
  apply le_of_tendsto hLimit
  filter_upwards [hOdd hW, hEven hW] with n hn hm
  exact Metric.dist_le_diam_of_mem hBound ⟨_, hn, rfl⟩ ⟨_, hm, rfl⟩

/-- At each distinct shift, the actual diameter of the local ordinary
derivative image tends to twice the positive coefficient as the radius
decreases to zero.

Math Workspace anchor: h-addf1df3e85b04a5
-/
theorem oscillatorySeries_deriv_local_diameter_tendsto {a c : ℕ → ℝ}
    (ha : ∀ n, a n ∈ Ioo (0 : ℝ) 1) (hinj : Function.Injective a)
    (hc : Summable c) (hPos : ∀ n, 0 < c n) (j : ℕ) :
    Tendsto (fun r : ℝ => Metric.diam
      (deriv (fun x => ∑' n, c n * oscillatoryKernel (x - a n)) '' (Ioo 0 1 ∩ Metric.ball (a j) r)))
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * c j)) := by
  let F := deriv (fun x => ∑' n, c n * oscillatoryKernel (x - a n))
  let G := oscDerivativeTail a c j
  have hcAbs : Summable (fun n => |c n|) :=
    hc.congr fun n => (abs_of_pos (hPos n)).symm
  have hTail : ContinuousAt G (a j) := continuousAt_oscDerivativeTail ha hcAbs hinj j
  refine Metric.tendsto_nhdsWithin_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hNear⟩ := Metric.continuousAt_iff.1 hTail (ε / 4) (by positivity)
  let ρ := min δ (ε / (8 * (c j + 1)))
  have hj := hPos j
  have hDenom : 0 < 8 * (c j + 1) := by positivity
  have hρ : 0 < ρ := lt_min hδ (div_pos hε hDenom)
  refine ⟨ρ, hρ, fun r hr hrDist => ?_⟩
  have hrPos : 0 < r := hr
  have hrSmall : r < ρ := by
    simpa only [Real.dist_eq, sub_zero, abs_of_pos hrPos] using hrDist
  have hrδ : r < δ := hrSmall.trans_le (min_le_left _ _)
  have hrε : r * (8 * (c j + 1)) < ε :=
    (lt_div_iff₀ hDenom).1 (hrSmall.trans_le (min_le_right _ _))
  let W := Ioo 0 1 ∩ Metric.ball (a j) r
  let B := c j * (1 + 2 * r) + ε / 4
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hEnclosed : F '' W ⊆ Metric.closedBall (G (a j)) B := by
    rintro _ ⟨x, hx, rfl⟩
    have hxDist : dist x (a j) < r := hx.2
    have hTailDist := hNear (hxDist.trans hrδ)
    have hxAbs : |x - a j| < r := by simpa only [Real.dist_eq] using hxDist
    have hKernel : |deriv oscillatoryKernel (x - a j)| ≤ 1 + 2 * r :=
      (abs_deriv_oscillatoryKernel_le_one_add _).trans (by linarith)
    rw [Metric.mem_closedBall, Real.dist_eq]
    change |deriv (fun y => ∑' n, c n * oscillatoryKernel (y - a n)) x - G (a j)| ≤ B
    rw [deriv_oscillatorySeries_split (fun n => Ioo_subset_Icc_self (ha n)) hcAbs hx.1 j]
    change |c j * deriv oscillatoryKernel (x - a j) + G x - G (a j)| ≤ B
    rw [show c j * deriv oscillatoryKernel (x - a j) + G x - G (a j) =
      c j * deriv oscillatoryKernel (x - a j) + (G x - G (a j)) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hj]
    exact add_le_add (mul_le_mul_of_nonneg_left hKernel hj.le) (by
      simpa only [Real.dist_eq] using hTailDist.le)
  have hUpper : Metric.diam (F '' W) ≤ 2 * B := Metric.diam_le_of_subset_closedBall hB hEnclosed
  have hLower : 2 * c j ≤ Metric.diam (F '' W) :=
    two_mul_le_oscillatorySeries_deriv_ball_diam ha hcAbs hinj j hj.le hrPos
  change dist (Metric.diam (F '' W)) (2 * c j) < ε
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hLower)]
  dsimp [B] at hUpper
  nlinarith only [hUpper, hrε, hrPos.le]

end MathLibrary.Analysis
