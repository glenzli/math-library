import MathLibrary.Analysis.MetricCurveLength
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace MathLibrary.Analysis.SupNormParabola

open Set Filter MeasureTheory
open scoped ENNReal Topology

noncomputable section

/-- The parabola with the maximum metric on the product of two real lines. -/
def curve (t : ℝ) : ℝ × ℝ := (t, t ^ 2)

/-- The same coordinates in the Euclidean plane. -/
def euclideanCurve (t : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[t, t ^ 2]

private theorem sup_chord (s t : ℝ) :
    dist (curve t) (curve s) = |t - s| * max 1 |t + s| := by
  rw [Prod.dist_eq]
  change max (dist t s) (dist (t ^ 2) (s ^ 2)) = _
  simp only [Real.dist_eq]
  rw [show t ^ 2 - s ^ 2 = (t - s) * (t + s) by ring, abs_mul,
    mul_max_of_nonneg _ _ (abs_nonneg _), mul_one]

private theorem euclidean_chord (s t : ℝ) :
    dist (euclideanCurve t) (euclideanCurve s) = |t - s| * √(1 + (t + s) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  change √(dist t s ^ 2 + dist (t ^ 2) (s ^ 2) ^ 2) = _
  simp only [Real.dist_eq, sq_abs]
  rw [show (t - s) ^ 2 + (t ^ 2 - s ^ 2) ^ 2 = (t - s) ^ 2 * (1 + (t + s) ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

private theorem speed_of_chord {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X} {t : ℝ}
    {profile : ℝ → ℝ} (hProfile : Continuous profile)
    (hChord : ∀ h, dist (γ (t + h)) (γ t) = |h| * profile h) :
    Tendsto (fun h => dist (γ (t + h)) (γ t) / |h|)
      (𝓝[{h : ℝ | h ≠ 0 ∧ t + h ∈ Icc 0 1}] 0) (𝓝 (profile 0)) := by
  have hLimit : Tendsto profile (𝓝[{h : ℝ | h ≠ 0 ∧ t + h ∈ Icc 0 1}] 0) (𝓝 (profile 0)) :=
    hProfile.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine hLimit.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := {h : ℝ | h ≠ 0 ∧ t + h ∈ Icc 0 1})]
    with h hh
  rw [hChord h, mul_div_cancel_left₀ _ (abs_ne_zero.mpr hh.1)]

/-- The metric speed for the maximum norm, including the one-sided endpoint limits.

Math Workspace anchor: h-97c4ae9b782eef3f Metric speed of the maximum-norm parabola.
-/
theorem metric_speed {t : ℝ} (ht : t ∈ Icc 0 1) :
    Tendsto (fun h => dist (curve (t + h)) (curve t) / |h|)
      (𝓝[{h : ℝ | h ≠ 0 ∧ t + h ∈ Icc 0 1}] 0) (𝓝 (max 1 (2 * t))) := by
  have hLimit := speed_of_chord (γ := curve) (t := t) (profile := fun h => max 1 |t + h + t|)
    (by fun_prop) (fun h => by rw [sup_chord, add_sub_cancel_left])
  have hzero : |t + 0 + t| = 2 * t := by
    rw [add_zero, abs_of_nonneg (add_nonneg ht.1 ht.1)]
    ring
  simpa only [hzero] using hLimit

/-- The Euclidean metric speed of the same parabola. -/
theorem euclidean_metric_speed (t : ℝ) :
    Tendsto (fun h => dist (euclideanCurve (t + h)) (euclideanCurve t) / |h|)
      (𝓝[{h : ℝ | h ≠ 0 ∧ t + h ∈ Icc 0 1}] 0) (𝓝 (√(1 + 4 * t ^ 2))) := by
  have hLimit := speed_of_chord (γ := euclideanCurve) (t := t)
    (profile := fun h => √(1 + (t + h + t) ^ 2))
    (by fun_prop) (fun h => by rw [euclidean_chord, add_sub_cancel_left])
  have hzero : 1 + (t + 0 + t) ^ 2 = 1 + 4 * t ^ 2 := by ring
  simpa only [hzero] using hLimit

/-- At positive times the Euclidean speed strictly exceeds the maximum-norm speed. -/
theorem metric_speed_lt_euclidean {t : ℝ} (ht : 0 < t) :
    max 1 (2 * t) < √(1 + 4 * t ^ 2) := by
  apply max_lt_iff.mpr
  constructor
  · exact (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)).mpr (by nlinarith [sq_pos_of_pos ht])
  · exact (Real.lt_sqrt (by positivity : 0 ≤ 2 * t)).mpr (by nlinarith)

private theorem variation_le_increment {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X}
    {a b : ℝ} {f : ℝ → ℝ}
    (h : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → dist (γ t) (γ s) ≤ f t - f s) :
    eVariationOn γ (Icc a b) ≤ ENNReal.ofReal (f b - f a) := by
  rw [eVariationOn_eq_metric_endpoint_partition_sums]
  refine iSup_le ?_
  rintro ⟨n, u, hu, hmem, hfirst, hlast⟩
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∑ i ∈ Finset.range n, (f (u (i + 1)) - f (u i)) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hlt := Finset.mem_range.mp hi
      exact h _ (hmem _ hlt.le) _ (hmem _ hlt) (hu.monotoneOn hlt.le hlt (Nat.le_succ i))
    _ = f (u n) - f (u 0) := Finset.sum_range_sub (fun i => f (u i)) n
    _ = f b - f a := by rw [hfirst, hlast]

private theorem variation_eq_increment {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X}
    {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (h : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → dist (γ t) (γ s) = f t - f s) :
    eVariationOn γ (Icc a b) = ENNReal.ofReal (f b - f a) := by
  refine le_antisymm (variation_le_increment fun s hs t ht hst => (h s hs t ht hst).le) ?_
  rw [← h a (left_mem_Icc.mpr hab) b (right_mem_Icc.mpr hab) hab, ← edist_dist]
  exact eVariationOn.edist_le γ (right_mem_Icc.mpr hab) (left_mem_Icc.mpr hab)

/-- The total length under the maximum norm is exactly `5 / 4`.

Math Workspace anchor: h-97c4ae9b782eef3f Exact maximum-norm length of the parabola.
-/
theorem length_eq : eVariationOn curve (Icc 0 1) = ENNReal.ofReal (5 / 4) := by
  have hLeft : eVariationOn curve (Icc 0 (1 / 2)) = ENNReal.ofReal (1 / 2 - 0) := by
    apply variation_eq_increment (f := id) (by norm_num)
    intro s hs t ht hst
    rw [sup_chord, abs_of_nonneg (sub_nonneg.mpr hst), abs_of_nonneg (add_nonneg ht.1 hs.1),
      max_eq_left (by linarith [ht.2, hs.2] : t + s ≤ 1), mul_one]
    rfl
  have hRight : eVariationOn curve (Icc (1 / 2) 1) = ENNReal.ofReal (1 ^ 2 - (1 / 2) ^ 2) := by
    apply variation_eq_increment (f := fun x => x ^ 2) (by norm_num)
    intro s hs t ht hst
    have hSum : 1 ≤ t + s := by linarith [ht.1, hs.1]
    rw [sup_chord, abs_of_nonneg (sub_nonneg.mpr hst), abs_of_nonneg (by linarith : 0 ≤ t + s),
      max_eq_right hSum]
    ring
  have hAdd : eVariationOn curve (Icc 0 (1 / 2)) + eVariationOn curve (Icc (1 / 2) 1) =
      eVariationOn curve (Icc 0 1) := by
    simpa only [univ_inter] using eVariationOn.Icc_add_Icc curve (s := univ)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) ≤ 1 by norm_num) (mem_univ _)
  rw [← hAdd, hLeft, hRight, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  congr 1
  norm_num

/-- Integrating the maximum-norm speed over the whole parameter interval gives `5 / 4`. -/
theorem integral_speed_eq : (∫ t : ℝ in 0..1, max 1 (2 * t)) = 5 / 4 := by
  have hcont : Continuous fun t : ℝ => max 1 (2 * t) := by fun_prop
  have hLeft : (∫ t : ℝ in 0..(1 / 2), max 1 (2 * t)) = (∫ _ : ℝ in 0..(1 / 2), (1 : ℝ)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (show (0 : ℝ) ≤ 1 / 2 by norm_num)] at ht
    exact max_eq_left (by linarith [ht.2])
  have hRight : (∫ t : ℝ in (1 / 2)..1, max 1 (2 * t)) = (∫ t : ℝ in (1 / 2)..1, 2 * t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (show (1 / 2 : ℝ) ≤ 1 by norm_num)] at ht
    exact max_eq_right (by linarith [ht.1])
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 (1 / 2)) (hcont.intervalIntegrable (1 / 2) 1), hLeft, hRight,
    integral_one, intervalIntegral.integral_const_mul, integral_id]
  norm_num

/-- The endpoint chord bounds the Euclidean length below, and `√5` is a finite upper bound. -/
theorem euclidean_length_bounds :
    ENNReal.ofReal (√2) ≤ eVariationOn euclideanCurve (Icc 0 1) ∧
    eVariationOn euclideanCurve (Icc 0 1) ≤ ENNReal.ofReal (√5) := by
  constructor
  · have hChord : dist (euclideanCurve 1) (euclideanCurve 0) = √2 := by
      rw [euclidean_chord]
      norm_num
    rw [← hChord, ← edist_dist]
    exact eVariationOn.edist_le euclideanCurve
      (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one)
  · have hBound := variation_le_increment (γ := euclideanCurve) (a := 0) (b := 1)
      (f := fun t => t * √5) ?_
    · simpa only [one_mul, zero_mul, sub_zero] using hBound
    intro s hs t ht hst
    have hSum : 0 ≤ t + s := add_nonneg ht.1 hs.1
    have hSumBound : t + s ≤ 2 := by linarith [ht.2, hs.2]
    have hSquare : (t + s) ^ 2 ≤ 4 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hSumBound) (by linarith : 0 ≤ 2 + (t + s))]
    rw [euclidean_chord, abs_of_nonneg (sub_nonneg.mpr hst)]
    calc
      _ ≤ (t - s) * √5 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith))
        (sub_nonneg.mpr hst)
      _ = t * √5 - s * √5 := by ring

/-- The Euclidean arc length strictly exceeds the maximum-norm arc length.

Math Workspace anchor: h-97c4ae9b782eef3f Strict comparison of the two lengths of the parabola.
-/
theorem length_lt_euclidean_length :
    eVariationOn curve (Icc 0 1) < eVariationOn euclideanCurve (Icc 0 1) := by
  rw [length_eq]
  calc
    _ < ENNReal.ofReal (√2) := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)).mpr
      ((Real.lt_sqrt (by norm_num)).mpr (by norm_num))
    _ ≤ _ := euclidean_length_bounds.1

end
end MathLibrary.Analysis.SupNormParabola
