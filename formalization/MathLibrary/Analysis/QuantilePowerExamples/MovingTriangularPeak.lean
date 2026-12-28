import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Filter Set
open scoped Topology

namespace MathLibrary.Analysis

/-- The triangular peak centered at `1/n`. Its textbook indices start at one. -/
noncomputable def movingTriangularPeak (n : ℕ) (x : ℝ) : ℝ :=
  max 0 (1 - (n : ℝ) * |x - 1 / (n : ℝ)|)

/-- Each fixed nonnegative point eventually misses the support of the moving peak. -/
theorem movingTriangularPeak_eventually_eq_zero {x : ℝ} (hx : 0 ≤ x) :
    ∀ᶠ n in atTop, movingTriangularPeak n x = 0 := by
  rcases eq_or_lt_of_le hx with h | h
  · subst x
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [movingTriangularPeak, zero_sub, abs_neg, abs_of_nonneg (one_div_nonneg.mpr hnR.le),
      mul_one_div, div_self hnR.ne', sub_self, max_self]
  · filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (2 / x)] with n hn
    have hnR : 0 < (n : ℝ) := (div_pos (by norm_num) h).trans hn
    have hFar : 2 < (n : ℝ) * x := (div_lt_iff₀ h).mp hn
    have hCenter : 1 / (n : ℝ) ≤ x := by
      rw [div_le_iff₀ hnR, mul_comm x]
      linarith
    rw [movingTriangularPeak, abs_of_nonneg (sub_nonneg.mpr hCenter), mul_sub,
      mul_one_div, div_self hnR.ne', max_eq_left]
    linarith

/-- The pointwise limit on the closed unit interval is zero.

Math Workspace anchor: h-251f61d716e1d831
-/
theorem movingTriangularPeak_pointwise_limit {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n => movingTriangularPeak n x) atTop (𝓝 0) :=
  (tendsto_congr' (movingTriangularPeak_eventually_eq_zero hx.1)).2 tendsto_const_nhds

/-- The absolute error attains its maximum one at the center of each positive-index peak.

Math Workspace anchor: h-251f61d716e1d831
-/
theorem movingTriangularPeak_max_error {n : ℕ} (hn : 0 < n) :
    IsGreatest ((fun x => |movingTriangularPeak n x - 0|) '' Icc (0 : ℝ) 1) 1 := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hCenter : (1 / (n : ℝ)) ∈ Icc (0 : ℝ) 1 := by
    refine ⟨one_div_nonneg.mpr hnR.le, ?_⟩
    rw [div_le_iff₀ hnR, one_mul]
    exact_mod_cast hn
  refine ⟨⟨_, hCenter, ?_⟩, ?_⟩
  · change |movingTriangularPeak n (1 / (n : ℝ)) - 0| = 1
    norm_num [movingTriangularPeak]
  · rintro y ⟨x, _, rfl⟩
    change |movingTriangularPeak n x - 0| ≤ 1
    rw [movingTriangularPeak, sub_zero, abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (sub_le_self _ (mul_nonneg hnR.le (abs_nonneg _)))

/-- The first two peaks decrease at one and increase at one half. -/
theorem movingTriangularPeak_first_two_values :
    movingTriangularPeak 1 1 = 1 ∧ movingTriangularPeak 2 1 = 0 ∧
      movingTriangularPeak 1 (1 / 2) = 1 / 2 ∧ movingTriangularPeak 2 (1 / 2) = 1 := by
  norm_num [movingTriangularPeak]

/-- The positive-index peaks have no common monotonicity direction on the unit interval.

Math Workspace anchor: h-251f61d716e1d831
-/
theorem movingTriangularPeak_no_common_direction :
    (¬ ∀ x ∈ Icc (0 : ℝ) 1, Monotone (fun n : ℕ => movingTriangularPeak (n + 1) x)) ∧
      ¬ ∀ x ∈ Icc (0 : ℝ) 1, Antitone (fun n : ℕ => movingTriangularPeak (n + 1) x) := by
  obtain ⟨h11, h21, h12, h22⟩ := movingTriangularPeak_first_two_values
  constructor
  · intro h
    have h12ord := h 1 ⟨zero_le_one, le_rfl⟩ (show (0 : ℕ) ≤ 1 by decide)
    change movingTriangularPeak 1 1 ≤ movingTriangularPeak 2 1 at h12ord
    norm_num [h11, h21] at h12ord
  · intro h
    have h12ord := h (1 / 2) (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1)
      (show (0 : ℕ) ≤ 1 by decide)
    change movingTriangularPeak 2 (1 / 2) ≤ movingTriangularPeak 1 (1 / 2) at h12ord
    norm_num [h12, h22] at h12ord

end MathLibrary.Analysis
