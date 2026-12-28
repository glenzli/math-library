import MathLibrary.Analysis.DyadicPoweredPeaks.TrianglePeakShape
import Mathlib.Analysis.PSeries

namespace MathLibrary.Analysis

open Set

/-- The right endpoint of the textbook peak indexed by `n + 1`. -/
noncomputable def dyadicPeakRight (n : ℕ) : ℝ := ((2 : ℝ) ^ (n + 1))⁻¹

noncomputable def dyadicPeakLeft (n : ℕ) : ℝ := dyadicPeakRight (n + 1)

noncomputable def dyadicPeakMid (n : ℕ) : ℝ := (dyadicPeakLeft n + dyadicPeakRight n) / 2

theorem dyadicPeakRight_pos (n : ℕ) : 0 < dyadicPeakRight n := by
  unfold dyadicPeakRight
  positivity

theorem strictAnti_dyadicPeakRight : StrictAnti dyadicPeakRight := by
  apply strictAnti_nat_of_succ_lt
  intro n
  unfold dyadicPeakRight
  have hPos : 0 < (2 : ℝ) ^ (n + 1) := by positivity
  have hStep : (2 : ℝ) ^ (n + 1) < 2 ^ (n + 1 + 1) := by
    rw [show (2 : ℝ) ^ (n + 1 + 1) = 2 ^ (n + 1) * 2 from pow_succ _ _]
    linarith
  exact (inv_lt_inv₀ (by positivity) hPos).2 hStep

theorem dyadicPeakLeft_lt_right (n : ℕ) : dyadicPeakLeft n < dyadicPeakRight n :=
  strictAnti_dyadicPeakRight (Nat.lt_succ_self n)

theorem dyadicPeak_interval_bounds (n : ℕ) :
    (0 : ℝ) ≤ dyadicPeakLeft n ∧ dyadicPeakLeft n ≤ dyadicPeakRight n ∧ dyadicPeakRight n ≤ 1 := by
  have hHalf : dyadicPeakRight 0 ≤ 1 := by norm_num [dyadicPeakRight]
  exact ⟨(dyadicPeakRight_pos (n + 1)).le, (dyadicPeakLeft_lt_right n).le,
    (strictAnti_dyadicPeakRight.antitone (Nat.zero_le n)).trans hHalf⟩

theorem dyadicPeak_mid_bounds (n : ℕ) :
    dyadicPeakLeft n ≤ dyadicPeakMid n ∧ dyadicPeakMid n ≤ dyadicPeakRight n := by
  have h := dyadicPeakLeft_lt_right n
  unfold dyadicPeakMid
  exact ⟨by linarith, by linarith⟩

theorem trianglePeak_eq_zero_on_other_dyadicPeak {n k : ℕ} {x : ℝ}
    (hx : x ∈ Icc (dyadicPeakLeft n) (dyadicPeakRight n)) (hk : k ≠ n) :
    trianglePeak (dyadicPeakLeft k) (dyadicPeakRight k) x = 0 := by
  rcases lt_or_gt_of_ne hk with hkn | hnk
  · exact trianglePeak_eq_zero_of_le_left (dyadicPeakLeft_lt_right k)
      (hx.2.trans (strictAnti_dyadicPeakRight.antitone hkn))
  · exact trianglePeak_eq_zero_of_right_le (dyadicPeakLeft_lt_right k)
      ((strictAnti_dyadicPeakRight.antitone hnk).trans hx.1)

/-- Original height `n⁻ᵖ`, with the formal natural number index starting at zero. -/
noncomputable def dyadicPeakHeight (p : ℝ) (n : ℕ) : ℝ := ((((n + 1 : ℕ) : ℝ) ^ p)⁻¹)

theorem dyadicPeakHeight_pos (p : ℝ) (n : ℕ) : 0 < dyadicPeakHeight p n := by
  unfold dyadicPeakHeight
  positivity

theorem summable_dyadicPeakHeight_iff (p : ℝ) :
    Summable (dyadicPeakHeight p) ↔ 1 < p :=
  (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ p)⁻¹) 1).trans Real.summable_nat_rpow_inv

theorem dyadicPeakHeight_rpow (p α : ℝ) (n : ℕ) :
    dyadicPeakHeight p n ^ α = dyadicPeakHeight (p * α) n := by
  unfold dyadicPeakHeight
  rw [Real.inv_rpow (by positivity), ← Real.rpow_mul (by positivity)]

/-- Actual input function of the exercise, a pointwise sum of its triangular peaks. -/
noncomputable def dyadicPeakTrain (p x : ℝ) : ℝ :=
  ∑' n : ℕ, dyadicPeakHeight p n * trianglePeak (dyadicPeakLeft n) (dyadicPeakRight n) x

theorem dyadicPeakTrain_eq_on_peak (p : ℝ) {n : ℕ} {x : ℝ}
    (hx : x ∈ Icc (dyadicPeakLeft n) (dyadicPeakRight n)) :
    dyadicPeakTrain p x = dyadicPeakHeight p n * trianglePeak (dyadicPeakLeft n) (dyadicPeakRight n) x := by
  unfold dyadicPeakTrain
  refine tsum_eq_single n ?_
  intro k hk
  rw [trianglePeak_eq_zero_on_other_dyadicPeak hx hk, mul_zero]

/-- The function on the left of the composition has the prescribed midpoint height. -/
theorem dyadicPeakTrain_midpoint (p : ℝ) (n : ℕ) :
    dyadicPeakTrain p (dyadicPeakMid n) = dyadicPeakHeight p n := by
  rw [dyadicPeakTrain_eq_on_peak p (dyadicPeak_mid_bounds n)]
  unfold dyadicPeakMid
  rw [trianglePeak_midpoint (dyadicPeakLeft_lt_right n), mul_one]

theorem dyadicPeakTrain_left (p : ℝ) (n : ℕ) : dyadicPeakTrain p (dyadicPeakLeft n) = 0 := by
  rw [dyadicPeakTrain_eq_on_peak p ⟨le_rfl, (dyadicPeakLeft_lt_right n).le⟩,
    trianglePeak_eq_zero_of_le_left (dyadicPeakLeft_lt_right n) le_rfl, mul_zero]

theorem dyadicPeakTrain_right (p : ℝ) (n : ℕ) : dyadicPeakTrain p (dyadicPeakRight n) = 0 := by
  rw [dyadicPeakTrain_eq_on_peak p ⟨(dyadicPeakLeft_lt_right n).le, le_rfl⟩,
    trianglePeak_eq_zero_of_right_le (dyadicPeakLeft_lt_right n) le_rfl, mul_zero]

theorem dyadicPeakTrain_eq_zero_off_peaks (p : ℝ) {x : ℝ}
    (hx : ∀ n, x ∉ Ioo (dyadicPeakLeft n) (dyadicPeakRight n)) : dyadicPeakTrain p x = 0 := by
  unfold dyadicPeakTrain
  have heq : (fun n => dyadicPeakHeight p n * trianglePeak (dyadicPeakLeft n) (dyadicPeakRight n) x) =
      (0 : ℕ → ℝ) := by
    funext n
    simp only [trianglePeak_eq_zero_of_not_mem_Ioo (dyadicPeakLeft_lt_right n) (hx n), mul_zero, Pi.zero_apply]
  simpa only [heq, Pi.zero_apply] using (tsum_zero : (∑' n : ℕ, (0 : ℝ)) = 0)

/-- Taking the power acts termwise because the interiors of the supports are disjoint.

Math Workspace anchor: h-57e25d6bc835df98
-/
theorem dyadicPeakTrain_rpow_eq_tsum (p : ℝ) {α : ℝ} (hα : 0 < α) (x : ℝ) :
    dyadicPeakTrain p x ^ α = ∑' n : ℕ,
      dyadicPeakHeight (p * α) n * trianglePeak (dyadicPeakLeft n) (dyadicPeakRight n) x ^ α := by
  by_cases hx : ∃ n, x ∈ Ioo (dyadicPeakLeft n) (dyadicPeakRight n)
  · obtain ⟨n, hn⟩ := hx
    have hnclosed := Ioo_subset_Icc_self hn
    rw [dyadicPeakTrain_eq_on_peak p hnclosed, Real.mul_rpow (dyadicPeakHeight_pos p n).le
      (trianglePeak_nonneg _ _ _), dyadicPeakHeight_rpow, tsum_eq_single n]
    intro k hk
    rw [trianglePeak_eq_zero_on_other_dyadicPeak hnclosed hk, Real.zero_rpow hα.ne', mul_zero]
  · have hOff : ∀ n, x ∉ Ioo (dyadicPeakLeft n) (dyadicPeakRight n) := fun n hn => hx ⟨n, hn⟩
    rw [dyadicPeakTrain_eq_zero_off_peaks p hOff, Real.zero_rpow hα.ne']
    simp only [trianglePeak_eq_zero_of_not_mem_Ioo (dyadicPeakLeft_lt_right _) (hOff _),
      Real.zero_rpow hα.ne', mul_zero, tsum_zero]

/-- The peak train takes values in the outer function's nonnegative unit interval.

Math Workspace anchor: h-57e25d6bc835df98
-/
theorem dyadicPeakTrain_mem_unit {p : ℝ} (hp : 0 ≤ p) (x : ℝ) : dyadicPeakTrain p x ∈ Icc 0 1 := by
  by_cases hx : ∃ n, x ∈ Ioo (dyadicPeakLeft n) (dyadicPeakRight n)
  · obtain ⟨n, hn⟩ := hx
    rw [dyadicPeakTrain_eq_on_peak p (Ioo_subset_Icc_self hn)]
    have hH : dyadicPeakHeight p n ≤ 1 := by
      unfold dyadicPeakHeight
      apply inv_le_one_of_one_le₀ (Real.one_le_rpow ?_ hp)
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    exact ⟨mul_nonneg (dyadicPeakHeight_pos p n).le (trianglePeak_nonneg _ _ _),
      (mul_le_mul hH (trianglePeak_le_one (dyadicPeakLeft_lt_right n) x)
        (trianglePeak_nonneg _ _ _) zero_le_one).trans_eq (one_mul 1)⟩
  · rw [dyadicPeakTrain_eq_zero_off_peaks p (fun n hn => hx ⟨n, hn⟩)]
    exact ⟨le_rfl, zero_le_one⟩

end MathLibrary.Analysis
