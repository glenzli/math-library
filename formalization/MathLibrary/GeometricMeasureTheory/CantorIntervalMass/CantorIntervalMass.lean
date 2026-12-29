import MathLibrary.GeometricMeasureTheory.CantorMass.DyadicCantorProbability
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace MathLibrary.GeometricMeasureTheory

open Filter MeasureTheory Set MathLibrary.Analysis.Whitney
open scoped ENNReal Topology

local notation "criticalExponent" => Real.log 2 / Real.log 3

/-- The half-open triadic scale bins are disjoint and cover all positive lengths less than one.

Math Workspace anchor: h-97cc85fa5b69a949
-/
theorem existsUnique_cantor_triadic_scale {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∃! n : ℕ, (3⁻¹ : ℝ) ^ (n + 1) ≤ r ∧ r < (3⁻¹ : ℝ) ^ n := by
  have hLimit : Tendsto (fun n : ℕ => (3⁻¹ : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)
  have hEventually : ∀ᶠ n : ℕ in atTop, (3⁻¹ : ℝ) ^ n < r := hLimit (Iio_mem_nhds hr)
  obtain ⟨initialLevel, hSmall⟩ := hEventually.exists
  have hSome : ∃ n : ℕ, (3⁻¹ : ℝ) ^ n ≤ r := ⟨initialLevel, hSmall.le⟩
  have hMin := Nat.find_spec hSome
  cases hIndex : Nat.find hSome with
  | zero =>
    have hOne : 1 ≤ r := by simpa only [hIndex, pow_zero] using hMin
    exact (not_lt_of_ge hOne hr1).elim
  | succ n =>
    have hLower : (3⁻¹ : ℝ) ^ (n + 1) ≤ r := by
      simpa only [hIndex] using hMin
    have hPrev : n < Nat.find hSome := by rw [hIndex]; exact Nat.lt_succ_self n
    have hUpper : r < (3⁻¹ : ℝ) ^ n := lt_of_not_ge (Nat.find_min hSome hPrev)
    refine ⟨n, ⟨hLower, hUpper⟩, fun m hm => ?_⟩
    have hDecrease : Antitone (fun j : ℕ => (3⁻¹ : ℝ) ^ j) :=
      (pow_right_strictAnti₀ (by norm_num) (by norm_num)).antitone
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact (not_lt_of_ge ((hDecrease (Nat.succ_le_of_lt h)).trans hm.1)) hUpper
    · exact (not_lt_of_ge ((hDecrease (Nat.succ_le_of_lt h)).trans hLower)) hm.2

/-- An interval shorter than a triadic level's separation cannot intersect two distinct words
at that level. Both closed interval endpoints are allowed in the intersections.

Math Workspace anchor: h-97cc85fa5b69a949
-/
theorem cantor_Icc_retained_word_unique {a b : ℝ} {p q : List Bool}
    (hLevel : p.length = q.length) (hShort : b - a < (3⁻¹ : ℝ) ^ p.length)
    (hp : (Icc a b ∩ cantorRetainedInterval p).Nonempty)
    (hq : (Icc a b ∩ cantorRetainedInterval q).Nonempty) : p = q := by
  obtain ⟨x, hxJ, hxp⟩ := hp
  obtain ⟨y, hyJ, hyq⟩ := hq
  by_contra hne
  have hSep := cantor_retained_interval_separation hLevel hne hxp hyq
  have hDist : dist x y ≤ b - a := by
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith only [hxJ.1, hyJ.2], by linarith only [hxJ.2, hyJ.1]⟩
  exact not_lt_of_ge (hSep.trans hDist) hShort

/-- The mass bound from a single level whose retained intervals are farther apart
than the interval being measured.

Math Workspace anchor: h-97cc85fa5b69a949
-/
theorem dyadicCantorProbability_Icc_le_level {a b : ℝ} {n : ℕ}
    (hShort : b - a < (3⁻¹ : ℝ)^n) :
    dyadicCantorProbability (Icc a b) ≤ (1 / 2 : ℝ≥0∞) ^ n := by
  rw [← measure_inter_conull (s := Icc a b) dyadicCantorProbability_cantorSet_compl]
  have hWord {x : ℝ} (hx : x ∈ cantorSet) :
      ∃ p : List Bool, p.length = n ∧ x ∈ cantorRetainedInterval p := by
    have h : x ∈ preCantorSet n := mem_iInter.1 hx n
    rwa [preCantorSet_eq_word_intervals] at h
  by_cases hNonempty : (Icc a b ∩ cantorSet).Nonempty
  · obtain ⟨x, hxJ, hxC⟩ := hNonempty
    obtain ⟨p, hp, hxp⟩ := hWord hxC
    have hSub : Icc a b ∩ cantorSet ⊆ cantorRetainedInterval p := by
      intro y hy
      obtain ⟨q, hq, hyq⟩ := hWord hy.2
      have heq : p = q := cantor_Icc_retained_word_unique (hp.trans hq.symm)
        (by rwa [hp]) ⟨x, hxJ, hxp⟩ ⟨y, hy.1, hyq⟩
      simpa only [heq] using hyq
    exact (measure_mono hSub).trans_eq (by rw [dyadicCantorProbability_retainedInterval, hp])
  · rw [not_nonempty_iff_eq_empty.mp hNonempty, measure_empty]
    exact zero_le _

private theorem triadicScale_rpow (n : ℕ) :
    ((3⁻¹ : ℝ) ^ n) ^ criticalExponent = (1 / 2 : ℝ) ^ n := by
  have hThree : (3 : ℝ) ^ criticalExponent = 2 :=
    Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)
  rw [← Real.rpow_natCast_mul (by positivity), mul_comm (n : ℝ),
    Real.rpow_mul_natCast (by positivity), Real.inv_rpow (by norm_num), hThree, one_div]

/-- On every closed interval of length between zero and one, the textbook Cantor
probability is bounded by twice the critical power of its length.

Math Workspace anchor: h-97cc85fa5b69a949
-/
theorem dyadicCantorProbability_Icc_le_two_mul_rpow {a b : ℝ}
    (hab : a ≤ b) (hLength : b - a ≤ 1) :
    dyadicCantorProbability (Icc a b) ≤ ENNReal.ofReal (2 * (b - a) ^ criticalExponent) := by
  rcases eq_or_lt_of_le hab with rfl | hPos
  · rw [Icc_self, dyadicCantorProbability_singleton]
    exact zero_le _
  rcases eq_or_lt_of_le hLength with hOne | hLt
  · rw [hOne, Real.one_rpow]
    exact prob_le_one.trans (by norm_num)
  obtain ⟨n, ⟨hnlo, hnhi⟩, _⟩ := existsUnique_cantor_triadic_scale (sub_pos.mpr hPos) hLt
  have hExponent : 0 < criticalExponent := by
    exact div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
  have hEquality : (1 / 2 : ℝ) ^ n = 2 * ((3⁻¹ : ℝ) ^ (n + 1)) ^ criticalExponent := by
    rw [triadicScale_rpow, pow_succ]
    ring
  have hReal : (1 / 2 : ℝ) ^ n ≤ 2 * (b - a) ^ criticalExponent := by
    rw [hEquality]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hnlo hExponent.le) (by norm_num)
  have hHalf : ENNReal.ofReal (1 / 2 : ℝ) = 1 / 2 := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num [one_div]
  calc
    dyadicCantorProbability (Icc a b) ≤ (1 / 2 : ℝ≥0∞)^n :=
      dyadicCantorProbability_Icc_le_level hnhi
    _ = ENNReal.ofReal ((1 / 2 : ℝ)^n) := by rw [ENNReal.ofReal_pow (by positivity), hHalf]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hReal

end MathLibrary.GeometricMeasureTheory
