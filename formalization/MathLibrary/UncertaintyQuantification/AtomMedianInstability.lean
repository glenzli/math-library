import Mathlib.Data.Real.Archimedean
import Mathlib.Order.ConditionallyCompletePartialOrder.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathLibrary.UncertaintyQuantification

noncomputable section

/-- The CDF of the masses `r` at zero and `1-r` at one. -/
def twoPointCDF (r x : ℝ) : ℝ := if x < 0 then 0 else if x < 1 then r else 1

/-- The inverse-CDF median, using the left quantile in the exercise. -/
def twoPointLeftMedian (r : ℝ) : ℝ := sInf {x | (1 / 2 : ℝ) ≤ twoPointCDF r x}

/-- Uniform absolute error between the CDFs with the given masses at zero. -/
def twoPointCDFError (r s : ℝ) : ℝ := sSup (Set.range fun x => |twoPointCDF r x - twoPointCDF s x|)

theorem twoPointCDF_sub (r s x : ℝ) :
    twoPointCDF r x - twoPointCDF s x = if x < 0 then 0 else if x < 1 then r - s else 0 := by
  by_cases h₀ : x < 0 <;> by_cases h₁ : x < 1 <;> simp [twoPointCDF, h₀, h₁]

theorem twoPointCDFError_eq (r s : ℝ) : twoPointCDFError r s = |r - s| := by
  let difference := fun x => |twoPointCDF r x - twoPointCDF s x|
  have hBound (x : ℝ) : difference x ≤ |r - s| := by
    change |twoPointCDF r x - twoPointCDF s x| ≤ |r - s|
    rw [twoPointCDF_sub]
    by_cases h₀ : x < 0 <;> by_cases h₁ : x < 1 <;> simp [h₀, h₁, abs_nonneg (r - s)]
  have hAtZero : difference 0 = |r - s| := by
    change |twoPointCDF r 0 - twoPointCDF s 0| = |r - s|
    norm_num [twoPointCDF]
  have hUpper : BddAbove (Set.range difference) := ⟨|r - s|, by rintro _ ⟨x, rfl⟩; exact hBound x⟩
  have hMember : |r - s| ∈ Set.range difference := ⟨0, hAtZero⟩
  exact le_antisymm (csSup_le ⟨_, hMember⟩ (by rintro _ ⟨x, rfl⟩; exact hBound x))
    (le_csSup hUpper hMember)

theorem twoPointLeftMedian_half : twoPointLeftMedian (1 / 2) = 0 := by
  have hThreshold : {x | (1 / 2 : ℝ) ≤ twoPointCDF (1 / 2) x} = Set.Ici 0 := by
    ext x
    change (1 / 2 : ℝ) ≤ twoPointCDF (1 / 2) x ↔ 0 ≤ x
    by_cases h₀ : x < 0
    · norm_num [twoPointCDF, h₀, not_le_of_gt h₀]
    · by_cases h₁ : x < 1
      · simp [twoPointCDF, h₀, h₁, le_of_not_gt h₀]
      · norm_num [twoPointCDF, h₀, h₁, le_of_not_gt h₀]
  rw [twoPointLeftMedian, hThreshold, csInf_Ici]

theorem twoPointLeftMedian_of_lt_half {r : ℝ} (hr : r < 1 / 2) : twoPointLeftMedian r = 1 := by
  have hThreshold : {x | (1 / 2 : ℝ) ≤ twoPointCDF r x} = Set.Ici 1 := by
    ext x
    change (1 / 2 : ℝ) ≤ twoPointCDF r x ↔ 1 ≤ x
    by_cases h₀ : x < 0
    · have h₁ : x < 1 := h₀.trans zero_lt_one
      norm_num [twoPointCDF, h₀, not_le_of_gt h₁]
    · by_cases h₁ : x < 1
      · rw [twoPointCDF, if_neg h₀, if_pos h₁]
        exact iff_of_false (not_le_of_gt hr) (not_le_of_gt h₁)
      · norm_num [twoPointCDF, h₀, h₁, le_of_not_gt h₁]
  rw [twoPointLeftMedian, hThreshold, csInf_Ici]

/-- Math Workspace anchor: h-55453bd972246877

Exercise 20.1. Moving mass `ε` from zero to one gives uniform CDF error `ε`
and moves the left median by one. The original CDF has no positive local lower slope. -/
theorem atom_median_perturbation (ε : ℝ) (h₀ : 0 < ε) (h₁ : ε < 1 / 2) :
    0 < (1 / 2 : ℝ) - ε ∧ 0 < 1 / 2 + ε ∧ twoPointCDFError (1 / 2) (1 / 2 - ε) = ε ∧
    twoPointLeftMedian (1 / 2) = 0 ∧ twoPointLeftMedian (1 / 2 - ε) = 1 ∧
    ¬ ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ x y : ℝ,
      -d ≤ x → x ≤ y → y ≤ d → c * (y - x) ≤ twoPointCDF (1 / 2) y - twoPointCDF (1 / 2) x := by
  refine ⟨by linarith, by linarith, ?_, twoPointLeftMedian_half,
    twoPointLeftMedian_of_lt_half (by linarith), ?_⟩
  · rw [twoPointCDFError_eq, sub_sub_cancel, abs_of_pos h₀]
  · rintro ⟨c, d, hc, hd, hSlope⟩
    let y := min d (1 / 2)
    have hy : 0 < y := lt_min hd (by norm_num)
    have hy₁ : y < 1 := (min_le_right d _).trans_lt (by norm_num)
    have h := hSlope 0 y (by linarith) hy.le (min_le_left d _)
    have hyCDF : twoPointCDF (1 / 2) y = 1 / 2 := by
      simp [twoPointCDF, not_lt_of_ge hy.le, hy₁]
    have hZeroCDF : twoPointCDF (1 / 2) 0 = 1 / 2 := by norm_num [twoPointCDF]
    rw [hyCDF, hZeroCDF, sub_self, sub_zero] at h
    exact (not_le_of_gt (mul_pos hc hy)) h

/-- Math Workspace anchor: h-55453bd972246877

A one-unit median jump persists under an arbitrarily small uniform CDF error. -/
theorem arbitrarily_small_cdf_error_median_gap (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧ twoPointCDFError (1 / 2) (1 / 2 - ε) < δ ∧
      |twoPointLeftMedian (1 / 2) - twoPointLeftMedian (1 / 2 - ε)| = 1 := by
  let ε := min (δ / 2) (1 / 4)
  have h₀ : 0 < ε := lt_min (by linarith) (by norm_num)
  have h₁ : ε < 1 / 2 := (min_le_right (δ / 2) _).trans_lt (by norm_num)
  obtain ⟨_, _, hError, hF, hG, _⟩ := atom_median_perturbation ε h₀ h₁
  refine ⟨ε, h₀, h₁, ?_, ?_⟩
  · rw [hError]
    exact (min_le_left (δ / 2) (1 / 4)).trans_lt (by linarith)
  · norm_num [hF, hG]

end

end MathLibrary.UncertaintyQuantification
