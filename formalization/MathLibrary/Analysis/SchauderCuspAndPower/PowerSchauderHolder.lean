import MathLibrary.Analysis.FaberSchauderHolder.DyadicHolderCoefficients
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace MathLibrary.Analysis

open MeasureTheory Set
open scoped Interval

private theorem integral_rpow_derivative {α a b : ℝ} (hα : 0 < α) :
    (∫ t in a..b, α * t^(α - 1)) = b^α - a^α := by
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
    show α - 1 + 1 = α by ring]
  field_simp

/-- The source comparison of the increment integrals, including the
integrable singularity at the left endpoint zero. -/
theorem rpow_increment_integral_comparison {α x h : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hx : 0 ≤ x) (hh : 0 ≤ h) :
    IntervalIntegrable (fun t : ℝ => α * t^(α - 1)) volume 0 h ∧
      (x + h)^α - x^α = (∫ t in x..x + h, α * t^(α - 1)) ∧
      (∫ t in x..x + h, α * t^(α - 1)) ≤ (∫ t in 0..h, α * t^(α - 1)) ∧
      (∫ t in 0..h, α * t^(α - 1)) = h^α := by
  let g : ℝ → ℝ := fun t => α * t^(α - 1)
  have hInt (a b : ℝ) : IntervalIntegrable g volume a b :=
    (intervalIntegral.intervalIntegrable_rpow' (a := a) (b := b) (r := α - 1) (by linarith)).const_mul α
  have hShiftInt : IntervalIntegrable (fun t => g (x + t)) volume 0 h := by
    simpa only [sub_self, add_sub_cancel_left] using (hInt x (x + h)).comp_add_left x
  have hShift : (∫ t in 0..h, g (x + t)) = ∫ t in x..x + h, g t := by
    simpa only [add_zero] using intervalIntegral.integral_comp_add_left (a := 0) (b := h) g x
  have hCompare := intervalIntegral.integral_mono_on_of_le_Ioo hh hShiftInt (hInt 0 h) (by
    intro t ht
    change α * (x + t)^(α - 1) ≤ α * t^(α - 1)
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos ht.1 (by linarith) (sub_nonpos.mpr hα1.le)) hα.le)
  rw [hShift] at hCompare
  refine ⟨hInt 0 h, (integral_rpow_derivative hα).symm, hCompare, ?_⟩
  rw [integral_rpow_derivative hα, Real.zero_rpow hα.ne', sub_zero]

/-- The exponent-`α` Hölder estimate for the power function has constant one.

Math Workspace anchor: h-f56b858a57289748
-/
theorem abs_rpow_sub_le_rpow_distance {α x y : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |x^α - y^α| ≤ |x - y|^α := by
  wlog hxy : x ≤ y generalizing x y with H
  · simpa only [abs_sub_comm] using H hy hx (le_of_not_ge hxy)
  obtain ⟨_, hFrom, hCmp, hTo⟩ :=
    rpow_increment_integral_comparison hα hα1 hx (sub_nonneg.mpr hxy)
  have hB := hFrom.trans_le (hCmp.trans_eq hTo)
  rw [add_sub_cancel] at hB
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.rpow_le_rpow hx hxy hα.le)),
    abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub, neg_sub]
  exact hB

private theorem rpow_left_coeff_prefactor_pos {α : ℝ} (hα1 : α < 1) :
    0 < (2 : ℝ)^(-α) - 1 / 2 := by
  have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
    (show (-1 : ℝ) < -α by linarith)
  rw [Real.rpow_neg_one] at h
  exact sub_pos.mpr (by simpa only [one_div] using h)

/-- The exact midpoint gap of the power function on the leftmost dyadic cell.

Math Workspace anchor: h-f56b858a57289748
-/
theorem dyadicMidpointCoeff_rpow_left {α : ℝ} (hα : 0 < α) (j : ℕ) :
    dyadicMidpointCoeff (fun x : ℝ => x^α) j 0 =
      ((2 : ℝ)^(-α) - 1 / 2) * (2 : ℝ)^(-α * (j : ℝ)) := by
  have hNode (n : ℕ) : dyadicNode n 1 = (1 / 2 : ℝ)^n := by
    simp [dyadicNode]
  simp only [dyadicMidpointCoeff, mul_zero, zero_add, dyadicNode_zero, hNode,
    Real.zero_rpow hα.ne', dyadic_half_pow_rpow, Nat.cast_add, Nat.cast_one]
  rw [show -α * ((j : ℝ) + 1) = -α + (-α * (j : ℝ)) by ring,
    Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  ring

theorem dyadicMidpointCoeff_rpow_left_pos {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (j : ℕ) :
    0 < dyadicMidpointCoeff (fun x : ℝ => x^α) j 0 := by
  rw [dyadicMidpointCoeff_rpow_left hα]
  exact mul_pos (rpow_left_coeff_prefactor_pos hα1) (Real.rpow_pos_of_pos (by norm_num) _)

/-- Relative to a proposed larger exponent, the actual leftmost coefficients
grow by the exact geometric factor from the source proof. -/
theorem dyadicMidpointCoeff_rpow_left_ratio {α γ : ℝ} (hα : 0 < α) (j : ℕ) :
    dyadicMidpointCoeff (fun x : ℝ => x^α) j 0 / (2 : ℝ)^(-γ * (j : ℝ)) =
      ((2 : ℝ)^(-α) - 1 / 2) * ((2 : ℝ)^(γ - α))^j := by
  rw [dyadicMidpointCoeff_rpow_left hα, mul_div_assoc, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
    ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  congr 2
  ring

/-- The midpoint coefficient necessary bound rules out every larger exponent
on the whole closed unit interval.

Math Workspace anchor: h-f56b858a57289748
-/
theorem rpow_not_holder_of_lt {α γ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hγ : α < γ) :
    ¬ ∃ K : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |x^α - y^α| ≤ K * |x - y|^γ := by
  rintro ⟨K, hK⟩
  let C : ℝ := (2 : ℝ)^(-α) - 1 / 2
  let R : ℝ := (2 : ℝ)^(γ - α)
  have hC : 0 < C := rpow_left_coeff_prefactor_pos hα1
  have hR : 1 < R := Real.one_lt_rpow (by norm_num) (sub_pos.mpr hγ)
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (K * (2 : ℝ)^(-γ) / C) hR
  have hLower :
      |dyadicMidpointCoeff (fun x : ℝ => x^α) j 0| ≤ dyadicMaxCoeff (dyadicMidpointCoeff (fun x : ℝ => x^α)) j :=
    abs_le_dyadicMaxCoeff _ (by positivity)
  have hBound := hLower.trans (dyadicMaxCoeff_le_of_holder hK j)
  rw [abs_of_pos (dyadicMidpointCoeff_rpow_left_pos hα hα1 j)] at hBound
  have hSplit : (2 : ℝ)^(-γ * ((j : ℝ) + 1)) =
      (2 : ℝ)^(-γ) * (2 : ℝ)^(-γ * (j : ℝ)) := by
    rw [show -γ * ((j : ℝ) + 1) = -γ + (-γ * (j : ℝ)) by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  rw [hSplit, ← mul_assoc] at hBound
  have hRatio := (div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)).2 hBound
  rw [dyadicMidpointCoeff_rpow_left_ratio hα] at hRatio
  have hUpper : R^j ≤ K * (2 : ℝ)^(-γ) / C := by
    exact (le_div_iff₀ hC).2 (by simpa only [mul_comm] using hRatio)
  exact (not_lt_of_ge hUpper) hj

end MathLibrary.Analysis
