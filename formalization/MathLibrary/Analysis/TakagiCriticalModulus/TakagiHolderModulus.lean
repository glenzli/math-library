import MathLibrary.Analysis.TakagiCriticalModulus.TakagiModulus
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Topology.MetricSpace.Holder

namespace MathLibrary.Analysis

open Set

/-- The explicit Hölder constant for the Takagi function on `[0,1]`.

Math Workspace anchor: h-f8c0cbc1cd2ffc6b
-/
noncomputable def takagiHolderConstant (α : ℝ) : ℝ :=
  2 + 1 / (Real.exp 1 * (1 - α) * Real.log 2)

private theorem takagiHolderConstant_ge_two {α : ℝ} (hα : α < 1) : 2 ≤ takagiHolderConstant α := by
  have hp := sub_pos.mpr hα
  have hB := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  exact le_add_of_nonneg_right (by positivity)

private theorem rpow_mul_logb_le {h p : ℝ} (hh : 0 < h) (hp : 0 < p) :
    h ^ p * Real.logb 2 (1 / h) ≤ 1 / (Real.exp 1 * p * Real.log 2) := by
  let t := Real.log (1 / h)
  let u := p * t
  have hBase := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have ht : t = -Real.log h := by simp [t, one_div, Real.log_inv]
  have hu : Real.log h * p = -u := by unfold u; rw [ht]; ring
  calc
    _ = (u * Real.exp (-u)) / (p * Real.log 2) := by
      rw [Real.rpow_def_of_pos hh, hu, Real.logb]
      change Real.exp (-u) * (t / Real.log 2) = (u * Real.exp (-u)) / (p * Real.log 2)
      unfold u
      field_simp
    _ ≤ Real.exp (-1) / (p * Real.log 2) :=
      div_le_div_of_nonneg_right (Real.mul_exp_neg_le_exp_neg_one u) (by positivity)
    _ = _ := by
      rw [Real.exp_neg]
      field_simp

/-- The explicit power bound for the whole range of step sizes in the book.

Math Workspace anchor: h-f8c0cbc1cd2ffc6b
-/
theorem takagi_modulus_le_holderConstant_mul_rpow {α h : ℝ} (hα₁ : α < 1)
    (hh : 0 < h) (hh₁ : h ≤ 1) : takagiModulus h ≤ takagiHolderConstant α * h ^ α := by
  by_cases hh₂ : h ≤ 1 / 2
  · have hp := sub_pos.mpr hα₁
    have hpow : h ^ (1 - α) ≤ 1 := Real.rpow_le_one hh.le hh₁ hp.le
    have hFact : h ^ α * h ^ (1 - α) = h := by
      rw [← Real.rpow_add hh, add_sub_cancel, Real.rpow_one]
    have hLog := rpow_mul_logb_le hh hp
    calc
      _ ≤ h * (Real.logb 2 (1 / h) + 2) := (takagi_modulus_bounds hh hh₂).2
      _ = (h ^ α * h ^ (1 - α)) * (Real.logb 2 (1 / h) + 2) := by rw [hFact]
      _ = h ^ α * (h ^ (1 - α) * Real.logb 2 (1 / h) + 2 * h ^ (1 - α)) := by ring
      _ ≤ h ^ α * takagiHolderConstant α :=
        mul_le_mul_of_nonneg_left (by unfold takagiHolderConstant; linarith only [hLog, hpow])
          (Real.rpow_nonneg hh.le _)
      _ = _ := mul_comm _ _
  · have hLePow : h ≤ h ^ α := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hh hh₁ hα₁.le
    calc
      _ ≤ 1 := takagi_modulus_le_one hh.le
      _ ≤ 2 * h ^ α := by linarith only [hLePow, lt_of_not_ge hh₂]
      _ ≤ _ := mul_le_mul_of_nonneg_right (takagiHolderConstant_ge_two hα₁) (Real.rpow_nonneg hh.le _)

theorem abs_takagi_sub_le_holderConstant_mul_rpow {α x y : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    |takagi x - takagi y| ≤ takagiHolderConstant α * |x - y| ^ α := by
  by_cases hxy : x = y
  · simp [hxy, Real.zero_rpow hα.ne']
  · have hd : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
    have hd₁ : |x - y| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
    exact (abs_takagi_sub_le_modulus hx hy le_rfl).trans (takagi_modulus_le_holderConstant_mul_rpow hα₁ hd hd₁)

/-- Actual Hölder continuity on the closed unit interval, in the Mathlib sense.

Math Workspace anchor: h-d4c5bef4afb3242c
-/
theorem holderOnWith_takagi {α : ℝ} (hα : 0 < α) (hα₁ : α < 1) :
    HolderOnWith (takagiHolderConstant α).toNNReal α.toNNReal takagi (Icc (0 : ℝ) 1) := by
  intro x hx y hy
  have hC : 0 ≤ takagiHolderConstant α := zero_le_two.trans (takagiHolderConstant_ge_two hα₁)
  rw [Real.coe_toNNReal _ hα.le, edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hα.le]
  change ENNReal.ofReal (dist (takagi x) (takagi y)) ≤ ENNReal.ofReal (takagiHolderConstant α) *
    ENNReal.ofReal (dist x y ^ α)
  rw [← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal (by simpa only [Real.dist_eq] using
    abs_takagi_sub_le_holderConstant_mul_rpow hα hα₁ hx hy)

/-- Math Workspace anchor: h-f8c0cbc1cd2ffc6b
-/
theorem not_holderOnWith_takagi_one (C : NNReal) : ¬ HolderOnWith C 1 takagi (Icc (0 : ℝ) 1) :=
  fun h => not_lipschitzOnWith_takagi C (holderOnWith_one.1 h)

end MathLibrary.Analysis
