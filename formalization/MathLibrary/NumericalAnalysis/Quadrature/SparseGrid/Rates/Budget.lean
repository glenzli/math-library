import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue

/-! # Conversion of simultaneous exponential bounds to a node-budget bound -/

open Set

namespace MathLibrary.NumericalAnalysis.Quadrature.SparseGrid

noncomputable section

/-- Math Workspace anchor: h-74bd17f402fcc0dd
Invert a continuous upper bound on the node count to attain the full logarithmic budget rate. -/
theorem exponential_budget {s C : ℝ} (spos : 0 < s) (e : ℕ) :
    ∃ D > 0, ∀ N : ℕ, max C 1 ≤ (N : ℝ) → ∃ L : ℝ, 0 ≤ L ∧
      C * (2 : ℝ) ^ (L / (1 + s)) * (1 + L) ^ e ≤ N ∧
      C * (2 : ℝ) ^ (-(s / (1 + s)) * L) * (1 + L) ^ e ≤
        D * (N : ℝ) ^ (-s) * (1 + Real.log (N : ℝ)) ^ ((1 + s) * e) := by
  let C₁ := max C 1
  let w := 1 + s
  let M := 1 + w / Real.log 2
  have wpos : 0 < w := by dsimp [w]; linarith
  have C₁one : 1 ≤ C₁ := le_max_right _ _
  have C₁pos : 0 < C₁ := zero_lt_one.trans_le C₁one
  have C_le : C ≤ C₁ := le_max_left _ _
  have log2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have Mpos : 0 < M := by dsimp [M]; positivity
  refine ⟨C₁ ^ w * M ^ (w * e), by positivity, ?_⟩
  intro N large
  have N_one : (1 : ℝ) ≤ N := C₁one.trans large
  have Npos : (0 : ℝ) < N := zero_lt_one.trans_le N_one
  let t := Real.logb 2 ((N : ℝ) / C₁)
  let F := fun x : ℝ => C₁ * (2 : ℝ) ^ x * (1 + w * x) ^ e
  have t_nonneg : 0 ≤ t := Real.logb_nonneg (by norm_num) ((le_div_iff₀ C₁pos).mpr (by simpa))
  have Fcont : Continuous F :=
    (continuous_const.mul (Real.continuous_const_rpow (by norm_num))).mul
      ((continuous_const.add (continuous_const.mul continuous_id)).pow e)
  have left : F 0 ≤ (N : ℝ) := by
    change C₁ ≤ (N : ℝ) at large
    simpa only [F, mul_zero, add_zero, Real.rpow_zero, one_pow, mul_one] using large
  have right : (N : ℝ) ≤ F t := by
    have power : (2 : ℝ) ^ t = (N : ℝ) / C₁ :=
      Real.rpow_logb (by norm_num) (by norm_num) (div_pos Npos C₁pos)
    have mul_eq : C₁ * ((N : ℝ) / C₁) = N := by field_simp
    rw [show F t = C₁ * (2 : ℝ) ^ t * (1 + w * t) ^ e by rfl, power, mul_eq]
    have one_le : 1 ≤ (1 + w * t) ^ e := one_le_pow₀ (by linarith [mul_nonneg wpos.le t_nonneg])
    simpa using (mul_le_mul_of_nonneg_left one_le Npos.le)
  obtain ⟨x, ⟨x₀, xt⟩, eq⟩ := intermediate_value_Icc t_nonneg Fcont.continuousOn ⟨left, right⟩
  let L := w * x
  let P := (1 + L) ^ e
  have L₀ : 0 ≤ L := mul_nonneg wpos.le x₀
  have Ppos : 0 < P := by dsimp [P]; positivity
  have xlog : x ≤ Real.log (N : ℝ) / Real.log 2 := by
    apply xt.trans
    change Real.log ((N : ℝ) / C₁) / Real.log 2 ≤ Real.log (N : ℝ) / Real.log 2
    apply div_le_div_of_nonneg_right _ log2pos.le
    apply Real.log_le_log (div_pos Npos C₁pos)
    apply (div_le_iff₀ C₁pos).mpr
    simpa using (mul_le_mul_of_nonneg_left C₁one Npos.le)
  have L_div : L / w = x := by dsimp [L]; field_simp
  have high_eq : C₁ * (2 : ℝ) ^ x * P = N := eq
  have norm_cost : C * (2 : ℝ) ^ (L / w) * P ≤ N := by
    rw [L_div, ← high_eq]
    gcongr
  refine ⟨L, L₀, norm_cost, ?_⟩
  have base_limit : 1 + L ≤ M * (1 + Real.log (N : ℝ)) := by
    have slow := mul_le_mul_of_nonneg_left xlog wpos.le
    have rewrite : w * (Real.log (N : ℝ) / Real.log 2) =
        (w / Real.log 2) * Real.log (N : ℝ) := by ring
    rw [rewrite] at slow
    dsimp [L, M]
    nlinarith [Real.log_nonneg N_one, (div_nonneg wpos.le log2pos.le : 0 ≤ w / Real.log 2)]
  have exponent_eq : -(s / w) * L = x * (-s) := by dsimp [L]; field_simp
  have error_identity :
      C₁ * (2 : ℝ) ^ (-(s / w) * L) * P = C₁ ^ w * (N : ℝ) ^ (-s) * P ^ w := by
    rw [exponent_eq, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← high_eq,
      Real.mul_rpow (mul_nonneg C₁pos.le (by positivity)) Ppos.le,
      Real.mul_rpow C₁pos.le (by positivity : 0 ≤ (2 : ℝ) ^ x)]
    have pow_C : C₁ ^ w * C₁ ^ (-s) = C₁ := by
      rw [← Real.rpow_add C₁pos, show w + -s = 1 by dsimp [w]; ring, Real.rpow_one]
    have pow_P : P ^ (-s) * P ^ w = P := by
      rw [← Real.rpow_add Ppos, show -s + w = 1 by dsimp [w]; ring, Real.rpow_one]
    calc
      _ = (C₁ ^ w * C₁ ^ (-s)) * ((2 : ℝ) ^ x) ^ (-s) * (P ^ (-s) * P ^ w) := by
        rw [pow_C, pow_P]
      _ = _ := by ring
  have P_bound : P ^ w ≤ M ^ (w * e) * (1 + Real.log (N : ℝ)) ^ (w * e) := by
    have logpos : 0 < 1 + Real.log (N : ℝ) := by linarith [Real.log_nonneg N_one]
    dsimp [P]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ 1 + L), mul_comm (e : ℝ) w,
      ← Real.mul_rpow Mpos.le logpos.le]
    exact Real.rpow_le_rpow (by linarith) base_limit (mul_nonneg wpos.le (Nat.cast_nonneg e))
  calc
    _ ≤ C₁ * (2 : ℝ) ^ (-(s / w) * L) * P := by
      gcongr
    _ = C₁ ^ w * (N : ℝ) ^ (-s) * P ^ w := error_identity
    _ ≤ C₁ ^ w * (N : ℝ) ^ (-s) *
        (M ^ (w * e) * (1 + Real.log (N : ℝ)) ^ (w * e)) :=
      mul_le_mul_of_nonneg_left P_bound (by positivity)
    _ = _ := by ring

end
end MathLibrary.NumericalAnalysis.Quadrature.SparseGrid
