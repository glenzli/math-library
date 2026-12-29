import MathLibrary.NumericalAnalysis.Quadrature.TanhSinh.Substitution.RealTransform
import Mathlib.Algebra.Order.Floor.Semiring

/-! # Explicit error budgets and exact cancellation for symmetric truncation -/

open Set Finset intervalIntegral

namespace MathLibrary.NumericalAnalysis.Quadrature.TanhSinh

noncomputable section

/-- The finite symmetric trapezoidal rule with step `h` and cutoff `N`. -/
def truncatedSum {E : Type*} [AddCommMonoid E] [SMul ℝ E] (g : ℝ → E) (h : ℝ) (N : ℕ) : E :=
  h • ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g ((j : ℝ) * h)

/-- The discretization term in (14.3). -/
def stepBound (M d h : ℝ) : ℝ := 2 * M / (Real.exp (2 * Real.pi * d / h) - 1)

/-- The two-sided truncation term in (14.3). -/
def tailBound (A B h : ℝ) (N : ℕ) : ℝ :=
  2 * A / (B * Real.exp ((N : ℝ) * h)) * Real.exp (-(B * Real.exp ((N : ℝ) * h)))

/-- Math Workspace anchor: h-4f50218490e2b13c
The explicit positive logarithmic test bounds the first term by half the target. -/
theorem stepBound_half {M d h ε : ℝ} (hM : 0 ≤ M) (hd : 0 < d) (hh : 0 < h) (hε : 0 < ε)
    (test : Real.log (1 + 4 * M / ε) ≤ 2 * Real.pi * d / h) : stepBound M d h ≤ ε / 2 := by
  have theta_pos : 0 < 2 * Real.pi * d / h := by positivity
  have den_pos : 0 < Real.exp (2 * Real.pi * d / h) - 1 := by
    rw [sub_pos, ← Real.exp_zero, Real.exp_lt_exp]
    exact theta_pos
  have arg_pos : 0 < 1 + 4 * M / ε := by positivity
  have tested := Real.exp_le_exp.mpr test
  rw [Real.exp_log arg_pos] at tested
  unfold stepBound
  apply (div_le_iff₀ den_pos).mpr
  have quotient : 4 * M / ε ≤ Real.exp (2 * Real.pi * d / h) - 1 := by linarith only [tested]
  have equivalent : 4 * M ≤ ε * (Real.exp (2 * Real.pi * d / h) - 1) := by
    simpa only [mul_comm ε] using (div_le_iff₀ hε).mp quotient
  calc
    2 * M ≤ ε * (Real.exp (2 * Real.pi * d / h) - 1) / 2 := by linarith only [equivalent]
    _ = _ := by ring

/-- Math Workspace anchor: h-4f50218490e2b13c
At zero boundary mass the discretization term is exactly zero. -/
theorem stepBound_zero (d h : ℝ) : stepBound 0 d h = 0 := by simp [stepBound]

/-- Math Workspace anchor: h-8db2f4dc5818bd06
The ceiling in the proposed cutoff guarantees the required transformed endpoint. -/
theorem tailBound_half {A B h ε : ℝ} {N : ℕ} (hA : 0 < A) (hB : 0 < B) (hh : 0 < h)
    (hε : 0 < ε)
    (test : max (1 : ℤ) ⌈h⁻¹ * Real.log (max 1 (Real.log (4 * A / ε)) / B)⌉ ≤ (N : ℤ)) :
    tailBound A B h N ≤ ε / 2 := by
  let U := max (1 : ℝ) (Real.log (4 * A / ε))
  let Z := B * Real.exp ((N : ℝ) * h)
  have U_ge : 1 ≤ U := le_max_left _ _
  have U_pos : 0 < U := zero_lt_one.trans_le U_ge
  have ceil_bound : h⁻¹ * Real.log (U / B) ≤ (N : ℝ) :=
    (Int.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans test))
  have log_bound : Real.log (U / B) ≤ (N : ℝ) * h := by
    rw [← div_eq_inv_mul] at ceil_bound
    exact (div_le_iff₀ hh).mp ceil_bound
  have mul_bound := Real.exp_le_exp.mpr log_bound
  rw [Real.exp_log (div_pos U_pos hB)] at mul_bound
  have U_Z : U ≤ Z := by simpa only [Z, mul_comm B] using (div_le_iff₀ hB).mp mul_bound
  have Z_ge : 1 ≤ Z := U_ge.trans U_Z
  have argument : 0 < 4 * A / ε := by positivity
  have exp_order : Real.exp (-Z) ≤ Real.exp (-Real.log (4 * A / ε)) :=
    Real.exp_le_exp.mpr (neg_le_neg ((le_max_right _ _ : Real.log (4 * A / ε) ≤ U).trans U_Z))
  calc
    tailBound A B h N = (2 * A * Real.exp (-Z)) / Z := by unfold tailBound Z; ring
    _ ≤ 2 * A * Real.exp (-Z) := div_le_self (by positivity) Z_ge
    _ ≤ 2 * A * Real.exp (-Real.log (4 * A / ε)) := mul_le_mul_of_nonneg_left exp_order (by positivity)
    _ = ε / 2 := by rw [Real.exp_neg, Real.exp_log argument]; field_simp; ring

/-- Math Workspace anchor: h-8db2f4dc5818bd06
The textbook pair of conditions controls each of the two terms individually. -/
theorem explicit_error_budgets {M A B d h ε : ℝ} {N : ℕ} (hM : 0 ≤ M) (hA : 0 < A) (hB : 0 < B)
    (hd : 0 < d) (hh : 0 < h) (hε : 0 < ε)
    (hstep : Real.log (1 + 4 * M / ε) ≤ 2 * Real.pi * d / h)
    (hcut : max (1 : ℤ) ⌈h⁻¹ * Real.log (max 1 (Real.log (4 * A / ε)) / B)⌉ ≤ (N : ℤ)) :
    1 ≤ N ∧ stepBound M d h ≤ ε / 2 ∧ tailBound A B h N ≤ ε / 2 :=
  ⟨by exact_mod_cast ((le_max_left _ _).trans hcut), stepBound_half hM hd hh hε hstep,
    tailBound_half hA hB hh hε hcut⟩

private theorem height_neg (t : ℝ) : height (-t) = -height t := by
  rw [height, height, Real.sinh_neg, mul_neg]

private theorem abscissa_neg (t : ℝ) : abscissa (-t) = -abscissa t := by
  rw [abscissa, abscissa, height_neg, Real.tanh_neg]

private theorem original_odd (a : ℝ) : Function.Odd (originalIntegrand a a id) := by
  intro x
  simp only [originalIntegrand, sub_neg_eq_add, ← sub_eq_add_neg, id_eq, smul_eq_mul, mul_neg]
  rw [mul_comm ((1 + x) ^ a)]

private theorem transformed_odd (a : ℝ) : Function.Odd (transformedIntegrand a a id) := by
  intro t
  simp only [transformedIntegrand, height_neg, abscissa_neg, Real.cosh_neg, sub_self, zero_mul, neg_zero,
    Real.exp_zero, mul_one, id_eq, smul_eq_mul, mul_neg]

private theorem truncatedSum_odd {g : ℝ → ℝ} (odd : Function.Odd g) (h : ℝ) (N : ℕ) :
    truncatedSum g h N = 0 := by
  let s := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let f : ℤ → ℝ := fun j => g ((j : ℝ) * h)
  have closed (j : ℤ) (hj : j ∈ s) : -j ∈ s := by
    simp only [s, Finset.mem_Icc] at hj ⊢
    omega
  have reflect : (∑ j ∈ s, f (-j)) = ∑ j ∈ s, f j := by
    refine Finset.sum_bij (fun j _ => -j) closed ?_ ?_ (fun _ _ => rfl)
    · intro i _ j _ eq
      exact neg_injective eq
    · intro j hj
      exact ⟨-j, closed j hj, neg_neg j⟩
  have pointwise (j : ℤ) : f (-j) = -f j := by
    simpa only [f, Int.cast_neg, neg_mul] using odd ((j : ℝ) * h)
  simp_rw [pointwise, Finset.sum_neg_distrib] at reflect
  have zero : (∑ j ∈ s, f j) = 0 := by linarith
  change h * (∑ j ∈ s, f j) = 0
  rw [zero, mul_zero]

/-- Math Workspace anchor: h-3b13851af1e4d6ec
Both exact integrals and every symmetric finite sum have value zero for the odd weighted trace. -/
theorem symmetric_rule_exact {a : ℝ} (ha : -1 < a) (h : ℝ) (N : ℕ) :
    truncatedSum (transformedIntegrand a a id) h N = (∫ x in (-1 : ℝ)..1, originalIntegrand a a id x) ∧
      (∫ x in (-1 : ℝ)..1, originalIntegrand a a id x) = 0 := by
  have exact_original : (∫ x in (-1 : ℝ)..1, originalIntegrand a a id x) = 0 := by
    have reflected := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1) (originalIntegrand a a id)
    have pointwise : (fun x : ℝ => originalIntegrand a a id (-x)) = fun x => -originalIntegrand a a id x :=
      funext (original_odd a)
    rw [pointwise, intervalIntegral.integral_neg, neg_neg] at reflected
    linarith
  have complete := tanhSinh_change_of_variables (w := id) ha ha continuous_id.continuousOn
  exact ⟨(truncatedSum_odd (transformed_odd a) h N).trans exact_original.symm, exact_original⟩

/-- Math Workspace anchor: h-244b30868459841c
With unequal weights the real exponential from the transformed integrand cannot be even. -/
theorem asymmetric_exponential_not_even {α β : ℝ} (distinct : α ≠ β) :
    ¬ Function.Even (fun t : ℝ => Real.exp ((β - α) * height t)) := by
  intro even
  have eq := even 1
  change Real.exp ((β - α) * height (-1)) = Real.exp ((β - α) * height 1) at eq
  rw [height_neg, Real.exp_eq_exp] at eq
  have pos_height : 0 < height 1 := by
    unfold height
    exact mul_pos (by positivity [Real.pi_pos]) (Real.sinh_pos_iff.mpr zero_lt_one)
  apply distinct
  have difference : (β - α) * (2 * height 1) = 0 := by linarith
  exact (sub_eq_zero.mp ((mul_eq_zero.mp difference).resolve_right (by positivity))).symm

/-- Math Workspace anchor: h-244b30868459841c
The original scalar weight for unequal exponents also fails reflection symmetry on the interval. -/
theorem asymmetric_original_weight {α β : ℝ} (distinct : α ≠ β) :
    (1 - (-1 / 2 : ℝ)) ^ α * (1 + (-1 / 2 : ℝ)) ^ β ≠
      (1 - (1 / 2 : ℝ)) ^ α * (1 + (1 / 2 : ℝ)) ^ β := by
  intro equal
  rw [show (1 - (-1 / 2 : ℝ)) = 3 * (1 / 2) by norm_num,
    show (1 + (1 / 2 : ℝ)) = 3 * (1 / 2) by norm_num,
    show (1 + (-1 / 2 : ℝ)) = 1 / 2 by norm_num,
    show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) ≤ 1 / 2),
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) ≤ 1 / 2)] at equal
  have scale_pos : 0 < (1 / 2 : ℝ) ^ α * (1 / 2 : ℝ) ^ β := by positivity
  have same : (3 : ℝ) ^ α * ((1 / 2 : ℝ) ^ α * (1 / 2 : ℝ) ^ β) =
      (3 : ℝ) ^ β * ((1 / 2 : ℝ) ^ α * (1 / 2 : ℝ) ^ β) := by linear_combination equal
  have power := mul_right_cancel₀ scale_pos.ne' same
  have logarithms := congrArg Real.log power
  simp only [Real.log_rpow (by norm_num : (0 : ℝ) < 3)] at logarithms
  exact distinct (mul_right_cancel₀ (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne' logarithms)

end
end MathLibrary.NumericalAnalysis.Quadrature.TanhSinh
