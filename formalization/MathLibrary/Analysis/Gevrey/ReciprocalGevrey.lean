import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.IteratedDeriv.WithinZpow
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MathLibrary.Analysis.ReciprocalGevrey

open Set
open scoped ENNReal NNReal

noncomputable section

def reciprocal (x : ℝ) : ℝ := (1 - x)⁻¹

/-- The two signs from reciprocal differentiation and reflection cancel in every order. -/
theorem iteratedDeriv_reciprocal (n : ℕ) (x : ℝ) :
    iteratedDeriv n reciprocal x = (n.factorial : ℝ) / (1 - x) ^ (n + 1) := by
  have hInv :
      iteratedDeriv n (fun y : ℝ => 1 / y) (1 - x) =
        (-1 : ℝ) ^ n * (n.factorial : ℝ) * (1 - x) ^ (-1 - (n : ℤ)) := by
    simpa only [iteratedDerivWithin_univ] using
      (iteratedDerivWithin_one_div (𝕜 := ℝ) n isOpen_univ)
        (show 1 - x ∈ (univ : Set ℝ) from mem_univ _)
  have hExp : (-1 : ℤ) - (n : ℤ) = -((n + 1 : ℕ) : ℤ) := by
    push_cast
    ring
  have hSign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← mul_pow]
    norm_num
  have hReciprocal : reciprocal = (fun y : ℝ => 1 / (1 - y)) :=
    funext fun y => (one_div _).symm
  rw [hReciprocal, iteratedDeriv_comp_const_sub]
  change (-1 : ℝ) ^ n • iteratedDeriv n (fun y : ℝ => 1 / y) (1 - x) = _
  rw [smul_eq_mul, hInv, hExp, zpow_neg, zpow_natCast]
  calc
    _ = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (n.factorial : ℝ) * ((1 - x) ^ (n + 1))⁻¹ := by ring
    _ = _ := by rw [hSign, one_mul, div_eq_mul_inv]

private theorem derivative_bound_of_le_denominator (n : ℕ) {x δ : ℝ}
    (hδ : 0 < δ) (hLe : δ ≤ 1 - x) :
    |iteratedDeriv n reciprocal x| ≤ δ⁻¹ * δ⁻¹ ^ n * (n.factorial : ℝ) := by
  have hDen : 0 < 1 - x := hδ.trans_le hLe
  have hPow : δ ^ (n + 1) ≤ (1 - x) ^ (n + 1) := pow_le_pow_left₀ hδ.le hLe _
  rw [iteratedDeriv_reciprocal, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (pow_nonneg hDen.le _))]
  calc
    _ ≤ (n.factorial : ℝ) / δ ^ (n + 1) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hδ _) hPow
    _ = _ := by
      rw [div_eq_mul_inv, ← inv_pow, pow_succ]
      ring

/-- The requested uniform constants on the closed interval are `C = A = 2`.

Math Workspace anchor: h-caae667bfd4353b9
-/
theorem derivative_bound_on_Icc (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) (1 / 2)) :
    |iteratedDeriv n reciprocal x| ≤ 2 * 2 ^ n * (n.factorial : ℝ) := by
  have hDen : (1 / 2 : ℝ) ≤ 1 - x := by linarith [hx.2]
  have h := derivative_bound_of_le_denominator n (by norm_num : 0 < (1 / 2 : ℝ)) hDen
  norm_num at h
  exact h

/-- The compact-set estimate for Gevrey order one on the interval to the left of the pole. -/
theorem gevrey_one_bounds_on_compact {K : Set ℝ} (hK : IsCompact K) (hSub : K ⊆ Iio 1) :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧
      ∀ n : ℕ, ∀ x ∈ K, |iteratedDeriv n reciprocal x| ≤ C * A ^ n * (n.factorial : ℝ) := by
  by_cases hNonempty : K.Nonempty
  · obtain ⟨b, hb, hMax⟩ := hK.exists_isMaxOn hNonempty continuous_id.continuousOn
    have hδ : 0 < 1 - b := sub_pos.mpr (hSub hb)
    refine ⟨(1 - b)⁻¹, (1 - b)⁻¹, inv_pos.mpr hδ, inv_pos.mpr hδ, ?_⟩
    intro n x hx
    exact derivative_bound_of_le_denominator n hδ (sub_le_sub_left (hMax hx) 1)
  · refine ⟨1, 1, zero_lt_one, zero_lt_one, ?_⟩
    intro _ x hx
    exact (hNonempty ⟨x, hx⟩).elim

/-- Math Workspace anchor: h-caae667bfd4353b9
-/
theorem analyticOnNhd_reciprocal : AnalyticOnNhd ℝ reciprocal (Iio 1) := by
  intro x hx
  have hAffine : AnalyticAt ℝ (fun z : ℝ => 1 - z) x := analyticAt_const.sub analyticAt_id
  change AnalyticAt ℝ (fun z : ℝ => 1 - z)⁻¹ x
  exact hAffine.inv (sub_ne_zero.mpr (ne_of_gt hx))

/-- The Taylor coefficient is the actual iterated derivative divided by the factorial. -/
def taylorCoeff (c : ℝ) (n : ℕ) : ℝ :=
  iteratedDeriv n reciprocal c / (n.factorial : ℝ)

theorem taylorCoeff_eq (c : ℝ) (n : ℕ) :
    taylorCoeff c n = 1 / (1 - c) ^ (n + 1) := by
  rw [taylorCoeff, iteratedDeriv_reciprocal, div_div, mul_comm,
    div_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_div]

theorem taylorCoeff_zero (n : ℕ) : taylorCoeff 0 n = 1 := by
  simp [taylorCoeff_eq]

private theorem taylor_term_eq_geometric {c : ℝ} (hc : c < 1) (h : ℝ) (n : ℕ) :
    taylorCoeff c n * h ^ n = (1 / (1 - c)) * (h / (1 - c)) ^ n := by
  have hD := sub_pos.mpr hc
  rw [taylorCoeff_eq, div_pow, pow_succ]
  field_simp [hD.ne', pow_ne_zero n hD.ne']

/-- The uniform Gevrey estimate guarantees a Taylor radius of at least one half
at each center in the prescribed compact interval.

Math Workspace anchor: h-caae667bfd4353b9
-/
theorem one_half_le_taylor_radius_from_bound {c : ℝ} (hc : c ∈ Icc (-1 : ℝ) (1 / 2)) :
    ((1 / 2 : ℝ≥0) : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℝ (taylorCoeff c)).radius := by
  apply FormalMultilinearSeries.le_radius_of_bound (C := 2)
  intro n
  have hFac : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hCoeff : |taylorCoeff c n| ≤ 2 * 2 ^ n := by
    rw [taylorCoeff, abs_div, abs_of_pos hFac, div_le_iff₀ hFac]
    exact derivative_bound_on_Icc n hc
  rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs]
  push_cast
  calc
    _ ≤ (2 * 2 ^ n) * (1 / 2 : ℝ) ^ n :=
      mul_le_mul_of_nonneg_right hCoeff (by positivity)
    _ = 2 := by
      rw [mul_assoc, ← mul_pow]
      norm_num

/-- At a center strictly to the left of the pole, the Taylor series converges
exactly for displacements of absolute value less than the distance to the pole. -/
theorem taylor_summable_iff {c h : ℝ} (hc : c < 1) :
    Summable (fun n : ℕ => taylorCoeff c n * h ^ n) ↔ |h| < 1 - c := by
  have hD : 0 < 1 - c := sub_pos.mpr hc
  have hInverse : (1 : ℝ) / (1 - c) ≠ 0 := div_ne_zero one_ne_zero hD.ne'
  simp_rw [taylor_term_eq_geometric hc]
  rw [summable_mul_left_iff hInverse, summable_geometric_iff_norm_lt_one,
    Real.norm_eq_abs, abs_div, abs_of_pos hD, div_lt_iff₀ hD, one_mul]

/-- The Taylor series sums to the actual reciprocal at each point of that interval. -/
theorem hasSum_taylor {c h : ℝ} (hc : c < 1) (hh : |h| < 1 - c) :
    HasSum (fun n : ℕ => taylorCoeff c n * h ^ n) (reciprocal (c + h)) := by
  have hD : 0 < 1 - c := sub_pos.mpr hc
  have hRatio : |h / (1 - c)| < 1 := by
    rwa [abs_div, abs_of_pos hD, div_lt_iff₀ hD, one_mul]
  have hSum := (hasSum_geometric_of_abs_lt_one hRatio).mul_left (1 / (1 - c))
  have hProduct : (1 - c) * (1 - h / (1 - c)) = 1 - (c + h) := by
    rw [mul_sub, mul_one, mul_div_cancel₀ h hD.ne']
    ring
  have hVal : (1 / (1 - c)) * (1 - h / (1 - c))⁻¹ = reciprocal (c + h) := by
    rw [reciprocal, one_div, ← hProduct, mul_inv_rev]
    exact mul_comm _ _
  rw [← hVal]
  simpa only [taylor_term_eq_geometric hc] using hSum

private theorem taylorSeries_zero_eq_geometric :
    FormalMultilinearSeries.ofScalars ℝ (taylorCoeff 0) = formalMultilinearSeries_geometric ℝ ℝ := by
  rw [formalMultilinearSeries_geometric_eq_ofScalars]
  congr 1
  exact funext taylorCoeff_zero

theorem hasFPowerSeriesOnBall_reciprocal_zero :
    HasFPowerSeriesOnBall reciprocal (FormalMultilinearSeries.ofScalars ℝ (taylorCoeff 0)) 0 1 := by
  rw [taylorSeries_zero_eq_geometric]
  exact hasFPowerSeriesOnBall_inv_one_sub ℝ ℝ

/-- Math Workspace anchor: h-caae667bfd4353b9
-/
theorem taylor_radius_zero :
    (FormalMultilinearSeries.ofScalars ℝ (taylorCoeff 0)).radius = 1 := by
  rw [taylorSeries_zero_eq_geometric, formalMultilinearSeries_geometric_radius]

end
end MathLibrary.Analysis.ReciprocalGevrey
