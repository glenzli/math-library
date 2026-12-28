import MathLibrary.Analysis.SchauderLogEndpoint.SchauderLogEndpoint
import MathLibrary.Analysis.TakagiDyadicInterpolants.TakagiDyadicInterpolation
import MathLibrary.Analysis.TakagiCriticalModulus.TakagiModulus

namespace MathLibrary.Analysis

open Set

private theorem takagi_eqOn_dyadicSeries_half_coeff :
    EqOn takagi (dyadicSeries 0 0 (fun j _ => (1 / 2 : ℝ)^(j + 1))) (Icc (0 : ℝ) 1) := by
  intro x hx
  simp only [takagi, dyadicSeries, dyadicBlend, mul_zero, add_zero, zero_add]
  exact tsum_congr fun j => takagiTerm_eq_dyadicLayer j hx

/-- The Takagi function is in the critical Faber–Schauder class, with the
actual midpoint coefficient of every valid cell at level `j` equal to
`2⁻⁽ʲ⁺¹⁾`. -/
theorem takagi_continuousOn_and_dyadicMidpointCoeff :
    ContinuousOn takagi (Icc (0 : ℝ) 1) ∧
      ∀ j k, k < 2^j → dyadicMidpointCoeff takagi j k = (1 / 2 : ℝ)^(j + 1) := by
  let c : ℕ → ℕ → ℝ := fun j _ => (1 / 2 : ℝ)^(j + 1)
  have hMax (j : ℕ) : dyadicMaxCoeff c j = (1 / 2 : ℝ)^(j + 1) := by
    obtain ⟨k, _, hEq⟩ := exists_dyadicMaxCoeff c j
    rw [hEq]
    exact abs_of_nonneg (by unfold c; positivity)
  have hSum : Summable (dyadicMaxCoeff c) :=
    ((summable_nat_add_iff 1).2
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))).congr
      (fun j => (hMax j).symm)
  obtain ⟨hCont, _, _, _, hRecover⟩ := dyadicSeries_of_summable 0 0 c hSum
  have hEq : EqOn takagi (dyadicSeries 0 0 c) (Icc (0 : ℝ) 1) := takagi_eqOn_dyadicSeries_half_coeff
  refine ⟨hCont.congr hEq, fun j k hk => ?_⟩
  have hMid : 2 * k + 1 ≤ (2 : ℕ)^(j + 1) := by rw [pow_succ]; omega
  rw [dyadicMidpointCoeff, hEq (dyadicNode_mem_unit _ _ hMid),
    hEq (dyadicNode_mem_unit j k hk.le), hEq (dyadicNode_mem_unit j (k + 1) hk)]
  exact hRecover j k hk

/-- Takagi supplies the sharp logarithmic order within the same critical
coefficient class, and no linear bound on its modulus holds.

Math Workspace anchor: h-9d0422fafaa2f821
-/
theorem takagi_dyadic_critical_sharp :
    ContinuousOn takagi (Icc (0 : ℝ) 1) ∧
      (∀ j k, k < 2^j → |dyadicMidpointCoeff takagi j k| ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ)^j) ∧
      (∀ h : ℝ, 0 < h → h ≤ 1 / 2 →
        (h / 2) * Real.logb 2 (1 / h) ≤ unitIntervalContinuityModulus takagi h) ∧
      ¬ ∃ C : ℝ, ∀ h : ℝ, 0 < h → h ≤ 1 → unitIntervalContinuityModulus takagi h ≤ C * h := by
  obtain ⟨hCont, hCoeff⟩ := takagi_continuousOn_and_dyadicMidpointCoeff
  refine ⟨hCont, ?_, ?_, ?_⟩
  · intro j k hk
    rw [hCoeff j k hk, abs_of_nonneg (by positivity), pow_succ, mul_comm]
  · intro h hh hh1
    change (h / 2) * Real.logb 2 (1 / h) ≤ takagiModulus h
    exact (takagi_modulus_bounds hh hh1).1
  · exact not_exists_takagi_modulus_linear_bound

end MathLibrary.Analysis
