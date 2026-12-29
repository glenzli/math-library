import MathLibrary.NumericalAnalysis.Quadrature.Simpson.Adaptive.Sixth

/-! # A smooth positive integral missed by both nested Simpson rules -/

open Finset Set MeasureTheory intervalIntegral

namespace MathLibrary.NumericalAnalysis.Quadrature.Simpson

noncomputable section

/-- The original chapter's product has a double zero at each of the five quarter-grid nodes. -/
def simpsonBlindPeak (x : ℝ) : ℝ := ∏ j ∈ range 5, (x - (j : ℝ) / 4) ^ 2

private theorem blind_nonneg (x : ℝ) : 0 ≤ simpsonBlindPeak x :=
  prod_nonneg (fun _ _ => sq_nonneg _)

private theorem blind_smooth {n : WithTop ℕ∞} : ContDiff ℝ n simpsonBlindPeak := by
  unfold simpsonBlindPeak
  apply contDiff_prod
  intro j _
  exact (contDiff_id.sub contDiff_const).pow 2

/-- Math Workspace anchor: h-89185f9cf1157d56
Every point in the five-node sample set is a root of the original product. -/
theorem simpsonBlindPeak_zero {j : ℕ} (hj : j < 5) : simpsonBlindPeak ((j : ℝ) / 4) = 0 :=
  prod_eq_zero (mem_range.mpr hj) (by simp)

private theorem blind_integral_pos : 0 < ∫ x in (0 : ℝ)..1, simpsonBlindPeak x := by
  apply intervalIntegral.integral_pos (by norm_num) (blind_smooth (n := 0)).continuous.continuousOn
    (fun x _ => blind_nonneg x)
  refine ⟨1 / 8, by norm_num, ?_⟩
  apply prod_pos
  intro j hj
  have hj' := mem_range.mp hj
  interval_cases j <;> norm_num

private theorem scaled_blind_values (c : ℝ) :
    let g := fun x => c * simpsonBlindPeak x
    simpsonPanel g 0 1 = 0 ∧ simpsonTwo g 0 1 = 0 ∧ simpsonDifference g 0 1 = 0 := by
  have z0 : simpsonBlindPeak 0 = 0 := by simpa using simpsonBlindPeak_zero (j := 0) (by decide)
  have z1 : simpsonBlindPeak (1 / 4) = 0 := by simpa using simpsonBlindPeak_zero (j := 1) (by decide)
  have z2 : simpsonBlindPeak (1 / 2) = 0 := by
    have eq : (2 : ℝ) / 4 = 1 / 2 := by norm_num
    exact eq ▸ simpsonBlindPeak_zero (j := 2) (by decide)
  have z3 : simpsonBlindPeak (3 / 4) = 0 := by simpa using simpsonBlindPeak_zero (j := 3) (by decide)
  have z4 : simpsonBlindPeak 1 = 0 := by simpa using simpsonBlindPeak_zero (j := 4) (by decide)
  dsimp only
  rw [simpsonDifference, simpsonTwo_weights, simpsonPanel]
  norm_num [panelMidpoint, z0, z1, z2, z3, z4]

/-- Math Workspace anchor: h-8583b40e8b8a46ee
Arbitrarily large positive integrals are compatible with the original five zero observations. -/
theorem simpson_blind_peak {target : ℝ} (positive : 0 < target) :
    ∃ c > 0, let g := fun x => c * simpsonBlindPeak x
      ContDiff ℝ 4 g ∧ (∀ x, 0 ≤ g x) ∧
      (∀ j : ℕ, j < 5 → g ((j : ℝ) / 4) = 0) ∧
      simpsonPanel g 0 1 = 0 ∧ simpsonTwo g 0 1 = 0 ∧ simpsonDifference g 0 1 = 0 ∧
      (∫ x in (0 : ℝ)..1, g x) = target := by
  let c := target / ∫ x in (0 : ℝ)..1, simpsonBlindPeak x
  have hc : 0 < c := div_pos positive blind_integral_pos
  obtain ⟨coarse, fine, diff⟩ := scaled_blind_values c
  refine ⟨c, hc, contDiff_const.mul (blind_smooth (n := 4)), fun x => mul_nonneg hc.le (blind_nonneg x),
    fun j hj => by simp only [simpsonBlindPeak_zero hj, mul_zero], coarse, fine, diff, ?_⟩
  rw [intervalIntegral.integral_const_mul]
  exact div_mul_cancel₀ _ blind_integral_pos.ne'

/-- Math Workspace anchor: h-611d921c3d04c44d
The original scaled example has fourth derivative at most one but strictly positive fine error. -/
theorem simpson_blind_bounded_fourth :
    ∃ c > 0, let g := fun x => c * simpsonBlindPeak x
      ContDiff ℝ 4 g ∧
      (∀ j : ℕ, j < 5 → g ((j : ℝ) / 4) = 0) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, |iteratedDerivWithin 4 g (Icc 0 1) x| ≤ 1) ∧
      simpsonPanel g 0 1 = 0 ∧ simpsonTwo g 0 1 = 0 ∧ simpsonDifference g 0 1 = 0 ∧
      0 < ((∫ x in (0 : ℝ)..1, g x) - simpsonTwo g 0 1) ∧
      ((∫ x in (0 : ℝ)..1, g x) - simpsonTwo g 0 1) ≤ 1 / 46080 := by
  let I := Icc (0 : ℝ) 1
  let d := iteratedDerivWithin 4 simpsonBlindPeak I
  have hc : ContDiffOn ℝ 4 simpsonBlindPeak I := blind_smooth.contDiffOn
  obtain ⟨y, hy, maximum⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num))
    ((hc.continuousOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_Icc (by norm_num))).abs :
      ContinuousOn (fun x => |d x|) I)
  let M := max 1 |d y|
  have Mpos : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  let c := M⁻¹
  let g := fun x => c * simpsonBlindPeak x
  have cpos : 0 < c := inv_pos.mpr Mpos
  have smoothG : ContDiff ℝ 4 g := contDiff_const.mul (blind_smooth (n := 4))
  have bounded (x : ℝ) (hx : x ∈ I) : |iteratedDerivWithin 4 g I x| ≤ 1 := by
    change |iteratedDerivWithin 4 (fun t => c * simpsonBlindPeak t) I x| ≤ _
    rw [iteratedDerivWithin_const_mul_field, abs_mul, abs_of_pos cpos]
    have maxBound : |d x| ≤ M := ((isMaxOn_iff.mp maximum) x hx).trans (le_max_right _ _)
    exact (mul_le_mul_of_nonneg_left maxBound cpos.le).trans_eq (inv_mul_cancel₀ Mpos.ne')
  obtain ⟨coarse, fine, diff⟩ := scaled_blind_values c
  have integral_positive : 0 < ∫ x in (0 : ℝ)..1, g x := by
    unfold g
    rw [intervalIntegral.integral_const_mul]
    exact mul_pos cpos blind_integral_pos
  have error_positive : 0 < ((∫ x in (0 : ℝ)..1, g x) - simpsonTwo g 0 1) := by
    rw [fine, sub_zero]
    exact integral_positive
  have bound := (simpson_coarse_fine_bounds (by norm_num) (c4_of_contDiffOn (by norm_num)
    smoothG.contDiffOn) bounded).2
  rw [abs_of_pos error_positive] at bound
  refine ⟨c, cpos, smoothG, fun j hj => by simp only [simpsonBlindPeak_zero hj, mul_zero], bounded,
    coarse, fine, diff, error_positive, ?_⟩
  change (∫ x in (0 : ℝ)..1, g x) - simpsonTwo g 0 1 ≤ _
  exact bound.trans_eq (by norm_num)

end
end MathLibrary.NumericalAnalysis.Quadrature.Simpson
