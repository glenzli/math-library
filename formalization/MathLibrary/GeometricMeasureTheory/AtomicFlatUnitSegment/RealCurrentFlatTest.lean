import MathLibrary.GeometricMeasureTheory.FractionalRectangleVariation.RectangleEdgeCutoffs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Smooth test functions for the two real endpoints in exercise 34.1 -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff ENat Topology

namespace MathLibrary.GeometricMeasureTheory

private def flat_test_outer_bump : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, by norm_num, by norm_num⟩

private theorem flat_test_outer_deriv_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, |deriv (⇑flat_test_outer_bump) x| ≤ C := by
  have hSmooth : ContDiff ℝ ∞ (⇑flat_test_outer_bump) := flat_test_outer_bump.contDiff
  have hCont : Continuous (deriv (⇑flat_test_outer_bump)) := hSmooth.continuous_deriv (by simp)
  obtain ⟨M, hM⟩ := flat_test_outer_bump.hasCompactSupport.deriv.exists_bound_of_continuous hCont
  refine ⟨max M 1, zero_lt_one.trans_le (le_max_right _ _), fun x => ?_⟩
  exact (by simpa only [Real.norm_eq_abs] using hM x : |deriv (⇑flat_test_outer_bump) x| ≤ M).trans
    (le_max_left _ _)

private def flat_test_scaled_outer (a : ℝ) (x : ℝ) : ℝ :=
  flat_test_outer_bump (a * x)

private theorem flat_test_scaled_outer_contDiff (a : ℝ) :
    ContDiff ℝ ∞ (flat_test_scaled_outer a) := by
  have hBump : ContDiff ℝ ∞ (⇑flat_test_outer_bump) := flat_test_outer_bump.contDiff
  have hConst : ContDiff ℝ ∞ (fun _ : ℝ => a) := contDiff_const
  have hId : ContDiff ℝ ∞ (fun x : ℝ => x) := contDiff_id
  exact hBump.comp (hConst.mul hId)

private theorem flat_test_scaled_outer_deriv (a x : ℝ) :
    deriv (flat_test_scaled_outer a) x = deriv (⇑flat_test_outer_bump) (a * x) * a := by
  have hBump : ContDiff ℝ 1 (⇑flat_test_outer_bump) := flat_test_outer_bump.contDiff
  have hLinear : HasDerivAt (fun y : ℝ => a * y) a x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul a
  have hBumpDeriv : HasDerivAt (⇑flat_test_outer_bump) (deriv (⇑flat_test_outer_bump) (a * x)) (a * x) :=
    ((hBump.differentiable one_ne_zero) (a * x)).hasDerivAt
  exact (hBumpDeriv.comp x hLinear).deriv

private theorem flat_test_scaled_outer_one {a x : ℝ} (ha : 0 ≤ a) (haSmall : a ≤ 1 / 2)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    flat_test_scaled_outer a x = 1 ∧ deriv (flat_test_scaled_outer a) x = 0 := by
  have hPoint : a * x ∈ ball (0 : ℝ) flat_test_outer_bump.rIn := by
    change dist (a * x) (0 : ℝ) < 1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg ha hx.1)]
    exact ((mul_le_mul_of_nonneg_left hx.2 ha).trans (by simpa only [mul_one] using haSmall)).trans_lt
      (by norm_num)
  have hEq := flat_test_outer_bump.eventuallyEq_one_of_mem_ball hPoint
  have hDeriv : deriv (⇑flat_test_outer_bump) (a * x) = 0 :=
    ((hasDerivAt_const (a * x) (1 : ℝ)).congr_of_eventuallyEq hEq).deriv
  constructor
  · exact hEq.eq_of_nhds
  · rw [flat_test_scaled_outer_deriv, hDeriv, zero_mul]

/-- A compactly supported smooth cutoff that is identically one on the unit interval,
with an arbitrarily small prescribed global bound on its derivative. -/
theorem exists_smooth_real_cutoff_zero_one {scale : ℝ} (hscale : 0 < scale) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, χ x = 1 ∧ deriv χ x = 0) ∧
      (∀ x, |deriv χ x| ≤ scale) := by
  obtain ⟨C, hC, hBound⟩ := flat_test_outer_deriv_bound
  let a := min (1 / 2 : ℝ) (scale / C)
  have ha : 0 < a := lt_min (by norm_num) (div_pos hscale hC)
  have haSmall : a ≤ 1 / 2 := min_le_left _ _
  have haBound : a * C ≤ scale := (le_div_iff₀ hC).mp (min_le_right _ _)
  have hSupport : HasCompactSupport (flat_test_scaled_outer a) := by
    change HasCompactSupport (fun x : ℝ => flat_test_outer_bump (a • x))
    exact flat_test_outer_bump.hasCompactSupport.comp_smul ha.ne'
  refine ⟨flat_test_scaled_outer a, flat_test_scaled_outer_contDiff a, hSupport, ?_, ?_, ?_⟩
  · intro x
    exact ⟨flat_test_outer_bump.nonneg' (a * x), flat_test_outer_bump.le_one⟩
  · exact fun _ hx => flat_test_scaled_outer_one ha.le haSmall hx
  · intro x
    rw [flat_test_scaled_outer_deriv, abs_mul, abs_of_pos ha]
    calc
      |deriv (⇑flat_test_outer_bump) (a * x)| * a ≤ C * a :=
        mul_le_mul_of_nonneg_right (hBound (a * x)) ha.le
      _ ≤ scale := by simpa only [mul_comm] using haBound

private theorem flat_test_bump_zero {δ : ℝ} (hδ : 0 < δ) (hδSmall : 2 * δ < 1)
    {x : ℝ} (hx : x ≤ 0 ∨ 1 ≤ x) :
    rectangle_edge_interior 1 δ hδ hδSmall x = 0 := by
  apply (rectangle_edge_interior 1 δ hδ hδSmall).zero_of_le_dist
  change (1 : ℝ) / 2 - δ / 2 ≤ dist x (1 / 2)
  rw [Real.dist_eq]
  rcases hx with hx | hx
  · exact (show (1 : ℝ) / 2 - δ / 2 ≤ -(x - 1 / 2) by linarith).trans (neg_le_abs _)
  · exact (show (1 : ℝ) / 2 - δ / 2 ≤ x - 1 / 2 by linarith).trans (le_abs_self _)

private theorem flat_test_primitive_bounds {δ : ℝ} (hδ : 0 < δ) (hδSmall : 2 * δ < 1)
    (x : ℝ) :
    0 ≤ (∫ t in (0 : ℝ)..x, rectangle_edge_interior 1 δ hδ hδSmall t) ∧
      (∫ t in (0 : ℝ)..x, rectangle_edge_interior 1 δ hδ hδSmall t) ≤ 1 := by
  let g := rectangle_edge_interior 1 δ hδ hδSmall
  have hCont : Continuous (⇑g) := (g.contDiff (n := 1)).continuous
  have hWithin (y : ℝ) (h0 : 0 ≤ y) (h1 : y ≤ 1) :
      0 ≤ (∫ t in (0 : ℝ)..y, g t) ∧ (∫ t in (0 : ℝ)..y, g t) ≤ 1 := by
    refine ⟨intervalIntegral.integral_nonneg_of_forall h0 g.nonneg', ?_⟩
    calc
      (∫ t in (0 : ℝ)..y, g t) ≤ ∫ _ : ℝ in (0 : ℝ)..y, (1 : ℝ) :=
        intervalIntegral.integral_mono_on h0 (hCont.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _) (fun _ _ => g.le_one)
      _ ≤ 1 := by simpa using h1
  rcases le_or_gt x 0 with hx | hx
  · have hZero : (∫ t in (0 : ℝ)..x, g t) = 0 := by
      calc
        (∫ t in (0 : ℝ)..x, g t) = ∫ _ : ℝ in (0 : ℝ)..x, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [uIcc_of_ge hx] at ht
          exact flat_test_bump_zero hδ hδSmall (Or.inl ht.2)
        _ = 0 := by simp
    change 0 ≤ (∫ t in (0 : ℝ)..x, g t) ∧ (∫ t in (0 : ℝ)..x, g t) ≤ 1
    simp [hZero]
  · rcases le_or_gt x 1 with hx1 | hx1
    · exact hWithin x hx.le hx1
    · have hZero : (∫ t in (1 : ℝ)..x, g t) = 0 := by
        calc
          (∫ t in (1 : ℝ)..x, g t) = ∫ _ : ℝ in (1 : ℝ)..x, (0 : ℝ) := by
            apply intervalIntegral.integral_congr
            intro t ht
            rw [uIcc_of_le hx1.le] at ht
            exact flat_test_bump_zero hδ hδSmall (Or.inr ht.1)
          _ = 0 := by simp
      have hConstant : (∫ t in (0 : ℝ)..x, g t) = ∫ t in (0 : ℝ)..1, g t := by
        have hAdd : (∫ t in (0 : ℝ)..1, g t) + (∫ t in (1 : ℝ)..x, g t) =
            ∫ t in (0 : ℝ)..x, g t :=
          intervalIntegral.integral_add_adjacent_intervals
            (hCont.intervalIntegrable (0 : ℝ) 1) (hCont.intervalIntegrable 1 x)
        rw [hZero, add_zero] at hAdd
        exact hAdd.symm
      change 0 ≤ (∫ t in (0 : ℝ)..x, g t) ∧ (∫ t in (0 : ℝ)..x, g t) ≤ 1
      rw [hConstant]
      exact hWithin 1 zero_le_one le_rfl

/-- Smooth compactly supported tests for `3[0] - 2[1]` give values arbitrarily
close to the lower bound in exercise 34.1 under both pointwise constraints. -/
theorem exists_smooth_real_flat_test_for_three_zero_two_one {scale ε : ℝ}
    (hscale : 0 < scale) (hε : 0 < ε) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∀ x, |φ x| ≤ 1) ∧ (∀ x, |deriv φ x| ≤ scale) ∧
      1 + 2 * min scale 2 - ε ≤ 3 * φ 0 - 2 * φ 1 := by
  obtain ⟨χ, hχ, hχSupport, hχRange, hχCentral, hχBound⟩ := exists_smooth_real_cutoff_zero_one hscale
  let δ := min (1 / 4 : ℝ) (ε / 8)
  have hδ : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδSmall : 2 * δ < 1 := by linarith [min_le_left (1 / 4 : ℝ) (ε / 8)]
  let g := rectangle_edge_interior 1 δ hδ hδSmall
  have hSmooth : ContDiff ℝ ∞ (⇑g) := g.contDiff
  let F (x : ℝ) := ∫ t in (0 : ℝ)..x, g t
  have hF (x : ℝ) : HasDerivAt F (g x) x :=
    (hSmooth.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hFSmooth : ContDiff ℝ ∞ F := by
    apply contDiff_infty_iff_deriv.mpr
    refine ⟨fun x => (hF x).differentiableAt, ?_⟩
    have hEq : deriv F = ⇑g := funext (fun x => (hF x).deriv)
    rw [hEq]
    exact hSmooth
  have hFBounds (x : ℝ) : 0 ≤ F x ∧ F x ≤ 1 := flat_test_primitive_bounds hδ hδSmall x
  let c := min scale 2
  have hc : 0 ≤ c := le_min hscale.le (by norm_num)
  have hcTwo : c ≤ 2 := min_le_right _ _
  have hcLambda : c ≤ scale := min_le_left _ _
  let q (x : ℝ) := 1 - c * F x
  have hqSmooth : ContDiff ℝ ∞ q := contDiff_const.sub (contDiff_const.mul hFSmooth)
  have hqAbs (x : ℝ) : |q x| ≤ 1 := by
    have hProduct := mul_nonneg hc (hFBounds x).1
    have hProductBound := mul_le_mul_of_nonneg_left (hFBounds x).2 hc
    apply abs_le.mpr
    change -(1 : ℝ) ≤ 1 - c * F x ∧ 1 - c * F x ≤ 1
    constructor <;> linarith
  let φ (x : ℝ) := χ x * q x
  refine ⟨φ, hχ.mul hqSmooth, hχSupport.mul_right, ?_, ?_, ?_⟩
  · intro x
    change |χ x * q x| ≤ 1
    rw [abs_mul, abs_of_nonneg (hχRange x).1]
    calc
      χ x * |q x| ≤ χ x * 1 := mul_le_mul_of_nonneg_left (hqAbs x) (hχRange x).1
      _ ≤ 1 := by simpa only [mul_one] using (hχRange x).2
  · intro x
    have hq (y : ℝ) : HasDerivAt q (-(c * g y)) y := by
      simpa only [zero_sub] using (hasDerivAt_const y (1 : ℝ)).sub ((hF y).const_mul c)
    have hDeriv : deriv φ x = deriv χ x * q x + χ x * (-(c * g x)) :=
      (((hχ.differentiable (by simp)) x).hasDerivAt.mul (hq x)).deriv
    rw [hDeriv]
    by_cases hg : g x = 0
    · rw [hg, mul_zero, neg_zero, mul_zero, add_zero, abs_mul]
      exact (mul_le_mul_of_nonneg_left (hqAbs x) (abs_nonneg _)).trans
        (by simpa only [mul_one] using hχBound x)
    · have hx : x ∈ Icc (0 : ℝ) 1 := by
        constructor
        · exact le_of_not_gt (fun h => hg (flat_test_bump_zero hδ hδSmall (Or.inl h.le)))
        · exact le_of_not_gt (fun h => hg (flat_test_bump_zero hδ hδSmall (Or.inr h.le)))
      rw [(hχCentral x hx).1, (hχCentral x hx).2, zero_mul, zero_add, one_mul,
        abs_neg, abs_of_nonneg (mul_nonneg hc (g.nonneg' x))]
      exact (mul_le_mul_of_nonneg_left (g.le_one : g x ≤ 1) hc).trans
        (by simpa only [mul_one] using hcLambda)
  · have hFzero : F 0 = 0 := intervalIntegral.integral_same
    have hFlow : 1 - 2 * δ ≤ F 1 := by
      change 1 - 2 * δ ≤ ∫ t in (0 : ℝ)..1, g t
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      exact rectangle_edge_interior_integral_lower hδ hδSmall
    have hLoss : 2 * c * (1 - F 1) ≤ ε := calc
      _ ≤ 4 * (1 - F 1) :=
        mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr (hFBounds 1).2)
      _ ≤ 4 * (2 * δ) :=
        mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
      _ ≤ ε := by linarith [min_le_right (1 / 4 : ℝ) (ε / 8)]
    change 1 + 2 * c - ε ≤
      3 * (χ 0 * (1 - c * F 0)) - 2 * (χ 1 * (1 - c * F 1))
    rw [(hχCentral 0 ⟨le_rfl, zero_le_one⟩).1, (hχCentral 1 ⟨zero_le_one, le_rfl⟩).1, hFzero]
    nlinarith only [hLoss]

end MathLibrary.GeometricMeasureTheory
