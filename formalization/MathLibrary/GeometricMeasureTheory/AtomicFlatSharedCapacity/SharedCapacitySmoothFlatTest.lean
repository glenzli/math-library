import MathLibrary.GeometricMeasureTheory.AtomicFlatUnitSegment.RealCurrentFlatTest

/-! # Smooth flat-norm tests for the shared-capacity example -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff ENat Topology

namespace MathLibrary.GeometricMeasureTheory

/-- The test for exercise 34.4 has a plateau of value `-1` at both negative
points. The smooth cutoff preserves both global constraints and the value
of the three point evaluations up to the specified tolerance. -/
theorem exists_smooth_real_flat_test_for_shared_capacity {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∀ x, |φ x| ≤ 1) ∧ (∀ x, |deriv φ x| ≤ 1) ∧
      (∀ x ∈ Icc (2 / 5 : ℝ) 1, φ x = -1) ∧
      (7 / 5 : ℝ) - ε ≤ φ 0 - φ (2 / 5) - φ (3 / 5) := by
  let δ := min (1 / 20 : ℝ) (ε / 2)
  have hδ : 0 < δ := lt_min (by norm_num) (by linarith)
  have hSmall : 2 * δ < (2 / 5 : ℝ) := by linarith [min_le_left (1 / 20 : ℝ) (ε / 2)]
  let g := rectangle_edge_interior (2 / 5) δ hδ hSmall
  have hg : ContDiff ℝ ∞ (⇑g) := g.contDiff
  have hCont := hg.continuous
  have hZero (x : ℝ) (hx : x ≤ 0 ∨ 2 / 5 ≤ x) : g x = 0 := by
    apply g.zero_of_le_dist
    change (2 / 5 : ℝ) / 2 - δ / 2 ≤ dist x ((2 / 5 : ℝ) / 2)
    rw [Real.dist_eq]
    rcases hx with hx | hx
    · exact (show (2 / 5 : ℝ) / 2 - δ / 2 ≤ -(x - (2 / 5) / 2) by linarith).trans
        (neg_le_abs _)
    · exact (show (2 / 5 : ℝ) / 2 - δ / 2 ≤ x - (2 / 5) / 2 by linarith).trans
        (le_abs_self _)
  have hSupport : Function.support (⇑g) ⊆ Ioc (0 : ℝ) (2 / 5) := by
    intro x hx
    exact ⟨lt_of_not_ge (fun h => hx (hZero x (Or.inl h))),
      le_of_not_gt (fun h => hx (hZero x (Or.inr h.le)))⟩
  have hIntegrable : Integrable (⇑g) := hCont.integrable_of_hasCompactSupport g.hasCompactSupport
  have hAll : (∫ x, g x) ≤ (2 / 5 : ℝ) := calc
    _ = ∫ x in (0 : ℝ)..(2 / 5), g x :=
      (intervalIntegral.integral_eq_integral_of_support_subset hSupport).symm
    _ ≤ ∫ _ : ℝ in (0 : ℝ)..(2 / 5), (1 : ℝ) :=
      intervalIntegral.integral_mono_on (by norm_num) (hCont.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) (fun _ _ => g.le_one)
    _ = 2 / 5 := by simp
  let F (x : ℝ) := -(∫ t in (2 / 5 : ℝ)..x, g t)
  have hFEq (x : ℝ) : F x = ∫ t in x..(2 / 5), g t :=
    (intervalIntegral.integral_symm (2 / 5 : ℝ) x).symm
  have hF (x : ℝ) : HasDerivAt F (-g x) x :=
    (hCont.integral_hasStrictDerivAt (2 / 5) x).hasDerivAt.neg
  have hFD : deriv F = fun x : ℝ => -g x := funext fun x => (hF x).deriv
  have hFSmooth : ContDiff ℝ ∞ F := by
    apply contDiff_infty_iff_deriv.mpr
    refine ⟨fun x => (hF x).differentiableAt, ?_⟩
    rw [hFD]
    exact hg.neg
  have hTail (x : ℝ) (hx : (2 / 5 : ℝ) ≤ x) : F x = 0 := by
    rw [hFEq]
    calc
      _ = ∫ _ : ℝ in x..(2 / 5), (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_ge hx] at ht
        exact hZero t (Or.inr ht.1)
      _ = 0 := by simp
  have hFRange (x : ℝ) : 0 ≤ F x ∧ F x ≤ 2 / 5 := by
    rcases le_or_gt x (2 / 5) with hx | hx
    · rw [hFEq, intervalIntegral.integral_of_le hx]
      exact ⟨setIntegral_nonneg measurableSet_Ioc (fun t _ => g.nonneg' t),
        (setIntegral_le_integral hIntegrable (Eventually.of_forall g.nonneg')).trans hAll⟩
    · rw [hTail x hx.le]
      norm_num
  let q (x : ℝ) := -1 + F x
  have hq : ContDiff ℝ ∞ q := contDiff_const.add hFSmooth
  have hqBound (x : ℝ) : |q x| ≤ 1 := by
    apply abs_le.mpr
    change -(1 : ℝ) ≤ -1 + F x ∧ -1 + F x ≤ 1
    exact ⟨by linarith [(hFRange x).1], by linarith [(hFRange x).2]⟩
  obtain ⟨χ, hχ, hχS, hχRange, hχOne, hχD⟩ := exists_smooth_real_cutoff_zero_one (scale := 1) one_pos
  let φ (x : ℝ) := χ x * q x
  have hPlateau (x : ℝ) (hx : x ∈ Icc (2 / 5 : ℝ) 1) : φ x = -1 := by
    have h01 : x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
    change χ x * (-1 + F x) = -1
    rw [(hχOne x h01).1, hTail x hx.1, add_zero, one_mul]
  refine ⟨φ, hχ.mul hq, hχS.mul_right, ?_, ?_, hPlateau, ?_⟩
  · intro x
    change |χ x * q x| ≤ 1
    rw [abs_mul, abs_of_nonneg (hχRange x).1]
    exact (mul_le_mul_of_nonneg_left (hqBound x) (hχRange x).1).trans
      (by simpa only [mul_one] using (hχRange x).2)
  · intro x
    have hqd : HasDerivAt q (-g x) x := by
      simpa only [zero_add] using (hasDerivAt_const x (-1 : ℝ)).add (hF x)
    have hPhi : deriv φ x = deriv χ x * q x + χ x * (-g x) :=
      (((hχ.differentiable (by simp)) x).hasDerivAt.mul hqd).deriv
    rw [hPhi]
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · rw [(hχOne x hx).1, (hχOne x hx).2, zero_mul, zero_add, one_mul,
        abs_neg, abs_of_nonneg (g.nonneg' x)]
      exact g.le_one
    · have hz : g x = 0 := by
        apply hZero
        by_cases h0 : x ≤ 0
        · exact Or.inl h0
        · have h1 : 1 < x := lt_of_not_ge fun h => hx ⟨le_of_not_ge h0, h⟩
          exact Or.inr (by linarith)
      rw [hz, neg_zero, mul_zero, add_zero, abs_mul]
      exact (mul_le_mul_of_nonneg_left (hqBound x) (abs_nonneg _)).trans
        (by simpa only [mul_one] using hχD x)
  · have hLower : (2 / 5 : ℝ) - 2 * δ ≤ F 0 := by
      rw [hFEq, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2 / 5),
        integral_Ioc_eq_integral_Ioo]
      exact rectangle_edge_interior_integral_lower hδ hSmall
    have h0 : φ 0 = -1 + F 0 := by
      change χ 0 * (-1 + F 0) = -1 + F 0
      rw [(hχOne 0 ⟨le_rfl, zero_le_one⟩).1, one_mul]
    rw [h0, hPlateau (2 / 5) ⟨le_rfl, by norm_num⟩, hPlateau (3 / 5) ⟨by norm_num, by norm_num⟩]
    linarith only [hLower, min_le_right (1 / 20 : ℝ) (ε / 2)]

end MathLibrary.GeometricMeasureTheory
