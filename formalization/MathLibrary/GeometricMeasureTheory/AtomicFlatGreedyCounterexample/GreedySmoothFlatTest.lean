import MathLibrary.GeometricMeasureTheory.AtomicFlatUnitSegment.RealCurrentFlatTest

/-! # Smooth flat-norm tests for the four positions in exercise 34.3 -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff ENat Topology

namespace MathLibrary.GeometricMeasureTheory

private theorem greedy_edge_bump_eq_zero {L δ x : ℝ} (hδ : 0 < δ) (hL : 2 * δ < L)
    (hx : x ≤ 0 ∨ L ≤ x) :
    rectangle_edge_interior L δ hδ hL x = 0 := by
  apply (rectangle_edge_interior L δ hδ hL).zero_of_le_dist
  change L / 2 - δ / 2 ≤ dist x (L / 2)
  rw [Real.dist_eq]
  rcases hx with hx | hx
  · exact (show L / 2 - δ / 2 ≤ -(x - L / 2) by linarith).trans (neg_le_abs _)
  · exact (show L / 2 - δ / 2 ≤ x - L / 2 by linarith).trans (le_abs_self _)

private theorem greedy_primitive_bounds {g : ℝ → ℝ} (hCont : Continuous g)
    (hRange : ∀ t, 0 ≤ g t ∧ g t ≤ 1) (hOutside : ∀ t, t ≤ 0 ∨ 1 ≤ t → g t = 0)
    (x : ℝ) :
    0 ≤ (∫ t in (0 : ℝ)..x, g t) ∧ (∫ t in (0 : ℝ)..x, g t) ≤ 1 := by
  have hSupport : Function.support g ⊆ Ioc (0 : ℝ) 1 := by
    intro y hy
    exact ⟨lt_of_not_ge (fun h => hy (hOutside y (Or.inl h))),
      le_of_not_gt (fun h => hy (hOutside y (Or.inr h.le)))⟩
  have hCompact : HasCompactSupport g :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset isClosed_closure <|
      closure_minimal (hSupport.trans Ioc_subset_Icc_self) isClosed_Icc
  have hIntegrable : Integrable g := hCont.integrable_of_hasCompactSupport hCompact
  have hUpper : (∫ t, g t) ≤ 1 := calc
    _ = ∫ t in (0 : ℝ)..1, g t :=
      (intervalIntegral.integral_eq_integral_of_support_subset hSupport).symm
    _ ≤ ∫ _ : ℝ in (0 : ℝ)..1, (1 : ℝ) :=
      intervalIntegral.integral_mono_on zero_le_one (hCont.intervalIntegrable 0 1)
        (continuous_const.intervalIntegrable _ _) (fun t _ => (hRange t).2)
    _ = 1 := by simp
  rcases le_or_gt 0 x with hx | hx
  · rw [intervalIntegral.integral_of_le hx]
    exact ⟨setIntegral_nonneg measurableSet_Ioc (fun t _ => (hRange t).1),
      (setIntegral_le_integral hIntegrable (Eventually.of_forall fun t => (hRange t).1)).trans hUpper⟩
  · have hz : (∫ t in (0 : ℝ)..x, g t) = 0 := calc
      _ = ∫ _ : ℝ in (0 : ℝ)..x, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro y hy
        rw [uIcc_of_ge hx.le] at hy
        exact hOutside y (Or.inl hy.2)
      _ = 0 := by simp
    simp [hz]

/-- The value of the actual four point evaluations in exercise 34.3 is at least
(7/10-ε) on a smooth compactly supported test with both global
bounds and a genuine middle plateau. -/
theorem exists_smooth_real_flat_test_for_greedy_example {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∀ x, |φ x| ≤ 1) ∧ (∀ x, |deriv φ x| ≤ 1) ∧
      (∀ x ∈ Icc (2 / 5 : ℝ) (3 / 5), φ x = φ (2 / 5)) ∧
      (7 / 10 : ℝ) - ε ≤ φ 0 + φ (3 / 5) - φ (2 / 5) - φ (9 / 10) := by
  let δ := min (1 / 20 : ℝ) (ε / 4)
  have hδ : 0 < δ := lt_min (by norm_num) (by linarith)
  have hSmall₁ : 2 * δ < (2 / 5 : ℝ) := by linarith [min_le_left (1 / 20 : ℝ) (ε / 4)]
  have hSmall₂ : 2 * δ < (3 / 10 : ℝ) := by linarith [min_le_left (1 / 20 : ℝ) (ε / 4)]
  let b₁ := rectangle_edge_interior (2 / 5) δ hδ hSmall₁
  let b₂ := rectangle_edge_interior (3 / 10) δ hδ hSmall₂
  let g (x : ℝ) := b₁ x + b₂ (x - 3 / 5)
  have hg₂ : ContDiff ℝ ∞ (⇑b₂) := b₂.contDiff
  have hShift : ContDiff ℝ ∞ (fun x : ℝ => x - 3 / 5) := contDiff_id.sub contDiff_const
  have hSmooth : ContDiff ℝ ∞ g := b₁.contDiff.add (hg₂.comp hShift)
  have hCont := hSmooth.continuous
  have hZero₁ (x : ℝ) (hx : x ≤ 0 ∨ 2 / 5 ≤ x) : b₁ x = 0 :=
    greedy_edge_bump_eq_zero hδ hSmall₁ hx
  have hZero₂ (x : ℝ) (hx : x ≤ 3 / 5 ∨ 9 / 10 ≤ x) : b₂ (x - 3 / 5) = 0 := by
    apply greedy_edge_bump_eq_zero hδ hSmall₂
    rcases hx with hx | hx
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hRange (x : ℝ) : 0 ≤ g x ∧ g x ≤ 1 := by
    change 0 ≤ b₁ x + b₂ (x - 3 / 5) ∧ b₁ x + b₂ (x - 3 / 5) ≤ 1
    rcases le_or_gt x (3 / 5) with hx | hx
    · rw [hZero₂ x (Or.inl hx), add_zero]
      exact ⟨b₁.nonneg' x, b₁.le_one⟩
    · rw [hZero₁ x (Or.inr (by linarith)), zero_add]
      exact ⟨b₂.nonneg' _, b₂.le_one⟩
  have hOutside (x : ℝ) (hx : x ≤ 0 ∨ 1 ≤ x) : g x = 0 := by
    change b₁ x + b₂ (x - 3 / 5) = 0
    rcases hx with hx | hx
    · rw [hZero₁ x (Or.inl hx), hZero₂ x (Or.inl (by linarith)), add_zero]
    · rw [hZero₁ x (Or.inr (by linarith)), hZero₂ x (Or.inr (by linarith)), add_zero]
  let F (x : ℝ) := ∫ t in (0 : ℝ)..x, g t
  have hF (x : ℝ) : HasDerivAt F (g x) x :=
    (hCont.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hDeriv : deriv F = g := funext fun x => (hF x).deriv
  have hFdiff : ContDiff ℝ ∞ F :=
    contDiff_infty_iff_deriv.mpr ⟨fun x => (hF x).differentiableAt, hDeriv.symm ▸ hSmooth⟩
  have hFRange (x : ℝ) : 0 ≤ F x ∧ F x ≤ 1 := greedy_primitive_bounds hCont hRange hOutside x
  have hFadd (a b : ℝ) : F a + (∫ t in a..b, g t) = F b :=
    intervalIntegral.integral_add_adjacent_intervals (hCont.intervalIntegrable 0 a)
      (hCont.intervalIntegrable a b)
  have hFplateau (x : ℝ) (hx : x ∈ Icc (2 / 5 : ℝ) (3 / 5)) : F x = F (2 / 5) := by
    have hz : (∫ t in (2 / 5 : ℝ)..x, g t) = 0 := calc
      _ = ∫ _ : ℝ in (2 / 5 : ℝ)..x, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hx.1] at ht
        change b₁ t + b₂ (t - 3 / 5) = 0
        rw [hZero₁ t (Or.inr ht.1), hZero₂ t (Or.inl (ht.2.trans hx.2)), add_zero]
      _ = 0 := by simp
    simpa only [hz, add_zero] using (hFadd (2 / 5) x).symm
  let q (x : ℝ) := 1 - F x
  have hq : ContDiff ℝ ∞ q := contDiff_const.sub hFdiff
  have hqRange (x : ℝ) : 0 ≤ q x ∧ q x ≤ 1 :=
    ⟨sub_nonneg.mpr (hFRange x).2, sub_le_self _ (hFRange x).1⟩
  obtain ⟨χ, hχ, hχS, hχRange, hχOne, hχD⟩ := exists_smooth_real_cutoff_zero_one (scale := 1) one_pos
  let φ (x : ℝ) := χ x * q x
  refine ⟨φ, hχ.mul hq, hχS.mul_right, ?_, ?_, ?_, ?_⟩
  · intro x
    change |χ x * q x| ≤ 1
    rw [abs_of_nonneg (mul_nonneg (hχRange x).1 (hqRange x).1)]
    exact (mul_le_mul_of_nonneg_left (hqRange x).2 (hχRange x).1).trans
      (by simpa only [mul_one] using (hχRange x).2)
  · intro x
    have hqd : HasDerivAt q (-g x) x := by
      simpa only [zero_sub] using (hasDerivAt_const x (1 : ℝ)).sub (hF x)
    have hPhi : deriv φ x = deriv χ x * q x + χ x * (-g x) :=
      (((hχ.differentiable (by simp)) x).hasDerivAt.mul hqd).deriv
    rw [hPhi]
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · rw [(hχOne x hx).1, (hχOne x hx).2, zero_mul, zero_add, one_mul,
        abs_neg, abs_of_nonneg (hRange x).1]
      exact (hRange x).2
    · have hz : g x = 0 := by
        apply hOutside
        by_cases h0 : x ≤ 0
        · exact Or.inl h0
        · exact Or.inr (le_of_lt (lt_of_not_ge fun h => hx ⟨le_of_not_ge h0, h⟩))
      rw [hz, neg_zero, mul_zero, add_zero, abs_mul, abs_of_nonneg (hqRange x).1]
      exact (mul_le_mul_of_nonneg_left (hqRange x).2 (abs_nonneg _)).trans
        (by simpa only [mul_one] using hχD x)
  · intro x hx
    have hc₁ := (hχOne x ⟨by linarith [hx.1], by linarith [hx.2]⟩).1
    have hc₂ := (hχOne (2 / 5) ⟨by norm_num, by norm_num⟩).1
    change χ x * (1 - F x) = χ (2 / 5) * (1 - F (2 / 5))
    rw [hc₁, hc₂, hFplateau x hx]
  · have hFirst : (2 / 5 : ℝ) - 2 * δ ≤ ∫ t in (0 : ℝ)..(2 / 5), g t := by
      calc
        _ ≤ ∫ t in Ioo (0 : ℝ) (2 / 5), b₁ t := rectangle_edge_interior_integral_lower hδ hSmall₁
        _ = ∫ t in (0 : ℝ)..(2 / 5), g t := by
          rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2 / 5),
            integral_Ioc_eq_integral_Ioo]
          apply setIntegral_congr_fun measurableSet_Ioo
          intro t ht
          change b₁ t = b₁ t + b₂ (t - 3 / 5)
          rw [hZero₂ t (Or.inl (by linarith [ht.2])), add_zero]
    have hSecond : (3 / 10 : ℝ) - 2 * δ ≤ ∫ t in (3 / 5 : ℝ)..(9 / 10), g t := by
      calc
        _ ≤ ∫ t in Ioo (0 : ℝ) (3 / 10), b₂ t := rectangle_edge_interior_integral_lower hδ hSmall₂
        _ = ∫ t in (0 : ℝ)..(3 / 10), b₂ t := by
          rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 3 / 10),
            integral_Ioc_eq_integral_Ioo]
        _ = ∫ t in (3 / 5 : ℝ)..(9 / 10), b₂ (t - 3 / 5) := by
          rw [intervalIntegral.integral_comp_sub_right]
          norm_num
        _ = ∫ t in (3 / 5 : ℝ)..(9 / 10), g t := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [uIcc_of_le (by norm_num : (3 / 5 : ℝ) ≤ 9 / 10)] at ht
          change b₂ (t - 3 / 5) = b₁ t + b₂ (t - 3 / 5)
          rw [hZero₁ t (Or.inr (by linarith [ht.1])), zero_add]
    have h0 := (hχOne 0 ⟨by norm_num, by norm_num⟩).1
    have h₂ := (hχOne (2 / 5) ⟨by norm_num, by norm_num⟩).1
    have h₃ := (hχOne (3 / 5) ⟨by norm_num, by norm_num⟩).1
    have h₄ := (hχOne (9 / 10) ⟨by norm_num, by norm_num⟩).1
    change (7 / 10 : ℝ) - ε ≤ χ 0 * (1 - F 0) + χ (3 / 5) * (1 - F (3 / 5)) -
      χ (2 / 5) * (1 - F (2 / 5)) - χ (9 / 10) * (1 - F (9 / 10))
    rw [h0, h₂, h₃, h₄]
    linarith only [hFirst, hSecond, hFadd 0 (2 / 5), hFadd (3 / 5) (9 / 10),
      min_le_right (1 / 20 : ℝ) (ε / 4)]

end MathLibrary.GeometricMeasureTheory
