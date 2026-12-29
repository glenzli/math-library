import MathLibrary.GeometricMeasureTheory.AtomicFlatUnitSegment.RealCurrentFlatTest
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # A smooth lower-bound test for the four atoms in exercise 34.2 -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff ENat Topology

namespace MathLibrary.GeometricMeasureTheory

private theorem exists_flat_unit_transition {δ : ℝ} (hδ : 0 < δ) (hδSmall : 2 * δ < 1) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧
      (∀ x ≤ 0, F x = 0) ∧ (∀ x ≥ 1, F x = F 1) ∧
      (∀ x, 0 ≤ F x ∧ F x ≤ F 1) ∧ F 1 ≤ 1 ∧ 1 - 2 * δ ≤ F 1 ∧
      (∀ x, 0 ≤ deriv F x ∧ deriv F x ≤ 1) ∧
      (∀ x : ℝ, x ≤ 0 ∨ 1 ≤ x → deriv F x = 0) := by
  let g := rectangle_edge_interior 1 δ hδ hδSmall
  have hg : ContDiff ℝ ∞ (⇑g) := g.contDiff
  have hCont := hg.continuous
  let F (x : ℝ) := ∫ t in (0 : ℝ)..x, g t
  have hF (x : ℝ) : HasDerivAt F (g x) x :=
    (hCont.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hFD : Differentiable ℝ F := fun x => (hF x).differentiableAt
  have hDeriv : deriv F = ⇑g := funext fun x => (hF x).deriv
  have hDiff : ContDiff ℝ ∞ F :=
    contDiff_infty_iff_deriv.mpr ⟨hFD, hDeriv.symm ▸ hg⟩
  have hStat (x : ℝ) (hx : x ≤ 0 ∨ 1 ≤ x) : g x = 0 := by
    apply g.zero_of_le_dist
    change (1 : ℝ) / 2 - δ / 2 ≤ dist x (1 / 2)
    rw [Real.dist_eq]
    rcases hx with hx | hx
    · exact (show (1 : ℝ) / 2 - δ / 2 ≤ -(x - 1 / 2) by linarith).trans (neg_le_abs _)
    · exact (show (1 : ℝ) / 2 - δ / 2 ≤ x - 1 / 2 by linarith).trans (le_abs_self _)
  have hLeft (x : ℝ) (hx : x ≤ 0) : F x = 0 := by
    calc
      F x = ∫ _ : ℝ in (0 : ℝ)..x, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_ge hx] at ht
        exact hStat t (Or.inl ht.2)
      _ = 0 := by simp
  have hRight (x : ℝ) (hx : 1 ≤ x) : F x = F 1 := by
    have hZero : (∫ t in (1 : ℝ)..x, g t) = 0 := by
      calc
        _ = ∫ _ : ℝ in (1 : ℝ)..x, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [uIcc_of_le hx] at ht
          exact hStat t (Or.inr ht.1)
        _ = 0 := by simp
    have hAdd : F 1 + (∫ t in (1 : ℝ)..x, g t) = F x :=
      intervalIntegral.integral_add_adjacent_intervals (hCont.intervalIntegrable 0 1)
        (hCont.intervalIntegrable 1 x)
    rwa [hZero, add_zero, eq_comm] at hAdd
  have hMono : Monotone F := monotone_of_deriv_nonneg hFD (hDeriv.symm ▸ g.nonneg')
  have hBounds (x : ℝ) : 0 ≤ F x ∧ F x ≤ F 1 := by
    constructor
    · rcases le_or_gt x 0 with hx | hx
      · rw [hLeft x hx]
      · simpa only [hLeft 0 le_rfl] using hMono hx.le
    · rcases le_or_gt x 1 with hx | hx
      · exact hMono hx
      · rw [hRight x hx.le]
  have hUpper : F 1 ≤ 1 := calc
    F 1 ≤ ∫ _ : ℝ in (0 : ℝ)..1, (1 : ℝ) :=
      intervalIntegral.integral_mono_on zero_le_one (hCont.intervalIntegrable 0 1)
        (continuous_const.intervalIntegrable _ _) (fun _ _ => g.le_one)
    _ = 1 := by simp
  have hLower : 1 - 2 * δ ≤ F 1 := by
    change 1 - 2 * δ ≤ ∫ t in (0 : ℝ)..1, g t
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    exact rectangle_edge_interior_integral_lower hδ hδSmall
  refine ⟨F, hDiff, hLeft, hRight, hBounds, hUpper, hLower, ?_, ?_⟩
  · rw [hDeriv]
    exact fun x => ⟨g.nonneg' x, g.le_one⟩
  · rw [hDeriv]
    exact hStat

private def four_point_flat_profile (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  1 - F x + F ((x - 1) / 3) - 2 * F ((x - 4) / 6)

private theorem four_point_flat_profile_deriv {F : ℝ → ℝ} (hF : Differentiable ℝ F) (x : ℝ) :
    deriv (four_point_flat_profile F) x =
      -deriv F x + deriv F ((x - 1) / 3) / 3 - 2 * (deriv F ((x - 4) / 6) / 6) := by
  have hArg₁ : HasDerivAt (fun y : ℝ => (y - 1) / 3) (1 / 3) x :=
    ((hasDerivAt_id' x).sub_const 1).div_const 3
  have hArg₂ : HasDerivAt (fun y : ℝ => (y - 4) / 6) (1 / 6) x :=
    ((hasDerivAt_id' x).sub_const 4).div_const 6
  have h₁ := (hF ((x - 1) / 3)).hasDerivAt.comp x hArg₁
  have h₂ := (hF ((x - 4) / 6)).hasDerivAt.comp x hArg₂
  have h := (((hasDerivAt_const x (1 : ℝ)).sub (hF x).hasDerivAt).add h₁).sub (h₂.const_mul 2)
  simpa only [zero_sub, mul_one_div, four_point_flat_profile] using h.deriv

private theorem four_point_profile_abs {F : ℝ → ℝ}
    (hLeft : ∀ x ≤ 0, F x = 0) (hRight : ∀ x ≥ 1, F x = F 1)
    (hRange : ∀ x, 0 ≤ F x ∧ F x ≤ F 1) (hUpper : F 1 ≤ 1) (x : ℝ) :
    |four_point_flat_profile F x| ≤ 1 := by
  apply abs_le.mpr
  unfold four_point_flat_profile
  rcases le_or_gt x 1 with hx | hx
  · rw [hLeft ((x - 1) / 3) (by linarith), hLeft ((x - 4) / 6) (by linarith)]
    constructor <;> linarith only [(hRange x).1, (hRange x).2, hUpper]
  · rcases le_or_gt x 4 with hx₄ | hx₄
    · rw [hRight x hx.le, hLeft ((x - 4) / 6) (by linarith)]
      constructor <;> linarith only [(hRange ((x - 1) / 3)).1, (hRange ((x - 1) / 3)).2, hUpper]
    · rw [hRight x hx.le, hRight ((x - 1) / 3) (by linarith)]
      constructor <;> linarith only [(hRange ((x - 4) / 6)).1, (hRange ((x - 4) / 6)).2, hUpper]

private theorem four_point_profile_deriv_abs {F : ℝ → ℝ} (hF : Differentiable ℝ F)
    (hRange : ∀ x, 0 ≤ deriv F x ∧ deriv F x ≤ 1)
    (hStat : ∀ x : ℝ, x ≤ 0 ∨ 1 ≤ x → deriv F x = 0) (x : ℝ) :
    |deriv (four_point_flat_profile F) x| ≤ 1 := by
  rw [four_point_flat_profile_deriv hF]
  apply abs_le.mpr
  rcases le_or_gt x 1 with hx | hx
  · rw [hStat ((x - 1) / 3) (Or.inl (by linarith)), hStat ((x - 4) / 6) (Or.inl (by linarith))]
    constructor <;> linarith only [(hRange x).1, (hRange x).2]
  · rcases le_or_gt x 4 with hx₄ | hx₄
    · rw [hStat x (Or.inr hx.le), hStat ((x - 4) / 6) (Or.inl (by linarith))]
      constructor <;> linarith only [(hRange ((x - 1) / 3)).1, (hRange ((x - 1) / 3)).2]
    · rw [hStat x (Or.inr hx.le), hStat ((x - 1) / 3) (Or.inr (by linarith))]
      constructor <;> linarith only [(hRange ((x - 4) / 6)).1, (hRange ((x - 4) / 6)).2]

private theorem four_point_profile_deriv_zero {F : ℝ → ℝ} (hF : Differentiable ℝ F)
    (hStat : ∀ x : ℝ, x ≤ 0 ∨ 1 ≤ x → deriv F x = 0) {x : ℝ}
    (hx : x ∉ Icc (0 : ℝ) 10) : deriv (four_point_flat_profile F) x = 0 := by
  rw [four_point_flat_profile_deriv hF]
  by_cases h0 : x ≤ 0
  · rw [hStat x (Or.inl h0), hStat ((x - 1) / 3) (Or.inl (by linarith)),
      hStat ((x - 4) / 6) (Or.inl (by linarith))]
    norm_num
  · have h10 : 10 < x := lt_of_not_ge fun h => hx ⟨le_of_not_ge h0, h⟩
    rw [hStat x (Or.inr (by linarith)), hStat ((x - 1) / 3) (Or.inr (by linarith)),
      hStat ((x - 4) / 6) (Or.inr (by linarith))]
    norm_num

/-- Smooth compactly supported tests approach the value three for the actual four
point evaluations in exercise 34.2 while satisfying both global bounds. -/
theorem exists_smooth_real_flat_test_for_zero_four_one_ten {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∀ x, |φ x| ≤ 1) ∧ (∀ x, |deriv φ x| ≤ 1) ∧
      3 - ε ≤ φ 0 + φ 4 - φ 1 - φ 10 := by
  let δ := min (1 / 4 : ℝ) (ε / 6)
  have hδ : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδSmall : 2 * δ < 1 := by linarith [min_le_left (1 / 4 : ℝ) (ε / 6)]
  obtain ⟨F, hF, hLeft, hRight, hRange, hUpper, hLower, hDRange, hDStat⟩ :=
    exists_flat_unit_transition hδ hδSmall
  have hDF : Differentiable ℝ F := hF.differentiable (by simp)
  let q := four_point_flat_profile F
  have hSmooth : ContDiff ℝ ∞ q := by
    have hId : ContDiff ℝ ∞ (fun x : ℝ => x) := contDiff_id
    have h₁ : ContDiff ℝ ∞ (fun x : ℝ => (x - 1) / 3) :=
      (hId.sub contDiff_const).div_const 3
    have h₂ : ContDiff ℝ ∞ (fun x : ℝ => (x - 4) / 6) :=
      (hId.sub contDiff_const).div_const 6
    exact ((contDiff_const.sub hF).add (hF.comp h₁)).sub (contDiff_const.mul (hF.comp h₂))
  obtain ⟨χ₀, hχ₀, hχ₀S, hχ₀Range, hχ₀One, hχ₀D⟩ :=
    exists_smooth_real_cutoff_zero_one (scale := 1) one_pos
  let a : ℝ := 1 / 10
  let χ (x : ℝ) := χ₀ (a * x)
  have hχ : ContDiff ℝ ∞ χ := by
    have hA : ContDiff ℝ ∞ (fun _ : ℝ => a) := contDiff_const
    have hI : ContDiff ℝ ∞ (fun x : ℝ => x) := contDiff_id
    exact hχ₀.comp (hA.mul hI)
  have ha : 0 < a := by norm_num [a]
  have hχS : HasCompactSupport χ := by
    change HasCompactSupport (fun x : ℝ => χ₀ (a • x))
    exact hχ₀S.comp_smul ha.ne'
  have hχD (x : ℝ) : deriv χ x = deriv χ₀ (a * x) * a :=
    (((hχ₀.differentiable (by simp)) (a * x)).hasDerivAt.comp x (hasDerivAt_const_mul a)).deriv
  have hχRange (x : ℝ) : 0 ≤ χ x ∧ χ x ≤ 1 := hχ₀Range (a * x)
  have hχOne (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 10) : χ x = 1 ∧ deriv χ x = 0 := by
    have hpoint : a * x ∈ Icc (0 : ℝ) 1 := by
      refine ⟨mul_nonneg ha.le hx.1, ?_⟩
      dsimp only [a]
      linarith [hx.2]
    have h := hχ₀One (a * x) hpoint
    exact ⟨h.1, by rw [hχD, h.2, zero_mul]⟩
  have hχBound (x : ℝ) : |deriv χ x| ≤ 1 := by
    rw [hχD, abs_mul, abs_of_pos ha]
    exact (mul_le_mul_of_nonneg_right (hχ₀D (a * x)) ha.le).trans (by norm_num [a])
  let φ (x : ℝ) := χ x * q x
  refine ⟨φ, hχ.mul hSmooth, hχS.mul_right, ?_, ?_, ?_⟩
  · intro x
    change |χ x * q x| ≤ 1
    rw [abs_mul, abs_of_nonneg (hχRange x).1]
    have hBound := four_point_profile_abs hLeft hRight hRange hUpper x
    exact (mul_le_mul_of_nonneg_left hBound (hχRange x).1).trans
      (by simpa only [mul_one] using (hχRange x).2)
  · intro x
    have hDerivative : deriv φ x = deriv χ x * q x + χ x * deriv q x :=
      (((hχ.differentiable (by simp)) x).hasDerivAt.mul
        ((hSmooth.differentiable (by simp)) x).hasDerivAt).deriv
    rw [hDerivative]
    by_cases hx : x ∈ Icc (0 : ℝ) 10
    · rw [(hχOne x hx).1, (hχOne x hx).2, zero_mul, zero_add, one_mul]
      exact four_point_profile_deriv_abs hDF hDRange hDStat x
    · rw [four_point_profile_deriv_zero hDF hDStat hx, mul_zero, add_zero, abs_mul]
      exact (mul_le_mul_of_nonneg_left (four_point_profile_abs hLeft hRight hRange hUpper x)
        (abs_nonneg _)).trans (by simpa only [mul_one] using hχBound x)
  · have h0 := (hχOne 0 ⟨le_rfl, by norm_num⟩).1
    have h1 := (hχOne 1 ⟨by norm_num, by norm_num⟩).1
    have h4 := (hχOne 4 ⟨by norm_num, by norm_num⟩).1
    have h10 := (hχOne 10 ⟨by norm_num, le_rfl⟩).1
    change 3 - ε ≤ χ 0 * q 0 + χ 4 * q 4 - χ 1 * q 1 - χ 10 * q 10
    rw [h0, h1, h4, h10]
    simp only [one_mul, q, four_point_flat_profile]
    have hv0 : F 0 = 0 := hLeft 0 le_rfl
    have hv₁ : F ((0 - 1) / 3) = 0 := hLeft _ (by norm_num)
    have hv₂ : F ((0 - 4) / 6) = 0 := hLeft _ (by norm_num)
    have hv₃ : F ((4 - 1) / 3) = F 1 := hRight _ (by norm_num)
    have hv₄ : F ((4 - 4) / 6) = 0 := hLeft _ (by norm_num)
    have hv₅ : F ((1 - 1) / 3) = 0 := hLeft _ (by norm_num)
    have hv₆ : F ((1 - 4) / 6) = 0 := hLeft _ (by norm_num)
    have hv₇ : F ((10 - 1) / 3) = F 1 := hRight _ (by norm_num)
    have hv₈ : F ((10 - 4) / 6) = F 1 := hRight _ (by norm_num)
    rw [hv0, hv₁, hv₂, hv₃, hv₄, hv₅, hv₆, hv₇, hv₈, hRight 4 (by norm_num), hRight 10 (by norm_num)]
    linarith only [hLower, min_le_right (1 / 4 : ℝ) (ε / 6)]

end MathLibrary.GeometricMeasureTheory
