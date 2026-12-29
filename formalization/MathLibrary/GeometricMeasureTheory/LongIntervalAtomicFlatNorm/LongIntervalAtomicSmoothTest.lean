import MathLibrary.GeometricMeasureTheory.AtomicFlatUnitSegment.RealCurrentFlatTest
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Smooth tests for the long interval counterexample in exercise 35.3 -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff ENat Topology

namespace MathLibrary.GeometricMeasureTheory

private theorem long_atomic_bump_zero {L δ x : ℝ} (hδ : 0 < δ) (hL : 2 * δ < L)
    (hx : x ≤ 0 ∨ L ≤ x) :
    rectangle_edge_interior L δ hδ hL x = 0 := by
  apply (rectangle_edge_interior L δ hδ hL).zero_of_le_dist
  change L / 2 - δ / 2 ≤ dist x (L / 2)
  rw [Real.dist_eq]
  rcases hx with hx | hx
  · exact (show L / 2 - δ / 2 ≤ -(x - L / 2) by linarith).trans (neg_le_abs _)
  · exact (show L / 2 - δ / 2 ≤ x - L / 2 by linarith).trans (le_abs_self _)

private theorem exists_long_atomic_cutoff :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x ∈ Icc (0 : ℝ) 20, χ x = 1 ∧ deriv χ x = 0) ∧
      (∀ x, |deriv χ x| ≤ 1) := by
  obtain ⟨ψ, hψ, hψS, hψRange, hψPlateau, hψD⟩ :=
    exists_smooth_real_cutoff_zero_one (scale := 1) one_pos
  let r : ℝ := 1 / 20
  let χ (x : ℝ) := ψ (r * x)
  have hr : 0 < r := by norm_num [r]
  have hχ : ContDiff ℝ ∞ χ := by
    have hConst : ContDiff ℝ ∞ (fun _ : ℝ => r) := contDiff_const
    have hId : ContDiff ℝ ∞ (fun x : ℝ => x) := contDiff_id
    exact hψ.comp (hConst.mul hId)
  have hχS : HasCompactSupport χ := by
    change HasCompactSupport (fun x : ℝ => ψ (r • x))
    exact hψS.comp_smul hr.ne'
  have hD (x : ℝ) : deriv χ x = deriv ψ (r * x) * r :=
    (((hψ.differentiable (by simp)) (r * x)).hasDerivAt.comp x (hasDerivAt_const_mul r)).deriv
  refine ⟨χ, hχ, hχS, fun x => hψRange (r * x), ?_, ?_⟩
  · intro x hx
    have hp : r * x ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hr.le hx.1, by
      dsimp only [r]
      linarith [hx.2]⟩
    exact ⟨(hψPlateau (r * x) hp).1, by rw [hD, (hψPlateau (r * x) hp).2, zero_mul]⟩
  · intro x
    rw [hD, abs_mul, abs_of_pos hr]
    exact (mul_le_mul_of_nonneg_right (hψD (r * x)) hr.le).trans (by norm_num [r])

/-- Smooth compactly supported tests approach the value five halves for the
four point evaluations in exercise 35.3. The left and far-right values are
fixed exactly while both constraints hold on the whole real line. -/
theorem exists_smooth_real_flat_test_for_long_atomic_interval {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∀ x, |φ x| ≤ 1) ∧ (∀ x, |deriv φ x| ≤ 1) ∧
      (∀ x ∈ Icc (0 : ℝ) 9, φ x = 1) ∧ φ 20 = -1 ∧
      (5 / 2 : ℝ) - ε ≤ φ 0 + φ 9 - φ (19 / 2) - φ 20 := by
  let δ := min (1 / 20 : ℝ) (ε / 2)
  have hδ : 0 < δ := lt_min (by norm_num) (by linarith)
  have hSmall : 2 * δ < (1 / 2 : ℝ) := by linarith [min_le_left (1 / 20 : ℝ) (ε / 2)]
  have hSecondSmall : 2 * (1 / 4 : ℝ) < 21 / 2 := by norm_num
  let b₁ := rectangle_edge_interior (1 / 2) δ hδ hSmall
  let b₂ := rectangle_edge_interior (21 / 2) (1 / 4) (by norm_num) hSecondSmall
  have hb₁ : ContDiff ℝ ∞ (⇑b₁) := b₁.contDiff
  have hb₂ : ContDiff ℝ ∞ (⇑b₂) := b₂.contDiff
  let A := ∫ t in (0 : ℝ)..(1 / 2), b₁ t
  let B := ∫ t in (0 : ℝ)..(21 / 2), b₂ t
  have hALower : (1 / 2 : ℝ) - 2 * δ ≤ A := by
    dsimp only [A]
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), integral_Ioc_eq_integral_Ioo]
    exact rectangle_edge_interior_integral_lower hδ hSmall
  have hAUpper : A ≤ 1 / 2 := calc
    A ≤ ∫ _ : ℝ in (0 : ℝ)..(1 / 2), (1 : ℝ) :=
      intervalIntegral.integral_mono_on (by norm_num) (hb₁.continuous.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) (fun _ _ => b₁.le_one)
    _ = 1 / 2 := by simp
  have hBLower : (21 / 2 : ℝ) - 2 * (1 / 4) ≤ B := by
    dsimp only [B]
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 21 / 2), integral_Ioc_eq_integral_Ioo]
    exact rectangle_edge_interior_integral_lower (by norm_num) hSecondSmall
  have hB : 0 < B := by linarith
  let c := (2 - A) / B
  have hc : 0 ≤ c := div_nonneg (by linarith) hB.le
  have hcOne : c ≤ 1 := (div_le_one hB).mpr (by linarith)
  have hcMass : c * B = 2 - A := div_mul_cancel₀ _ hB.ne'
  let g (x : ℝ) := b₁ (x - 9) + c * b₂ (x - 19 / 2)
  have hShift₁ : ContDiff ℝ ∞ (fun x : ℝ => x - 9) := contDiff_id.sub contDiff_const
  have hShift₂ : ContDiff ℝ ∞ (fun x : ℝ => x - 19 / 2) := contDiff_id.sub contDiff_const
  have hg : ContDiff ℝ ∞ g := (hb₁.comp hShift₁).add (contDiff_const.mul (hb₂.comp hShift₂))
  have hCont := hg.continuous
  have hZero₁ (x : ℝ) (hx : x ≤ 9 ∨ 19 / 2 ≤ x) : b₁ (x - 9) = 0 := by
    apply long_atomic_bump_zero hδ hSmall
    rcases hx with hx | hx
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hZero₂ (x : ℝ) (hx : x ≤ 19 / 2 ∨ 20 ≤ x) : b₂ (x - 19 / 2) = 0 := by
    apply long_atomic_bump_zero (by norm_num) hSecondSmall
    rcases hx with hx | hx
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hRange (x : ℝ) : 0 ≤ g x ∧ g x ≤ 1 := by
    change 0 ≤ b₁ (x - 9) + c * b₂ (x - 19 / 2) ∧ b₁ (x - 9) + c * b₂ (x - 19 / 2) ≤ 1
    rcases le_or_gt x (19 / 2) with hx | hx
    · rw [hZero₂ x (Or.inl hx), mul_zero, add_zero]
      exact ⟨b₁.nonneg' _, b₁.le_one⟩
    · rw [hZero₁ x (Or.inr hx.le), zero_add]
      exact ⟨mul_nonneg hc (b₂.nonneg' _),
        (mul_le_mul_of_nonneg_left b₂.le_one hc).trans (by simpa only [mul_one] using hcOne)⟩
  have hOutside (x : ℝ) (hx : x ≤ 9 ∨ 20 ≤ x) : g x = 0 := by
    change b₁ (x - 9) + c * b₂ (x - 19 / 2) = 0
    rcases hx with hx | hx
    · rw [hZero₁ x (Or.inl hx), hZero₂ x (Or.inl (by linarith)), mul_zero, add_zero]
    · rw [hZero₁ x (Or.inr (by linarith)), hZero₂ x (Or.inr hx), mul_zero, add_zero]
  let P (x : ℝ) := ∫ t in (0 : ℝ)..x, g t
  have hP (x : ℝ) : HasDerivAt P (g x) x :=
    (hCont.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hPD : Differentiable ℝ P := fun x => (hP x).differentiableAt
  have hPDeriv : deriv P = g := funext fun x => (hP x).deriv
  have hPSmooth : ContDiff ℝ ∞ P := contDiff_infty_iff_deriv.mpr ⟨hPD, hPDeriv.symm ▸ hg⟩
  have hAdd (a b : ℝ) : P a + (∫ t in a..b, g t) = P b :=
    intervalIntegral.integral_add_adjacent_intervals (hCont.intervalIntegrable 0 a)
      (hCont.intervalIntegrable a b)
  have hPLeft (x : ℝ) (hx : x ≤ 9) : P x = 0 := calc
    P x = ∫ _ : ℝ in (0 : ℝ)..x, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      have hmax : t ≤ max (0 : ℝ) x := ht.2
      exact hOutside t (Or.inl (hmax.trans (max_le (by norm_num) hx)))
    _ = 0 := by simp
  have hPMid : P (19 / 2) = A := by
    have hIntegral : (∫ t in (9 : ℝ)..(19 / 2), g t) = A := calc
      _ = ∫ t in (9 : ℝ)..(19 / 2), b₁ (t - 9) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le (by norm_num : (9 : ℝ) ≤ 19 / 2)] at ht
        change b₁ (t - 9) + c * b₂ (t - 19 / 2) = b₁ (t - 9)
        rw [hZero₂ t (Or.inl ht.2), mul_zero, add_zero]
      _ = A := by
        dsimp only [A]
        rw [intervalIntegral.integral_comp_sub_right]
        norm_num
    simpa only [hPLeft 9 le_rfl, zero_add, hIntegral] using (hAdd 9 (19 / 2)).symm
  have hP20 : P 20 = 2 := by
    have hIntegral : (∫ t in (19 / 2 : ℝ)..20, g t) = c * B := calc
      _ = ∫ t in (19 / 2 : ℝ)..20, c * b₂ (t - 19 / 2) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le (by norm_num : (19 / 2 : ℝ) ≤ 20)] at ht
        change b₁ (t - 9) + c * b₂ (t - 19 / 2) = c * b₂ (t - 19 / 2)
        rw [hZero₁ t (Or.inr ht.1), zero_add]
      _ = c * B := by
        dsimp only [B]
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right]
        norm_num
    linarith only [hPMid, hIntegral, hcMass, hAdd (19 / 2) 20]
  have hPAbove (x : ℝ) (hx : 20 ≤ x) : P x = 2 := by
    have hz : (∫ t in (20 : ℝ)..x, g t) = 0 := calc
      _ = ∫ _ : ℝ in (20 : ℝ)..x, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hx] at ht
        exact hOutside t (Or.inr ht.1)
      _ = 0 := by simp
    simpa only [hP20, hz, add_zero] using (hAdd 20 x).symm
  have hMono : Monotone P := monotone_of_deriv_nonneg hPD
    (fun x => by rw [hPDeriv]; exact (hRange x).1)
  have hPRange (x : ℝ) : 0 ≤ P x ∧ P x ≤ 2 := by
    constructor
    · rcases le_or_gt x 9 with hx | hx
      · rw [hPLeft x hx]
      · simpa only [hPLeft 9 le_rfl] using hMono hx.le
    · rcases le_or_gt x 20 with hx | hx
      · simpa only [hP20] using hMono hx
      · rw [hPAbove x hx.le]
  let q (x : ℝ) := 1 - P x
  have hq : ContDiff ℝ ∞ q := contDiff_const.sub hPSmooth
  have hqBound (x : ℝ) : |q x| ≤ 1 := by
    apply abs_le.mpr
    change -(1 : ℝ) ≤ 1 - P x ∧ 1 - P x ≤ 1
    exact ⟨by linarith [(hPRange x).2], by linarith [(hPRange x).1]⟩
  obtain ⟨χ, hχ, hχS, hχRange, hχOne, hχD⟩ := exists_long_atomic_cutoff
  let φ (x : ℝ) := χ x * q x
  have hφLeft (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 9) : φ x = 1 := by
    have hp := (hχOne x ⟨hx.1, by linarith [hx.2]⟩).1
    change χ x * (1 - P x) = 1
    rw [hp, hPLeft x hx.2, sub_zero, one_mul]
  have hφ20 : φ 20 = -1 := by
    have hp := (hχOne 20 ⟨by norm_num, le_rfl⟩).1
    change χ 20 * (1 - P 20) = -1
    rw [hp, hP20]
    norm_num
  refine ⟨φ, hχ.mul hq, hχS.mul_right, ?_, ?_, hφLeft, hφ20, ?_⟩
  · intro x
    change |χ x * q x| ≤ 1
    rw [abs_mul, abs_of_nonneg (hχRange x).1]
    exact (mul_le_mul_of_nonneg_left (hqBound x) (hχRange x).1).trans
      (by simpa only [mul_one] using (hχRange x).2)
  · intro x
    have hqd : HasDerivAt q (-g x) x := by
      simpa only [zero_sub] using (hasDerivAt_const x (1 : ℝ)).sub (hP x)
    have hD : deriv φ x = deriv χ x * q x + χ x * (-g x) :=
      (((hχ.differentiable (by simp)) x).hasDerivAt.mul hqd).deriv
    rw [hD]
    by_cases hx : x ∈ Icc (0 : ℝ) 20
    · rw [(hχOne x hx).1, (hχOne x hx).2, zero_mul, zero_add, one_mul,
        abs_neg, abs_of_nonneg (hRange x).1]
      exact (hRange x).2
    · have hz : g x = 0 := by
        apply hOutside
        by_cases h0 : x ≤ 0
        · exact Or.inl (by linarith)
        · exact Or.inr (le_of_lt (lt_of_not_ge fun h => hx ⟨le_of_not_ge h0, h⟩))
      rw [hz, neg_zero, mul_zero, add_zero, abs_mul]
      exact (mul_le_mul_of_nonneg_left (hqBound x) (abs_nonneg _)).trans
        (by simpa only [mul_one] using hχD x)
  · have hMid : φ (19 / 2) = 1 - A := by
      have hp := (hχOne (19 / 2) ⟨by norm_num, by norm_num⟩).1
      change χ (19 / 2) * (1 - P (19 / 2)) = 1 - A
      rw [hp, hPMid, one_mul]
    rw [hφLeft 0 ⟨le_rfl, by norm_num⟩, hφLeft 9 ⟨by norm_num, le_rfl⟩, hMid, hφ20]
    linarith only [hALower, min_le_right (1 / 20 : ℝ) (ε / 2)]

end MathLibrary.GeometricMeasureTheory
