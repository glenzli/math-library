import MathLibrary.GeometricMeasureTheory.AtomicFlatUnitSegment.RealCurrentFlatTest
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Smooth separation of the two intervals in exercise 35.2 -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff ENat Topology

namespace MathLibrary.GeometricMeasureTheory

private theorem exists_separated_normalized_transition {K : ℝ} (hK : 1 < K) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧
      (∀ x ≤ 0, F x = 0) ∧ (∀ x ≥ 1, F x = 1) ∧
      (∀ x, 0 ≤ F x ∧ F x ≤ 1) ∧ (∀ x, |deriv F x| ≤ K) ∧
      (∀ x : ℝ, x ≤ 0 ∨ 1 ≤ x → deriv F x = 0) := by
  have hKPos : 0 < K := zero_lt_one.trans hK
  have hInvLt : 1 / K < 1 := (div_lt_one hKPos).mpr hK
  let δ := min (1 / 4 : ℝ) ((1 - 1 / K) / 4)
  have hδ : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδSmall : 2 * δ < 1 := by linarith [min_le_left (1 / 4 : ℝ) ((1 - 1 / K) / 4)]
  let g := rectangle_edge_interior 1 δ hδ hδSmall
  have hg : ContDiff ℝ ∞ (⇑g) := g.contDiff
  have hCont := hg.continuous
  let P (x : ℝ) := ∫ t in (0 : ℝ)..x, g t
  let I := P 1
  have hLower : 1 - 2 * δ ≤ I := by
    change 1 - 2 * δ ≤ ∫ t in (0 : ℝ)..1, g t
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    exact rectangle_edge_interior_integral_lower hδ hδSmall
  have hMass : 1 / K < I := by
    have hδBound : δ ≤ (1 - 1 / K) / 4 := min_le_right _ _
    linarith only [hInvLt, hLower, hδBound]
  have hI : 0 < I := (div_pos one_pos hKPos).trans hMass
  have hInvBound : 1 / I ≤ K := by
    apply (div_le_iff₀ hI).mpr
    simpa only [mul_comm] using (div_le_iff₀ hKPos).mp hMass.le
  have hP (x : ℝ) : HasDerivAt P (g x) x :=
    (hCont.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hPD : Differentiable ℝ P := fun x => (hP x).differentiableAt
  have hPEq : deriv P = ⇑g := funext fun x => (hP x).deriv
  have hPSmooth : ContDiff ℝ ∞ P :=
    contDiff_infty_iff_deriv.mpr ⟨hPD, hPEq.symm ▸ hg⟩
  have hZero (x : ℝ) (hx : x ≤ 0 ∨ 1 ≤ x) : g x = 0 := by
    apply g.zero_of_le_dist
    change (1 : ℝ) / 2 - δ / 2 ≤ dist x (1 / 2)
    rw [Real.dist_eq]
    rcases hx with hx | hx
    · exact (show (1 : ℝ) / 2 - δ / 2 ≤ -(x - 1 / 2) by linarith).trans (neg_le_abs _)
    · exact (show (1 : ℝ) / 2 - δ / 2 ≤ x - 1 / 2 by linarith).trans (le_abs_self _)
  have hLeft (x : ℝ) (hx : x ≤ 0) : P x = 0 := calc
    P x = ∫ _ : ℝ in (0 : ℝ)..x, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_ge hx] at ht
      exact hZero t (Or.inl ht.2)
    _ = 0 := by simp
  have hRight (x : ℝ) (hx : 1 ≤ x) : P x = I := by
    have hz : (∫ t in (1 : ℝ)..x, g t) = 0 := calc
      _ = ∫ _ : ℝ in (1 : ℝ)..x, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hx] at ht
        exact hZero t (Or.inr ht.1)
      _ = 0 := by simp
    have hAdd : I + (∫ t in (1 : ℝ)..x, g t) = P x :=
      intervalIntegral.integral_add_adjacent_intervals (hCont.intervalIntegrable 0 1)
        (hCont.intervalIntegrable 1 x)
    simpa only [hz, add_zero] using hAdd.symm
  have hMono : Monotone P := monotone_of_deriv_nonneg hPD (hPEq.symm ▸ g.nonneg')
  have hRange (x : ℝ) : 0 ≤ P x ∧ P x ≤ I := by
    constructor
    · rcases le_or_gt x 0 with hx | hx
      · rw [hLeft x hx]
      · simpa only [hLeft 0 le_rfl] using hMono hx.le
    · rcases le_or_gt x 1 with hx | hx
      · exact hMono hx
      · rw [hRight x hx.le]
  let F (x : ℝ) := P x / I
  have hF (x : ℝ) : HasDerivAt F (g x / I) x := (hP x).div_const I
  refine ⟨F, hPSmooth.div_const I, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    change P x / I = 0
    rw [hLeft x hx, zero_div]
  · intro x hx
    change P x / I = 1
    rw [hRight x hx, div_self hI.ne']
  · intro x
    exact ⟨div_nonneg (hRange x).1 hI.le, (div_le_one hI).mpr (hRange x).2⟩
  · intro x
    rw [(hF x).deriv, abs_of_nonneg (div_nonneg (g.nonneg' x) hI.le)]
    exact (div_le_div_of_nonneg_right g.le_one hI.le).trans hInvBound
  · intro x hx
    rw [(hF x).deriv, hZero x hx, zero_div]

private theorem exists_separated_wide_cutoff {L scale : ℝ} (hL : 1 ≤ L) (hscale : 0 < scale) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x ∈ Icc (0 : ℝ) L, χ x = 1 ∧ deriv χ x = 0) ∧
      (∀ x, |deriv χ x| ≤ scale) := by
  obtain ⟨ψ, hψ, hψS, hψR, hψOne, hψD⟩ := exists_smooth_real_cutoff_zero_one hscale
  have hLPos : 0 < L := zero_lt_one.trans_le hL
  let r : ℝ := 1 / L
  have hr : 0 < r := div_pos one_pos hLPos
  have hrOne : r ≤ 1 := (div_le_one hLPos).mpr hL
  let χ (x : ℝ) := ψ (r * x)
  have hχ : ContDiff ℝ ∞ χ := by
    have hC : ContDiff ℝ ∞ (fun _ : ℝ => r) := contDiff_const
    have hId : ContDiff ℝ ∞ (fun x : ℝ => x) := contDiff_id
    exact hψ.comp (hC.mul hId)
  have hχS : HasCompactSupport χ := by
    change HasCompactSupport (fun x : ℝ => ψ (r • x))
    exact hψS.comp_smul hr.ne'
  have hD (x : ℝ) : deriv χ x = deriv ψ (r * x) * r :=
    (((hψ.differentiable (by simp)) (r * x)).hasDerivAt.comp x (hasDerivAt_const_mul r)).deriv
  refine ⟨χ, hχ, hχS, fun x => hψR (r * x), ?_, ?_⟩
  · intro x hx
    have hp : r * x ∈ Icc (0 : ℝ) 1 := by
      refine ⟨mul_nonneg hr.le hx.1, ?_⟩
      have hrEq : r * x = x / L := by simp [r, div_eq_mul_inv, mul_comm]
      rw [hrEq]
      exact (div_le_one hLPos).mpr hx.2
    exact ⟨(hψOne (r * x) hp).1, by rw [hD, (hψOne (r * x) hp).2, zero_mul]⟩
  · intro x
    rw [hD, abs_mul, abs_of_pos hr]
    calc
      |deriv ψ (r * x)| * r ≤ |deriv ψ (r * x)| * 1 :=
        mul_le_mul_of_nonneg_left hrOne (abs_nonneg _)
      _ ≤ scale := by simpa only [mul_one] using hψD (r * x)

/-- A smooth compactly supported test separates the intervals in exercise 35.2
at every scale with a strictly sufficient gap. Both plateau values hold
exactly, including the endpoints. -/
theorem exists_smooth_real_flat_test_for_separated_intervals {a scale : ℝ}
    (hscale : 0 < scale) (hSep : 1 + 2 / scale < a) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∀ x, |φ x| ≤ 1) ∧ (∀ x, |deriv φ x| ≤ scale) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, φ x = 1) ∧
      (∀ x ∈ Icc a (a + 1), φ x = -1) := by
  let gap := a - 1
  have hGapSep : 2 / scale < gap := by dsimp only [gap]; linarith
  have hGap : 0 < gap := (div_pos (by norm_num) hscale).trans hGapSep
  have hGapBound : 2 < scale * gap := by
    simpa only [mul_comm] using (div_lt_iff₀ hscale).mp hGapSep
  let K := scale * gap / 2
  have hK : 1 < K := by dsimp only [K]; linarith
  obtain ⟨F, hF, hFLeft, hFRight, hFRange, hFDeriv, hFZero⟩ := exists_separated_normalized_transition hK
  let u (x : ℝ) := (x - 1) / gap
  let q (x : ℝ) := 1 - 2 * F (u x)
  have hU : ContDiff ℝ ∞ u := (contDiff_id.sub contDiff_const).div_const gap
  have hq : ContDiff ℝ ∞ q := contDiff_const.sub (contDiff_const.mul (hF.comp hU))
  have hqBound (x : ℝ) : |q x| ≤ 1 := by
    apply abs_le.mpr
    change -(1 : ℝ) ≤ 1 - 2 * F (u x) ∧ 1 - 2 * F (u x) ≤ 1
    exact ⟨by linarith [(hFRange (u x)).2], by linarith [(hFRange (u x)).1]⟩
  have hqD (x : ℝ) : deriv q x = -(2 * (deriv F (u x) * (1 / gap))) := by
    have hu : HasDerivAt u (1 / gap) x := ((hasDerivAt_id' x).sub_const 1).div_const gap
    have hFu := ((hF.differentiable (by simp)) (u x)).hasDerivAt.comp x hu
    simpa only [zero_sub] using ((hasDerivAt_const x (1 : ℝ)).sub (hFu.const_mul 2)).deriv
  have hqDRange (x : ℝ) : |deriv q x| ≤ scale := by
    rw [hqD, abs_neg, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_pos (div_pos one_pos hGap)]
    calc
      2 * (|deriv F (u x)| * (1 / gap)) ≤ 2 * (K * (1 / gap)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hFDeriv (u x)) (by positivity))
          (by norm_num)
      _ = scale := by
        dsimp only [K]
        field_simp [hGap.ne']
  have hLeft (x : ℝ) (hx : x ≤ 1) : u x ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hGap.le
  have hRight (x : ℝ) (hx : a ≤ x) : 1 ≤ u x := by
    apply (le_div_iff₀ hGap).mpr
    dsimp only [gap]
    linarith
  have ha : 1 ≤ a := by dsimp only [gap] at hGap; linarith
  obtain ⟨χ, hχ, hχS, hχR, hχOne, hχD⟩ :=
    exists_separated_wide_cutoff (L := a + 1) (by linarith) hscale
  let φ (x : ℝ) := χ x * q x
  refine ⟨φ, hχ.mul hq, hχS.mul_right, ?_, ?_, ?_, ?_⟩
  · intro x
    change |χ x * q x| ≤ 1
    rw [abs_mul, abs_of_nonneg (hχR x).1]
    exact (mul_le_mul_of_nonneg_left (hqBound x) (hχR x).1).trans
      (by simpa only [mul_one] using (hχR x).2)
  · intro x
    have hφD : deriv φ x = deriv χ x * q x + χ x * deriv q x :=
      (((hχ.differentiable (by simp)) x).hasDerivAt.mul
        ((hq.differentiable (by simp)) x).hasDerivAt).deriv
    rw [hφD]
    by_cases hx : x ∈ Icc (0 : ℝ) (a + 1)
    · rw [(hχOne x hx).1, (hχOne x hx).2, zero_mul, zero_add, one_mul]
      exact hqDRange x
    · have hStat : deriv F (u x) = 0 := by
        apply hFZero
        by_cases hx₀ : x ≤ 0
        · exact Or.inl (hLeft x (by linarith))
        · have hxA : a + 1 < x := lt_of_not_ge fun h => hx ⟨le_of_not_ge hx₀, h⟩
          exact Or.inr (hRight x (by linarith))
      have hqZero : deriv q x = 0 := by rw [hqD, hStat, zero_mul, mul_zero, neg_zero]
      rw [hqZero, mul_zero, add_zero, abs_mul]
      exact (mul_le_mul_of_nonneg_left (hqBound x) (abs_nonneg _)).trans
        (by simpa only [mul_one] using hχD x)
  · intro x hx
    have hχx := (hχOne x ⟨hx.1, by linarith [hx.2]⟩).1
    change χ x * (1 - 2 * F (u x)) = 1
    rw [hχx, hFLeft (u x) (hLeft x hx.2)]
    norm_num
  · intro x hx
    have hχx := (hχOne x ⟨by linarith [hx.1], hx.2⟩).1
    change χ x * (1 - 2 * F (u x)) = -1
    rw [hχx, hFRight (u x) (hRight x hx.1)]
    norm_num

end MathLibrary.GeometricMeasureTheory
