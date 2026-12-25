import MathLibrary.Analysis.UniformImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# A conditionally convergent logarithmically weighted sine integral

The cutoff and the tail bound refer to the Darboux integral on real closed
intervals. The same cutoff definition is used for absolute convergence.
-/

open Filter MeasureTheory Set
open scoped Interval Topology

namespace MathLibrary.Analysis

open Darboux (orientedIntegral orientedIntegral_eq_intervalIntegral_of_continuousOn)

/-- The integrand of the logarithmically weighted sine exercise on `[2,∞)`. -/
noncomputable def sineOverXLog (x : ℝ) : ℝ :=
  Real.sin x / (x * Real.log x)

private noncomputable def logarithmicWeight (x : ℝ) : ℝ :=
  (x * Real.log x)⁻¹

private theorem log_pos_of_two_le {x : ℝ} (hx : 2 ≤ x) : 0 < Real.log x :=
  Real.log_pos (one_lt_two.trans_le hx)

private theorem logarithmicWeight_den_pos {x : ℝ} (hx : 2 ≤ x) :
    0 < x * Real.log x :=
  mul_pos (zero_lt_two.trans_le hx) (log_pos_of_two_le hx)

private theorem logarithmicWeight_nonneg (x : ℝ) (hx : 2 ≤ x) : 0 ≤ logarithmicWeight x :=
  inv_nonneg.mpr (logarithmicWeight_den_pos hx).le

private theorem logarithmicWeight_contDiff :
    ContDiffOn ℝ 1 logarithmicWeight (Ici 2) := by
  have hlog : ContDiffOn ℝ 1 Real.log (Ici 2) := Real.contDiffOn_log.mono fun _ hx =>
    (zero_lt_two.trans_le hx).ne'
  exact (contDiff_id.contDiffOn.mul hlog).inv fun _ hx => (logarithmicWeight_den_pos hx).ne'

private theorem logarithmicWeight_antitone : AntitoneOn logarithmicWeight (Ici 2) := by
  intro x hx y hy hxy
  exact inv_anti₀ (logarithmicWeight_den_pos hx) (mul_le_mul hxy
    (Real.log_le_log (zero_lt_two.trans_le hx) hxy) (log_pos_of_two_le hx).le
    (zero_lt_two.trans_le hy).le)

private theorem logarithmicWeight_tendsto_zero :
    Tendsto logarithmicWeight atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_id.atTop_mul_atTop₀ Real.tendsto_log_atTop)

private theorem sineOverXLog_mul_weight :
    (fun x => logarithmicWeight x * Real.sin x) = sineOverXLog := by
  funext x
  rw [sineOverXLog, div_eq_mul_inv, logarithmicWeight, mul_comm]

private theorem sineOverXLog_continuousOn : ContinuousOn sineOverXLog (Ici 2) := by
  rw [← sineOverXLog_mul_weight]
  exact logarithmicWeight_contDiff.continuousOn.mul Real.continuous_sin.continuousOn

/-- The prescribed tail constant controls both finite tails and the
difference between the improper value and its cutoff at any `A ≥ 2`. -/
theorem sine_over_x_log_dirichlet_tail :
    (∀ A ≥ (2 : ℝ), ∀ B ≥ A, |orientedIntegral sineOverXLog A B| ≤ 2 / (A * Real.log A)) ∧
      ∃ L, HasTailImproperIntegral sineOverXLog 2 L ∧
        ∀ A ≥ (2 : ℝ), |L - orientedIntegral sineOverXLog 2 A| ≤ 2 / (A * Real.log A) := by
  let H (x : ℝ) := -Real.cos x
  have hH (x : ℝ) : HasDerivAt H (Real.sin x) x := by
    simpa only [H, neg_neg] using (Real.hasDerivAt_cos x).neg
  have hBound (x : ℝ) : |H x| ≤ 1 := by simpa only [H, abs_neg] using Real.abs_cos_le_one x
  obtain ⟨htail, L, hL⟩ := darboux_oscillatory_improper_tail Real.continuous_sin.continuousOn
    (fun x _ => (hH x).hasDerivWithinAt) (fun x _ => hBound x)
    logarithmicWeight_contDiff logarithmicWeight_antitone logarithmicWeight_nonneg
    logarithmicWeight_tendsto_zero
  rw [sineOverXLog_mul_weight] at htail hL
  have htail' (A : ℝ) (hA : 2 ≤ A) (B : ℝ) (hB : A ≤ B) :
      |orientedIntegral sineOverXLog A B| ≤ 2 / (A * Real.log A) := by
    simpa only [logarithmicWeight, mul_one, div_eq_mul_inv] using htail A hA B hB
  refine ⟨htail', L, hL, fun A hA => ?_⟩
  apply le_of_tendsto (hL.2.sub_const (orientedIntegral sineOverXLog 2 A)).abs
  filter_upwards [eventually_ge_atTop (max A 3)] with B hB
  have hAB : A ≤ B := (le_max_left A 3).trans hB
  have h2B : (2 : ℝ) < B := (by norm_num : (2 : ℝ) < 3).trans_le ((le_max_right A 3).trans hB)
  have hadd := Darboux.orientedIntegral_add (hL.1 B h2B)
    ⟨le_rfl, h2B.le⟩ ⟨hA, hAB⟩ ⟨h2B.le, le_rfl⟩
  have heq : orientedIntegral sineOverXLog 2 B - orientedIntegral sineOverXLog 2 A =
      orientedIntegral sineOverXLog A B := by linarith
  simpa only [heq] using htail' A hA B hAB


/-- The Darboux integral of the positive logarithmic weight has its usual
double-logarithm value at every cutoff. -/
theorem darboux_logarithmic_weight_cutoff {R : ℝ} (hR : 2 ≤ R) :
    orientedIntegral (fun x : ℝ => 1 / (x * Real.log x)) 2 R =
      Real.log (Real.log R) - Real.log (Real.log 2) := by
  have hs : uIcc (2 : ℝ) R ⊆ Ici 2 := by
    rw [uIcc_of_le hR]
    exact fun _ hx => hx.1
  have hlog : ContinuousOn Real.log (uIcc (2 : ℝ) R) :=
    continuousOn_id.log fun x hx => (zero_lt_two.trans_le (hs hx)).ne'
  have hC : ContinuousOn (fun x : ℝ => Real.log (Real.log x)) (uIcc 2 R) :=
    hlog.log fun x hx => (log_pos_of_two_le (hs hx)).ne'
  have hD (x : ℝ) (hx : x ∈ uIoo (2 : ℝ) R) :
      HasDerivAt (fun y : ℝ => Real.log (Real.log y)) (logarithmicWeight x) x := by
    have hx2 := hs (uIoo_subset_uIcc_self hx)
    simpa only [logarithmicWeight, div_eq_mul_inv, mul_inv] using
      (Real.hasDerivAt_log (zero_lt_two.trans_le hx2).ne').log (log_pos_of_two_le hx2).ne'
  simpa only [one_div, logarithmicWeight] using
    (Darboux.orientedIntegral_eq_sub_of_continuousOn
      (logarithmicWeight_contDiff.continuousOn.mono hs) hC hD).2

private theorem logarithmic_weighted_cosine_converges :
    ∃ L, HasTailImproperIntegral (fun x => logarithmicWeight x * Real.cos (2 * x)) 2 L := by
  let H (x : ℝ) := Real.sin (2 * x) / 2
  have hH (x : ℝ) : HasDerivAt H (Real.cos (2 * x)) x := by
    have h := (Real.hasDerivAt_sin (2 * x)).comp x ((hasDerivAt_id' x).const_mul (2 : ℝ))
    convert h.div_const 2 using 1
    simp
  have hBound (x : ℝ) : |H x| ≤ 1 / 2 := by
    dsimp only [H]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by norm_num)
  exact (darboux_oscillatory_improper_tail (by fun_prop)
    (fun x _ => (hH x).hasDerivWithinAt) (fun x _ => hBound x)
    logarithmicWeight_contDiff logarithmicWeight_antitone logarithmicWeight_nonneg
    logarithmicWeight_tendsto_zero).2

/-- Its absolute-value Darboux cutoffs diverge to positive infinity. The
comparison with sine squared isolates a divergent positive weight and a
convergent oscillatory correction. -/
theorem sine_over_x_log_abs_cutoffs_tendsto_atTop :
    Tendsto (fun R => orientedIntegral (fun x => |sineOverXLog x|) 2 R) atTop atTop := by
  let v (x : ℝ) := logarithmicWeight x * Real.cos (2 * x)
  let s (x : ℝ) := logarithmicWeight x * Real.sin x ^ 2
  have hwC : ContinuousOn logarithmicWeight (Ici 2) := logarithmicWeight_contDiff.continuousOn
  have hCv : ContinuousOn v (Ici 2) := hwC.mul (by fun_prop)
  have hCs : ContinuousOn s (Ici 2) := hwC.mul (by fun_prop)
  have hCa := sineOverXLog_continuousOn.abs
  have heq (x : ℝ) : s x = (logarithmicWeight x - v x) / 2 := by
    dsimp only [s, v]
    rw [Real.cos_two_mul_eq_one_sub]
    ring
  have hW : Tendsto (fun R => orientedIntegral logarithmicWeight 2 R) atTop atTop := by
    have hLog : Tendsto (fun R : ℝ => Real.log (Real.log R) - Real.log (Real.log 2)) atTop atTop := by
      simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop
        (-Real.log (Real.log 2)) (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
    refine hLog.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with R hR
    simpa only [logarithmicWeight, one_div] using (darboux_logarithmic_weight_cutoff hR).symm
  obtain ⟨L, hL⟩ := logarithmic_weighted_cosine_converges
  have hV : ∀ᶠ R in atTop, orientedIntegral v 2 R < L + 1 := by
    exact hL.2.eventually (Iio_mem_nhds (lt_add_of_pos_right L zero_lt_one))
  have hCut (R : ℝ) (hR : 2 ≤ R) : orientedIntegral s 2 R =
      (orientedIntegral logarithmicWeight 2 R - orientedIntegral v 2 R) / 2 := by
    have hs : uIcc (2 : ℝ) R ⊆ Ici 2 := by
      rw [uIcc_of_le hR]
      exact fun _ hx => hx.1
    rw [orientedIntegral_eq_intervalIntegral_of_continuousOn (hCs.mono hs),
      orientedIntegral_eq_intervalIntegral_of_continuousOn (hwC.mono hs),
      orientedIntegral_eq_intervalIntegral_of_continuousOn (hCv.mono hs)]
    simp_rw [heq, intervalIntegral.integral_div]
    rw [intervalIntegral.integral_sub (hwC.mono hs).intervalIntegrable (hCv.mono hs).intervalIntegrable]
  have hCompare (R : ℝ) (hR : 2 ≤ R) :
      orientedIntegral s 2 R ≤ orientedIntegral (fun x => |sineOverXLog x|) 2 R := by
    have hs : Icc (2 : ℝ) R ⊆ Ici 2 := fun _ hx => hx.1
    have hIs := Darboux.integrableOn_of_continuousOn hR (hCs.mono hs)
    have hIa := Darboux.integrableOn_of_continuousOn hR (hCa.mono hs)
    apply Darboux.orientedIntegral_mono_on hIs hIa (left_mem_Icc.mpr hR) (right_mem_Icc.mpr hR) hR
    intro x hx
    rw [← sineOverXLog_mul_weight, abs_mul, abs_of_nonneg (logarithmicWeight_nonneg x hx.1)]
    have hsq : Real.sin x ^ 2 ≤ |Real.sin x| := by
      rw [← sq_abs (Real.sin x), pow_two]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
    exact mul_le_mul_of_nonneg_left hsq (logarithmicWeight_nonneg x hx.1)
  refine tendsto_atTop.mpr fun C => ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ), (tendsto_atTop.mp hW) (2 * C + L + 1), hV]
    with R hR hw hv
  linarith [hCompare R hR, hCut R hR]

/-- Conditional convergence in the textbook's Darboux sense, with the
logarithmic cutoff error bound. -/
theorem sine_over_x_log_conditional :
    (∃ L, HasTailImproperIntegral sineOverXLog 2 L ∧
      ∀ A ≥ (2 : ℝ), |L - orientedIntegral sineOverXLog 2 A| ≤ 2 / (A * Real.log A)) ∧
      ¬ ∃ L, HasTailImproperIntegral (fun x => |sineOverXLog x|) 2 L := by
  refine ⟨sine_over_x_log_dirichlet_tail.2, ?_⟩
  rintro ⟨L, hL⟩
  exact not_tendsto_nhds_of_tendsto_atTop sine_over_x_log_abs_cutoffs_tendsto_atTop L hL.2

end MathLibrary.Analysis
