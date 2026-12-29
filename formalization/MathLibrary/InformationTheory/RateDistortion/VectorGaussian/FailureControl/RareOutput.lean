import MathLibrary.InformationTheory.RateDistortion.VectorGaussian.FailureControl.FailureBound
import Mathlib.Probability.CDF

/-!
# A rare output with a nonvanishing loss contribution
-/

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set Function

namespace MathLibrary.InformationTheory.RateDistortion.VectorGaussian

noncomputable section

theorem continuous_cdf_of_noAtoms (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ] :
    Continuous (cdf μ) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  apply ((cdf μ).mono.continuousAt_iff_leftLim_eq_rightLim).mpr
  rw [(cdf μ).rightLim_eq]
  have h := (cdf μ).measure_singleton x
  rw [measure_cdf, measure_singleton] at h
  have hl := ENNReal.ofReal_eq_zero.mp h.symm
  exact (((cdf μ).mono.leftLim_le (le_refl x)).antisymm (by linarith only [hl]))

private theorem gaussian_median_zero : cdf (gaussianReal 0 1) 0 = 1/2 := by
  let μ := gaussianReal 0 1
  letI : NoAtoms μ := noAtoms_gaussianReal one_ne_zero
  have hneg : μ.map (fun x => -x) = μ := by
    simpa only [neg_zero] using (gaussianReal_map_neg (μ := 0) (v := 1))
  have hpre : (fun x : ℝ => -x) ⁻¹' Ioi (0:ℝ) = Iio 0 := by
    ext x
    simp
  have hsym : μ (Iio 0) = μ (Ioi 0) := by
    rw [← hpre, ← Measure.map_apply measurable_neg measurableSet_Ioi, hneg]
  have hI : μ (Iic 0) = μ (Iio 0) := by
    have hs : Iio (0:ℝ) ∪ {0} = Iic 0 := by
      ext x
      change (x < 0 ∨ x = 0) ↔ x ≤ 0
      constructor
      · rintro (h|h)
        · exact h.le
        · exact h.le
      · exact lt_or_eq_of_le
    have hd : Disjoint (Iio (0:ℝ)) {(0:ℝ)} := by
      refine disjoint_left.mpr ?_
      intro x hx hy
      exact (mem_Iio.mp hx).ne (mem_singleton_iff.mp hy)
    rw [← hs, measure_union hd (measurableSet_singleton _), measure_singleton, add_zero]
  have hsum := measureReal_add_measureReal_compl (μ := μ) (s := Iic (0:ℝ)) measurableSet_Iic
  rw [compl_Iic, probReal_univ] at hsum
  rw [cdf_eq_real]
  change μ.real (Iic 0) = 1/2
  have hreal : μ.real (Iic 0) = μ.real (Ioi 0) := congrArg ENNReal.toReal (hI.trans hsym)
  linarith only [hsum,hreal]

theorem gaussian_upperTail_threshold {n : ℕ} (hn : 2 ≤ n) :
    ∃ u : ℝ, 0 ≤ u ∧ (gaussianReal 0 1).real (Ioi u) = 1/(n:ℝ) := by
  let μ := gaussianReal 0 1
  letI : NoAtoms μ := noAtoms_gaussianReal one_ne_zero
  have hn' : (2:ℝ) ≤ n := Nat.cast_le.mpr hn
  have hpos : (0:ℝ) < n := lt_of_lt_of_le (by norm_num) hn'
  have hup : (1:ℝ)-1/n < 1 := by
    have : 0 < (1:ℝ)/n := by positivity
    linarith
  have hstart : cdf μ 0 ≤ (1:ℝ)-1/n := by
    have hle := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 1 by norm_num) (by norm_num : (0:ℝ)<2) hn'
    change cdf (gaussianReal 0 1) 0 ≤ _
    rw [gaussian_median_zero]
    linarith only [hle]
  have hlarge := (tendsto_cdf_atTop μ).eventually (lt_mem_nhds hup)
  obtain ⟨b,hb,hb'⟩ := ((eventually_ge_atTop (0:ℝ)).and hlarge).exists
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc hb (continuous_cdf_of_noAtoms μ).continuousOn
    (show (1:ℝ)-1/n ∈ Icc (cdf μ 0) (cdf μ b) from ⟨hstart,hb'.le⟩)
  refine ⟨u,hu.1,?_⟩
  change μ.real (Ioi u) = _
  rw [← (show (Iic u)ᶜ = Ioi u from compl_Iic), probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real, he]
  ring

def rareGaussianOutput (n : ℕ) (u x : ℝ) : ℝ :=
  if u < x then -Real.sqrt (n:ℝ) else 0

theorem rareGaussianOutput_measurable (n : ℕ) (u : ℝ) : Measurable (rareGaussianOutput n u) := by
  classical
  exact Measurable.piecewise (s := Ioi u) measurableSet_Ioi measurable_const measurable_const

theorem rareGaussianOutput_event {n : ℕ} (hn : 0 < n) (u : ℝ) :
    {x | rareGaussianOutput n u x ≠ 0} = Ioi u := by
  have hs := (Real.sqrt_pos.mpr (show (0:ℝ) < n from Nat.cast_pos.mpr hn)).ne'
  ext x
  by_cases hx : u < x <;> simp [rareGaussianOutput,hx,hs]

theorem rareGaussianOutput_added_loss (n : ℕ) (u : ℝ) :
    (fun x => (x-rareGaussianOutput n u x)^2 - x^2) =
      (Ioi u).indicator (fun x => (n:ℝ)+2*Real.sqrt (n:ℝ)*x) := by
  funext x
  by_cases hx : u < x
  · rw [rareGaussianOutput, if_pos hx, indicator_of_mem (show x ∈ Ioi u from hx)]
    nlinarith only [Real.sq_sqrt (Nat.cast_nonneg n)]
  · rw [rareGaussianOutput, if_neg hx, indicator_of_notMem (show x ∉ Ioi u from hx), sub_zero, sub_self]

/-- Math Workspace anchor: #h-8b1260b9949d6627

For each n at least two, the exact Gaussian upper tail of mass 1/n can be
assigned an output of size sqrt(n) in the opposite direction. The added
expected squared loss remains at least one. -/
theorem rareGaussianOutput_expected_loss {n : ℕ} (hn : 2 ≤ n) :
    ∃ u : ℝ, 0 ≤ u ∧ Measurable (rareGaussianOutput n u) ∧
      (gaussianReal 0 1).real {x | rareGaussianOutput n u x ≠ 0} = 1/(n:ℝ) ∧
      1 ≤ ∫ x, (x-rareGaussianOutput n u x)^2 - x^2 ∂gaussianReal 0 1 := by
  obtain ⟨u,hu,hm⟩ := gaussian_upperTail_threshold hn
  have hn' : 0 < n := lt_of_lt_of_le (by decide) hn
  have hnr : (0:ℝ) < n := Nat.cast_pos.mpr hn'
  refine ⟨u,hu,rareGaussianOutput_measurable n u, ?_, ?_⟩
  · rw [rareGaussianOutput_event hn', hm]
  · rw [rareGaussianOutput_added_loss n u, integral_indicator measurableSet_Ioi]
    have hX : Integrable (fun x : ℝ => x) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal 1).integrable (by norm_num)
    have hi : Integrable (fun x : ℝ => (n:ℝ)+2*Real.sqrt (n:ℝ)*x) (gaussianReal 0 1) :=
      (integrable_const _).add (hX.const_mul _)
    have hmono := setIntegral_mono_on (integrable_const (n:ℝ)).integrableOn hi.integrableOn
      measurableSet_Ioi (fun x hx =>
        le_add_of_nonneg_right (mul_nonneg (by positivity) (hu.trans (le_of_lt hx))))
    rw [setIntegral_const, smul_eq_mul, hm, one_div, inv_mul_cancel₀ hnr.ne'] at hmono
    exact hmono

end

end MathLibrary.InformationTheory.RateDistortion.VectorGaussian
