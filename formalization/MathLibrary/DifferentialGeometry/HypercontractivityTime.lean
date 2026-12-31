import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace MathLibrary.DifferentialGeometry.HypercontractivityTime
open MeasureTheory
open scoped ENNReal
noncomputable section

/-- Actual exponent path from (49.11), for the numerical question and
the p0=1 degeneracy. -/
def exponent (K p0 t : ℝ) : ℝ := 1+(p0-1)*Real.exp (2*K*t)
def threshold : ℝ := Real.log 8 / 2

theorem exponent_two (t : ℝ) : exponent 1 2 t=1+Real.exp (2*t) := by
  norm_num [exponent]

theorem threshold_pos : 0<threshold := by
  exact div_pos (Real.log_pos (by norm_num)) (by norm_num)

theorem at_threshold : exponent 1 2 threshold=9 := by
  rw [exponent_two,threshold,show (2:ℝ)*(Real.log 8/2)=Real.log 8 by ring,
    Real.exp_log (by norm_num)]
  norm_num

/-- The exact first time in the given estimate, not an optimality
claim among all heat-semigroup estimates. -/
theorem reaches_nine_iff (t : ℝ) : 9≤exponent 1 2 t ↔ threshold≤t := by
  rw [exponent_two,threshold]
  constructor
  · intro H
    have H' : Real.exp (Real.log 8)≤Real.exp (2*t) := by
      rw [Real.exp_log (by norm_num)]
      linarith
    have := Real.exp_le_exp.mp H'
    linarith
  · intro H
    have H' : Real.exp (Real.log 8)≤Real.exp (2*t) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_log (by norm_num)] at H'
    linarith

theorem exact_time_iff (t : ℝ) : exponent 1 2 t=9 ↔ t=threshold := by
  constructor
  · intro H
    rw [exponent_two] at H
    have H' : Real.exp (2*t)=Real.exp (Real.log 8) := by
      rw [Real.exp_log (by norm_num)]
      linarith
    have := Real.exp_injective H'
    unfold threshold
    linarith
  · rintro rfl
    exact at_threshold

/-- The exponent remains 1 for p0=1, even at arbitrary t and K.
Thus the displayed formula itself cannot yield an exponent >1.
This is not a claim that L¹ heat smoothing is impossible. -/
theorem exponent_one (K t : ℝ) : exponent K 1 t=1 := by
  simp [exponent]

theorem no_p1_gain (K t q : ℝ) (hq : 1<q) : ¬q≤exponent K 1 t := by
  rw [exponent_one]
  exact not_le_of_gt hq

section Probability
variable {X : Type*} [MeasurableSpace X]
variable (μ : Measure X) [IsProbabilityMeasure μ]

/-- Apply the prior textbook estimate (49.11) to the actual measurable
time slices w t = P_t v. Probability-measure Lp monotonicity is a
Mathlib result, not another assumed inequality. The prior estimate is
an explicit input; this exercise does not construct a heat semigroup. -/
theorem actual_norm_bound
    (v : X→ℝ) (w : ℝ→X→ℝ)
    (hhyper : ∀ t≥0,eLpNorm (w t) (ENNReal.ofReal (exponent 1 2 t)) μ≤eLpNorm v 2 μ)
    (hmeas : ∀ t≥0,AEStronglyMeasurable (w t) μ)
    {t : ℝ} (ht : threshold≤t) :
    eLpNorm (w t) 9 μ≤eLpNorm v 2 μ := by
  have ht0 : 0≤t := threshold_pos.le.trans ht
  have hp : (9:ℝ≥0∞)≤ENNReal.ofReal (exponent 1 2 t) := by
    have H := ENNReal.ofReal_le_ofReal ((reaches_nine_iff t).mpr ht)
    simpa using H
  exact (eLpNorm_le_eLpNorm_of_exponent_le hp (hmeas t ht0)).trans (hhyper t ht0)

theorem actual_finite_norm_bound
    (v : X→ℝ) (w : ℝ→X→ℝ)
    (hL2 : MemLp v 2 μ)
    (hhyper : ∀ t≥0,eLpNorm (w t) (ENNReal.ofReal (exponent 1 2 t)) μ≤eLpNorm v 2 μ)
    (hmeas : ∀ t≥0,AEStronglyMeasurable (w t) μ)
    {t : ℝ} (ht : threshold≤t) :
    MemLp (w t) 9 μ ∧ (eLpNorm (w t) 9 μ).toReal≤(eLpNorm v 2 μ).toReal := by
  have H := actual_norm_bound μ v w hhyper hmeas ht
  exact ⟨⟨hmeas t (threshold_pos.le.trans ht),lt_of_le_of_lt H hL2.eLpNorm_lt_top⟩,
    ENNReal.toReal_mono hL2.eLpNorm_lt_top.ne H⟩

/-- Math Workspace anchor: h-431c998aea7672c7
Complete Exercise 49.3 and its answer: exact first exponent-9 time,
all subsequent bounds for genuine Lp norms on a probability space,
and p0=1 impossibility of exponent improvement *from this formula*. -/
theorem original_exercise
    (v : X→ℝ) (w : ℝ→X→ℝ)
    (hL2 : MemLp v 2 μ)
    (hhyper : ∀ t≥0,eLpNorm (w t) (ENNReal.ofReal (exponent 1 2 t)) μ≤eLpNorm v 2 μ)
    (hmeas : ∀ t≥0,AEStronglyMeasurable (w t) μ) :
    0<threshold ∧ exponent 1 2 threshold=9 ∧
    (∀ t,9≤exponent 1 2 t↔threshold≤t) ∧
    (∀ t,exponent 1 2 t=9↔t=threshold) ∧
    (∀ t≥threshold,MemLp (w t) 9 μ ∧
      (eLpNorm (w t) 9 μ).toReal≤(eLpNorm v 2 μ).toReal) ∧
    (∀ K t,exponent K 1 t=1) ∧
    (∀ K t q,1<q→¬q≤exponent K 1 t) := by
  exact ⟨threshold_pos,at_threshold,reaches_nine_iff,exact_time_iff,
    fun t ht=>actual_finite_norm_bound μ v w hL2 hhyper hmeas ht,exponent_one,no_p1_gain⟩

end Probability
end
end MathLibrary.DifferentialGeometry.HypercontractivityTime
