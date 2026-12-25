import MathLibrary.Probability.ContinuousDistributions.DensityCDF
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory Topology

namespace MathLibrary.Probability.ContinuousDistributions

noncomputable section

local notation "uniformInterval[" a "," b "]" => ProbabilityTheory.cond (volume : Measure ℝ) (Ioo a b)

private theorem uniformInterval_probability {a b : ℝ} (hab : a < b) :
    IsProbabilityMeasure uniformInterval[a,b] := by
  apply cond_isProbabilityMeasure_of_finite
  · rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  · rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top

/-- The interval-uniform law uses the textbook density with respect to Lebesgue measure. -/
theorem uniformInterval_density {a b : ℝ} (hab : a < b) :
    uniformInterval[a,b] = (volume : Measure ℝ).withDensity
      (fun x => ENNReal.ofReal (if x ∈ Ioo a b then (b-a)⁻¹ else 0)) := by
  have hEq : (fun x => ENNReal.ofReal (if x ∈ Ioo a b then (b-a)⁻¹ else 0)) =
      (Ioo a b).indicator (fun _ => (volume (Ioo a b))⁻¹) := by
    funext x
    by_cases hx : x ∈ Ioo a b
    · rw [if_pos hx, Set.indicator_of_mem hx, Real.volume_Ioo, ENNReal.ofReal_inv_of_pos (sub_pos.mpr hab)]
    · rw [if_neg hx, Set.indicator_of_notMem hx, ENNReal.ofReal_zero]
  rw [hEq, withDensity_indicator measurableSet_Ioo, withDensity_const, ProbabilityTheory.cond]

/-- A constant nonnegative density on the interval is normalized only at the reciprocal length. -/
theorem uniformInterval_normalized_iff {a b c : ℝ} (hab : a < b) (hc : 0 ≤ c) :
    (∫⁻ x, ENNReal.ofReal (if x ∈ Ioo a b then c else 0)) = 1 ↔ c = (b-a)⁻¹ := by
  have he : (fun x => ENNReal.ofReal (if x ∈ Ioo a b then c else 0)) =
      (Ioo a b).indicator (fun _ => ENNReal.ofReal c) := by
    funext x
    by_cases hx : x ∈ Ioo a b <;> simp [hx]
  rw [he, lintegral_indicator measurableSet_Ioo, lintegral_const, Measure.restrict_apply_univ,
    Real.volume_Ioo, ← ENNReal.ofReal_mul hc, ENNReal.ofReal_eq_one, ← one_div,
    eq_div_iff (sub_pos.mpr hab).ne']

private theorem uniformInterval_eq_Ioc (a b : ℝ) :
    uniformInterval[a,b] = ProbabilityTheory.cond (volume : Measure ℝ) (Ioc a b) := by
  simp only [ProbabilityTheory.cond, Real.volume_Ioo, Real.volume_Ioc, restrict_Ioo_eq_restrict_Ioc]

private theorem uniformInterval_mass {a b : ℝ} (hab : a < b) (A : Set ℝ) :
    (uniformInterval[a,b]).real A = (volume : Measure ℝ).real (Ioc a b ∩ A) / (b-a) := by
  rw [uniformInterval_eq_Ioc, measureReal_def, cond_apply measurableSet_Ioc, ENNReal.toReal_mul,
    ENNReal.toReal_inv, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_pos.mpr hab).le, div_eq_inv_mul,
    measureReal_def]

/-- Arbitrary half-open intervals intersect the uniform support by taking the maximum lower
endpoint and minimum upper endpoint. -/
theorem uniformInterval_halfOpen_probability {a b : ℝ} (hab : a < b) (u v : ℝ) :
    uniformInterval[a,b].real (Ioc u v) = max 0 (min v b - max u a) / (b-a) := by
  rw [uniformInterval_mass hab]
  have hSet : Ioc a b ∩ Ioc u v = Ioc (max u a) (min v b) := by
    ext x
    simp only [mem_inter_iff,mem_Ioc,max_lt_iff,le_min_iff]
    tauto
  rw [hSet, measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal']
  congr 1
  exact max_comm _ _

/-- The CDF of the actual interval-uniform law, including both closed support boundaries. -/
theorem uniformInterval_cdf {a b : ℝ} (hab : a < b) (t : ℝ) :
    cdf uniformInterval[a,b] t = if t ≤ a then 0 else if t < b then (t-a)/(b-a) else 1 := by
  letI := uniformInterval_probability hab
  rw [cdf_eq_real, uniformInterval_mass hab, Ioc_inter_Iic, measureReal_def,
    Real.volume_Ioc, ENNReal.toReal_ofReal']
  split_ifs with ha hb
  · rw [min_eq_right (ha.trans hab.le), max_eq_right (sub_nonpos.mpr ha), zero_div]
  · rw [min_eq_right hb.le, max_eq_left (sub_nonneg.mpr (le_of_not_ge ha))]
  · rw [min_eq_left (le_of_not_gt hb), max_eq_left (sub_pos.mpr hab).le, div_self (sub_pos.mpr hab).ne']

private theorem uniformInterval_integral {a b : ℝ} (hab : a < b) (g : ℝ → ℝ) :
    (∫ x, g x ∂uniformInterval[a,b]) = (b-a)⁻¹ * (∫ x in a..b, g x) := by
  rw [ProbabilityTheory.cond, integral_smul_measure, Real.volume_Ioo, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (sub_pos.mpr hab).le, restrict_Ioo_eq_restrict_Ioc,
    ← intervalIntegral.integral_of_le hab.le, smul_eq_mul]

/-- The first two moments and variance for the same normalized law. -/
theorem uniformInterval_moments {a b : ℝ} (hab : a < b) :
    (∫ x, x ∂uniformInterval[a,b]) = (a+b)/2 ∧
    (∫ x, x ^ 2 ∂uniformInterval[a,b]) = (a^2+a*b+b^2)/3 ∧
    Var[id; uniformInterval[a,b]] = (b-a)^2/12 := by
  letI := uniformInterval_probability hab
  have hM : ∀ᵐ x ∂uniformInterval[a,b], ‖id x‖ ≤ max |a| |b| := by
    refine ae_cond_of_forall_mem measurableSet_Ioo (fun x (hx : a < x ∧ x < b) => ?_)
    rw [id_eq, Real.norm_eq_abs, abs_le]
    exact ⟨((neg_le_neg (le_max_left _ _)).trans (neg_abs_le a)).trans hx.1.le,
      (hx.2.le.trans (le_abs_self b)).trans (le_max_right _ _)⟩
  have hLp : MemLp id 2 uniformInterval[a,b] :=
    (memLp_top_of_bound measurable_id.aestronglyMeasurable _ hM).mono_exponent le_top
  have h1 : (∫ x, x ∂uniformInterval[a,b]) = (a+b)/2 := by
    rw [uniformInterval_integral hab (fun x : ℝ => x), integral_id]
    field_simp [(sub_pos.mpr hab).ne']
    ring
  have h2 : (∫ x, x ^ 2 ∂uniformInterval[a,b]) = (a^2+a*b+b^2)/3 := by
    rw [uniformInterval_integral hab (fun x => x ^ 2), integral_pow]
    norm_num only [Nat.reduceAdd, Nat.cast_ofNat]
    field_simp [(sub_pos.mpr hab).ne']
    ring
  refine ⟨h1,h2,?_⟩
  rw [variance_eq_sub hLp]
  change (∫ x, x ^ 2 ∂uniformInterval[a,b]) - (∫ x, x ∂uniformInterval[a,b]) ^ 2 = _
  rw [h1,h2]
  ring

private theorem uniformInterval_noAtoms {a b : ℝ} (hab : a < b) : NoAtoms uniformInterval[a,b] := by
  rw [uniformInterval_density hab]
  infer_instance

/-- The ten-minute bus wait has mass `3/10` on `[2,5)` and zero at the exact time three. -/
theorem busWait_interval_and_point :
    uniformInterval[0,10].real (Ico 2 5) = 3/10 ∧ uniformInterval[0,10].real {3} = 0 := by
  letI := uniformInterval_noAtoms (a := 0) (b := 10) (by norm_num)
  refine ⟨?_,?_⟩
  · rw [measureReal_def, measure_congr Ico_ae_eq_Ioc, ← measureReal_def,
      uniformInterval_halfOpen_probability (by norm_num : (0 : ℝ) < 10)]
    norm_num
  · rw [measureReal_def, measure_singleton, ENNReal.toReal_zero]

/-- The density value of four at an interior point still gives zero mass to that point. -/
theorem narrowUniform_density_and_point {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) (1/4)) :
    (if x ∈ Ioo (0 : ℝ) (1/4) then ((1/4 : ℝ) - 0)⁻¹ else 0) = 4 ∧
      uniformInterval[0,1/4].real {x} = 0 := by
  letI := uniformInterval_noAtoms (a := 0) (b := 1/4) (by norm_num)
  refine ⟨?_,?_⟩
  · rw [if_pos hx]
    norm_num
  · rw [measureReal_def, measure_singleton, ENNReal.toReal_zero]

/-- At the left endpoint the two one-sided derivatives are different. -/
theorem uniformInterval_cdf_left_endpoint {a b : ℝ} (hab : a < b) :
    HasDerivWithinAt (cdf uniformInterval[a,b]) 0 (Iic a) a ∧
    HasDerivWithinAt (cdf uniformInterval[a,b]) ((b-a)⁻¹) (Ici a) a ∧
    ¬ DifferentiableAt ℝ (cdf uniformInterval[a,b]) a := by
  have hL : HasDerivWithinAt (cdf uniformInterval[a,b]) 0 (Iic a) a := by
    apply (hasDerivWithinAt_const a (Iic a) (0 : ℝ)).congr_of_mem _ self_mem_Iic
    intro x (hx : x ≤ a)
    rw [uniformInterval_cdf hab, if_pos hx]
  have hD : HasDerivAt (fun x => (x-a)/(b-a)) ((b-a)⁻¹) a := by
    simpa only [one_div] using ((hasDerivAt_id a).sub_const a).div_const (b-a)
  have hR : HasDerivWithinAt (cdf uniformInterval[a,b]) ((b-a)⁻¹) (Ici a) a := by
    apply hD.hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ self_mem_Ici
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hab)] with x
      (hx : a ≤ x) (hxB : x < b)
    rcases hx.eq_or_lt with rfl | hlt
    · rw [uniformInterval_cdf hab, if_pos le_rfl, sub_self, zero_div]
    · rw [uniformInterval_cdf hab, if_neg hlt.not_ge, if_pos hxB]
  refine ⟨hL,hR,?_⟩
  intro h
  have hDL : HasDerivWithinAt (cdf uniformInterval[a,b]) (deriv (cdf uniformInterval[a,b]) a) (Iic a) a :=
    h.hasDerivAt.hasDerivWithinAt
  have hDR : HasDerivWithinAt (cdf uniformInterval[a,b]) (deriv (cdf uniformInterval[a,b]) a) (Ici a) a :=
    h.hasDerivAt.hasDerivWithinAt
  have hl := (hL.derivWithin (uniqueDiffWithinAt_Iic a)).symm.trans (hDL.derivWithin (uniqueDiffWithinAt_Iic a))
  have hr := (hR.derivWithin (uniqueDiffWithinAt_Ici a)).symm.trans (hDR.derivWithin (uniqueDiffWithinAt_Ici a))
  exact (inv_ne_zero (sub_pos.mpr hab).ne') (hr.trans hl.symm)

end

end MathLibrary.Probability.ContinuousDistributions
