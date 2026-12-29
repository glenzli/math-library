import MathLibrary.InformationTheory.GaussianHeatFlow.Normal.ScalarGaussian
import Mathlib.Algebra.BigOperators.Field

/-!
# Nondegenerate finite Gaussian mixtures on the real line
-/

open scoped BigOperators ENNReal NNReal MeasureTheory
open Classical MeasureTheory ProbabilityTheory Set Filter
open MathLibrary.InformationTheory.RateDistortion.ScalarGaussian

namespace MathLibrary.InformationTheory.GaussianHeatFlow

noncomputable section

structure RealGaussianMixture (ι : Type*) [Fintype ι] where
  weight : ι → ℝ≥0
  mean : ι → ℝ
  variance : ι → ℝ
  weight_pos : ∀ i, 0 < weight i
  weight_sum : ∑ i, weight i = 1
  variance_pos : ∀ i, 0 < variance i

namespace RealGaussianMixture

variable {ι : Type*} [Fintype ι] (P : RealGaussianMixture ι)

def ValidAt (t : ℝ) : Prop := ∀ i, 0 < P.variance i + t

theorem validAt_of_nonneg {t : ℝ} (ht : 0 ≤ t) : P.ValidAt t :=
  fun i => add_pos_of_pos_of_nonneg (P.variance_pos i) ht

def component (t : ℝ) (i : ι) (x : ℝ) : ℝ :=
  (P.weight i : ℝ) * normalDensity (P.mean i) (P.variance i + t) x

def density (t x : ℝ) : ℝ := ∑ i, P.component t i x

def componentScore (t : ℝ) (i : ι) (x : ℝ) : ℝ := -(x - P.mean i)/(P.variance i + t)

def derivative (t x : ℝ) : ℝ := ∑ i, P.component t i x * P.componentScore t i x

def secondDerivative (t x : ℝ) : ℝ :=
  ∑ i, P.component t i x * ((P.componentScore t i x)^2 - 1/(P.variance i + t))

def law (t : ℝ) : Measure ℝ :=
  ∑ i, (P.weight i : ℝ≥0∞) • gaussianReal (P.mean i) (P.variance i + t).toNNReal

theorem component_pos {t : ℝ} (ht : P.ValidAt t) (i : ι) (x : ℝ) :
    0 < P.component t i x :=
  mul_pos (NNReal.coe_pos.mpr (P.weight_pos i)) (normalDensity_pos _ (ht i) _)

theorem density_pos {t : ℝ} (ht : P.ValidAt t) (x : ℝ) : 0 < P.density t x := by
  have hNonempty : Nonempty ι := by
    by_contra! hh
    letI := hh
    simpa using P.weight_sum
  letI := hNonempty
  exact Finset.sum_pos (fun i _ => P.component_pos ht i x) Finset.univ_nonempty

theorem continuous_density (t : ℝ) : Continuous (P.density t) := by
  unfold density component
  exact continuous_finset_sum _ fun i _ => (continuous_normalDensity _ _).const_mul _

theorem continuous_derivative (t : ℝ) : Continuous (P.derivative t) := by
  unfold derivative component componentScore
  apply continuous_finset_sum
  intro i _
  refine ((continuous_normalDensity _ _).const_mul _).mul ?_
  fun_prop

theorem continuous_secondDerivative (t : ℝ) : Continuous (P.secondDerivative t) := by
  unfold secondDerivative component componentScore
  apply continuous_finset_sum
  intro i _
  refine ((continuous_normalDensity _ _).const_mul _).mul ?_
  fun_prop

theorem density_hasDerivAt {t : ℝ} (ht : P.ValidAt t) (x : ℝ) :
    HasDerivAt (P.density t) (P.derivative t x) x := by
  unfold density derivative
  apply HasDerivAt.fun_sum
  intro i _
  unfold component componentScore
  convert (normalDensity_hasDerivAt_space (P.mean i) (ht i) x).const_mul (P.weight i : ℝ) using 1
  ring

theorem derivative_hasDerivAt {t : ℝ} (ht : P.ValidAt t) (x : ℝ) :
    HasDerivAt (P.derivative t) (P.secondDerivative t x) x := by
  unfold derivative secondDerivative
  apply HasDerivAt.fun_sum
  intro i _
  have hfun : deriv (normalDensity (P.mean i) (P.variance i + t)) =
      fun y => normalDensity (P.mean i) (P.variance i+t) y * P.componentScore t i y :=
    funext fun y => (normalDensity_hasDerivAt_space (P.mean i) (ht i) y).deriv
  have h := (normalDensity_second_space (P.mean i) (ht i) x).const_mul (P.weight i : ℝ)
  rw [hfun] at h
  unfold component componentScore
  unfold componentScore at h
  convert h using 1
  · funext y
    ring
  · simp only [div_pow, neg_sq, mul_assoc]

theorem density_hasDerivAt_time {t : ℝ} (ht : P.ValidAt t) (x : ℝ) :
    HasDerivAt (fun u => P.density u x) (P.secondDerivative t x/2) t := by
  unfold density secondDerivative
  rw [Finset.sum_div]
  apply HasDerivAt.fun_sum
  intro i _
  have h := ((normalDensity_hasDerivAt_variance (P.mean i) x (ht i)).comp t
    ((hasDerivAt_id t).const_add (P.variance i))).const_mul (P.weight i : ℝ)
  unfold component componentScore
  convert h using 1
  simp only [mul_one, div_eq_mul_inv, mul_inv_rev, ← inv_pow]
  ring

theorem density_log_hasDerivAt {t : ℝ} (ht : P.ValidAt t) (x : ℝ) :
    HasDerivAt (fun y => Real.log (P.density t y)) (P.derivative t x / P.density t x) x :=
  (P.density_hasDerivAt ht x).log (P.density_pos ht x).ne'

theorem score_eq_derivative_div_density {t : ℝ} (ht : P.ValidAt t) (x : ℝ) :
    scalarScore (P.density t) x = P.derivative t x / P.density t x :=
  (P.density_log_hasDerivAt ht x).deriv

theorem score_eq_weighted_components {t : ℝ} (ht : P.ValidAt t) (x : ℝ) :
    scalarScore (P.density t) x =
      ∑ i, (P.component t i x / P.density t x) * P.componentScore t i x := by
  rw [P.score_eq_derivative_div_density ht, derivative, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem posterior_weights_sum {t : ℝ} (ht : P.ValidAt t) (x : ℝ) :
    ∑ i, (P.component t i x / P.density t x) = 1 := by
  rw [← Finset.sum_div]
  exact div_self (P.density_pos ht x).ne'

theorem law_withDensity {t : ℝ} (ht : P.ValidAt t) :
    P.law t = (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (P.density t x)) := by
  refine Measure.ext fun s hs => ?_
  rw [law, Measure.finset_sum_apply _ _ s, withDensity_apply _ hs]
  simp_rw [Measure.smul_apply]
  have hr (i : ι) : (P.variance i+t).toNNReal = ⟨P.variance i+t,(ht i).le⟩ :=
    NNReal.eq (Real.coe_toNNReal _ (ht i).le)
  have hi (i : ι) : gaussianReal (P.mean i) (P.variance i + t).toNNReal s =
      ∫⁻ x in s, ENNReal.ofReal (normalDensity (P.mean i) (P.variance i+t) x) := by
    rw [hr i, normalDensity_gaussianLaw _ (ht i), withDensity_apply _ hs]
  simp_rw [hi, smul_eq_mul]
  have hm (i : ι) : Measurable (fun x => ENNReal.ofReal (P.component t i x)) :=
    ENNReal.measurable_ofReal.comp ((continuous_normalDensity _ _).const_mul _).measurable
  simp_rw [density, ENNReal.ofReal_sum_of_nonneg (fun i _ => (P.component_pos ht i _).le),
    lintegral_finset_sum _ (fun i _ => hm i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc (x : ℝ) : ENNReal.ofReal (P.component t i x) =
      (P.weight i : ℝ≥0∞) * ENNReal.ofReal (normalDensity (P.mean i) (P.variance i+t) x) := by
    rw [component, ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
  have hg : Measurable (fun x => ENNReal.ofReal (normalDensity (P.mean i) (P.variance i+t) x)) :=
    ENNReal.measurable_ofReal.comp (continuous_normalDensity _ _).measurable
  simp_rw [hc]
  rw [lintegral_const_mul _ hg]

instance law_probability (t : ℝ) : IsProbabilityMeasure (P.law t) where
  measure_univ := by
    rw [law, Measure.finset_sum_apply _ _ univ]
    simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact_mod_cast P.weight_sum

theorem integral_law_eq_density {t : ℝ} (ht : P.ValidAt t) (g : ℝ → ℝ) :
    (∫ x, g x ∂P.law t) = ∫ x, P.density t x * g x := by
  have hf : Measurable (fun x => ENNReal.ofReal (P.density t x)) :=
    ENNReal.measurable_ofReal.comp (P.continuous_density t).measurable
  rw [P.law_withDensity ht, integral_withDensity_eq_integral_toReal_smul hf
    (.of_forall fun _ => ENNReal.ofReal_lt_top) g]
  simp only [ENNReal.toReal_ofReal (P.density_pos ht _).le, smul_eq_mul]

omit [Fintype ι] in
private theorem finset_conv_left (Q : Measure ℝ) [IsFiniteMeasure Q]
    (A : ι → Measure ℝ) [∀ i, IsFiniteMeasure (A i)] (s : Finset ι) :
    (∑ i ∈ s, A i) ∗ Q = ∑ i ∈ s, A i ∗ Q := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Measure.add_conv, ih]

theorem law_heat (t : ℝ) (ht : 0 ≤ t) :
    scalarHeatLaw (P.law 0) t = P.law t := by
  let A (i : ι) := (P.weight i : ℝ≥0∞) • gaussianReal (P.mean i) (P.variance i + 0).toNNReal
  let Q := (gaussianReal 0 1).map (fun z => Real.sqrt t*z)
  have hAQ (i : ι) : IsFiniteMeasure (A i) := by
    change IsFiniteMeasure ((P.weight i : ℝ≥0∞) • gaussianReal _ _)
    constructor
    rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.coe_lt_top
  letI (i : ι) : IsFiniteMeasure (A i) := hAQ i
  change (∑ i, A i) ∗ Q = _
  rw [finset_conv_left Q A]
  unfold law
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold A
  rw [Measure.conv_smul_left]
  change (P.weight i : ℝ≥0∞) • scalarHeatLaw (gaussianReal (P.mean i) (P.variance i + 0).toNNReal) t = _
  rw [gaussian_scalarHeatLaw _ _ ht]
  congr 2
  rw [add_zero, Real.toNNReal_add (P.variance_pos i).le ht]

end RealGaussianMixture

end

end MathLibrary.InformationTheory.GaussianHeatFlow
