import MathLibrary.OpticalCoherence.MixedPoissonFactorialMoments
import Mathlib.Probability.Distributions.Binomial
import Mathlib.Probability.Independence.InfinitePi

open MeasureTheory ProbabilityTheory Filter Set unitInterval
open scoped ENNReal NNReal ProbabilityTheory Topology unitInterval
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

/-- Math Workspace anchor: h-1e4e45b894afd731。真实计数概率、阶乘矩和方差。 -/
def actualBinomialMarginal (m:ℕ) (p:I) (i:ℕ) : Measure Prop :=
    toNNReal p • Measure.dirac (i ∈ Iio m) + toNNReal (σ p) • Measure.dirac False

/-- Math Workspace anchor: h-1e4e45b894afd731。真实计数概率、阶乘矩和方差。 -/
instance actual_binomial_marginal_prob (m:ℕ) (p:I) (i:ℕ) :
    IsProbabilityMeasure (actualBinomialMarginal m p i) := by
  constructor
  unfold actualBinomialMarginal
  simp only [measure_univ]

/-- Math Workspace anchor: h-1e4e45b894afd731。真实计数概率、阶乘矩和方差。 -/
def actualBinomialProduct (m:ℕ) (p:I) : Measure (ℕ→Prop) :=
  Measure.infinitePi (actualBinomialMarginal m p)

/-- Math Workspace anchor: h-1e4e45b894afd731。真实计数概率、阶乘矩和方差。 -/
instance actual_binomial_product_prob (m:ℕ) (p:I) :
    IsProbabilityMeasure (actualBinomialProduct m p) := by
  unfold actualBinomialProduct
  infer_instance

def bernoulliPropValue (b:Prop) : ℝ := if b then 1 else 0

theorem bernoulli_prop_value_measurable : Measurable bernoulliPropValue :=
  measurable_of_countable _

theorem bernoulli_prop_value_bound (b:Prop) : |bernoulliPropValue b|≤1 := by
  unfold bernoulliPropValue
  split <;> norm_num

theorem bernoulli_prop_value_sq (b:Prop) : (bernoulliPropValue b)^2=bernoulliPropValue b := by
  unfold bernoulliPropValue
  split <;> norm_num

theorem actual_binomial_marginal_value_mean (m:ℕ) (p:I) (i:ℕ) (hi:i<m) :
    (∫ b,bernoulliPropValue b ∂actualBinomialMarginal m p i)=(p:ℝ) := by
  unfold actualBinomialMarginal
  rw [integral_add_measure,integral_smul_nnreal_measure,integral_smul_nnreal_measure,integral_dirac,integral_dirac]
  · simp only [bernoulliPropValue,Set.mem_Iio,hi,if_true,if_false,smul_zero,add_zero]
    change ((toNNReal p:NNReal):ℝ)*1=(p:ℝ)
    rw [mul_one,unitInterval.coe_toNNReal]
  · exact (integrable_dirac (f:=bernoulliPropValue) (by simp)).smul_measure_nnreal
  · exact (integrable_dirac (f:=bernoulliPropValue) (by simp)).smul_measure_nnreal

theorem actual_binomial_product_coordinate_memLp (m:ℕ) (p:I) (i:ℕ) :
    MemLp (fun ω:ℕ→Prop=>bernoulliPropValue (ω i)) 2 (actualBinomialProduct m p) := by
  have hm : Measurable (fun ω:ℕ→Prop=>bernoulliPropValue (ω i)) :=
    bernoulli_prop_value_measurable.comp (measurable_pi_apply i)
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  apply Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable 1
  exact Eventually.of_forall fun ω=>by
    rw [bernoulli_prop_value_sq,Real.norm_eq_abs]
    exact bernoulli_prop_value_bound _

/-- Math Workspace anchor: h-1e4e45b894afd731。真实计数概率、阶乘矩和方差。 -/
theorem actual_binomial_product_coordinate_mean (m:ℕ) (p:I) (i:ℕ) (hi:i<m) :
    (∫ ω:ℕ→Prop,bernoulliPropValue (ω i) ∂actualBinomialProduct m p)=(p:ℝ) := by
  unfold actualBinomialProduct
  rw [← integral_map (measurable_pi_apply i).aemeasurable bernoulli_prop_value_measurable.aestronglyMeasurable,
    Measure.infinitePi_map_eval]
  exact actual_binomial_marginal_value_mean m p i hi

/-- Math Workspace anchor: h-1e4e45b894afd731。真实计数概率、阶乘矩和方差。 -/
theorem actual_binomial_product_coordinate_variance (m:ℕ) (p:I) (i:ℕ) (hi:i<m) :
    Var[fun ω:ℕ→Prop=>bernoulliPropValue (ω i);actualBinomialProduct m p]=(p:ℝ)*(1-(p:ℝ)) := by
  rw [variance_eq_sub (actual_binomial_product_coordinate_memLp m p i)]
  simp only [Pi.pow_apply,bernoulli_prop_value_sq,actual_binomial_product_coordinate_mean m p i hi]
  ring

/-- Math Workspace anchor: h-1e4e45b894afd731。真实计数概率、阶乘矩和方差。 -/
theorem actual_binomial_product_independent (m:ℕ) (p:I) :
    iIndepFun (fun i (ω:ℕ→Prop)=>bernoulliPropValue (ω i)) (actualBinomialProduct m p) := by
  unfold actualBinomialProduct
  exact iIndepFun_infinitePi (fun _=>bernoulli_prop_value_measurable)

/-- Math Workspace anchor: h-1e4e45b894afd731。真实计数概率、阶乘矩和方差。 -/
theorem actual_binomial_source_map (m:ℕ) (p:I) :
    binomial m p = (actualBinomialProduct m p).map (fun ω:ℕ→Prop=>({i|ω i}:Set ℕ).ncard) := by
  unfold binomial actualBinomialProduct
  rw [setBernoulli_eq_map,Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

theorem actual_binomial_product_ae_subset (m:ℕ) (p:I) :
    ∀ᵐ ω:ℕ→Prop ∂actualBinomialProduct m p, {i|ω i} ⊆ Iio m := by
  have h : ∀ᵐ s:Set ℕ ∂setBer(Iio m,p), s⊆Iio m := setBernoulli_ae_subset
  rw [setBernoulli_eq_map] at h
  have hm : Measurable (fun ω:ℕ→Prop=>({i|ω i}:Set ℕ)) := MeasurableEquiv.setOf.measurable
  have hE : MeasurableSet {s:Set ℕ | s⊆Iio m} := by
    have heq : {s:Set ℕ | s⊆Iio m} = ⋂ i:ℕ, {s:Set ℕ | i∈s → i<m} := by ext s;simp [Set.subset_def]
    rw [heq]
    apply MeasurableSet.iInter
    intro i
    by_cases hi : i<m
    · simp [hi]
    · have he : {s:Set ℕ | i∈s → i<m} = {s:Set ℕ | i∉s} := by ext s;simp [hi]
      rw [he]
      exact (measurableSet_mem i).compl
  exact (ae_map_iff hm.aemeasurable hE).mp h

theorem actual_count_card_eq_sum (m:ℕ) (ω:ℕ→Prop) (h : {i|ω i} ⊆ Iio m) :
    (({i|ω i}:Set ℕ).ncard:ℝ) = ∑ i∈Finset.range m,bernoulliPropValue (ω i) := by
  have heq : ({i|ω i}:Set ℕ) = (↑((Finset.range m).filter ω) : Set ℕ) := by
    ext i
    simp only [Set.mem_setOf_eq,Finset.mem_coe,Finset.mem_filter,Finset.mem_range]
    exact ⟨fun hi=>⟨h hi,hi⟩,And.right⟩
  rw [heq,Set.ncard_coe_finset]
  simp only [bernoulliPropValue,Finset.sum_boole]

/-- Math Workspace anchor: h-1e4e45b894afd731。真实计数概率、阶乘矩和方差。 -/
theorem actual_binomial_count_ae_sum (m:ℕ) (p:I) :
    (fun ω:ℕ→Prop=>(({i|ω i}:Set ℕ).ncard:ℝ)) =ᵐ[actualBinomialProduct m p]
      (fun ω=>∑ i∈Finset.range m,bernoulliPropValue (ω i)) := by
  filter_upwards [actual_binomial_product_ae_subset m p] with ω h
  exact actual_count_card_eq_sum m ω h

/-- Math Workspace anchor: h-1e4e45b894afd731。真实计数概率、阶乘矩和方差。 -/
theorem actual_binomial_count_mean (m:ℕ) (p:I) :
    (∫ n:ℕ,(n:ℝ) ∂binomial m p)=(m:ℝ)*(p:ℝ) := by
  rw [actual_binomial_source_map,integral_map (by fun_prop) (by fun_prop)]
  rw [integral_congr_ae (actual_binomial_count_ae_sum m p)]
  rw [integral_finset_sum _ (fun i _=>(actual_binomial_product_coordinate_memLp m p i).integrable (by norm_num))]
  rw [Finset.sum_congr rfl (fun i hi=>actual_binomial_product_coordinate_mean m p i (Finset.mem_range.mp hi))]
  simp

/-- Math Workspace anchor: h-1e4e45b894afd731。真实计数概率、阶乘矩和方差。 -/
theorem actual_binomial_count_variance (m:ℕ) (p:I) :
    Var[fun n:ℕ=>(n:ℝ);binomial m p]=(m:ℝ)*(p:ℝ)*(1-(p:ℝ)) := by
  rw [actual_binomial_source_map,variance_map (measurable_of_countable _).aemeasurable (by fun_prop)]
  change Var[fun ω:ℕ→Prop=>(({i|ω i}:Set ℕ).ncard:ℝ);actualBinomialProduct m p] = _
  rw [variance_congr (actual_binomial_count_ae_sum m p)]
  have heq : (fun ω:ℕ→Prop=>∑ i∈Finset.range m,bernoulliPropValue (ω i)) =
      ∑ i∈Finset.range m,(fun ω:ℕ→Prop=>bernoulliPropValue (ω i)) := by ext ω;simp
  rw [heq,IndepFun.variance_sum (fun i _=>actual_binomial_product_coordinate_memLp m p i)
      (fun i _ j _ hij=>(actual_binomial_product_independent m p).indepFun hij)]
  rw [Finset.sum_congr rfl (fun i hi=>actual_binomial_product_coordinate_variance m p i (Finset.mem_range.mp hi))]
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  ring

/-- Math Workspace anchor: h-1e4e45b894afd731。真实计数概率、阶乘矩和方差。 -/
theorem actual_binomial_count_finite_second (m:ℕ) (p:I) :
    MemLp (fun n:ℕ=>(n:ℝ)) 2 (binomial m p) := by
  apply (memLp_two_iff_integrable_sq (by fun_prop)).2
  apply Integrable.of_bound (by fun_prop) ((m:ℝ)^2)
  have h : HasLaw (fun n:ℕ=>n) (binomial m p) (binomial m p) := HasLaw.id
  filter_upwards [ae_le_of_hasLaw_binomial h] with n hn
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hn) _

/-- Math Workspace anchor: h-1e4e45b894afd731。真实计数概率、阶乘矩和方差。 -/
theorem actual_binomial_underdispersed (m:ℕ) (p:I) (hm:0<m) (hp:0<(p:ℝ)) :
    Var[fun n:ℕ=>(n:ℝ);binomial m p]-(∫ n:ℕ,(n:ℝ) ∂binomial m p) =
      -(m:ℝ)*(p:ℝ)^2 ∧ ¬IsMixedPoisson (binomial m p) := by
  rw [actual_binomial_count_mean,actual_binomial_count_variance]
  constructor
  · ring
  · apply underdispersed_not_mixed_poisson _ (actual_binomial_count_finite_second m p)
    rw [actual_binomial_count_mean,actual_binomial_count_variance]
    have hm' : (0:ℝ)<m := by exact_mod_cast hm
    nlinarith [mul_pos hm' (sq_pos_of_pos hp)]

/-- Math Workspace anchor: h-1e4e45b894afd731。真实计数概率、阶乘矩和方差。 -/
theorem actual_binomial_zero_intensity (m:ℕ) :
    binomial m 0 = Measure.dirac 0 ∧ IsMixedPoisson (binomial m 0) := by
  have hb : binomial m 0=Measure.dirac 0 := by
    simp [binomial]
  refine ⟨hb,Measure.dirac 0,inferInstance,?_⟩
  rw [fixed_intensity_poisson,zero_intensity_poisson_dirac,hb]

end MathLibrary.OpticalCoherence
