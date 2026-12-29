import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Analysis.Complex.Exponential

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal ProbabilityTheory Topology
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

theorem poisson_kernel_measurable (n : ℕ) : Measurable (fun x:NNReal => poissonPMFReal x n) := by
  unfold poissonPMFReal
  fun_prop

theorem poisson_kernel_le_one (x : NNReal) (n : ℕ) : poissonPMFReal x n ≤ 1 := by
  rw [← (poissonPMFRealSum x).tsum_eq]
  exact (poissonPMFRealSum x).summable.le_tsum n (fun i _ => poissonPMFReal_nonneg)

theorem poisson_kernel_integrable (μ : Measure NNReal) [IsFiniteMeasure μ] (n : ℕ) :
    Integrable (fun x=>poissonPMFReal x n) μ := by
  refine (integrable_const (1:ℝ)).mono' (poisson_kernel_measurable n).aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg poissonPMFReal_nonneg]
    exact poisson_kernel_le_one x n

def mixedPoissonPMF (μ : Measure NNReal) [IsProbabilityMeasure μ] : PMF ℕ := by
  let f := fun n:ℕ => ∫⁻ x,ENNReal.ofReal (poissonPMFReal x n) ∂μ
  have hsum : ∑' n,f n = 1 := by
    unfold f
    rw [← lintegral_tsum (fun n => (poisson_kernel_measurable n).aemeasurable.ennreal_ofReal)]
    simp_rw [poissonPMFReal_ofReal_eq_poissonPMF,PMF.tsum_coe]
    simp
  exact ⟨f,hsum ▸ ENNReal.summable.hasSum⟩

/-- Math Workspace anchor: h-2f2c889e3e4999f2。源对象的真实混合泊松概率及测度断言。 -/
def mixedPoissonMeasure (μ : Measure NNReal) [IsProbabilityMeasure μ] : Measure ℕ :=
  (mixedPoissonPMF μ).toMeasure

instance mixedPoisson_prob (μ : Measure NNReal) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (mixedPoissonMeasure μ) := by
  unfold mixedPoissonMeasure
  infer_instance

def IsMixedPoisson (ρ : Measure ℕ) : Prop :=
  ∃ (μ : Measure NNReal) (_ : IsProbabilityMeasure μ),mixedPoissonMeasure μ=ρ

theorem mixedPoisson_singleton (μ : Measure NNReal) [IsProbabilityMeasure μ] (n : ℕ) :
    mixedPoissonMeasure μ {n} = ∫⁻ x,ENNReal.ofReal (poissonPMFReal x n) ∂μ := by
  unfold mixedPoissonMeasure
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rfl

/-- Math Workspace anchor: h-2f2c889e3e4999f2。源对象的真实混合泊松概率及测度断言。 -/
theorem mixedPoisson_mass_real (μ : Measure NNReal) [IsProbabilityMeasure μ] (n : ℕ) :
    (mixedPoissonMeasure μ).real {n} = ∫ x,poissonPMFReal x n ∂μ := by
  rw [measureReal_def,mixedPoisson_singleton,←
    ofReal_integral_eq_lintegral_ofReal (poisson_kernel_integrable μ n)
      (Eventually.of_forall fun _=>poissonPMFReal_nonneg)]
  exact ENNReal.toReal_ofReal (integral_nonneg fun _=>poissonPMFReal_nonneg)

def poissonCountMoment (ρ : Measure ℕ) (n : ℕ) : ℝ :=
  (n.factorial:ℝ) * ρ.real {n}

def poissonExpWeight (x : NNReal) : NNReal := (Real.exp (-(x:ℝ))).toNNReal

theorem poisson_exp_weight_real (x : NNReal) :
    (poissonExpWeight x:ℝ) = Real.exp (-(x:ℝ)) := Real.coe_toNNReal _ (Real.exp_pos _).le

theorem poisson_exp_weight_measurable : Measurable poissonExpWeight := by
  unfold poissonExpWeight
  fun_prop

/-- Math Workspace anchor: h-2f2c889e3e4999f2。源对象的真实混合泊松概率及测度断言。 -/
def poissonWeightedMeasure (μ : Measure NNReal) : Measure NNReal :=
  μ.withDensity fun x => (poissonExpWeight x:ℝ≥0∞)

theorem poisson_weighted_power_bound (x : NNReal) (n : ℕ) :
    Real.exp (-(x:ℝ))*(x:ℝ)^n ≤ (n.factorial:ℝ) := by
  have hf : (0:ℝ)<(n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  have h := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp _ x.coe_nonneg n)
  rw [Real.exp_neg]
  calc
    _ ≤ (Real.exp (x:ℝ))⁻¹*(Real.exp (x:ℝ)*n.factorial) :=
      mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (Real.exp_pos _).le)
    _ = _ := by field_simp [Real.exp_ne_zero _]

/-- Math Workspace anchor: h-2f2c889e3e4999f2。源对象的真实混合泊松概率及测度断言。 -/
theorem poisson_weighted_power_integrable (μ : Measure NNReal) [IsFiniteMeasure μ] (n : ℕ) :
    Integrable (fun x:NNReal => (x:ℝ)^n) (poissonWeightedMeasure μ) := by
  unfold poissonWeightedMeasure
  apply (integrable_withDensity_iff_integrable_smul poisson_exp_weight_measurable).mpr
  have hm : Measurable (fun x:NNReal => (poissonExpWeight x:ℝ)*(x:ℝ)^n) := by
    exact (NNReal.continuous_coe.measurable.comp poisson_exp_weight_measurable).mul
      (NNReal.continuous_coe.measurable.pow_const _)
  refine (integrable_const (n.factorial:ℝ)).mono' hm.aestronglyMeasurable ?_
  exact Eventually.of_forall fun x=>by
    change |(poissonExpWeight x:ℝ)*(x:ℝ)^n| ≤ _
    rw [poisson_exp_weight_real,abs_of_nonneg (by positivity)]
    exact poisson_weighted_power_bound x n

/-- Math Workspace anchor: h-2f2c889e3e4999f2。源对象的真实混合泊松概率及测度断言。 -/
theorem poisson_weighted_moment_eq (μ : Measure NNReal) [IsProbabilityMeasure μ] (n : ℕ) :
    poissonCountMoment (mixedPoissonMeasure μ) n =
      ∫ x:NNReal,(x:ℝ)^n ∂poissonWeightedMeasure μ := by
  rw [poissonCountMoment,mixedPoisson_mass_real,poissonWeightedMeasure,
    integral_withDensity_eq_integral_smul poisson_exp_weight_measurable]
  have h (x:NNReal) : poissonExpWeight x • ((x:ℝ)^n) = (n.factorial:ℝ)*poissonPMFReal x n := by
    change (poissonExpWeight x:ℝ)*(x:ℝ)^n = _
    rw [poisson_exp_weight_real]
    unfold poissonPMFReal
    field_simp [show (n.factorial:ℝ)≠0 by exact_mod_cast Nat.factorial_ne_zero n]
  simp_rw [h]
  exact (integral_const_mul _ _).symm

/-- Math Workspace anchor: h-2f2c889e3e4999f2。源对象的真实混合泊松概率及测度断言。 -/
theorem poisson_weighted_mass_eq (μ : Measure NNReal) [IsProbabilityMeasure μ] :
    (poissonWeightedMeasure μ).real univ = (mixedPoissonMeasure μ).real {0} := by
  have h := poisson_weighted_moment_eq μ 0
  simp only [poissonCountMoment,Nat.factorial_zero,Nat.cast_one,one_mul,pow_zero,integral_const,
    smul_eq_mul,mul_one] at h
  exact h.symm

theorem poisson_weighted_measure_finite (μ : Measure NNReal) [IsProbabilityMeasure μ] :
    IsFiniteMeasure (poissonWeightedMeasure μ) := by
  constructor
  unfold poissonWeightedMeasure
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have h : (∫⁻ x,(poissonExpWeight x:ℝ≥0∞) ∂μ) ≤ ∫⁻ x, 1 ∂μ := by
    apply lintegral_mono
    intro x
    change (poissonExpWeight x:ℝ≥0∞) ≤ 1
    rw [← ENNReal.coe_one,ENNReal.coe_le_coe]
    change (poissonExpWeight x:ℝ)≤1
    rw [poisson_exp_weight_real,Real.exp_le_one_iff]
    exact neg_nonpos.mpr x.coe_nonneg
  exact h.trans_lt (by simp)

-- The conditional sufficiency step of the source's Stieltjes-moment argument:
-- its input is an actual moment-representing measure, not the matrix test alone.
def poissonReverseWeightedMeasure (ν : Measure NNReal) : Measure NNReal :=
  ν.withDensity fun x=>ENNReal.ofReal (Real.exp (x:ℝ))

/-- Math Workspace anchor: h-e152c89a3e873c82。仅定理17.2已证子结果；Stieltjes代表测度存在性未证。 -/
theorem poisson_reverse_weight_roundtrip (ν : Measure NNReal) :
    poissonWeightedMeasure (poissonReverseWeightedMeasure ν)=ν := by
  unfold poissonWeightedMeasure poissonReverseWeightedMeasure
  have hf : Measurable (fun x:NNReal=>ENNReal.ofReal (Real.exp (x:ℝ))) := by fun_prop
  have hg : Measurable (fun x:NNReal=>(poissonExpWeight x:ℝ≥0∞)) := poisson_exp_weight_measurable.coe_nnreal_ennreal
  rw [← withDensity_mul ν hf hg]
  rw [show ((fun x:NNReal => ENNReal.ofReal (Real.exp (x:ℝ)))*fun x=>(poissonExpWeight x:ℝ≥0∞)) =
      (1 : NNReal→ℝ≥0∞) by
    funext x
    rw [Pi.mul_apply,← ENNReal.ofReal_coe_nnreal,poisson_exp_weight_real,← ENNReal.ofReal_mul (Real.exp_pos _).le,
      Real.exp_neg,mul_inv_cancel₀ (Real.exp_ne_zero _),ENNReal.ofReal_one]
    rfl,withDensity_one]

/-- Math Workspace anchor: h-e152c89a3e873c82。仅定理17.2已证子结果；Stieltjes代表测度存在性未证。 -/
theorem poisson_reverse_weight_probability (ν : Measure NNReal) (p : PMF ℕ)
    (hm : ∀ n:ℕ, Integrable (fun x:NNReal=>(x:ℝ)^n) ν ∧
      (∫ x:NNReal,(x:ℝ)^n ∂ν)=(n.factorial:ℝ)*(p n).toReal) :
    IsProbabilityMeasure (poissonReverseWeightedMeasure ν) := by
  constructor
  unfold poissonReverseWeightedMeasure
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have he (x:NNReal) : ENNReal.ofReal (Real.exp (x:ℝ)) =
      ∑' n:ℕ,ENNReal.ofReal ((x:ℝ)^n/(n.factorial:ℝ)) := by
    have hs : HasSum (fun n:ℕ=>(x:ℝ)^n/(n.factorial:ℝ)) (Real.exp (x:ℝ)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp _
    rw [← hs.tsum_eq,ENNReal.ofReal_tsum_of_nonneg (fun _=>by positivity) hs.summable]
  simp_rw [he]
  rw [lintegral_tsum (fun n => ((NNReal.continuous_coe.measurable.pow_const n).div_const _).aemeasurable.ennreal_ofReal)]
  have hn (n:ℕ) : (∫⁻ x:NNReal,ENNReal.ofReal ((x:ℝ)^n/(n.factorial:ℝ)) ∂ν)=p n := by
    rw [← ofReal_integral_eq_lintegral_ofReal ((hm n).1.div_const _)
        (Eventually.of_forall fun _=>by positivity),integral_div,(hm n).2,
      mul_div_cancel_left₀ (p n).toReal (show (n.factorial:ℝ)≠0 by exact_mod_cast Nat.factorial_ne_zero n),
      ENNReal.ofReal_toReal (p.apply_ne_top n)]
  simp_rw [hn,PMF.tsum_coe]

/-- Math Workspace anchor: h-e152c89a3e873c82。仅定理17.2已证子结果；Stieltjes代表测度存在性未证。 -/
theorem poisson_reverse_weight_actual_mixture (ν : Measure NNReal) (p : PMF ℕ)
    (hm : ∀ n:ℕ, Integrable (fun x:NNReal=>(x:ℝ)^n) ν ∧
      (∫ x:NNReal,(x:ℝ)^n ∂ν)=(n.factorial:ℝ)*(p n).toReal) :
    IsMixedPoisson p.toMeasure := by
  let μ := poissonReverseWeightedMeasure ν
  letI : IsProbabilityMeasure μ := poisson_reverse_weight_probability ν p hm
  refine ⟨μ,inferInstance,?_⟩
  unfold mixedPoissonMeasure
  congr 1
  ext n
  have h := poisson_weighted_moment_eq μ n
  rw [show poissonWeightedMeasure μ=ν from poisson_reverse_weight_roundtrip ν,(hm n).2] at h
  unfold poissonCountMoment mixedPoissonMeasure at h
  rw [measureReal_def,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at h
  have he := mul_left_cancel₀ (show (n.factorial:ℝ)≠0 by exact_mod_cast Nat.factorial_ne_zero n) h
  exact ENNReal.toReal_eq_toReal_iff' (by exact (mixedPoissonPMF μ).apply_ne_top n) (p.apply_ne_top n) |>.mp he

/-- Math Workspace anchor: h-e152c89a3e873c82。仅定理17.2已证子结果；Stieltjes代表测度存在性未证。 -/
theorem mixed_poisson_iff_actual_weighted_moments (p : PMF ℕ) :
    IsMixedPoisson p.toMeasure ↔
      ∃ ν : Measure NNReal, ∀ n:ℕ, Integrable (fun x:NNReal=>(x:ℝ)^n) ν ∧
      (∫ x:NNReal,(x:ℝ)^n ∂ν)=(n.factorial:ℝ)*(p n).toReal := by
  constructor
  · rintro ⟨μ,hμ,he⟩
    letI := hμ
    refine ⟨poissonWeightedMeasure μ,fun n=>⟨poisson_weighted_power_integrable μ n,?_⟩⟩
    rw [←poisson_weighted_moment_eq μ n,he,poissonCountMoment,measureReal_def,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  · rintro ⟨ν,hn⟩
    exact poisson_reverse_weight_actual_mixture ν p hn

end MathLibrary.OpticalCoherence
