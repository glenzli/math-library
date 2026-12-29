import MathLibrary.OpticalCoherence.MixedPoissonSimpleExamples
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal ProbabilityTheory Topology
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

theorem poisson_kernel_succ_factorial (x:NNReal) (n:ℕ) :
    ((n:ℝ)+1)*poissonPMFReal x (n+1)=(x:ℝ)*poissonPMFReal x n := by
  unfold poissonPMFReal
  rw [Nat.factorial_succ,pow_succ]
  push_cast
  field_simp [show (n.factorial:ℝ)≠0 by exact_mod_cast Nat.factorial_ne_zero n,
    show (n:ℝ)+1≠0 by positivity]

/-- Math Workspace anchor: h-f6331f18e6117b47。真实计数概率、阶乘矩和方差。 -/
theorem poisson_first_factorial_hasSum (x:NNReal) :
    HasSum (fun n:ℕ=>(n:ℝ)*poissonPMFReal x n) (x:ℝ) := by
  apply (hasSum_nat_add_iff' 1).mp
  simp only [Finset.sum_range_one,Nat.cast_zero,zero_mul,sub_zero]
  convert (poissonPMFRealSum x).mul_left (x:ℝ) using 1
  · funext n
    push_cast
    exact poisson_kernel_succ_factorial x n
  · ring

/-- Math Workspace anchor: h-f6331f18e6117b47。真实计数概率、阶乘矩和方差。 -/
theorem poisson_second_factorial_hasSum (x:NNReal) :
    HasSum (fun n:ℕ=>(n:ℝ)*((n:ℝ)-1)*poissonPMFReal x n) ((x:ℝ)^2) := by
  apply (hasSum_nat_add_iff' 2).mp
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,Nat.cast_zero,zero_mul,
    Nat.cast_one,sub_self,mul_zero,add_zero,sub_zero]
  convert (poissonPMFRealSum x).mul_left ((x:ℝ)^2) using 1
  · funext n
    push_cast
    calc
      _ = ((n:ℝ)+1)*(((n:ℝ)+1)+1)*poissonPMFReal x ((n+1)+1) := by
        congr 1; ring
      _ = ((n:ℝ)+1)*(((n:ℝ)+1+1)*poissonPMFReal x ((n+1)+1)) := by ring
      _ = ((n:ℝ)+1)*((x:ℝ)*poissonPMFReal x (n+1)) := by rw [← Nat.cast_succ,poisson_kernel_succ_factorial]
      _ = (x:ℝ)*(((n:ℝ)+1)*poissonPMFReal x (n+1)) := by ring
      _ = _ := by rw [poisson_kernel_succ_factorial];ring
  · ring

theorem factorial_two_nonnegative (n:ℕ) : 0≤(n:ℝ)*((n:ℝ)-1) := by
  cases n with
  | zero => simp
  | succ n =>
    push_cast
    rw [add_sub_cancel_right]
    positivity

/-- Math Workspace anchor: h-f6331f18e6117b47。真实计数概率、阶乘矩和方差。 -/
theorem mixed_poisson_lintegral_test (μ:Measure NNReal) [IsProbabilityMeasure μ] (f:ℕ→ℝ≥0∞) :
    (∫⁻ n:ℕ,f n ∂mixedPoissonMeasure μ) =
      ∫⁻ x, ∑' n:ℕ, f n * ENNReal.ofReal (poissonPMFReal x n) ∂μ := by
  rw [lintegral_countable']
  simp_rw [mixedPoisson_singleton,← lintegral_const_mul _ (poisson_kernel_measurable _).ennreal_ofReal]
  rw [lintegral_tsum (fun n=>(measurable_const.mul (poisson_kernel_measurable n).ennreal_ofReal).aemeasurable)]

/-- Math Workspace anchor: h-f6331f18e6117b47。真实计数概率、阶乘矩和方差。 -/
theorem mixed_poisson_first_lintegral (μ:Measure NNReal) [IsProbabilityMeasure μ] :
    (∫⁻ n:ℕ,ENNReal.ofReal (n:ℝ) ∂mixedPoissonMeasure μ) =
      ∫⁻ x:NNReal,ENNReal.ofReal (x:ℝ) ∂μ := by
  rw [mixed_poisson_lintegral_test]
  congr 1
  funext x
  simp_rw [← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun n=>mul_nonneg (Nat.cast_nonneg _) poissonPMFReal_nonneg)
      (poisson_first_factorial_hasSum x).summable,(poisson_first_factorial_hasSum x).tsum_eq]

/-- Math Workspace anchor: h-f6331f18e6117b47。真实计数概率、阶乘矩和方差。 -/
theorem mixed_poisson_second_factorial_lintegral (μ:Measure NNReal) [IsProbabilityMeasure μ] :
    (∫⁻ n:ℕ,ENNReal.ofReal ((n:ℝ)*((n:ℝ)-1)) ∂mixedPoissonMeasure μ) =
      ∫⁻ x:NNReal,ENNReal.ofReal ((x:ℝ)^2) ∂μ := by
  rw [mixed_poisson_lintegral_test]
  congr 1
  funext x
  simp_rw [← ENNReal.ofReal_mul (factorial_two_nonnegative _)]
  rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun n=>mul_nonneg (factorial_two_nonnegative _) poissonPMFReal_nonneg)
      (poisson_second_factorial_hasSum x).summable,(poisson_second_factorial_hasSum x).tsum_eq]

theorem count_square_lintegral_split (ρ:Measure ℕ) :
    (∫⁻ n:ℕ,ENNReal.ofReal ((n:ℝ)^2) ∂ρ)=
      (∫⁻ n:ℕ,ENNReal.ofReal ((n:ℝ)*((n:ℝ)-1)) ∂ρ)+(∫⁻ n:ℕ,ENNReal.ofReal (n:ℝ) ∂ρ) := by
  have h (n:ℕ) : ENNReal.ofReal ((n:ℝ)^2)=
      ENNReal.ofReal ((n:ℝ)*((n:ℝ)-1))+ENNReal.ofReal (n:ℝ) := by
    rw [← ENNReal.ofReal_add (factorial_two_nonnegative n) (Nat.cast_nonneg n)]
    congr 1;ring
  simp_rw [h]
  exact lintegral_add_left (by fun_prop) _

/-- Math Workspace anchor: h-f6331f18e6117b47。真实计数概率、阶乘矩和方差。 -/
theorem mixed_poisson_memLp_two_iff (μ:Measure NNReal) [IsProbabilityMeasure μ] :
    MemLp (fun n:ℕ=>(n:ℝ)) 2 (mixedPoissonMeasure μ) ↔ MemLp (fun x:NNReal=>(x:ℝ)) 2 μ := by
  rw [memLp_two_iff_integrable_sq (by fun_prop),memLp_two_iff_integrable_sq (by fun_prop)]
  constructor
  · intro hn
    refine ⟨(by fun_prop),?_⟩
    apply (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _=>sq_nonneg _)).mpr
    rw [←mixed_poisson_second_factorial_lintegral μ]
    have hf := (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _=>sq_nonneg _)).mp hn.2
    rw [count_square_lintegral_split] at hf
    exact lt_of_le_of_lt le_self_add hf
  · intro hx
    have hmem : MemLp (fun x:NNReal=>(x:ℝ)) 2 μ :=
      (memLp_two_iff_integrable_sq (by fun_prop)).2 hx
    have h1 := (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x:NNReal=>x.coe_nonneg)).mp
      (hmem.integrable (by norm_num)).2
    have h2 := (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _=>sq_nonneg _)).mp hx.2
    refine ⟨(by fun_prop),?_⟩
    apply (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _=>sq_nonneg _)).mpr
    rw [count_square_lintegral_split,mixed_poisson_second_factorial_lintegral,mixed_poisson_first_lintegral]
    exact ENNReal.add_lt_top.mpr ⟨h2,h1⟩

/-- Math Workspace anchor: h-f6331f18e6117b47。真实计数概率、阶乘矩和方差。 -/
theorem mixed_poisson_real_mean (μ:Measure NNReal) [IsProbabilityMeasure μ] :
    (∫ n:ℕ,(n:ℝ) ∂mixedPoissonMeasure μ) = ∫ x:NNReal,(x:ℝ) ∂μ := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun n=>Nat.cast_nonneg n) (by fun_prop),
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x:NNReal=>x.coe_nonneg) (by fun_prop),
      mixed_poisson_first_lintegral]

/-- Math Workspace anchor: h-f6331f18e6117b47。真实计数概率、阶乘矩和方差。 -/
theorem mixed_poisson_real_second_factorial (μ:Measure NNReal) [IsProbabilityMeasure μ] :
    (∫ n:ℕ,(n:ℝ)*((n:ℝ)-1) ∂mixedPoissonMeasure μ) = ∫ x:NNReal,(x:ℝ)^2 ∂μ := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall factorial_two_nonnegative) (by fun_prop),
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _=>sq_nonneg _) (by fun_prop),
      mixed_poisson_second_factorial_lintegral]

/-- Math Workspace anchor: h-f6331f18e6117b47。真实计数概率、阶乘矩和方差。 -/
theorem mixed_poisson_actual_variance (μ:Measure NNReal) [IsProbabilityMeasure μ]
    (h : MemLp (fun n:ℕ=>(n:ℝ)) 2 (mixedPoissonMeasure μ)) :
    Var[fun n:ℕ=>(n:ℝ);mixedPoissonMeasure μ]-(∫ n:ℕ,(n:ℝ) ∂mixedPoissonMeasure μ) =
      (∫ n:ℕ,(n:ℝ)*((n:ℝ)-1) ∂mixedPoissonMeasure μ)-
        (∫ n:ℕ,(n:ℝ) ∂mixedPoissonMeasure μ)^2 ∧
    (∫ n:ℕ,(n:ℝ)*((n:ℝ)-1) ∂mixedPoissonMeasure μ)-
        (∫ n:ℕ,(n:ℝ) ∂mixedPoissonMeasure μ)^2 =
      Var[fun x:NNReal=>(x:ℝ);μ] ∧ 0≤Var[fun x:NNReal=>(x:ℝ);μ] := by
  have hμ := (mixed_poisson_memLp_two_iff μ).mp h
  have hsq := (memLp_two_iff_integrable_sq (by fun_prop)).mp h
  have h1 := h.integrable (by norm_num)
  have h2 : Integrable (fun n:ℕ=>(n:ℝ)*((n:ℝ)-1)) (mixedPoissonMeasure μ) := by
    convert hsq.sub h1 using 1
    funext n; simp only [Pi.sub_apply]; ring
  rw [variance_eq_sub h,variance_eq_sub hμ]
  simp only [Pi.pow_apply]
  have heq : (∫ n:ℕ,(n:ℝ)^2 ∂mixedPoissonMeasure μ) =
      (∫ n:ℕ,(n:ℝ)*((n:ℝ)-1) ∂mixedPoissonMeasure μ)+(∫ n:ℕ,(n:ℝ) ∂mixedPoissonMeasure μ) := by
    rw [← integral_add h2 h1]
    congr 1;funext n;ring
  refine ⟨by rw [heq];ring,?_,?_⟩
  · rw [mixed_poisson_real_mean,mixed_poisson_real_second_factorial]
  · simpa only [variance_eq_sub hμ,Pi.pow_apply] using (variance_nonneg (fun x:NNReal=>(x:ℝ)) μ)

/-- Math Workspace anchor: h-f6331f18e6117b47。真实计数概率、阶乘矩和方差。 -/
theorem underdispersed_not_mixed_poisson (ρ:Measure ℕ)
    (h : MemLp (fun n:ℕ=>(n:ℝ)) 2 ρ)
    (hneg : Var[fun n:ℕ=>(n:ℝ);ρ] < ∫ n:ℕ,(n:ℝ) ∂ρ) : ¬IsMixedPoisson ρ := by
  rintro ⟨μ,hμ,rfl⟩
  letI := hμ
  have he := mixed_poisson_actual_variance μ h
  linarith [he.1,he.2.1,he.2.2]

end MathLibrary.OpticalCoherence
