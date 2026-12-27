import MathLibrary.Probability.BranchingProcesses.CriticalMarkedSpine
import MathLibrary.Probability.BranchingProcesses.CriticalManyAncestor
import Mathlib.Probability.Distributions.Gamma

open Set Filter Finset MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped BigOperators NNReal ENNReal Topology

namespace MathLibrary.Probability.BranchingProcesses

section IndependentLabels

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

noncomputable def generation_extended_second (X : Label → Ω → ℕ) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, (generation_size n (fun v => X v ω):ℝ≥0∞)^2 ∂μ

private theorem root_partition_generation_second
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν)
    (n k : ℕ) :
    (∫⁻ ω in {ω | X [] ω = k},
      (generation_size (n+1) (fun v => X v ω):ℝ≥0∞)^2 ∂μ) =
      ν {k} * ((k:ℝ≥0∞)*generation_extended_second μ X n+
        (k:ℝ≥0∞)*((k-1:ℕ):ℝ≥0∞)*(generation_extended_mean μ X n)^2) := by
  let R := {ω | X [] ω = k}
  let s := Finset.range k
  let F := fun f : Label → ℕ => (generation_size n f:ℝ≥0∞)
  let Y := fun i ω => F (fun v => X (i::v) ω)
  let a := generation_extended_mean μ X n
  let b := generation_extended_second μ X n
  have hroot : MeasurableSet R := (MeasurableSet.singleton k).preimage (hm [])
  have hF : Measurable F := (measurable_of_countable fun l : ℕ => (l:ℝ≥0∞)).comp
    (measurable_generation_size n)
  have hY : ∀ i, Measurable (Y i) :=
    fun i => hF.comp (measurable_pi_lambda _ fun v => hm (i::v))
  have hS : Measurable (fun ω => ∑ i ∈ s,Y i ω) :=
    Finset.measurable_sum _ fun i _ => hY i
  change (∫⁻ ω in R, (generation_size (n+1) (fun v => X v ω):ℝ≥0∞)^2 ∂μ) = _
  rw [setLIntegral_congr_fun hroot (g := fun ω =>
    (∑ i ∈ s,Y i ω)^2) (fun ω h => by
      change X [] ω = k at h
      rw [generation_size,h,Nat.cast_sum]
      rfl)]
  have hB : (∫⁻ ω in R, (∑ i ∈ s,Y i ω)^2 ∂μ) =
      (k:ℝ≥0∞)*(ν {k}*b) +
      (k:ℝ≥0∞)*((k-1:ℕ):ℝ≥0∞)*(ν {k}*a^2) := by
    have hexp : (fun ω => (∑ i ∈ s,Y i ω)^2) =
      (fun ω => ∑ i ∈ s, ∑ j ∈ s, Y i ω*Y j ω) := by
      funext ω
      rw [pow_two,Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    rw [hexp,lintegral_finset_sum s (f := fun i ω => ∑ j ∈ s,Y i ω*Y j ω)
      (fun i _ => Finset.measurable_sum _ fun j _ => (hY i).mul (hY j))]
    have hinner : ∀ i, (∫⁻ ω in R, ∑ j ∈ s,Y i ω*Y j ω ∂μ) =
        ∑ j ∈ s, ∫⁻ ω in R,Y i ω*Y j ω ∂μ :=
      fun i => lintegral_finset_sum s (fun j _ => (hY i).mul (hY j))
    simp_rw [hinner]
    have hdiag : ∀ i, (∫⁻ ω in R,Y i ω*Y i ω ∂μ) = ν {k}*b := by
      intro i
      simpa [Y,F,b,R,generation_extended_second,pow_two] using
        root_subtree_product_lintegral μ ν X hm hi hlaw (fun _ f => F f * F f)
          (fun _ => hF.mul hF) k {i}
    have hoff : ∀ i j, i ≠ j → (∫⁻ ω in R,Y i ω*Y j ω ∂μ) = ν {k}*a^2 := by
      intro i j hij
      have h := root_subtree_product_lintegral μ ν X hm hi hlaw (fun _ => F)
        (fun _ => hF) k ({i,j}:Finset ℕ)
      simp_rw [Finset.prod_pair hij] at h
      simpa [Y,R,pow_two,a,generation_extended_mean,F] using h
    have hsrow : ∀ i ∈ s, (∑ j ∈ s, ∫⁻ ω in R,Y i ω*Y j ω ∂μ) =
          ν {k}*b + ((k-1:ℕ):ℝ≥0∞)*(ν {k}*a^2) := by
      intro i hi'
      rw [← Finset.add_sum_erase s _ hi',hdiag]
      have hsum : (∑ j ∈ s.erase i, ∫⁻ ω in R,Y i ω*Y j ω ∂μ) =
          ∑ _j ∈ s.erase i, ν {k}*a^2 := by
        apply Finset.sum_congr rfl
        intro j hj
        exact hoff i j (Ne.symm (Finset.mem_erase.mp hj).1)
      rw [hsum,Finset.sum_const,Finset.card_erase_of_mem hi',nsmul_eq_mul]
      simp [s]
    calc
      ∑ i ∈ s, ∑ j ∈ s, ∫⁻ ω in R,Y i ω*Y j ω ∂μ =
        ∑ _i ∈ s, (ν {k}*b + ((k-1:ℕ):ℝ≥0∞)*(ν {k}*a^2)) :=
          Finset.sum_congr rfl hsrow
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]; simp [s]; ring
  rw [hB]
  change (k:ℝ≥0∞)*(ν {k}*b)+(k:ℝ≥0∞)*((k-1:ℕ):ℝ≥0∞)*(ν {k}*a^2) = _
  ring

theorem generation_extended_second_succ
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν) (n : ℕ) :
    generation_extended_second μ X (n+1) =
      offspring_mean ν*generation_extended_second μ X n +
      offspring_factorial_second ν*(generation_extended_mean μ X n)^2 := by
  let E := fun k : ℕ => {ω | X [] ω = k}
  let a := generation_extended_mean μ X n
  let b := generation_extended_second μ X n
  have hU : (⋃ k : ℕ,E k) = univ := by
    ext ω
    simp only [mem_iUnion,mem_univ,iff_true,E,mem_setOf_eq]
    exact ⟨X [] ω,rfl⟩
  have hme : ∀ k, MeasurableSet (E k) :=
    fun k => (MeasurableSet.singleton k).preimage (hm [])
  have hd : Pairwise (fun i j => Disjoint (E i) (E j)) :=
    fun i j hij => Set.disjoint_left.mpr fun ω hi' hj' => hij (hi'.symm.trans hj')
  change (∫⁻ ω,(generation_size (n+1) (fun v => X v ω):ℝ≥0∞)^2 ∂μ) = _
  rw [← setLIntegral_univ,← hU,lintegral_iUnion hme hd]
  have he : ∀ k, (∫⁻ ω in E k,(generation_size (n+1) (fun v => X v ω):ℝ≥0∞)^2 ∂μ) =
      ν {k}*((k:ℝ≥0∞)*b+(k:ℝ≥0∞)*((k-1:ℕ):ℝ≥0∞)*a^2) :=
    fun k => root_partition_generation_second μ ν X hm hi hlaw n k
  simp_rw [he]
  have hnorm : (∑' k : ℕ,ν {k}) = 1 := ν.toPMF.tsum_coe
  have hsplit : (fun k : ℕ => ν {k}*
      ((k:ℝ≥0∞)*b+(k:ℝ≥0∞)*((k-1:ℕ):ℝ≥0∞)*a^2)) =
      (fun k : ℕ => ((k:ℝ≥0∞)*ν {k})*b + ((k:ℝ≥0∞)*((k-1:ℕ):ℝ≥0∞)*ν {k})*a^2) := by
    funext k
    ring
  rw [hsplit,ENNReal.tsum_add,ENNReal.tsum_mul_right,ENNReal.tsum_mul_right]
  rfl

end IndependentLabels

private theorem critical_factorial_second_toReal (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hmean : offspring_mean ν=1)
    (hvar : 0 < ProbabilityTheory.variance (fun k : ℕ => (k:ℝ)) ν) :
    (offspring_factorial_second ν).toReal =
      ProbabilityTheory.variance (fun k : ℕ => (k:ℝ)) ν := by
  have hfin := positive_count_variance_second_moment_finite ν hvar
  rw [offspring_second_moment_decomposition,ENNReal.add_ne_top] at hfin
  have hm : AEStronglyMeasurable (fun k : ℕ => (k:ℝ)) ν :=
    (measurable_of_countable _).aestronglyMeasurable
  have hLp := memLp_two_of_variance_ne_zero hm hvar.ne'
  have h1 : (∫ k : ℕ, (k:ℝ) ∂ν) = (offspring_mean ν).toReal := by
    have hme : AEMeasurable (fun k : ℕ => (k:ℝ≥0∞)) ν := (measurable_of_countable _).aemeasurable
    have ht : ∀ᵐ k : ℕ ∂ν, (k:ℝ≥0∞) < ∞ :=
      ae_of_all _ fun k => ENNReal.natCast_lt_top k
    simpa [← offspring_mean_eq_lintegral] using integral_toReal hme ht
  have h2 : (∫ k : ℕ, (k:ℝ)^2 ∂ν) = (offspring_second_moment ν).toReal := by
    have hme : AEMeasurable (fun k : ℕ => (k:ℝ≥0∞)^2) ν :=
      (measurable_of_countable _).aemeasurable
    have ht : ∀ᵐ k : ℕ ∂ν, (k:ℝ≥0∞)^2 < ∞ :=
      ae_of_all _ fun k => ENNReal.pow_lt_top (ENNReal.natCast_lt_top k)
    simpa [ENNReal.toReal_pow,← offspring_second_moment_eq_lintegral] using integral_toReal hme ht
  rw [ProbabilityTheory.variance_eq_sub hLp]
  change _ = (∫ k : ℕ, (k:ℝ)^2 ∂ν) - (∫ k : ℕ, (k:ℝ) ∂ν)^2
  rw [h1,h2,offspring_second_moment_decomposition,ENNReal.toReal_add hfin.1 hfin.2,hmean]
  simp

theorem critical_generation_second {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v)=ν)
    (hmean : offspring_mean ν=1)
    (hvar : 0 < ProbabilityTheory.variance (fun k : ℕ => (k:ℝ)) ν)
    (n : ℕ) :
    generation_extended_second μ X n = 1+(n:ℝ≥0∞)*
      ENNReal.ofReal (ProbabilityTheory.variance (fun k : ℕ => (k:ℝ)) ν) := by
  have hfin := positive_count_variance_second_moment_finite ν hvar
  rw [offspring_second_moment_decomposition,ENNReal.add_ne_top] at hfin
  have hv := critical_factorial_second_toReal ν hmean hvar
  have he : offspring_factorial_second ν =
      ENNReal.ofReal (ProbabilityTheory.variance (fun k : ℕ => (k:ℝ)) ν) := by
    rw [← hv, ENNReal.ofReal_toReal hfin.1]
  induction n with
  | zero => simp [generation_extended_second,generation_size]
  | succ n ih =>
    rw [generation_extended_second_succ μ ν X hm hi hlaw,
      generation_extended_mean_eq_pow μ ν X hm hi hlaw,hmean,one_pow,one_mul,one_pow,mul_one,ih,he]
    push_cast
    ring


abbrev SpineOriginalSpace := Label → ℕ
abbrev SpineMarkedSpace := (ℕ → SpinePick) × SpineOriginalSpace
noncomputable def spine_original_measure (ν : Measure ℕ) : Measure SpineOriginalSpace :=
  infinitePi (fun _ : Label => ν)
instance spine_original_probability (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (spine_original_measure ν) := by
  unfold spine_original_measure
  infer_instance
abbrev spine_original_X (v : Label) (y : SpineOriginalSpace) := y v
abbrev spine_marked_count (n : ℕ) (z : SpineMarkedSpace) : ℕ :=
  generation_size n (marked_spine_family z.1 z.2)

private theorem original_indep (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    iIndepFun spine_original_X (spine_original_measure ν) :=
  iIndepFun_infinitePi (P := fun _ : Label => ν) (fun _ => measurable_id)

private theorem original_law (ν : Measure ℕ) [IsProbabilityMeasure ν] (v : Label) :
    (spine_original_measure ν).map (spine_original_X v)=ν := infinitePi_map_eval _ _

theorem measurable_marked_count (n : ℕ) : Measurable (spine_marked_count n) :=
  (measurable_generation_size n).comp measurable_marked_spine_family

/-- Exact count distribution of the actual infinite marked construction
equals that of the unmarked tree tilted by the generation size. -/
theorem marked_count_law_eq (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hmean : offspring_mean ν=1) (n : ℕ) :
    (marked_spine_space ν hmean).map (spine_marked_count n) =
      (generation_size_biased_measure (spine_original_measure ν) spine_original_X n).map
        (generation_size n) := by
  apply Measure.ext
  intro B hB
  rw [Measure.map_apply (measurable_marked_count n) hB,Measure.map_apply (measurable_generation_size n) hB]
  let j : Fin (n+1) := ⟨n,Nat.lt_succ_self n⟩
  let T : Set (ObservedPrefix n) := {T | (T j).card ∈ B}
  have h := marked_prefix_size_bias_marginal ν hmean n T
  have he (y : SpineOriginalSpace) : ((observed_prefix n y) j).card = generation_size n y :=
    typed_frontier_card n y
  simpa only [T,Set.preimage,Set.mem_setOf_eq,he,spine_marked_count,spine_original_measure,spine_original_X] using h

/-- Size bias identity for every real-valued count observable. This uses
the actual measures, not an assumed identity for expectations. -/
theorem marked_count_integral (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hmean : offspring_mean ν=1) (n : ℕ) (f : ℕ → ℝ) :
    (∫ z : SpineMarkedSpace, f (spine_marked_count n z) ∂marked_spine_space ν hmean) =
      ∫ y : SpineOriginalSpace,(generation_size n y:ℝ)*f (generation_size n y)
        ∂spine_original_measure ν := by
  rw [← integral_map (measurable_marked_count n).aemeasurable
    (measurable_of_countable f).aestronglyMeasurable,marked_count_law_eq ν hmean n,
    integral_map (measurable_generation_size n).aemeasurable
      (measurable_of_countable f).aestronglyMeasurable]
  unfold generation_size_biased_measure
  exact integral_withDensity_eq_integral_smul
    ((measurable_of_countable fun k : ℕ => (k:ℝ≥0)).comp (measurable_generation_size n)) _

/-- The first conclusion of Proposition 7.4 for the actual marked tree. -/
theorem marked_generation_mean (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hmean : offspring_mean ν=1)
    (hvar : 0 < ProbabilityTheory.variance (fun k : ℕ => (k:ℝ)) ν) (n : ℕ) :
    (∫ z : SpineMarkedSpace,(spine_marked_count n z:ℝ) ∂marked_spine_space ν hmean) =
      1+(n:ℝ)*ProbabilityTheory.variance (fun k : ℕ => (k:ℝ)) ν := by
  rw [marked_count_integral ν hmean n (fun k => (k:ℝ))]
  simp_rw [← pow_two]
  have h := critical_generation_second (spine_original_measure ν) ν spine_original_X
    (fun _ => measurable_pi_apply _) (original_indep ν) (original_law ν) hmean hvar n
  change (∫⁻ y : SpineOriginalSpace,(generation_size n y:ℝ≥0∞)^2 ∂spine_original_measure ν) = _ at h
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => sq_nonneg (generation_size n y:ℝ))
    (((measurable_of_countable fun k : ℕ => (k:ℝ)^2).comp (measurable_generation_size n)).aestronglyMeasurable)]
  simp_rw [ENNReal.ofReal_pow (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  rw [h,ENNReal.toReal_add ENNReal.one_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top),
    ENNReal.toReal_one,ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal hvar.le]

/-- Actual scaled conditional population size on the nonnegative reals. -/
noncomputable def conditional_nn_generation (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (n : ℕ) (hp : 0 < branching_survival_probability (spine_original_measure ν) spine_original_X n) :
    ProbabilityMeasure ℝ≥0 :=
  ⟨(generation_survival_measure (spine_original_measure ν) spine_original_X n).map
      (fun y => Real.toNNReal (scaled_generation spine_original_X n y)),
    by
      letI := generation_survival_measure_isProbability (spine_original_measure ν) spine_original_X n hp
      exact Measure.isProbabilityMeasure_map
        (measurable_real_toNNReal.comp (measurable_scaled_generation spine_original_X
          (fun _ => measurable_pi_apply _) n)).aemeasurable⟩

theorem spine_original_survival_positive (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hmean : offspring_mean ν=1)
    (hvar : 0 < ProbabilityTheory.variance (fun k : ℕ => (k:ℝ)) ν) (n : ℕ) :
    0 < branching_survival_probability (spine_original_measure ν) spine_original_X n :=
  ((branching_critical_survival_controls (spine_original_measure ν) ν spine_original_X
    (fun _ => measurable_pi_apply _) (original_indep ν) (original_law ν) hmean
    (positive_count_variance_second_moment_finite ν hvar) hvar).1 n).1

noncomputable def spine_exponential_nn_probability (r : ℝ) (hr : 0 < r) :
    ProbabilityMeasure ℝ≥0 := ⟨nn_exponential r,nn_exponential_probability r hr⟩

/-- Genuine conditional weak convergence on the original size scale,
from the previously derived Yaglom law and Laplace uniqueness. -/
theorem critical_conditional_nn_weak (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hmean : offspring_mean ν=1)
    (hvar : 0 < ProbabilityTheory.variance (fun k : ℕ => (k:ℝ)) ν) :
    let a := ProbabilityTheory.variance (fun k : ℕ => (k:ℝ)) ν / 2
    Tendsto (fun n => conditional_nn_generation ν n (spine_original_survival_positive ν hmean hvar n))
      atTop (𝓝 (spine_exponential_nn_probability a⁻¹ (inv_pos.mpr (div_pos hvar (by norm_num))))) := by
  dsimp only
  let a := ProbabilityTheory.variance (fun k : ℕ => (k:ℝ)) ν/2
  have ha : 0 < a := div_pos hvar (by norm_num)
  apply nn_probability_tendsto_of_laplace
  intro j
  have he (n : ℕ) :
      ∫ y, nn_laplace_test (j:ℝ≥0) y ∂(conditional_nn_generation ν n
        (spine_original_survival_positive ν hmean hvar n):Measure ℝ≥0) =
      ∫ y, Real.exp (-(j:ℝ)*scaled_generation spine_original_X n y)
        ∂generation_survival_measure (spine_original_measure ν) spine_original_X n := by
    change (∫ y, nn_laplace_test (j:ℝ≥0) y ∂(generation_survival_measure
      (spine_original_measure ν) spine_original_X n).map (Real.toNNReal ∘ scaled_generation spine_original_X n)) = _
    rw [integral_map (measurable_real_toNNReal.comp (measurable_scaled_generation spine_original_X
      (fun _ => measurable_pi_apply _) n)).aemeasurable
      (continuous_nn_laplace_test _).aestronglyMeasurable]
    simp [nn_laplace_test,Real.coe_toNNReal _ (scaled_generation_nonneg spine_original_X n _)]
  simp_rw [he]
  change Tendsto _ _ (𝓝 (∫ y,nn_laplace_test (j:ℝ≥0) y ∂nn_exponential a⁻¹))
  rw [nn_exponential_real_laplace _ (inv_pos.mpr ha)]
  have h := branching_critical_conditional_laplace_limit (spine_original_measure ν) ν spine_original_X
    (fun _ => measurable_pi_apply _) (original_indep ν) (original_law ν)
    hmean hvar (t := (j:ℝ)) (Nat.cast_nonneg j)
  convert h using 2
  push_cast
  field_simp [ha.ne',show 0 < 1+a*(j:ℝ) by positivity]
  ring


/-- The shape-two gamma density is the rate-r exponential density
multiplied by r*x. The statement includes x=0 and negative x. -/
theorem gamma_two_density (r : ℝ) (x : ℝ) :
    gammaPDF 2 r x = ENNReal.ofReal (if x>0 then r^2*x*Real.exp (-(r*x)) else 0) := by
  have hG : Real.Gamma 2 = 1 := by
    norm_num [show (2:ℝ) = (1:ℕ)+1 by norm_num,Real.Gamma_nat_eq_factorial]
  rw [gammaPDF_eq]
  norm_num [hG,Real.rpow_natCast]
  by_cases hx : 0 < x
  · simp [hx,hx.le]
  · by_cases hx0 : x=0
    · simp [hx0]
    · simp [hx,show ¬ 0≤x from not_le.mpr (lt_of_le_of_ne (le_of_not_gt hx) hx0)]

theorem gamma_two_size_bias (r : ℝ) (hr : 0 < r) :
    gammaMeasure 2 r = (expMeasure r).withDensity
      (fun x => ENNReal.ofReal (r*x)) := by
  apply Measure.ext
  intro A hA
  rw [gammaMeasure,withDensity_apply _ hA, withDensity_apply _ hA, expMeasure]
  unfold gammaMeasure
  have hf : Measurable (gammaPDF 1 r) := (measurable_gammaPDFReal 1 r).ennreal_ofReal
  have hg : Measurable (fun x : ℝ => ENNReal.ofReal (r*x)) :=
    (measurable_const.mul measurable_id).ennreal_ofReal
  rw [restrict_withDensity hA,lintegral_withDensity_eq_lintegral_mul _ hf hg]
  apply lintegral_congr
  intro x
  change gammaPDF 2 r x = exponentialPDF r x * ENNReal.ofReal (r*x)
  rw [gamma_two_density r]
  by_cases hx : 0 < x
  · rw [if_pos hx,exponentialPDF_of_nonneg hx.le,← ENNReal.ofReal_mul
      (mul_nonneg hr.le (Real.exp_pos _).le)]
    congr 1
    ring
  · rw [if_neg hx,ENNReal.ofReal_zero,ENNReal.ofReal_eq_zero.mpr
      (mul_nonpos_of_nonneg_of_nonpos hr.le (le_of_not_gt hx)),mul_zero]

noncomputable def gamma_two_nn (r : ℝ) (hr : 0 < r) : ProbabilityMeasure ℝ≥0 :=
  ⟨(gammaMeasure 2 r).map Real.toNNReal,by
    letI := isProbabilityMeasure_gammaMeasure (a:=2) (by norm_num) hr
    exact Measure.isProbabilityMeasure_map measurable_real_toNNReal.aemeasurable⟩

theorem gamma_two_nn_weighted_integral (r : ℝ) (hr : 0 < r) (f : ℝ≥0 → ℝ)
    (hf : Measurable f) :
    (∫ y, f y ∂(gamma_two_nn r hr:Measure ℝ≥0)) =
      r*(∫ y,(y:ℝ)*f y ∂nn_exponential r) := by
  change (∫ y,f y ∂(gammaMeasure 2 r).map Real.toNNReal) = _
  rw [integral_map measurable_real_toNNReal.aemeasurable hf.aestronglyMeasurable,
    gamma_two_size_bias r hr]
  have he : (fun x : ℝ => ENNReal.ofReal (r*x)) =
      fun x => ((Real.toNNReal (r*x)):ℝ≥0∞) := by ext x; rfl
  have hm : Measurable (fun x : ℝ => Real.toNNReal (r*x)) :=
    measurable_real_toNNReal.comp (measurable_const.mul measurable_id)
  rw [he,integral_withDensity_eq_integral_smul hm]
  have hf' : Measurable (fun y : ℝ≥0 => (y:ℝ)*f y) := measurable_subtype_coe.mul hf
  rw [nn_exponential,integral_map measurable_real_toNNReal.aemeasurable
    hf'.aestronglyMeasurable,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  change (Real.toNNReal (r*x):ℝ)*f x.toNNReal = r*((x.toNNReal:ℝ)*f x.toNNReal)
  by_cases hx : 0 ≤ x
  · rw [Real.coe_toNNReal _ hx,Real.coe_toNNReal _ (mul_nonneg hr.le hx)]
    ring
  · simp [Real.toNNReal_of_nonpos (le_of_not_ge hx),
      Real.toNNReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hr.le (le_of_not_ge hx))]

/-- Actual scaled marked-generation law. -/
noncomputable def marked_scaled_generation_law (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hmean : offspring_mean ν=1) (n : ℕ) : ProbabilityMeasure ℝ≥0 :=
  ⟨(marked_spine_space ν hmean).map (fun z => ((spine_marked_count n z:ℝ≥0)/(n:ℝ≥0))),
    Measure.isProbabilityMeasure_map ((measurable_of_countable
      (fun k : ℕ => (k:ℝ≥0)/(n:ℝ≥0))).comp (measurable_marked_count n)).aemeasurable⟩

private theorem weighted_test_norm (t : ℝ≥0) (ht : 0<t) (y : ℝ≥0) :
    ‖(y:ℝ)*nn_laplace_test t y‖ ≤ (t:ℝ)⁻¹ := by
  have ht' : 0 < (t:ℝ) := ht
  have hy : 0≤(y:ℝ) := y.2
  rw [Real.norm_of_nonneg (mul_nonneg hy (nn_laplace_test_nonneg t y))]
  unfold nn_laplace_test
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,inv_eq_one_div]
  apply (div_le_div_iff₀ (Real.exp_pos _) ht').mpr
  simp only [one_mul]
  calc
    (y:ℝ)*t ≤ 1+(t:ℝ)*y := by linarith only [show (y:ℝ)*t=(t:ℝ)*y from mul_comm _ _]
    _ ≤ Real.exp ((t:ℝ)*y) := Real.add_one_le_exp _ |>.trans_eq' (add_comm _ _)

private noncomputable def weighted_laplace_bcf (t : ℝ≥0) (ht : 0<t) : BoundedContinuousFunction ℝ≥0 ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun y => (y:ℝ)*nn_laplace_test t y)
    (NNReal.continuous_coe.mul (continuous_nn_laplace_test t))
    (t:ℝ)⁻¹ (weighted_test_norm t ht)

/-- Exact size-biased Laplace identity at each positive generation,
using the actual conditional law and marked probability. -/
theorem marked_scaled_laplace_identity (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hmean : offspring_mean ν=1)
    (hvar : 0 < ProbabilityTheory.variance (fun k : ℕ => (k:ℝ)) ν)
    (n : ℕ) (hn : 0<n) (t : ℝ≥0) (ht : 0<t) :
    (∫ y, nn_laplace_test t y ∂(marked_scaled_generation_law ν hmean n : Measure ℝ≥0)) =
      ((n:ℝ)*branching_survival_probability (spine_original_measure ν) spine_original_X n)*
      (∫ y, (y:ℝ)*nn_laplace_test t y ∂(conditional_nn_generation ν n
        (spine_original_survival_positive ν hmean hvar n):Measure ℝ≥0)) := by
  let P := spine_original_measure ν
  let A := branching_empty_event spine_original_X n
  let u := branching_survival_probability P spine_original_X n
  let g := fun y : SpineOriginalSpace => Real.toNNReal (scaled_generation spine_original_X n y)
  let f := fun y : ℝ≥0 => (y:ℝ)*nn_laplace_test t y
  have hg : Measurable g := measurable_real_toNNReal.comp
    (measurable_scaled_generation spine_original_X (fun _ => measurable_pi_apply _) n)
  have hf : Measurable f := (NNReal.continuous_coe.mul (continuous_nn_laplace_test t)).measurable
  have hA : MeasurableSet A := measurableSet_branching_empty_event spine_original_X
    (fun _ => measurable_pi_apply _) n
  have hu : 0<u := spine_original_survival_positive ν hmean hvar n
  have he (y : SpineOriginalSpace) : g y = (generation_size n y:ℝ≥0)/(n:ℝ≥0) := by
    apply NNReal.eq
    change (Real.toNNReal (scaled_generation spine_original_X n y):ℝ) = _
    rw [Real.coe_toNNReal _ (scaled_generation_nonneg spine_original_X n y)]
    simp [scaled_generation,spine_original_X]
  have hfi : Integrable (f ∘ g) P :=
    Integrable.of_bound (hf.comp hg).aestronglyMeasurable (t:ℝ)⁻¹
      (ae_of_all _ fun y => weighted_test_norm t ht (g y))
  change (∫ y,nn_laplace_test t y ∂(marked_spine_space ν hmean).map
    ((fun k : ℕ => (k:ℝ≥0)/(n:ℝ≥0)) ∘ spine_marked_count n)) =
    ((n:ℝ)*u)*(∫ y,f y ∂(generation_survival_measure P spine_original_X n).map g)
  rw [integral_map ((measurable_of_countable (fun k : ℕ =>
    (k:ℝ≥0)/(n:ℝ≥0))).comp (measurable_marked_count n)).aemeasurable
    (continuous_nn_laplace_test t).aestronglyMeasurable]
  simp only [Function.comp_apply]
  rw [marked_count_integral ν hmean n (fun k => nn_laplace_test t ((k:ℝ≥0)/(n:ℝ≥0))),
    integral_map hg.aemeasurable hf.aestronglyMeasurable]
  have hzero : (∫ y in A,f (g y) ∂P)=0 := by
    rw [setIntegral_congr_fun hA (show EqOn (fun y => f (g y)) (fun _ => (0:ℝ)) A from by
      intro y hy
      change generation_size n y=0 at hy
      simp [he,hy,f]),integral_zero]
  have hcond : (∫ y,(f ∘ g) y ∂generation_survival_measure P spine_original_X n) =
      u⁻¹*(∫ y,(f ∘ g) y ∂P) := by
    rw [generation_survival_measure,ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,
      smul_eq_mul,setIntegral_compl hA hfi]
    change u⁻¹*(_-_) = _
    rw [show (∫ y in A,(f ∘ g) y ∂P)=0 from hzero,sub_zero]
  change _ = (n*u)*(∫ y,(f ∘ g) y ∂generation_survival_measure P spine_original_X n)
  rw [hcond,← mul_assoc,mul_inv_cancel_right₀ hu.ne',← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with y
  change (generation_size n y:ℝ)*nn_laplace_test t ((generation_size n y:ℝ≥0)/n)=
    (n:ℝ)*((g y:ℝ)*nn_laplace_test t (g y))
  rw [he]
  simp only [NNReal.coe_div,NNReal.coe_natCast]
  field_simp [show (n:ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hn.ne']


/-- Weak convergence of the actual marked-spine generation law to
Gamma(shape 2, rate 1/a), with no additional moment assumptions. -/
theorem marked_scaled_generation_weak (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hmean : offspring_mean ν=1)
    (hvar : 0 < ProbabilityTheory.variance (fun k : ℕ => (k:ℝ)) ν) :
    let a := ProbabilityTheory.variance (fun k : ℕ => (k:ℝ)) ν/2
    Tendsto (fun n => marked_scaled_generation_law ν hmean n) atTop
      (𝓝 (gamma_two_nn a⁻¹ (inv_pos.mpr (div_pos hvar (by norm_num))))) := by
  dsimp only
  let a := ProbabilityTheory.variance (fun k : ℕ => (k:ℝ)) ν/2
  have ha : 0 < a := div_pos hvar (by norm_num)
  apply nn_probability_tendsto_of_laplace
  intro j
  by_cases hj : j=0
  · subst j
    simp [nn_laplace_test]
  have hj' : 0 < (j:ℝ≥0) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj)
  have hweak := critical_conditional_nn_weak ν hmean hvar
  have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak)
    (weighted_laplace_bcf (j:ℝ≥0) hj')
  change Tendsto (fun n => ∫ y, (y:ℝ)*nn_laplace_test (j:ℝ≥0) y
    ∂(conditional_nn_generation ν n (spine_original_survival_positive ν hmean hvar n):Measure ℝ≥0))
    atTop (𝓝 (∫ y,(y:ℝ)*nn_laplace_test (j:ℝ≥0) y ∂nn_exponential a⁻¹)) at ht
  have hs := branching_critical_survival_limit (spine_original_measure ν) ν spine_original_X
    (fun _ => measurable_pi_apply _) (original_indep ν) (original_law ν) hmean hvar
  have hsl : Tendsto (fun n : ℕ => (n:ℝ)*branching_survival_probability
    (spine_original_measure ν) spine_original_X n) atTop (𝓝 a⁻¹) := by
    convert hs using 1
    simp [a,inv_div]
  have h := hsl.mul ht
  rw [← gamma_two_nn_weighted_integral _ (inv_pos.mpr ha) _
    (continuous_nn_laplace_test (j:ℝ≥0)).measurable] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (marked_scaled_laplace_identity ν hmean hvar n hn (j:ℝ≥0) hj').symm


theorem marked_generation_integrable (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hmean : offspring_mean ν=1)
    (hvar : 0 < ProbabilityTheory.variance (fun k : ℕ => (k:ℝ)) ν) (n : ℕ) :
    Integrable (fun z : SpineMarkedSpace => (spine_marked_count n z:ℝ)) (marked_spine_space ν hmean) := by
  apply Integrable.of_integral_ne_zero
  rw [marked_generation_mean ν hmean hvar n]
  positivity

theorem gamma_two_real_support (r : ℝ) :
    ∀ᵐ x ∂gammaMeasure 2 r, 0≤x := by
  rw [ae_iff]
  change gammaMeasure 2 r {x | ¬0≤x}=0
  have he : {x : ℝ | ¬0≤x}=Set.Iio 0 := by ext x; simp
  rw [he,gammaMeasure,withDensity_apply _ measurableSet_Iio,lintegral_gammaPDF_of_nonpos le_rfl]

noncomputable def gamma_two_real (r : ℝ) (hr : 0<r) : ProbabilityMeasure ℝ :=
  ⟨gammaMeasure 2 r,isProbabilityMeasure_gammaMeasure (by norm_num) hr⟩

theorem gamma_two_nn_map_real (r : ℝ) (hr : 0<r) :
    (gamma_two_nn r hr).map NNReal.continuous_coe.measurable.aemeasurable =
      gamma_two_real r hr := by
  apply ProbabilityMeasure.toMeasure_injective
  change ((gammaMeasure 2 r).map Real.toNNReal).map (fun x : ℝ≥0 => (x:ℝ)) = gammaMeasure 2 r
  rw [Measure.map_map NNReal.continuous_coe.measurable measurable_real_toNNReal]
  have he : (NNReal.toReal ∘ Real.toNNReal) =ᵐ[gammaMeasure 2 r] id := by
    filter_upwards [gamma_two_real_support r] with x hx
    exact Real.coe_toNNReal _ hx
  rw [Measure.map_congr he,Measure.map_id]

/-- Weak limit in the usual real-valued population size, with the
exact manuscript density x/a^2 exp(-x/a) on the positive half-line. -/
theorem marked_scaled_generation_real_weak (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hmean : offspring_mean ν=1)
    (hvar : 0 < ProbabilityTheory.variance (fun k : ℕ => (k:ℝ)) ν) :
    let a := ProbabilityTheory.variance (fun k : ℕ => (k:ℝ)) ν/2
    Tendsto (fun n => (marked_scaled_generation_law ν hmean n).map
      NNReal.continuous_coe.measurable.aemeasurable) atTop
      (𝓝 (gamma_two_real a⁻¹ (inv_pos.mpr (div_pos hvar (by norm_num))))) := by
  dsimp only
  let a := ProbabilityTheory.variance (fun k : ℕ => (k:ℝ)) ν/2
  have ha : 0<a := div_pos hvar (by norm_num)
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (marked_scaled_generation_weak ν hmean hvar) NNReal.continuous_coe
  rw [gamma_two_nn_map_real _ (inv_pos.mpr ha)] at h
  exact h

theorem gamma_two_scale_density (a : ℝ) (ha : 0<a) :
    gammaMeasure 2 a⁻¹ = volume.withDensity (fun x =>
      ENNReal.ofReal (if x>0 then x/a^2*Real.exp (-x/a) else 0)) := by
  unfold gammaMeasure
  congr 1
  funext x
  rw [gamma_two_density]
  by_cases hx : 0<x
  · rw [if_pos hx,if_pos hx]
    congr 1
    have he : a⁻¹*x=x/a := by field_simp
    rw [he,neg_div]
    congr 1
    field_simp
  · rw [if_neg hx,if_neg hx]


/-- The real push-forward in the weak theorem is literally the real
random variable Z_n/n on the constructed marked space. -/
theorem marked_scaled_real_law_eq (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hmean : offspring_mean ν=1) (n : ℕ) :
    ((marked_scaled_generation_law ν hmean n).map
      NNReal.continuous_coe.measurable.aemeasurable : Measure ℝ) =
      (marked_spine_space ν hmean).map (fun z => (spine_marked_count n z:ℝ)/n) := by
  change ((marked_spine_space ν hmean).map (fun z =>
    (spine_marked_count n z:ℝ≥0)/(n:ℝ≥0))).map (fun x : ℝ≥0 => (x:ℝ)) = _
  rw [Measure.map_map NNReal.continuous_coe.measurable
    (show Measurable (fun z => (spine_marked_count n z:ℝ≥0)/(n:ℝ≥0)) from
      (measurable_of_countable (fun k : ℕ => (k:ℝ≥0)/(n:ℝ≥0))).comp
        (measurable_marked_count n))]
  congr 1

end MathLibrary.Probability.BranchingProcesses
