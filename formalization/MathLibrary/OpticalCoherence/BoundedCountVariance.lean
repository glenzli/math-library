import MathLibrary.OpticalCoherence.MixedPoissonFactorialMoments

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal ProbabilityTheory Topology
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

def boundedCountTwo (q:NNReal) : Measure ℕ :=
    (((1-q):NNReal):ℝ≥0∞) • Measure.dirac 0 + (q:ℝ≥0∞) • Measure.dirac 2

/-- Math Workspace anchor: h-f9f2067c9dc93993。真实计数概率、阶乘矩和方差。 -/
theorem boundedCountTwo_prob (q:NNReal) (hq:q≤1) : IsProbabilityMeasure (boundedCountTwo q) := by
  constructor
  unfold boundedCountTwo
  simp only [Measure.add_apply,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
  rw [← ENNReal.coe_add]
  rw [add_comm,add_tsub_cancel_of_le hq,ENNReal.coe_one]

/-- Math Workspace anchor: h-f9f2067c9dc93993。真实计数概率、阶乘矩和方差。 -/
theorem boundedCountTwo_integral (q:NNReal) (hq:q≤1) (f:ℕ→ℝ) :
    (∫ n,f n ∂boundedCountTwo q)=(1-(q:ℝ))*f 0+(q:ℝ)*f 2 := by
  unfold boundedCountTwo
  rw [integral_add_measure,integral_smul_measure,integral_smul_measure,integral_dirac,integral_dirac]
  · simp only [ENNReal.coe_toReal,NNReal.coe_sub hq,smul_eq_mul,NNReal.coe_one]
  · exact (integrable_dirac (f:=f) (by simp)).smul_measure ENNReal.coe_ne_top
  · exact (integrable_dirac (f:=f) (by simp)).smul_measure ENNReal.coe_ne_top

theorem boundedCountTwo_finite_second (q:NNReal) :
    MemLp (fun n:ℕ=>(n:ℝ)) 2 (boundedCountTwo q) := by
  apply (memLp_two_iff_integrable_sq (by fun_prop)).2
  unfold boundedCountTwo
  apply Integrable.add_measure
  · exact (integrable_dirac (f:=fun n:ℕ=>(n:ℝ)^2) (by simp)).smul_measure ENNReal.coe_ne_top
  · exact (integrable_dirac (f:=fun n:ℕ=>(n:ℝ)^2) (by simp)).smul_measure ENNReal.coe_ne_top

/-- Math Workspace anchor: h-f9f2067c9dc93993。真实计数概率、阶乘矩和方差。 -/
theorem boundedCountTwo_mean_second (q:NNReal) (hq:q≤1) :
    (∫ n:ℕ,(n:ℝ) ∂boundedCountTwo q)=2*(q:ℝ) ∧
    (∫ n:ℕ,(n:ℝ)^2 ∂boundedCountTwo q)=4*(q:ℝ) := by
  constructor
  · rw [boundedCountTwo_integral q hq];norm_num;ring
  · rw [boundedCountTwo_integral q hq];norm_num;ring

/-- Math Workspace anchor: h-f9f2067c9dc93993。真实计数概率、阶乘矩和方差。 -/
theorem boundedCountTwo_variance (q:NNReal) (hq:q≤1) :
    Var[fun n:ℕ=>(n:ℝ);boundedCountTwo q]=4*(q:ℝ)-4*(q:ℝ)^2 := by
  letI := boundedCountTwo_prob q hq
  rw [variance_eq_sub (boundedCountTwo_finite_second q)]
  simp only [Pi.pow_apply]
  rw [(boundedCountTwo_mean_second q hq).1,(boundedCountTwo_mean_second q hq).2]
  ring

/-- Math Workspace anchor: h-f9f2067c9dc93993。真实计数概率、阶乘矩和方差。 -/
theorem boundedCountTwo_all_masses (q:NNReal) (n:ℕ) :
    boundedCountTwo q {n}=(if n=0 then (((1-q):NNReal):ℝ≥0∞) else if n=2 then (q:ℝ≥0∞) else 0) := by
  unfold boundedCountTwo
  simp only [Measure.add_apply,Measure.smul_apply,smul_eq_mul,Measure.dirac_apply',measurableSet_singleton,
    Set.indicator_apply,Set.mem_singleton_iff,Pi.one_apply]
  by_cases h0 : n=0
  · subst n;norm_num
  · by_cases h2 : n=2
    · subst n;norm_num
    · simp [h0,h2,Ne.symm h0,Ne.symm h2]

theorem boundedCountTwo_masses (q:NNReal) :
    boundedCountTwo q {1}=0 ∧ boundedCountTwo q {2}=(q:ℝ≥0∞) ∧ boundedCountTwo q {3}=0 := by
  simp [boundedCountTwo_all_masses]

/-- Math Workspace anchor: h-f9f2067c9dc93993。真实计数概率、阶乘矩和方差。 -/
theorem boundedCountTwo_reject_moment (q:NNReal) (hq:0<q) :
    poissonCountMoment (boundedCountTwo q) 1=0 ∧
      poissonCountMoment (boundedCountTwo q) 2=2*(q:ℝ) ∧
      poissonCountMoment (boundedCountTwo q) 3=0 ∧
      poissonCountMoment (boundedCountTwo q) 1*poissonCountMoment (boundedCountTwo q) 3 <
        (poissonCountMoment (boundedCountTwo q) 2)^2 ∧
      ¬IsMixedPoisson (boundedCountTwo q) := by
  obtain ⟨h1,h2,h3⟩ := boundedCountTwo_masses q
  have hb1 : poissonCountMoment (boundedCountTwo q) 1=0 := by simp [poissonCountMoment,measureReal_def,h1]
  have hb2 : poissonCountMoment (boundedCountTwo q) 2=2*(q:ℝ) := by simp [poissonCountMoment,measureReal_def,h2]
  have hb3 : poissonCountMoment (boundedCountTwo q) 3=0 := by simp [poissonCountMoment,measureReal_def,h3]
  refine ⟨hb1,hb2,hb3,?_,?_⟩
  · rw [hb1,hb2,hb3,zero_mul]
    have hq' : 0<(q:ℝ) := hq
    positivity
  · intro hm
    have h := mixed_poisson_moments_logconvex hm 1
    rw [hb1,hb2,hb3] at h
    have hq' : 0<(q:ℝ) := hq
    have hpos := sq_pos_of_pos (mul_pos (by norm_num : (0:ℝ)<2) hq')
    nlinarith

/-- Math Workspace anchor: h-f6331f18e6117b47。真实计数概率、阶乘矩和方差。 -/
theorem bounded_count_quarter_example :
    let ρ := boundedCountTwo (1/4)
    (∫ n:ℕ,(n:ℝ) ∂ρ)=1/2 ∧
    Var[fun n:ℕ=>(n:ℝ);ρ]=3/4 ∧
    (∫ n:ℕ,(n:ℝ) ∂ρ)<Var[fun n:ℕ=>(n:ℝ);ρ] ∧
    poissonCountMoment ρ 1*poissonCountMoment ρ 3<(poissonCountMoment ρ 2)^2 ∧ ¬IsMixedPoisson ρ := by
  dsimp only
  rw [(boundedCountTwo_mean_second (1/4) (by exact_mod_cast (by norm_num : (1:ℝ)/4 ≤ 1))).1,boundedCountTwo_variance (1/4) (by exact_mod_cast (by norm_num : (1:ℝ)/4 ≤ 1))]
  norm_num
  exact ⟨(boundedCountTwo_reject_moment (1/4) (by norm_num)).2.2.2.1,
    (boundedCountTwo_reject_moment (1/4) (by norm_num)).2.2.2.2⟩

/-- Math Workspace anchor: h-f9f2067c9dc93993。真实计数概率、阶乘矩和方差。 -/
theorem bounded_count_fifth_source_exercise :
    let ρ := boundedCountTwo (1/5)
    (∫ n:ℕ,(n:ℝ) ∂ρ)=2/5 ∧
    (∫ n:ℕ,(n:ℝ)^2 ∂ρ)=4/5 ∧
    Var[fun n:ℕ=>(n:ℝ);ρ]=16/25 ∧
    Var[fun n:ℕ=>(n:ℝ);ρ]-(∫ n:ℕ,(n:ℝ) ∂ρ)=6/25 ∧
    (∫ n:ℕ,(n:ℝ) ∂ρ)<Var[fun n:ℕ=>(n:ℝ);ρ] ∧
    poissonCountMoment ρ 1=0 ∧ poissonCountMoment ρ 2=2/5 ∧ poissonCountMoment ρ 3=0 ∧
    poissonCountMoment ρ 1*poissonCountMoment ρ 3<(poissonCountMoment ρ 2)^2 ∧ ¬IsMixedPoisson ρ := by
  dsimp only
  have h := boundedCountTwo_reject_moment (1/5) (by norm_num)
  rw [(boundedCountTwo_mean_second (1/5) (by exact_mod_cast (by norm_num : (1:ℝ)/5 ≤ 1))).1,
    (boundedCountTwo_mean_second (1/5) (by exact_mod_cast (by norm_num : (1:ℝ)/5 ≤ 1))).2,boundedCountTwo_variance (1/5) (by exact_mod_cast (by norm_num : (1:ℝ)/5 ≤ 1))]
  norm_num at h ⊢
  exact h

end MathLibrary.OpticalCoherence
