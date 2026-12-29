import MathLibrary.OpticalCoherence.MixedPoissonHankel
import Mathlib.Probability.ProbabilityMassFunction.Monad

open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal NNReal ProbabilityTheory Topology
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

/-- Math Workspace anchor: h-5d9c6f7c14296c10。源对象的真实混合泊松概率及测度断言。 -/
theorem fixed_intensity_poisson (x : NNReal) :
    mixedPoissonMeasure (Measure.dirac x)=poissonMeasure x := by
  unfold mixedPoissonMeasure poissonMeasure
  congr 1
  ext n
  change (∫⁻ y:NNReal, ENNReal.ofReal (poissonPMFReal y n) ∂Measure.dirac x) = (poissonPMF x) n
  rw [lintegral_dirac,poissonPMFReal_ofReal_eq_poissonPMF]

/-- Math Workspace anchor: h-5d9c6f7c14296c10。源对象的真实混合泊松概率及测度断言。 -/
theorem fixed_poisson_count_moment (x : NNReal) (n : ℕ) :
    poissonCountMoment (poissonMeasure x) n = Real.exp (-(x:ℝ))*(x:ℝ)^n := by
  rw [← fixed_intensity_poisson,poissonCountMoment,mixedPoisson_mass_real,integral_dirac]
  unfold poissonPMFReal
  field_simp [show (n.factorial:ℝ)≠0 by exact_mod_cast Nat.factorial_ne_zero n]

theorem rank_vecMulVec_one_of_entry {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u : ι→ℝ) (v : κ→ℝ) (i:ι) (j:κ) (hu:u i≠0) (hv:v j≠0) :
    (Matrix.vecMulVec u v).rank=1 := by
  have hle := Matrix.rank_vecMulVec_le u v
  by_contra h
  have hz : (Matrix.vecMulVec u v).rank=0 := by omega
  rw [Matrix.rank_eq_finrank_span_cols,Submodule.finrank_eq_zero] at hz
  have hmem : (Matrix.vecMulVec u v).col j ∈
      Submodule.span ℝ (Set.range (Matrix.vecMulVec u v).col) :=
    Submodule.subset_span ⟨j,rfl⟩
  rw [hz,Submodule.mem_bot] at hmem
  have hh := congrFun hmem i
  simp only [Matrix.col_apply,Matrix.vecMulVec_apply,Pi.zero_apply] at hh
  exact (mul_ne_zero hu hv) hh

/-- Math Workspace anchor: h-5d9c6f7c14296c10。源对象的真实混合泊松概率及测度断言。 -/
theorem fixed_poisson_hankel_outer (x : NNReal) (r d : ℕ) :
    poissonHankel (poissonMeasure x) r d =
      Matrix.vecMulVec (fun i:Fin (r+1)=>Real.exp (-(x:ℝ))*(x:ℝ)^d*(x:ℝ)^(i:ℕ))
        (fun j:Fin (r+1)=>(x:ℝ)^(j:ℕ)) := by
  ext i j
  rw [poissonHankel,fixed_poisson_count_moment,Matrix.vecMulVec_apply,pow_add,pow_add]
  ring

/-- Math Workspace anchor: h-5d9c6f7c14296c10。源对象的真实混合泊松概率及测度断言。 -/
theorem fixed_poisson_hankel_rank (x : NNReal) (hx : 0<x) (r d : ℕ) :
    (poissonHankel (poissonMeasure x) r d).rank=1 := by
  rw [fixed_poisson_hankel_outer]
  apply rank_vecMulVec_one_of_entry _ _ (0:Fin (r+1)) (0:Fin (r+1))
  · simp only [Fin.val_zero,pow_zero,mul_one]
    positivity
  · simp

/-- Math Workspace anchor: h-5d9c6f7c14296c10。源对象的真实混合泊松概率及测度断言。 -/
theorem fixed_poisson_logconvex_equality (x : NNReal) (n : ℕ) :
    poissonCountMoment (poissonMeasure x) n*poissonCountMoment (poissonMeasure x) (n+2) =
      (poissonCountMoment (poissonMeasure x) (n+1))^2 := by
  simp_rw [fixed_poisson_count_moment]
  rw [pow_add,pow_succ]
  ring

/-- Math Workspace anchor: h-5d9c6f7c14296c10。源对象的真实混合泊松概率及测度断言。 -/
theorem fixed_poisson_probability_equality (x : NNReal) (n : ℕ) :
    ((n:ℝ)+1)*((poissonMeasure x).real {n+1})^2 =
      ((n:ℝ)+2)*(poissonMeasure x).real {n}*(poissonMeasure x).real {n+2} := by
  have h := poisson_probability_logconvex_scaling (poissonMeasure x) n
  rw [fixed_poisson_logconvex_equality,sub_self] at h
  have hpos : 0 < (n.factorial:ℝ)^2*((n:ℝ)+1) := by positivity
  have hz := (mul_eq_zero.mp h.symm).resolve_left hpos.ne'
  linarith

def twoPointPoissonIntensity (q c : NNReal) : Measure NNReal :=
  (q:ℝ≥0∞) • Measure.dirac 0 + (((1-q):NNReal):ℝ≥0∞) • Measure.dirac c

/-- Math Workspace anchor: h-64c2a21edb169f8b。源对象的真实混合泊松概率及测度断言。 -/
theorem two_point_intensity_prob (q c : NNReal) (hq : q≤1) :
    IsProbabilityMeasure (twoPointPoissonIntensity q c) := by
  constructor
  unfold twoPointPoissonIntensity
  simp only [Measure.add_apply,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
  rw [← ENNReal.coe_add,add_tsub_cancel_of_le hq,ENNReal.coe_one]

theorem two_point_intensity_masses (q c : NNReal) (hc : 0<c) :
    twoPointPoissonIntensity q c {0} = q ∧
    twoPointPoissonIntensity q c {c} = ((1-q):NNReal) := by
  unfold twoPointPoissonIntensity
  simp only [Measure.add_apply,Measure.smul_apply,smul_eq_mul,Measure.dirac_apply',measurableSet_singleton,Set.indicator_apply,Set.mem_singleton_iff,if_true,if_neg hc.ne',if_neg (Ne.symm hc.ne'),Pi.one_apply,mul_one,mul_zero,add_zero,zero_add,true_and]

/-- Math Workspace anchor: h-64c2a21edb169f8b。源对象的真实混合泊松概率及测度断言。 -/
theorem two_point_count_moment (q c : NNReal) (hq : q≤1) (n : ℕ) :
    letI := two_point_intensity_prob q c hq
    poissonCountMoment (mixedPoissonMeasure (twoPointPoissonIntensity q c)) n =
      (q:ℝ)*(if n=0 then 1 else 0) + (1-(q:ℝ))*Real.exp (-(c:ℝ))*(c:ℝ)^n := by
  letI := two_point_intensity_prob q c hq
  letI : IsFiniteMeasure ((q:ℝ≥0∞) • (Measure.dirac (0:NNReal))) := (Measure.dirac (0:NNReal)).smul_finite ENNReal.coe_ne_top
  letI : IsFiniteMeasure ((((1-q):NNReal):ℝ≥0∞) • Measure.dirac c) := (Measure.dirac c).smul_finite ENNReal.coe_ne_top
  have h0 : poissonPMFReal 0 n = if n=0 then 1 else 0 := by
    unfold poissonPMFReal
    by_cases hn : n=0
    · subst n;simp
    · simp [hn,zero_pow hn]
  rw [poissonCountMoment,mixedPoisson_mass_real,twoPointPoissonIntensity,
    integral_add_measure (poisson_kernel_integrable _ n) (poisson_kernel_integrable _ n),
    integral_smul_measure,integral_smul_measure,integral_dirac,integral_dirac,h0]
  simp only [ENNReal.coe_toReal,NNReal.coe_sub hq]
  unfold poissonPMFReal
  push_cast
  simp only [smul_eq_mul]
  by_cases hn : n=0
  · subst n;norm_num
  · rw [if_neg hn]
    field_simp [show (n.factorial:ℝ)≠0 by exact_mod_cast Nat.factorial_ne_zero n]
    ring

/-- Math Workspace anchor: h-64c2a21edb169f8b。源对象的真实混合泊松概率及测度断言。 -/
theorem two_point_logconvex_zero_strict (q c : NNReal) (hq0 : 0<q) (hq1 : q<1) (hc : 0<c) :
    letI := two_point_intensity_prob q c hq1.le
    let ρ := mixedPoissonMeasure (twoPointPoissonIntensity q c)
    poissonCountMoment ρ 0*poissonCountMoment ρ 2-(poissonCountMoment ρ 1)^2 =
      (q:ℝ)*(1-(q:ℝ))*Real.exp (-(c:ℝ))*(c:ℝ)^2 ∧
    0 < poissonCountMoment ρ 0*poissonCountMoment ρ 2-(poissonCountMoment ρ 1)^2 := by
  letI := two_point_intensity_prob q c hq1.le
  dsimp only
  rw [two_point_count_moment q c hq1.le 0,two_point_count_moment q c hq1.le 1,
    two_point_count_moment q c hq1.le 2]
  norm_num
  have hq : 0 < (q:ℝ) := hq0
  have h1 : 0 < 1-(q:ℝ) := sub_pos.mpr (show (q:ℝ)<1 from hq1)
  have hcp : 0 < (c:ℝ) := hc
  constructor
  · ring
  · nlinarith [mul_pos (mul_pos (mul_pos hq h1) (Real.exp_pos (-(c:ℝ)))) (pow_pos hcp 2)]

/-- Math Workspace anchor: h-64c2a21edb169f8b。源对象的真实混合泊松概率及测度断言。 -/
theorem two_point_logconvex_later_equality (q c : NNReal) (hq : q≤1) (n : ℕ) (hn : 0<n) :
    letI := two_point_intensity_prob q c hq
    let ρ := mixedPoissonMeasure (twoPointPoissonIntensity q c)
    poissonCountMoment ρ n*poissonCountMoment ρ (n+2)=(poissonCountMoment ρ (n+1))^2 := by
  letI := two_point_intensity_prob q c hq
  dsimp only
  rw [two_point_count_moment q c hq n,two_point_count_moment q c hq (n+1),
    two_point_count_moment q c hq (n+2)]
  simp only [if_neg hn.ne',if_neg (by omega : n+1≠0),if_neg (by omega : n+2≠0),mul_zero,zero_add]
  rw [pow_add,pow_succ]
  ring

theorem dirac_withDensity_exact {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (a : α) (f : α→ℝ≥0∞) :
    (Measure.dirac a).withDensity f = f a • Measure.dirac a := by
  ext s hs
  rw [withDensity_apply _ hs,Measure.smul_apply]
  by_cases ha : a∈s
  · rw [restrict_dirac' hs,if_pos ha,lintegral_dirac,Measure.dirac_apply_of_mem ha,smul_eq_mul,mul_one]
  · rw [restrict_dirac' hs,if_neg ha,lintegral_zero_measure,(dirac_eq_zero_iff_not_mem hs).mpr ha,smul_eq_mul,mul_zero]

/-- Math Workspace anchor: h-64c2a21edb169f8b。源对象的真实混合泊松概率及测度断言。 -/
theorem two_point_weighted_support_after_positive_power (q c : NNReal)
    (n : ℕ) (hn : 0<n) :
    (poissonWeightedMeasure (twoPointPoissonIntensity q c)).withDensity
      (fun x=>ENNReal.ofReal ((x:ℝ)^n)) =
      ((((1-q):NNReal):ℝ≥0∞)*ENNReal.ofReal (Real.exp (-(c:ℝ))*(c:ℝ)^n)) • Measure.dirac c := by
  unfold poissonWeightedMeasure
  have hf : Measurable (fun x:NNReal=>(poissonExpWeight x:ℝ≥0∞)) := poisson_exp_weight_measurable.coe_nnreal_ennreal
  have hg : Measurable (fun x:NNReal=>ENNReal.ofReal ((x:ℝ)^n)) := by fun_prop
  rw [← withDensity_mul _ hf hg]
  unfold twoPointPoissonIntensity
  rw [withDensity_add_measure,withDensity_smul_measure,withDensity_smul_measure]
  rw [dirac_withDensity_exact 0 _,dirac_withDensity_exact c _]
  simp only [Pi.mul_apply,NNReal.coe_zero,zero_pow hn.ne',ENNReal.ofReal_zero,mul_zero,zero_smul,smul_zero,zero_add]
  have hweight : (poissonExpWeight c:ℝ≥0∞)=ENNReal.ofReal (Real.exp (-(c:ℝ))) := by
    rw [← ENNReal.ofReal_coe_nnreal,poisson_exp_weight_real]
  rw [hweight,← ENNReal.ofReal_mul (Real.exp_pos _).le]
  simp [smul_smul]

/-- Math Workspace anchor: h-5a330af73a652b07。源对象的真实混合泊松概率及测度断言。 -/
theorem poisson_positive_cell_support (n : ℕ) (hn : 0<n) :
    Function.support (fun x:NNReal=>poissonPMFReal x n) = Ioi 0 := by
  ext x
  constructor
  · intro hx
    by_contra hh
    have hx0 : x=0 := le_antisymm (le_of_not_gt hh) bot_le
    exact hx (by simp [hx0,poissonPMFReal,zero_pow hn.ne'])
  · intro hx
    exact (poissonPMFReal_pos hx).ne'

/-- Math Workspace anchor: h-5a330af73a652b07。源对象的真实混合泊松概率及测度断言。 -/
theorem mixed_poisson_positive_tail (μ : Measure NNReal) [IsProbabilityMeasure μ]
    (h : 0<μ (Ioi 0)) (n : ℕ) :
    0 < (mixedPoissonMeasure μ).real {n} := by
  rw [mixedPoisson_mass_real,integral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun _=>poissonPMFReal_nonneg) (poisson_kernel_integrable μ n)]
  by_cases hn : n=0
  · subst n
    have hsub : Ioi (0:NNReal) ⊆ Function.support (fun x:NNReal=>poissonPMFReal x 0) :=
      fun x hx=>(poissonPMFReal_pos hx).ne'
    exact h.trans_le (measure_mono hsub)
  · rw [poisson_positive_cell_support n (Nat.pos_of_ne_zero hn)]
    exact h

/-- Math Workspace anchor: h-5a330af73a652b07。源对象的真实混合泊松概率及测度断言。 -/
theorem mixed_poisson_intensity_nonzero_of_positive_count (μ : Measure NNReal) [IsProbabilityMeasure μ]
    (n : ℕ) (hn : 0<n) (hp : 0<(mixedPoissonMeasure μ).real {n}) :
    0<μ (Ioi 0) := by
  rw [mixedPoisson_mass_real,integral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun _=>poissonPMFReal_nonneg) (poisson_kernel_integrable μ n),
    poisson_positive_cell_support n hn] at hp
  exact hp

/-- Math Workspace anchor: h-5a330af73a652b07。源对象的真实混合泊松概率及测度断言。 -/
theorem no_nontrivial_bounded_mixed_poisson (ρ : Measure ℕ)
    (hpos : ∃ n:ℕ,0<n ∧ 0<ρ.real {n})
    (hbounded : ∃ M:ℕ,∀ n≥M,ρ.real {n}=0) :
    ¬IsMixedPoisson ρ := by
  intro h
  obtain ⟨μ,hμ,rfl⟩ := h
  letI := hμ
  obtain ⟨n,hn,hp⟩ := hpos
  obtain ⟨M,hM⟩ := hbounded
  have hh := mixed_poisson_positive_tail μ (mixed_poisson_intensity_nonzero_of_positive_count μ n hn hp) M
  rw [hM M le_rfl] at hh
  exact (lt_irrefl _ hh)

/-- Math Workspace anchor: h-5a330af73a652b07。源对象的真实混合泊松概率及测度断言。 -/
theorem zero_positive_intensity_is_dirac (μ : Measure NNReal) [IsProbabilityMeasure μ]
    (h : μ (Ioi 0)=0) : μ=Measure.dirac 0 := by
  have hae : (fun x:NNReal=>x) =ᵐ[μ] (fun _=>0) := by
    rw [Filter.EventuallyEq,ae_iff]
    have heq : {x:NNReal | ¬x=0}=Ioi 0 := by ext x;simp [pos_iff_ne_zero]
    rwa [heq]
  have hh : Measure.map (fun x:NNReal=>x) μ = Measure.map (fun _ : NNReal=> (0:NNReal)) μ := Measure.map_congr hae
  rw [show (fun x:NNReal=>x)=id by rfl,Measure.map_id,Measure.map_const,measure_univ,one_smul] at hh
  exact hh

/-- Math Workspace anchor: h-64c2a21edb169f8b。源对象的真实混合泊松概率及测度断言。 -/
theorem two_point_intensity_not_dirac (q c : NNReal) (hq0 : 0<q) (hq1 : q<1) (hc : 0<c) (x:NNReal) :
    twoPointPoissonIntensity q c ≠ Measure.dirac x := by
  intro he
  obtain ⟨h0,hc'⟩ := two_point_intensity_masses q c hc
  rw [he] at h0 hc'
  by_cases hx : x=0
  · subst x
    have hz : (Measure.dirac (0:NNReal)) {c} = 0 :=
      (dirac_eq_zero_iff_not_mem (measurableSet_singleton c)).mpr (by simpa using hc.ne'.symm)
    rw [hz] at hc'
    exact (by exact_mod_cast (tsub_pos_of_lt hq1).ne' : (((1-q):NNReal):ℝ≥0∞)≠0) hc'.symm
  · have hz : (Measure.dirac x) {0} = 0 :=
      (dirac_eq_zero_iff_not_mem (measurableSet_singleton 0)).mpr (by simpa using hx)
    rw [hz] at h0
    exact (by exact_mod_cast hq0.ne' : (q:ℝ≥0∞)≠0) h0.symm

/-- Math Workspace anchor: h-64c2a21edb169f8b。源对象的真实混合泊松概率及测度断言。 -/
theorem two_point_probability_zero_strict (q c : NNReal) (hq0 : 0<q) (hq1 : q<1) (hc : 0<c) :
    letI := two_point_intensity_prob q c hq1.le
    let ρ := mixedPoissonMeasure (twoPointPoissonIntensity q c)
    (ρ.real {1})^2 < 2 * ρ.real {0} * ρ.real {2} := by
  letI := two_point_intensity_prob q c hq1.le
  have h := (two_point_logconvex_zero_strict q c hq0 hq1 hc).2
  rw [poisson_probability_logconvex_scaling] at h
  norm_num at h
  linarith

/-- Math Workspace anchor: h-64c2a21edb169f8b。源对象的真实混合泊松概率及测度断言。 -/
theorem two_point_probability_later_equality (q c : NNReal) (hq : q≤1) (n : ℕ) (hn : 0<n) :
    letI := two_point_intensity_prob q c hq
    let ρ := mixedPoissonMeasure (twoPointPoissonIntensity q c)
    ((n:ℝ)+1)*(ρ.real {n+1})^2=((n:ℝ)+2)*ρ.real {n}*ρ.real {n+2} := by
  letI := two_point_intensity_prob q c hq
  dsimp only
  have h := poisson_probability_logconvex_scaling (mixedPoissonMeasure (twoPointPoissonIntensity q c)) n
  rw [two_point_logconvex_later_equality q c hq n hn,sub_self] at h
  have hpos : 0 < (n.factorial:ℝ)^2*((n:ℝ)+1) := by positivity
  have hz := (mul_eq_zero.mp h.symm).resolve_left hpos.ne'
  linarith

theorem zero_intensity_poisson_dirac : poissonMeasure 0 = Measure.dirac 0 := by
  unfold poissonMeasure
  have h : poissonPMF 0 = PMF.pure 0 := by
    ext n
    rw [←poissonPMFReal_ofReal_eq_poissonPMF,PMF.pure_apply]
    by_cases hn : n=0
    · subst n; simp [poissonPMFReal]
    · simp [hn,poissonPMFReal,zero_pow hn]
  rw [h,PMF.toMeasure_pure]

/-- Math Workspace anchor: h-5a330af73a652b07。源对象的真实混合泊松概率及测度断言。 -/
theorem zero_positive_intensity_zero_count (μ : Measure NNReal) [IsProbabilityMeasure μ]
    (h : μ (Ioi 0)=0) : mixedPoissonMeasure μ = Measure.dirac 0 := by
  have heq := zero_positive_intensity_is_dirac μ h
  subst μ
  rw [fixed_intensity_poisson,zero_intensity_poisson_dirac]

/-- Math Workspace anchor: h-cb2c2ff3238ba407。源对象的真实混合泊松概率及测度断言。 -/
theorem bounded_test_order_not_sufficient (M : ℕ) :
    let ρ := Measure.dirac (2*M+2)
    (∀ r≤M, (poissonHankel ρ r 0).PosSemidef ∧ (poissonHankel ρ r 1).PosSemidef) ∧
      ¬IsMixedPoisson ρ := by
  dsimp only
  constructor
  · intro r hr
    have h (d : ℕ) (hd : d≤1) : poissonHankel (Measure.dirac (2*M+2)) r d = 0 := by
      ext i j
      rw [poissonHankel,poissonCountMoment,measureReal_def]
      have hi : (i:ℕ)≤M := by omega
      have hj : (j:ℕ)≤M := by omega
      have hne : 2*M+2 ≠ (i:ℕ)+(j:ℕ)+d := by omega
      rw [(dirac_eq_zero_iff_not_mem (measurableSet_singleton _)).mpr (by simpa using hne)]
      simp
    rw [h 0 (by omega),h 1 le_rfl]
    exact ⟨Matrix.PosSemidef.zero,Matrix.PosSemidef.zero⟩
  · apply no_nontrivial_bounded_mixed_poisson
    · refine ⟨2*M+2,by omega,?_⟩
      rw [measureReal_def,Measure.dirac_apply_of_mem (by simp)]
      norm_num
    · refine ⟨2*M+3,?_⟩
      intro n hn
      rw [measureReal_def,(dirac_eq_zero_iff_not_mem (measurableSet_singleton n)).mpr]
      · simp
      · simp
        omega

/-- Math Workspace anchor: h-64c2a21edb169f8b。源对象的真实混合泊松概率及测度断言。 -/
theorem two_point_weighted_nonzero (q c : NNReal) (hq : q<1) (hc : 0<c) (n : ℕ) :
    0 < (((1-q):NNReal):ℝ≥0∞)*ENNReal.ofReal (Real.exp (-(c:ℝ))*(c:ℝ)^n) := by
  have h1 : 0 < (((1-q):NNReal):ℝ≥0∞) := by exact_mod_cast tsub_pos_of_lt hq
  have h2 : 0 < ENNReal.ofReal (Real.exp (-(c:ℝ))*(c:ℝ)^n) :=
    ENNReal.ofReal_pos.mpr (mul_pos (Real.exp_pos _) (pow_pos hc n))
  exact ENNReal.mul_pos h1.ne' h2.ne'

end MathLibrary.OpticalCoherence
