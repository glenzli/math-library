import MathLibrary.Probability.BranchingProcesses.PurePowerCriticalSurvival
import MathLibrary.Probability.BranchingProcesses.CriticalManyAncestor
import MathLibrary.Probability.BranchingProcesses.TotalProgeny
import Mathlib.MeasureTheory.Measure.Prokhorov

open Set Filter Finset MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace MathLibrary.Probability.BranchingProcesses

private theorem pure_power_iterates_small {α c x : ℝ} (ha : 0<α)
    (hc : 0<c) (hc1 : c≤1/(1+α)) (hx : x∈Set.Ioc 0 1) (j : ℕ) :
    (pure_power_survival_map α c)^[j] x∈Set.Ioc 0 1 ∧
      (pure_power_survival_map α c)^[j] x≤x := by
  induction j with
  | zero => exact ⟨hx,le_rfl⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have h := pure_power_survival_map_bounds ha hc hc1 ih.1
    exact ⟨⟨h.1,h.2.le.trans ih.1.2⟩,h.2.le.trans ih.2⟩

/-- Uniform Cesàro estimate for actual small iterates of the pure-power
survival function. The power-reciprocal drift is the previously proved
derivative limit, uniformly along every vanishing row. -/
theorem pure_power_iteration_average (x : ℕ → ℝ) {α c : ℝ}
    (ha : 0<α) (hc : 0<c) (hc1 : c≤1/(1+α))
    (hx : ∀ n,x n∈Set.Ioc 0 1) (hxlim : Tendsto x atTop (𝓝 0)) :
    let g := pure_power_survival_map α c
    Tendsto (fun n : ℕ => (n:ℝ)⁻¹*∑ j ∈ Finset.range n,
      ((g^[j+1] (x n))^(-α)-(g^[j] (x n))^(-α))) atTop (𝓝 (α*c)) := by
  dsimp only
  let g := pure_power_survival_map α c
  have hdef := pure_power_reciprocal_drift α c ha
  rw [Metric.tendsto_nhds] at hdef ⊢
  intro ε hε
  have he := hdef (ε/2) (by linarith)
  obtain ⟨U,hU,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp he
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hU
  have hsmall : ∀ᶠ n in atTop,x n<δ := hxlim.eventually (gt_mem_nhds hδ)
  filter_upwards [hsmall,Ici_mem_atTop 1] with n hnsmall hnpos
  have hn' : (0:ℝ)<n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hnpos)
  let d := fun j : ℕ => ((g^[j+1] (x n))^(-α)-(g^[j] (x n))^(-α))
  have hbnd : ∀ j,|d j-α*c|≤ε/2 := by
    intro j
    obtain ⟨hm,hle⟩ := pure_power_iterates_small ha hc hc1 (hx n) j
    have hb : g^[j] (x n) ∈ Metric.ball 0 δ := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hm.1]
      exact hle.trans_lt hnsmall
    have hlt := hsub ⟨hball hb,hm.1⟩
    simpa [d,g,Function.iterate_succ_apply',Real.dist_eq] using hlt.le
  change dist ((n:ℝ)⁻¹*(∑ j ∈ Finset.range n,d j)) (α*c)<ε
  rw [Real.dist_eq]
  have hEq : (n:ℝ)⁻¹*(∑ j ∈ Finset.range n,d j)-α*c =
      (n:ℝ)⁻¹*∑ j ∈ Finset.range n,(d j-α*c) := by
    rw [Finset.sum_sub_distrib (f:=d) (g:=fun _ => α*c),Finset.sum_const,
      Finset.card_range,nsmul_eq_mul]
    field_simp [hn'.ne']
  rw [hEq,abs_mul,abs_of_pos (inv_pos.mpr hn')]
  calc
    (n:ℝ)⁻¹*|∑ j ∈ Finset.range n,(d j-α*c)| ≤
      (n:ℝ)⁻¹*∑ j ∈ Finset.range n,|d j-α*c| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hn'.le)
    _ ≤ (n:ℝ)⁻¹*∑ _j ∈ Finset.range n,ε/2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hbnd j) (inv_nonneg.mpr hn'.le)
    _ = ε/2 := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; field_simp [hn'.ne']
    _ < ε := by linarith

private theorem one_sub_exp_scale_limit (u : ℕ → ℝ) (hu : ∀ n,0<u n)
    (hu0 : Tendsto u atTop (𝓝 0)) (t : ℝ) (ht : 0<t) :
    Tendsto (fun n => (1-Real.exp (-t*u n))/u n) atTop (𝓝 t) := by
  have hn : Tendsto (fun n => -t*u n) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n => ?_⟩
    · simpa using hu0.const_mul (-t)
    · exact mul_ne_zero (neg_ne_zero.mpr ht.ne') (hu n).ne'
  have hd := (Real.hasDerivAt_exp 0).tendsto_slope
  have h := (hd.comp hn).const_mul t
  simp only [Real.exp_zero,mul_one] at h
  refine h.congr fun n => ?_
  rw [Function.comp_apply,slope_def_field,Real.exp_zero,sub_zero]
  field_simp [ht.ne',(hu n).ne']
  ring

/-- The exact moving-iterate ratio underlying Theorem 8.2.
The scale is the actual survival probability sequence, not n^-1. -/
theorem pure_power_moving_iterate_ratio (u : ℕ → ℝ) {α c : ℝ}
    (ha : 0<α) (hc : 0<c) (hc1 : c≤1/(1+α))
    (hu : ∀ n,u n∈Set.Ioc 0 1) (hlim : Tendsto u atTop (𝓝 0))
    (hrec : ∀ n,u (n+1)=pure_power_survival_map α c (u n)) (t : ℝ) (ht : 0<t) :
    let g := pure_power_survival_map α c
    Tendsto (fun n => (g^[n] (1-Real.exp (-t*u n)))/u n) atTop
      (𝓝 ((1+t^(-α))^(-1/α))) := by
  dsimp only
  let g := pure_power_survival_map α c
  let x := fun n => 1-Real.exp (-t*u n)
  have hxp (n : ℕ) : x n∈Set.Ioc 0 1 := by
    have h0 := Real.exp_pos (-t*u n)
    have h1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos ht) (hu n).1)
    exact ⟨by dsimp [x]; linarith,by dsimp [x]; linarith⟩
  have hx0 : Tendsto x atTop (𝓝 0) := by
    have h := Real.continuous_exp.continuousAt.tendsto.comp (hlim.const_mul (-t))
    simpa [x] using tendsto_const_nhds.sub h (a:=(1:ℝ))
  have hxs : Tendsto (fun n => x n/u n) atTop (𝓝 t) :=
    one_sub_exp_scale_limit u (fun n => (hu n).1) hlim t ht
  have hr := pure_power_reciprocal_sequence_limit u ha (fun n => (hu n).1) hlim hrec
  have havg := pure_power_iteration_average x ha hc hc1 hxp hx0
  have htel (n k : ℕ) : ∑ j ∈ Finset.range k,
      ((g^[j+1] (x n))^(-α)-(g^[j] (x n))^(-α)) =
      (g^[k] (x n))^(-α)-(x n)^(-α) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ,ih]; ring
  change Tendsto (fun n : ℕ => (n:ℝ)⁻¹*∑ j ∈ Finset.range n,
    ((g^[j+1] (x n))^(-α)-(g^[j] (x n))^(-α))) atTop (𝓝 (α*c)) at havg
  simp_rw [htel] at havg
  have hac : 0<α*c := mul_pos ha hc
  have hquot := havg.div hr hac.ne'
  simp only [div_self hac.ne'] at hquot
  have hstart := hxs.rpow_const (p:=-α) (Or.inl ht.ne')
  have hsum := hstart.add hquot
  have halg : Tendsto (fun n => (g^[n] (x n)/u n)^(-α)) atTop
      (𝓝 (t^(-α)+1)) := by
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n:ℝ)≠0 := Nat.cast_ne_zero.mpr hn.ne'
    have hu' : 0<u n := (hu n).1
    have hx' : 0<x n := (hxp n).1
    have hv' : 0<g^[n] (x n) := (pure_power_iterates_small ha hc hc1 (hxp n) n).1.1
    rw [Real.div_rpow hx'.le hu'.le,Real.div_rpow hv'.le hu'.le]
    simp only [Pi.div_apply]
    field_simp [hn',(Real.rpow_pos_of_pos hu' (-α)).ne']
    ring
  have hpow := halg.rpow_const (p:=-1/α) (Or.inl (by positivity))
  rw [add_comm] at hpow
  refine hpow.congr fun n => ?_
  have hy := div_pos (pure_power_iterates_small ha hc hc1 (hxp n) n).1.1 (hu n).1
  rw [← Real.rpow_mul hy.le,show -α*(-1/α)=1 by field_simp [ha.ne'],Real.rpow_one]


noncomputable def pure_power_scaled_count {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Label → Ω → ℕ) (n : ℕ) (ω : Ω) : ℝ≥0 :=
  Real.toNNReal (branching_survival_probability μ X n)*
    (generation_size n (fun v => X v ω):ℝ≥0)

theorem measurable_pure_power_scaled_count {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Label → Ω → ℕ) (hm : ∀ v,Measurable (X v)) (n : ℕ) :
    Measurable (pure_power_scaled_count μ X n) :=
  measurable_const.mul ((measurable_of_countable (fun k : ℕ => (k:ℝ≥0))).comp
    ((measurable_generation_size n).comp (measurable_pi_lambda _ hm)))

/-- The probability law of u_n times the actual generation population,
conditioned on actual survival. -/
noncomputable def pure_power_conditional_law {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Label → Ω → ℕ)
    (hm : ∀ v,Measurable (X v)) (n : ℕ)
    (hu : 0<branching_survival_probability μ X n) : ProbabilityMeasure ℝ≥0 :=
  ⟨(generation_survival_measure μ X n).map (pure_power_scaled_count μ X n),by
    letI := generation_survival_measure_isProbability μ X n hu
    exact Measure.isProbabilityMeasure_map (measurable_pure_power_scaled_count μ X hm n).aemeasurable⟩

/-- All actual conditional normalized laws have first extended moment 1.
This gives tightness without any finite second-moment assumption. -/
theorem pure_power_conditional_mean {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {α c : ℝ}
    (ha : 0<α) (ha1 : α≤1) (hc : 0<c) (hc1 : c≤1/(1+α))
    (X : Label → Ω → ℕ) (hm : ∀ v,Measurable (X v)) (hi : iIndepFun X μ)
    (hlaw : ∀ v,μ.map (X v)=(pure_power_offspring α c ha ha1 hc hc1).toMeasure)
    (n : ℕ) (hu : 0<branching_survival_probability μ X n) :
    ∫⁻ y : ℝ≥0,(y:ℝ≥0∞) ∂(pure_power_conditional_law μ X hm n hu:Measure ℝ≥0)=1 := by
  let ν := (pure_power_offspring α c ha ha1 hc hc1).toMeasure
  let A := branching_empty_event X n
  let f := fun ω => (generation_size n (fun v => X v ω):ℝ≥0∞)
  have hf : Measurable f := (measurable_of_countable (fun k : ℕ => (k:ℝ≥0∞))).comp
    ((measurable_generation_size n).comp (measurable_pi_lambda _ hm))
  have hA : MeasurableSet A := measurableSet_branching_empty_event X hm n
  have hM : (∫⁻ ω,f ω ∂μ)=1 := by
    change generation_extended_mean μ X n=1
    rw [generation_extended_mean_eq_pow μ ν X hm hi hlaw,
      pure_power_offspring_mean α c ha ha1 hc hc1,one_pow]
  have hz : ∫⁻ ω in A,f ω ∂μ=0 := by
    rw [setLIntegral_congr_fun hA (g:=fun _ => (0:ℝ≥0∞)) (fun ω hω => by
      change generation_size n (fun v => X v ω)=0 at hω
      simp [f,hω]),lintegral_zero]
  have hrest : ∫⁻ ω in Aᶜ,f ω ∂μ=1 := by
    have h := lintegral_add_compl (μ:=μ) f hA
    rw [hz,zero_add,hM] at h
    exact h
  have hpos : μ Aᶜ ≠ 0 := by
    intro hh
    change 0<(μ Aᶜ).toReal at hu
    simp [hh] at hu
  change (∫⁻ y : ℝ≥0,(y:ℝ≥0∞) ∂(generation_survival_measure μ X n).map
    (pure_power_scaled_count μ X n))=1
  rw [lintegral_map measurable_coe_nnreal_ennreal (measurable_pure_power_scaled_count μ X hm n)]
  have he (ω : Ω) : (pure_power_scaled_count μ X n ω:ℝ≥0∞)=μ Aᶜ*f ω := by
    unfold pure_power_scaled_count
    rw [ENNReal.coe_mul]
    change ENNReal.ofReal (μ Aᶜ).toReal * _ = _
    rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rfl
  simp_rw [he,lintegral_const_mul _ hf]
  rw [generation_survival_measure,ProbabilityTheory.cond,lintegral_smul_measure,smul_eq_mul,hrest,
    mul_one,ENNReal.mul_inv_cancel hpos (measure_ne_top _ _)]

/-- Exact pure-power conditional Laplace transform limit, obtained from
the actual branching PGF and moving iterate ratio. -/
theorem pure_power_conditional_laplace_limit {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {α c : ℝ}
    (ha : 0<α) (ha1 : α≤1) (hc : 0<c) (hc1 : c≤1/(1+α))
    (X : Label → Ω → ℕ) (hm : ∀ v,Measurable (X v)) (hi : iIndepFun X μ)
    (hlaw : ∀ v,μ.map (X v)=(pure_power_offspring α c ha ha1 hc hc1).toMeasure)
    (hp : ∀ n,0<branching_survival_probability μ X n)
    (t : ℝ≥0) (ht : 0<t) :
    Tendsto (fun n => ∫ y, nn_laplace_test t y ∂(pure_power_conditional_law μ X hm n (hp n):Measure ℝ≥0))
      atTop (𝓝 (1-(1+(t:ℝ)^(-α))^(-1/α))) := by
  let u := branching_survival_probability μ X
  let g := pure_power_survival_map α c
  let ν := (pure_power_offspring α c ha ha1 hc hc1).toMeasure
  obtain ⟨hu,hrec,hlim⟩ := pure_power_survival_controls μ ha ha1 hc hc1 X hm hi hlaw
  have ht' : 0<(t:ℝ) := ht
  have hratio := pure_power_moving_iterate_ratio u ha hc hc1 hu hlim hrec (t:ℝ) ht'
  have h := tendsto_const_nhds.sub hratio (a:=(1:ℝ))
  refine h.congr fun n => ?_
  let s := Real.exp (-(t:ℝ)*u n)
  have hs : s∈Set.Icc 0 1 := ⟨(Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr t.2) (hu n).1.le)⟩
  have hFn := generation_survival_transform_iterate μ ν X hm hi hlaw n hs
  have htrans (j : ℕ) : (survival_pgf (fun k => ν.real {k}))^[j] (1-s)=g^[j] (1-s) := by
    have hx : 1-s∈Set.Ioc 0 1 := by
      have hlt : s<1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos ht') (hu n).1)
      exact ⟨sub_pos.mpr hlt,by linarith [hs.1]⟩
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,survival_pgf]
      have hj := (pure_power_iterates_small ha hc hc1 hx j).1
      rw [pure_power_pgf α c ha ha1 hc hc1 ⟨sub_nonneg.mpr hj.2,by linarith [hj.1]⟩,
        sub_sub_cancel]
      unfold g pure_power_survival_map
      ring
  rw [htrans n] at hFn
  have huEq : u n=1-generation_pgf μ X n 0 := by
    rw [generation_pgf_at_zero μ X hm n]
    exact branching_survival_probability_eq μ X hm n
  change 1-g^[n] (1-s)/u n =
    ∫ y,nn_laplace_test t y ∂(generation_survival_measure μ X n).map
      (pure_power_scaled_count μ X n)
  rw [integral_map (measurable_pure_power_scaled_count μ X hm n).aemeasurable
    (continuous_nn_laplace_test t).aestronglyMeasurable]
  have he : (fun ω => nn_laplace_test t (pure_power_scaled_count μ X n ω)) =
    (fun ω => s^generation_size n (fun v => X v ω)) := by
    funext ω
    unfold nn_laplace_test pure_power_scaled_count
    simp only [NNReal.coe_mul,NNReal.coe_natCast,Real.coe_toNNReal _ (hu n).1.le]
    unfold s
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [he,conditioned_generation_pgf μ X hm n hs,← hFn]
  change 1-(1-generation_pgf μ X n s)/u n =
    (generation_pgf μ X n s-generation_pgf μ X n 0)/u n
  rw [huEq]
  have hne : 1-generation_pgf μ X n 0≠0 := huEq ▸ (hu n).1.ne'
  field_simp [hne]
  ring


/-- A first-moment-one family of actual nonnegative probability laws
is tight by the true Markov inequality. -/
theorem nonnegative_mean_one_tight (P : ℕ → ProbabilityMeasure ℝ≥0)
    (hmean : ∀ n, (∫⁻ y : ℝ≥0,(y:ℝ≥0∞) ∂(P n:Measure ℝ≥0))=1) :
    IsTightMeasureSet {μ : Measure ℝ≥0 | ∃ n,μ=(P n:Measure ℝ≥0)} := by
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  by_cases he : ε=∞
  · exact ⟨∅,isCompact_empty,fun μ _ => he ▸ le_top⟩
  let R := (ε⁻¹).toNNReal
  have hR : (R:ℝ≥0∞)=ε⁻¹ := ENNReal.coe_toNNReal (ENNReal.inv_ne_top.mpr hε.ne')
  have hR0 : (R:ℝ≥0∞)≠0 := by rw [hR]; exact ENNReal.inv_ne_zero.mpr he
  refine ⟨Set.Icc 0 R,isCompact_Icc,?_⟩
  rintro μ ⟨n,rfl⟩
  have h := meas_ge_le_lintegral_div (μ:=(P n:Measure ℝ≥0))
    measurable_coe_nnreal_ennreal.aemeasurable hR0 (ENNReal.coe_ne_top (r:=R))
  rw [hmean n,hR,one_div,inv_inv] at h
  apply (measure_mono _).trans h
  intro y hy
  have hy' : R<y := lt_of_not_ge fun hle => hy ⟨y.2,hle⟩
  change ε⁻¹≤(y:ℝ≥0∞)
  rw [← hR]
  exact ENNReal.coe_le_coe.mpr hy'.le

private noncomputable def nn_laplace_bcf (t : ℝ≥0) :
    BoundedContinuousFunction ℝ≥0 ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (nn_laplace_test t)
    (continuous_nn_laplace_test t) 1 (fun y => by
      rw [Real.norm_of_nonneg (nn_laplace_test_nonneg t y)]
      exact nn_laplace_test_le_one t y)

/-- Tightness plus the actual Laplace integral limits constructs an
actual weak probability limit. It then identifies every integer
Laplace test, so convergence is of the entire sequence. -/
theorem pure_power_weak_from_tight (P : ℕ → ProbabilityMeasure ℝ≥0) (α : ℝ)
    (hmean : ∀ n,(∫⁻ y : ℝ≥0,(y:ℝ≥0∞) ∂(P n:Measure ℝ≥0))=1)
    (hL : ∀ t : ℝ≥0,0<t → Tendsto
      (fun n => ∫ y,nn_laplace_test t y ∂(P n:Measure ℝ≥0)) atTop
      (𝓝 (1-(1+(t:ℝ)^(-α))^(-1/α)))) :
    ∃ W : ProbabilityMeasure ℝ≥0,
      Tendsto P atTop (𝓝 W) ∧ ∀ t : ℝ≥0,0<t →
        (∫ y,nn_laplace_test t y ∂(W:Measure ℝ≥0))=1-(1+(t:ℝ)^(-α))^(-1/α) := by
  have htight := nonnegative_mean_one_tight P hmean
  have he : {((μ : ProbabilityMeasure ℝ≥0):Measure ℝ≥0) | μ∈Set.range P} =
      {μ : Measure ℝ≥0 | ∃ n,μ=(P n:Measure ℝ≥0)} := by
    ext μ
    constructor
    · rintro ⟨Q,⟨n,rfl⟩,rfl⟩
      exact ⟨n,rfl⟩
    · rintro ⟨n,rfl⟩
      exact ⟨P n,⟨n,rfl⟩,rfl⟩
  have hcomp : IsCompact (closure (Set.range P)) :=
    isCompact_closure_of_isTightMeasureSet (he.symm ▸ htight)
  obtain ⟨W,_,φ,hφ,hconv⟩ := hcomp.tendsto_subseq (fun n => subset_closure (Set.mem_range_self n))
  have hW (t : ℝ≥0) (ht : 0<t) :
      (∫ y,nn_laplace_test t y ∂(W:Measure ℝ≥0))=1-(1+(t:ℝ)^(-α))^(-1/α) := by
    have hw := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hconv) (nn_laplace_bcf t)
    have h := (hL t ht).comp hφ.tendsto_atTop
    exact tendsto_nhds_unique hw h
  refine ⟨W,?_,hW⟩
  apply nn_probability_tendsto_of_laplace
  intro j
  by_cases hj : j=0
  · subst j
    simp [nn_laplace_test]
  have hj' : 0<(j:ℝ≥0) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj)
  rw [hW _ hj']
  exact hL _ hj'

/-- True weak convergence and probability existence for the normalized
surviving population of the constructed pure-power critical family. -/
theorem pure_power_conditional_weak {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {α c : ℝ}
    (ha : 0<α) (ha1 : α≤1) (hc : 0<c) (hc1 : c≤1/(1+α))
    (X : Label → Ω → ℕ) (hm : ∀ v,Measurable (X v)) (hi : iIndepFun X μ)
    (hlaw : ∀ v,μ.map (X v)=(pure_power_offspring α c ha ha1 hc hc1).toMeasure) :
    let hp := fun n => ((pure_power_survival_controls μ ha ha1 hc hc1 X hm hi hlaw).1 n).1
    ∃ W : ProbabilityMeasure ℝ≥0,
      Tendsto (fun n => pure_power_conditional_law μ X hm n (hp n)) atTop (𝓝 W) ∧
      ∀ t : ℝ≥0,0<t → (∫ y,nn_laplace_test t y ∂(W:Measure ℝ≥0))=
        1-(1+(t:ℝ)^(-α))^(-1/α) := by
  dsimp only
  let hp := fun n => ((pure_power_survival_controls μ ha ha1 hc hc1 X hm hi hlaw).1 n).1
  exact pure_power_weak_from_tight (fun n => pure_power_conditional_law μ X hm n (hp n)) α
    (fun n => pure_power_conditional_mean μ ha ha1 hc hc1 X hm hi hlaw n (hp n))
    (pure_power_conditional_laplace_limit μ ha ha1 hc hc1 X hm hi hlaw hp)


private theorem pure_power_laplace_defect_ratio (α t : ℝ) (ha : 0<α) (ht : 0<t) :
    (1+t^(-α))^(-1/α)/t = (1+t^α)^(-1/α) := by
  have hp : 0<t^α := Real.rpow_pos_of_pos ht α
  have h : 1+t^(-α)=(1+t^α)/t^α := by
    rw [Real.rpow_neg ht.le]
    field_simp [hp.ne']
    ring
  rw [h,Real.div_rpow (by positivity) hp.le,← Real.rpow_mul ht.le,
    show α*(-1/α)= -1 by field_simp [ha.ne'],Real.rpow_neg_one]
  field_simp [ht.ne']

/-- A true probability law with the pure-power Laplace formula has
no atom at zero. This follows from its probability integral as t→∞. -/
theorem pure_power_limit_zero_mass (W : ProbabilityMeasure ℝ≥0) {α : ℝ}
    (ha : 0<α)
    (hL : ∀ t : ℝ≥0,0<t → (∫ y,nn_laplace_test t y ∂(W:Measure ℝ≥0))=
      1-(1+(t:ℝ)^(-α))^(-1/α)) :
    (W:Measure ℝ≥0) {0}=0 := by
  let t := fun n : ℕ => (n:ℝ≥0)+1
  have ht (n : ℕ) : 0<t n := by dsimp [t]; positivity
  have htop : Tendsto (fun n => (t n:ℝ)) atTop atTop := by
    apply tendsto_atTop_mono (f:=fun n : ℕ => (n:ℝ)) _ tendsto_natCast_atTop_atTop
    intro n
    simp [t]
  have hT := (tendsto_rpow_neg_atTop ha).comp htop
  have hT' : Tendsto (fun n => 1+(t n:ℝ)^(-α)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hT (a:=(1:ℝ))
  have hT'' : Tendsto (fun n => (1+(t n:ℝ)^(-α))^(-1/α)) atTop (𝓝 1) := by
    simpa using hT'.rpow_const (p:=-1/α) (Or.inl one_ne_zero)
  have hh : Tendsto (fun n => 1-(1+(t n:ℝ)^(-α))^(-1/α)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.sub hT'' (a:=(1:ℝ))
  have hE := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hh
  have hE' : Tendsto (fun n => ENNReal.ofReal (1-(1+(t n:ℝ)^(-α))^(-1/α)))
      atTop (𝓝 0) := by simpa using hE
  apply le_antisymm _ (zero_le _)
  apply ge_of_tendsto hE'
  apply Eventually.of_forall
  intro n
  rw [← hL (t n) (ht n),← nn_laplace_eq_ofReal_integral]
  unfold nn_laplace
  rw [← lintegral_indicator_one (measurableSet_singleton (0:ℝ≥0))]
  apply lintegral_mono
  intro y
  by_cases hy : y=0
  · subst y
    simp [nn_laplace_test]
  · simp [hy]

/-- First extended moment of the actual limiting law equals one.
Fatou on pointwise exponential difference quotients gives the upper
bound, and their pointwise domination by x gives the reverse bound. -/
theorem pure_power_limit_mean (W : ProbabilityMeasure ℝ≥0) {α : ℝ}
    (ha : 0<α)
    (hL : ∀ t : ℝ≥0,0<t → (∫ y,nn_laplace_test t y ∂(W:Measure ℝ≥0))=
      1-(1+(t:ℝ)^(-α))^(-1/α)) :
    (∫⁻ y : ℝ≥0,(y:ℝ≥0∞) ∂(W:Measure ℝ≥0))=1 := by
  let t := fun n : ℕ => ((n:ℝ≥0)+1)⁻¹
  have ht (n : ℕ) : 0<t n := by dsimp [t]; positivity
  have ht0 : Tendsto (fun n => (t n:ℝ)) atTop (𝓝 0) := by
    have htop : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun n => le_add_of_nonneg_right (zero_le_one : (0:ℝ)≤1))
        tendsto_natCast_atTop_atTop
    simpa [t] using tendsto_inv_atTop_zero.comp htop
  let f (n : ℕ) (y : ℝ≥0) : ℝ := (1-nn_laplace_test (t n) y)/(t n:ℝ)
  have htn (n : ℕ) : 0<(t n:ℝ) := ht n
  have hf (n : ℕ) : Measurable (f n) :=
    ((continuous_const.sub (continuous_nn_laplace_test (t n))).div_const _).measurable
  have hf0 (n : ℕ) (y : ℝ≥0) : 0≤f n y :=
    div_nonneg (sub_nonneg.mpr (nn_laplace_test_le_one _ _)) (htn n).le
  have hfbound (n : ℕ) (y : ℝ≥0) : f n y ≤ (y:ℝ) := by
    unfold f nn_laplace_test
    apply (div_le_iff₀ (htn n)).mpr
    have h := Real.add_one_le_exp (-(t n:ℝ)*y)
    linarith only [h,show -(t n:ℝ)*y=-(y*(t n:ℝ)) by ring]
  have hi (n : ℕ) : Integrable (f n) (W:Measure ℝ≥0) := by
    apply Integrable.of_bound (hf n).aestronglyMeasurable (t n:ℝ)⁻¹
    exact ae_of_all _ (fun y => by
      rw [Real.norm_of_nonneg (hf0 n y)]
      unfold f
      exact div_le_iff₀ (htn n) |>.mpr (by
        rw [inv_mul_cancel₀ (htn n).ne']
        exact sub_le_self _ (nn_laplace_test_nonneg _ _)))
  have hInt (n : ℕ) : (∫ y,f n y ∂(W:Measure ℝ≥0))=(1+(t n:ℝ)^α)^(-1/α) := by
    unfold f
    simp_rw [div_eq_mul_inv]
    rw [integral_mul_const,integral_sub (integrable_const _) (integrable_nn_laplace_test _ _),
      integral_const,probReal_univ,smul_eq_mul,one_mul,hL _ (ht n)]
    rw [show 1-(1-(1+(t n:ℝ)^(-α))^(-1/α))=(1+(t n:ℝ)^(-α))^(-1/α) by ring,← div_eq_mul_inv,
      pure_power_laplace_defect_ratio α _ ha (htn n)]
    congr 1
  have hLin (n : ℕ) :
      (∫⁻ y,ENNReal.ofReal (f n y) ∂(W:Measure ℝ≥0))=
        ENNReal.ofReal ((1+(t n:ℝ)^α)^(-1/α)) := by
    rw [← hInt n,integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (hf0 n)) (hf n).aestronglyMeasurable,
      ENNReal.ofReal_toReal]
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ (hf0 n))).mp (hi n).hasFiniteIntegral |>.ne
  have hPow : Tendsto (fun n => (t n:ℝ)^α) atTop (𝓝 0) := by
    simpa [Real.zero_rpow ha.ne'] using ht0.rpow_const (p:=α) (Or.inr ha.le)
  have hPow' : Tendsto (fun n => (1+(t n:ℝ)^α)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hPow (a:=(1:ℝ))
  have hPow'' : Tendsto (fun n => (1+(t n:ℝ)^α)^(-1/α)) atTop (𝓝 1) := by
    simpa using hPow'.rpow_const (p:=-1/α) (Or.inl one_ne_zero)
  have hconv : Tendsto (fun n => ∫⁻ y,ENNReal.ofReal (f n y) ∂(W:Measure ℝ≥0)) atTop (𝓝 1) := by
    simp_rw [hLin]
    simpa using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hPow''
  have hpoint (y : ℝ≥0) : Tendsto (fun n => f n y) atTop (𝓝 (y:ℝ)) := by
    by_cases hy : y=0
    · subst y
      simp [f,nn_laplace_test]
    · have hy' : 0<(y:ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hy)
      have h := one_sub_exp_scale_limit (fun n => (t n:ℝ)) htn ht0 (y:ℝ) hy'
      refine h.congr fun n => ?_
      simp only [f,nn_laplace_test,mul_comm (-(y:ℝ)) _,neg_mul,mul_neg]
  have hpointE (y : ℝ≥0) : Tendsto (fun n => ENNReal.ofReal (f n y)) atTop (𝓝 (y:ℝ≥0∞)) := by
    simpa using ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hpoint y)
  have hupper : (∫⁻ y : ℝ≥0,(y:ℝ≥0∞) ∂(W:Measure ℝ≥0))≤1 := by
    have h := lintegral_liminf_le (μ:=(W:Measure ℝ≥0))
      (fun n => (hf n).ennreal_ofReal)
    simp_rw [(fun y => (hpointE y).liminf_eq)] at h
    rw [hconv.liminf_eq] at h
    exact h
  have hlower : 1≤∫⁻ y : ℝ≥0,(y:ℝ≥0∞) ∂(W:Measure ℝ≥0) := by
    apply le_of_tendsto hconv
    apply Eventually.of_forall
    intro n
    apply lintegral_mono
    intro y
    exact ENNReal.ofReal_le_iff_le_toReal (ENNReal.coe_ne_top) |>.mpr (by
      simpa using hfbound n y)
  exact le_antisymm hupper hlower


private theorem exp_neg_remainder_bound {z : ℝ} (hz : 0≤z) :
    0≤Real.exp (-z)-1+z ∧ Real.exp (-z)-1+z≤z^2 := by
  have h0 := Real.add_one_le_exp (-z)
  refine ⟨by linarith,?_⟩
  by_cases h : z≤1
  · have h1 := Real.abs_exp_sub_one_sub_id_le (x:=-z) (by simpa [abs_of_nonneg hz] using h)
    have h2 := (le_abs_self (Real.exp (-z)-1-(-z))).trans h1
    nlinarith
  · have h1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz)
    have hz1 : 1≤z := le_of_lt (lt_of_not_ge h)
    nlinarith [mul_nonneg hz (sub_nonneg.mpr hz1)]

/-- The normalized second-order Laplace defect diverges exactly when
α<1. This follows from the derivative of (1+x)^(-1/α) at zero. -/
theorem pure_power_limit_defect_diverges {α : ℝ} (ha : 0<α) (ha1 : α<1) :
    Tendsto (fun t : ℝ => (1-(1+t^α)^(-1/α))/t) (𝓝[Set.Ioi 0] 0) atTop := by
  let f := fun x : ℝ => (1+x)^(-1/α)
  have hd : HasDerivAt f (-1/α) 0 := by
    have h := ((hasDerivAt_id (0:ℝ)).const_add (1:ℝ)).rpow_const (p:=-1/α)
      (Or.inl (by simp))
    simpa [f] using h
  have hs := hd.tendsto_slope_zero_right.neg
  have hs' : Tendsto (fun x : ℝ => (1-(1+x)^(-1/α))/x) (𝓝[Set.Ioi 0] 0) (𝓝 (1/α)) := by
    convert hs using 1
    · funext x
      simp [f,smul_eq_mul]
      ring_nf
    · ring_nf
  have hp : Tendsto (fun t : ℝ => t^α) (𝓝[Set.Ioi 0] 0) (𝓝[Set.Ioi 0] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have h : Tendsto (fun t : ℝ => t) (𝓝[Set.Ioi 0] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa [Real.zero_rpow ha.ne'] using h.rpow_const (p:=α) (Or.inr ha.le)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact Real.rpow_pos_of_pos ht _
  have h1 := hs'.comp hp
  have h2 := tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr ha1 : α-1<0)
  have h := h1.pos_mul_atTop (by positivity : 0<1/α) h2
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0<t := ht
  have hx : 0<t^α := Real.rpow_pos_of_pos ht' α
  simp only [Function.comp_apply]
  rw [Real.rpow_sub ht',Real.rpow_one]
  field_simp [hx.ne',ht'.ne']

/-- The limit law's second extended moment is infinite for α<1.
A finite moment would make the normalized Laplace remainder bounded,
contradicting the genuine analytic divergence above. -/
theorem pure_power_limit_second_infinite (W : ProbabilityMeasure ℝ≥0) {α : ℝ}
    (ha : 0<α) (ha1 : α<1)
    (hL : ∀ t : ℝ≥0,0<t → (∫ y,nn_laplace_test t y ∂(W:Measure ℝ≥0))=
      1-(1+(t:ℝ)^(-α))^(-1/α)) :
    (∫⁻ y : ℝ≥0,(y:ℝ≥0∞)^2 ∂(W:Measure ℝ≥0))=∞ := by
  let μ := (W:Measure ℝ≥0)
  have hm := pure_power_limit_mean W ha hL
  have hI : Integrable (fun y : ℝ≥0 => (y:ℝ)) μ := by
    simpa using integrable_toReal_of_lintegral_ne_top
      (μ:=μ) measurable_coe_nnreal_ennreal.aemeasurable
      (by rw [hm]; exact ENNReal.one_ne_top)
  have hE : ∫ y : ℝ≥0,(y:ℝ) ∂μ=1 := by
    have h := integral_toReal (μ:=μ) measurable_coe_nnreal_ennreal.aemeasurable
      (ae_of_all _ fun y : ℝ≥0 => ENNReal.coe_lt_top (r:=y))
    change (∫⁻ y : ℝ≥0,(y:ℝ≥0∞) ∂μ)=1 at hm
    simpa [hm] using h
  by_contra hfin
  have h2I : Integrable (fun y : ℝ≥0 => (y:ℝ)^2) μ := by
    simpa [ENNReal.toReal_pow] using integrable_toReal_of_lintegral_ne_top
      (μ:=μ) (measurable_coe_nnreal_ennreal.pow_const 2).aemeasurable hfin
  let M := ∫ y : ℝ≥0,(y:ℝ)^2 ∂μ
  have hbound (t : ℝ) (ht : 0<t) : (1-(1+t^α)^(-1/α))/t≤M := by
    let s := Real.toNNReal t
    have hs : 0<s := Real.toNNReal_pos.mpr ht
    have hst : (s:ℝ)=t := Real.coe_toNNReal _ ht.le
    have hq := hL s hs
    let f := fun y : ℝ≥0 => nn_laplace_test s y-1+t*(y:ℝ)
    have hf : Integrable f μ :=
      ((integrable_nn_laplace_test μ s).sub (integrable_const _)).add (hI.const_mul t)
    have hI2 : Integrable (fun y : ℝ≥0 => t^2*(y:ℝ)^2) μ := h2I.const_mul _
    have he (y : ℝ≥0) : f y ≤ t^2*(y:ℝ)^2 := by
      have h := (exp_neg_remainder_bound (mul_nonneg ht.le y.2)).2
      dsimp [f,nn_laplace_test]
      rw [hst,neg_mul]
      simpa [mul_pow] using h
    have h := integral_mono hf hI2 he
    change (∫ y,f y ∂μ) ≤ ∫ y,t^2*(y:ℝ)^2 ∂μ at h
    change (∫ y, ((nn_laplace_test s - (fun _ : ℝ≥0 => (1:ℝ)) : ℝ≥0 → ℝ) y)+(t*(y:ℝ)) ∂μ) ≤ _ at h
    rw [integral_add ((integrable_nn_laplace_test μ s).sub (integrable_const _)) (hI.const_mul t)] at h
    simp only [Pi.sub_apply] at h
    rw [integral_sub (integrable_nn_laplace_test μ s) (integrable_const _),
      integral_const,probReal_univ,smul_eq_mul,one_mul,integral_const_mul,integral_const_mul,hE,hq,hst] at h
    have hratio := pure_power_laplace_defect_ratio α t ha ht
    have heq : (1+t^(-α))^(-1/α) = t*(1+t^α)^(-1/α) := by
      exact (div_eq_iff ht.ne').mp hratio |>.trans (mul_comm _ _)
    rw [heq] at h
    apply (div_le_iff₀ ht).mpr
    change _ ≤ M*t
    have h' : t*(1-(1+t^α)^(-1/α)) ≤ t*(M*t) := by
      dsimp [M] at *
      linarith only [h,show t*(1-(1+t^α)^(-1/α))=1-t*(1+t^α)^(-1/α)-1+t*1 by ring,
        show t*(M*t)=t^2*M by ring]
    exact le_of_mul_le_mul_left h' ht
  have htop := pure_power_limit_defect_diverges ha ha1
  have hb : ∀ᶠ t : ℝ in 𝓝[Set.Ioi 0] 0,(1-(1+t^α)^(-1/α))/t>M :=
    (tendsto_atTop.1 htop (M+1)).mono fun t ht => by linarith
  have hbad : ∀ᶠ t : ℝ in 𝓝[Set.Ioi 0] 0,False := by
    filter_upwards [hb,self_mem_nhdsWithin] with t hgt ht
    exact not_lt_of_ge (hbound t ht) hgt
  exact (show NeBot (𝓝[Set.Ioi (0:ℝ)] 0) by infer_instance).ne (eventually_false_iff_eq_bot.mp hbad)


/-- The limit is uniquely determined by α, independent of c and the
particular realization of the IID tree. -/
theorem pure_power_limit_unique (W V : ProbabilityMeasure ℝ≥0) (α : ℝ)
    (hW : ∀ t : ℝ≥0,0<t → (∫ y,nn_laplace_test t y ∂(W:Measure ℝ≥0))=
      1-(1+(t:ℝ)^(-α))^(-1/α))
    (hV : ∀ t : ℝ≥0,0<t → (∫ y,nn_laplace_test t y ∂(V:Measure ℝ≥0))=
      1-(1+(t:ℝ)^(-α))^(-1/α)) : W=V := by
  apply ProbabilityMeasure.toMeasure_injective
  apply nn_probability_eq_of_laplace_eq
  intro t
  rw [nn_laplace_eq_ofReal_integral,nn_laplace_eq_ofReal_integral]
  by_cases ht : t=0
  · subst t
    simp [nn_laplace_test]
  · rw [hW _ (pos_iff_ne_zero.mpr ht),hV _ (pos_iff_ne_zero.mpr ht)]

/-- At α=1 the limit is the genuine rate-one exponential law. -/
theorem pure_power_limit_alpha_one (W : ProbabilityMeasure ℝ≥0)
    (hL : ∀ t : ℝ≥0,0<t → (∫ y,nn_laplace_test t y ∂(W:Measure ℝ≥0))=
      1-(1+(t:ℝ)^(-(1:ℝ)))^(-1/(1:ℝ))) :
    (W:Measure ℝ≥0)=nn_exponential 1 := by
  letI := nn_exponential_probability 1 zero_lt_one
  apply nn_probability_eq_of_laplace_eq
  intro t
  rw [nn_laplace_eq_ofReal_integral,nn_laplace_eq_ofReal_integral,
    nn_exponential_real_laplace 1 zero_lt_one]
  by_cases ht : t=0
  · subst t
    simp [nn_laplace_test]
  · have ht' : 0<(t:ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
    rw [hL t (pos_iff_ne_zero.mpr ht)]
    congr 1
    simp only [div_one,Real.rpow_neg_one]
    have hpos : 0<1+(t:ℝ) := by positivity
    have hpos' : 0<1+(t:ℝ)⁻¹ := by positivity
    field_simp [ht'.ne',hpos.ne',hpos'.ne']
    ring

/-- Complete theorem 8.2: the actual pure-power critical branching
population, normalized by its actual survival probability and
conditioned on survival, converges weakly to a genuine nonnegative
probability law of the stated Laplace transform. The atom and exact
moment assertions, including the α=1 endpoint, are part of the theorem. -/
theorem pure_power_conditional_scaling {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {α c : ℝ}
    (ha : 0<α) (ha1 : α≤1) (hc : 0<c) (hc1 : c≤1/(1+α))
    (X : Label → Ω → ℕ) (hm : ∀ v,Measurable (X v)) (hi : iIndepFun X μ)
    (hlaw : ∀ v,μ.map (X v)=(pure_power_offspring α c ha ha1 hc hc1).toMeasure) :
    let hp := fun n => ((pure_power_survival_controls μ ha ha1 hc hc1 X hm hi hlaw).1 n).1
    ∃ W : ProbabilityMeasure ℝ≥0,
      Tendsto (fun n => pure_power_conditional_law μ X hm n (hp n)) atTop (𝓝 W) ∧
      (∀ t : ℝ≥0,0<t → (∫ y,nn_laplace_test t y ∂(W:Measure ℝ≥0))=
        1-(1+(t:ℝ)^(-α))^(-1/α)) ∧
      (W:Measure ℝ≥0) {0}=0 ∧
      (∫⁻ y : ℝ≥0,(y:ℝ≥0∞) ∂(W:Measure ℝ≥0))=1 ∧
      (α<1 → (∫⁻ y : ℝ≥0,(y:ℝ≥0∞)^2 ∂(W:Measure ℝ≥0))=∞) ∧
      (α=1 → (W:Measure ℝ≥0)=nn_exponential 1) := by
  dsimp only
  obtain ⟨W,hweak,hL⟩ := pure_power_conditional_weak μ ha ha1 hc hc1 X hm hi hlaw
  refine ⟨W,hweak,hL,pure_power_limit_zero_mass W ha hL,pure_power_limit_mean W ha hL,
    fun hα => pure_power_limit_second_infinite W ha hα hL,?_⟩
  intro hα
  subst α
  exact pure_power_limit_alpha_one W hL

end MathLibrary.Probability.BranchingProcesses
