import MathLibrary.Probability.BranchingProcesses.CriticalSurvival
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ConditionalProbability
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open Set Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace MathLibrary.Probability.BranchingProcesses

section IndependentLabels
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- The extended nonnegative generating expectation of the actual population
size, rather than a sequence specified by a recurrence. -/
noncomputable def generation_extended_pgf (X : Label → Ω → ℕ) (n : ℕ) (s : ℝ≥0∞) :=
    ∫⁻ ω, s ^ generation_size n (fun v => X v ω) ∂μ

theorem generation_extended_pgf_le_one (X : Label → Ω → ℕ) (n : ℕ)
    {s : ℝ≥0∞} (hs : s ≤ 1) : generation_extended_pgf μ X n s ≤ 1 := by
  unfold generation_extended_pgf
  calc
    (∫⁻ ω, s ^ generation_size n (fun v => X v ω) ∂μ) ≤ ∫⁻ _ : Ω, 1 ∂μ :=
      lintegral_mono fun _ => pow_le_one₀ (zero_le s) hs
    _ = 1 := by simp

private noncomputable def block_power_test (n k : ℕ) (s : ℝ≥0∞)
    (i : Option ℕ) : (BlockIndex i → ℕ) → ℝ≥0∞ :=
  match i with
  | none => fun f => if f () = k then 1 else 0
  | some _ => fun f => s ^ generation_size n f

private theorem measurable_block_power_test (n k : ℕ) (s : ℝ≥0∞) (i : Option ℕ) :
    Measurable (block_power_test n k s i) := by
  cases i with
  | none =>
    change Measurable (fun f : Unit → ℕ => if f () = k then (1 : ℝ≥0∞) else 0)
    exact measurable_const.ite ((MeasurableSet.singleton k).preimage (measurable_pi_apply ())) measurable_const
  | some i =>
    exact (measurable_of_countable fun a : ℕ => s^a).comp (measurable_generation_size n)

private theorem generation_child_extended_pgf_eq
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν)
    (n i : ℕ) (s : ℝ≥0∞) :
    (∫⁻ ω, s ^ generation_size n (fun v => X (i :: v) ω) ∂μ) =
      generation_extended_pgf μ X n s := by
  have hmf : Measurable (fun f : Label → ℕ => s ^ generation_size n f) :=
    (measurable_of_countable fun a : ℕ => s^a).comp (measurable_generation_size n)
  unfold generation_extended_pgf
  rw [← lintegral_map hmf (measurable_pi_lambda _ fun v => hm (i :: v)),
      ← lintegral_map hmf (measurable_pi_lambda _ hm)]
  change (∫⁻ f, s ^ generation_size n f ∂μ.map (offspring_block X (some i))) =
    ∫⁻ f, s ^ generation_size n f ∂μ.map (fun ω v => X v ω)
  rw [offspring_block_law μ ν X hm hi hlaw, whole_family_law μ ν X hm hi hlaw]
  rfl

private theorem root_partition_generation_pgf
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν)
    (n k : ℕ) (s : ℝ≥0∞) :
    (∫⁻ ω in {ω | X [] ω = k}, s ^ generation_size (n+1) (fun v => X v ω) ∂μ) =
      ν {k} * generation_extended_pgf μ X n s ^ k := by
  let K := insert (none : Option ℕ) ((Finset.range k).image some)
  let Y := fun i ω => block_power_test n k s i (offspring_block X i ω)
  have hmY : ∀ i, Measurable (Y i) :=
    fun i => (measurable_block_power_test n k s i).comp
      (measurable_pi_lambda _ fun j => hm (label_in_block i j))
  have hiY : iIndepFun Y μ :=
    (independent_offspring_blocks μ ν X hm hi hlaw).comp _ (measurable_block_power_test n k s)
  have hroot : MeasurableSet {ω | X [] ω = k} :=
    (MeasurableSet.singleton k).preimage (hm [])
  rw [← lintegral_indicator hroot]
  have heq : ({ω | X [] ω = k} : Set Ω).indicator
        (fun ω => s ^ generation_size (n+1) (fun v => X v ω)) =
      (fun ω => ∏ i ∈ K, Y i ω) := by
    funext ω
    dsimp [K]
    rw [Finset.prod_insert (by simp), Finset.prod_image (by
      intro i _ j _ h; exact Option.some.inj h)]
    change _ = (if X [] ω = k then 1 else 0) *
        ∏ i ∈ Finset.range k, s ^ generation_size n (fun v => X (i :: v) ω)
    by_cases h : X [] ω = k
    · rw [Set.indicator_of_mem (show ω ∈ {ω | X [] ω = k} from h), if_pos h, one_mul, generation_size, h, ← Finset.prod_pow_eq_pow_sum]
      rfl
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | X [] ω = k} from h), if_neg h, zero_mul]
  rw [heq, lintegral_prod_eq_prod_lintegral_of_indepFun K Y hiY hmY]
  dsimp [K]
  rw [Finset.prod_insert (by simp), Finset.prod_image (by
    intro i _ j _ h; exact Option.some.inj h)]
  have hR : (∫⁻ ω, Y none ω ∂μ) = ν {k} := by
    have he : Y none = ({ω | X [] ω = k} : Set Ω).indicator 1 := by
      funext ω
      by_cases hh : X [] ω = k <;> simp [Y, block_power_test, offspring_block, label_in_block, hh]
    rw [he, lintegral_indicator hroot]
    simp only [Pi.one_apply, lintegral_const, Measure.restrict_apply_univ, one_mul]
    change μ ((X []) ⁻¹' {k}) = ν {k}
    rw [← map_apply (hm []) (MeasurableSet.singleton k), hlaw]
  rw [hR]
  congr 1
  calc
    ∏ i ∈ Finset.range k, ∫⁻ ω, Y (some i) ω ∂μ =
        ∏ _i ∈ Finset.range k, generation_extended_pgf μ X n s := by
      apply Finset.prod_congr rfl
      intro i _
      exact generation_child_extended_pgf_eq μ ν X hm hi hlaw n i s
    _ = _ := by simp

/-- The full generation generating function obeys the offspring composition
law, using the actual root-count partition and independence of subtrees.
The countable root partition has all natural root counts. -/
theorem generation_extended_pgf_succ
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν)
    (n : ℕ) (s : ℝ≥0∞) :
    generation_extended_pgf μ X (n+1) s =
      ∑' k : ℕ, ν {k} * (generation_extended_pgf μ X n s)^k := by
  let E := fun k : ℕ => {ω | X [] ω = k}
  have hU : (⋃ k : ℕ, E k) = univ := by
    ext ω
    simp only [mem_iUnion, mem_univ, iff_true, E, mem_setOf_eq]
    exact ⟨X [] ω, rfl⟩
  have hmeas : ∀ k, MeasurableSet (E k) :=
    fun k => (MeasurableSet.singleton k).preimage (hm [])
  have hd : Pairwise (fun i j => Disjoint (E i) (E j)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun ω hi' hj' => hij (hi'.symm.trans hj')
  unfold generation_extended_pgf
  rw [← setLIntegral_univ, ← hU, lintegral_iUnion hmeas hd]
  exact congrArg tsum (funext fun k => root_partition_generation_pgf μ ν X hm hi hlaw n k s)

/-- The real generating expectation on the unit interval (s is allowed to
be any real at the definition, and theorem assumptions restrict its use). -/
noncomputable def generation_pgf (X : Label → Ω → ℕ) (n : ℕ) (s : ℝ) : ℝ :=
    ∫ ω, s ^ generation_size n (fun v => X v ω) ∂μ

omit [IsProbabilityMeasure μ] in
theorem generation_pgf_eq_extended (X : Label → Ω → ℕ)
    (hm : ∀ v, Measurable (X v)) (n : ℕ) {s : ℝ} (hs : s ∈ Icc 0 1) :
    generation_pgf μ X n s = (generation_extended_pgf μ X n (ENNReal.ofReal s)).toReal := by
  have hf : Measurable (fun ω => s ^ generation_size n (fun v => X v ω)) :=
    (measurable_of_countable fun a : ℕ => s^a).comp
      ((measurable_generation_size n).comp (measurable_pi_lambda _ hm))
  rw [generation_pgf, integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun ω => pow_nonneg hs.1 _) hf.aestronglyMeasurable]
  simp [generation_extended_pgf, ENNReal.ofReal_pow hs.1]

theorem generation_pgf_mem_Icc (X : Label → Ω → ℕ)
    (hm : ∀ v, Measurable (X v)) (n : ℕ) {s : ℝ} (hs : s ∈ Icc 0 1) :
    generation_pgf μ X n s ∈ Icc 0 1 := by
  rw [generation_pgf_eq_extended μ X hm n hs]
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top
    (generation_extended_pgf_le_one μ X n (ENNReal.ofReal_le_one.mpr hs.2))

theorem generation_pgf_succ
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν)
    (n : ℕ) {s : ℝ} (hs : s ∈ Icc 0 1) :
    generation_pgf μ X (n+1) s = pgf (fun k => ν.real {k}) (generation_pgf μ X n s) := by
  rw [generation_pgf_eq_extended μ X hm _ hs, generation_extended_pgf_succ μ ν X hm hi hlaw,
    generation_pgf_eq_extended μ X hm _ hs, pgf]
  rw [ENNReal.tsum_toReal_eq (fun k => ENNReal.mul_ne_top (measure_ne_top ν {k})
    (ENNReal.pow_ne_top (ne_of_lt ((generation_extended_pgf_le_one μ X n
      (ENNReal.ofReal_le_one.mpr hs.2)).trans_lt ENNReal.one_lt_top))))]
  simp [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_pow]

theorem generation_pgf_zero_generation (X : Label → Ω → ℕ) (s : ℝ) :
    generation_pgf μ X 0 s = s := by
  simp [generation_pgf, generation_size]

omit [IsProbabilityMeasure μ] in
theorem generation_pgf_at_zero (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v)) (n : ℕ) :
    generation_pgf μ X n 0 = μ.real (branching_empty_event X n) := by
  unfold generation_pgf
  have he : (fun ω => (0:ℝ)^generation_size n (fun v => X v ω)) =
      (branching_empty_event X n).indicator 1 := by
    funext ω
    by_cases h : generation_size n (fun v => X v ω) = 0
    · have hA : ω ∈ branching_empty_event X n := h
      rw [h, pow_zero, Set.indicator_of_mem hA]
      rfl
    · have hA : ω ∉ branching_empty_event X n := h
      rw [zero_pow h, Set.indicator_of_notMem hA]
  rw [he, integral_indicator_one (measurableSet_branching_empty_event X hm n)]

/-- The actual generation law has the composed generating function
f^[n](s) at every s∈[0,1], not only at the extinction point zero. -/
theorem generation_pgf_eq_iterate
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν)
    (n : ℕ) {s : ℝ} (hs : s ∈ Icc 0 1) :
    generation_pgf μ X n s = (pgf (fun k => ν.real {k}))^[n] s := by
  induction n with
  | zero => exact generation_pgf_zero_generation μ X s
  | succ n ih =>
    rw [generation_pgf_succ μ ν X hm hi hlaw n hs, ih, Function.iterate_succ_apply']

/-- Identity between full generating expectations and iterated survival
transforms, including all intermediate arguments in the unit interval. -/
theorem generation_survival_transform_iterate
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν)
    (n : ℕ) {s : ℝ} (hs : s ∈ Icc 0 1) :
    1-generation_pgf μ X n s = (survival_pgf (fun k => ν.real {k}))^[n] (1-s) := by
  induction n with
  | zero => simp [generation_pgf_zero_generation μ X]
  | succ n ih =>
    rw [generation_pgf_succ μ ν X hm hi hlaw n hs, Function.iterate_succ_apply',
      ← ih, survival_pgf]
    congr 2
    ring

end IndependentLabels

/-- Local reciprocal increment of the critical survival transform really
has limit σ²/2, by the quadratic remainder already proved. -/
theorem critical_reciprocal_defect_limit
    {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k)
    (hnorm : HasSum p 1) (hmean : HasSum (fun k : ℕ => p k * (k : ℝ)) 1)
    (hsecond : Summable (fun k : ℕ => p k * (k : ℝ)^2)) :
    Tendsto (fun u => (survival_pgf p u)⁻¹ - u⁻¹) (𝓝[Ioc 0 1] 0)
        (𝓝 (critical_variance p/2)) := by
  let g := survival_pgf p
  let r := fun u => (u-g u)/u^2
  have hr : Tendsto r (𝓝[Ioc 0 1] 0) (𝓝 (critical_variance p/2)) :=
    critical_defect_limit hp hnorm hmean hsecond
  have hu : Tendsto (fun u : ℝ => u) (𝓝[Ioc 0 1] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hratio : Tendsto (fun u => g u/u) (𝓝[Ioc 0 1] 0) (𝓝 1) := by
    have hc : Tendsto (fun _ : ℝ => (1:ℝ)) (𝓝[Ioc 0 1] 0) (𝓝 1) := tendsto_const_nhds
    have h := hc.sub (hu.mul hr)
    simp only [zero_mul,sub_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioc (0:ℝ) 1) (a := 0)] with u hu
    dsimp [r]
    field_simp [hu.1.ne']
    ring
  have hh := hr.div hratio one_ne_zero
  simp only [div_one] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioc (0:ℝ) 1) (a := 0)] with u hu
  have hgpos := (critical_survival_pgf_pos_le hp hnorm hmean hsecond hu).1
  change r u / (g u/u) = (g u)⁻¹ - u⁻¹
  dsimp only [r]
  field_simp [hu.1.ne', show g u ≠ 0 from hgpos.ne']

private theorem iterates_positive_and_small
    (g : ℝ → ℝ) (hg : ∀ u ∈ Ioc (0:ℝ) 1, 0 < g u ∧ g u ≤ u)
    {x : ℝ} (hx : x ∈ Ioc 0 1) (j : ℕ) :
    g^[j] x ∈ Ioc 0 1 ∧ g^[j] x ≤ x := by
  induction j with
  | zero => exact ⟨hx,le_rfl⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨⟨(hg _ ih.1).1,(hg _ ih.1).2.trans ih.1.2⟩,
      (hg _ ih.1).2.trans ih.2⟩

/-- Uniform control of all n iterates initiated at x_n→0: average
reciprocal increments converge, regardless of how n grows. This is the
triangular-array step in the critical conditional size limit. -/
theorem small_iteration_reciprocal_average
    (g : ℝ → ℝ) (x : ℕ → ℝ) {a : ℝ}
    (hg : ∀ u ∈ Ioc (0:ℝ) 1, 0 < g u ∧ g u ≤ u)
    (hx : ∀ᶠ n in atTop, x n ∈ Ioc 0 1)
    (hxlim : Tendsto x atTop (𝓝 0))
    (hdef : Tendsto (fun u => (g u)⁻¹-u⁻¹) (𝓝[Ioc 0 1] 0) (𝓝 a)) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n,
      ((g^[j+1] (x n))⁻¹-(g^[j] (x n))⁻¹)) atTop (𝓝 a) := by
  rw [Metric.tendsto_nhds] at hdef ⊢
  intro ε hε
  have he := hdef (ε/2) (by linarith)
  obtain ⟨U,hU,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp he
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hU
  have hsmall : ∀ᶠ n in atTop, x n < δ := hxlim.eventually (gt_mem_nhds hδ)
  filter_upwards [hx,hsmall,Ici_mem_atTop 1] with n hn hnsmall hnpos
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hnpos)
  let d := fun j : ℕ => ((g^[j+1] (x n))⁻¹-(g^[j] (x n))⁻¹)
  have hbound : ∀ j, |d j-a| ≤ ε/2 := by
    intro j
    obtain ⟨hm,hle⟩ := iterates_positive_and_small g hg hn j
    have hb : g^[j] (x n) ∈ Metric.ball 0 δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero,abs_of_pos hm.1]
      exact hle.trans_lt hnsmall
    have hlt := hsub ⟨hball hb,hm⟩
    simpa [d,Function.iterate_succ_apply',Real.dist_eq] using hlt.le
  change dist ((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, d j) a < ε
  rw [Real.dist_eq]
  have halg : (n : ℝ)⁻¹ * (∑ j ∈ Finset.range n,d j)-a =
      (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n,(d j-a) := by
    rw [Finset.sum_sub_distrib (f := d) (g := fun _ => a),Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    field_simp [hn'.ne']
  rw [halg,abs_mul,abs_of_pos (inv_pos.mpr hn')]
  calc
    (n:ℝ)⁻¹ * |∑ j ∈ Finset.range n,(d j-a)| ≤
      (n:ℝ)⁻¹ * ∑ j ∈ Finset.range n, |d j-a| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hn'.le)
    _ ≤ (n:ℝ)⁻¹ * ∑ _j ∈ Finset.range n, ε/2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hbound j) (inv_nonneg.mpr hn'.le)
    _ = ε/2 := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; field_simp [hn'.ne']
    _ < ε := by linarith

/-- For a vanishing initial value with n x_n→t>0, the scaled n-fold
iterate tends to (1/t+a)^(-1), provided the survival transform has
positive nonincreasing iterates and its reciprocal defect tends to a>0. -/
theorem small_iteration_scaled_limit
    (g : ℝ → ℝ) (x : ℕ → ℝ) {t a : ℝ}
    (ht : 0 < t) (ha : 0 < a)
    (hg : ∀ u ∈ Ioc (0:ℝ) 1, 0 < g u ∧ g u ≤ u)
    (hx : ∀ᶠ n in atTop, x n ∈ Ioc 0 1)
    (hxlim : Tendsto x atTop (𝓝 0))
    (hxscale : Tendsto (fun n : ℕ => (n : ℝ)*x n) atTop (𝓝 t))
    (hdef : Tendsto (fun u => (g u)⁻¹-u⁻¹) (𝓝[Ioc 0 1] 0) (𝓝 a)) :
    Tendsto (fun n : ℕ => (n : ℝ)*g^[n] (x n)) atTop (𝓝 (t⁻¹+a)⁻¹) := by
  have havg := small_iteration_reciprocal_average g x hg hx hxlim hdef
  have htel : ∀ n j, (∑ i ∈ Finset.range j,
      ((g^[i+1] (x n))⁻¹-(g^[i] (x n))⁻¹)) =
      (g^[j] (x n))⁻¹-(x n)⁻¹ := by
    intro n j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ,ih]
      ring
  simp_rw [htel] at havg
  have h := havg.add (hxscale.inv₀ ht.ne')
  have hh : Tendsto (fun n : ℕ => ((n : ℝ)*g^[n] (x n))⁻¹) atTop (𝓝 (t⁻¹+a)) := by
    rw [add_comm]
    refine h.congr fun n => ?_
    rw [mul_inv_rev,mul_inv_rev,mul_sub]
    ring
  simpa using hh.inv₀ (add_pos (inv_pos.mpr ht) ha).ne'

/-- The test point 1−exp(−t/n) has scaling n(1−exp(−t/n))→t. -/
theorem exponential_test_point_limit (t : ℝ) (ht : 0 < t) :
    Tendsto (fun n : ℕ => (n : ℝ)*(1-Real.exp (-t/n))) atTop (𝓝 t) := by
  have hni : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hx : Tendsto (fun n : ℕ => -t/(n:ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hni.const_mul (-t)
  have hx' : Tendsto (fun n : ℕ => -t/(n:ℝ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hx,?_⟩
    filter_upwards [Ici_mem_atTop 1] with n hn
    exact div_ne_zero (neg_ne_zero.mpr ht.ne') (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.succ_le_iff.mp hn)))
  have hder := (Real.hasDerivAt_exp 0).tendsto_slope
  simp only [Real.exp_zero] at hder
  have h := (hder.comp hx').const_mul t
  simp only [mul_one] at h
  refine h.congr' ?_
  filter_upwards [Ici_mem_atTop 1] with n hn
  rw [Function.comp_apply,slope_def_field,Real.exp_zero,sub_zero]
  have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.succ_le_iff.mp hn))
  field_simp [ht.ne',hn']
  ring

/-- Conditional-on-survival limit is derived from a full PGF, not from
an assumed near-one iteration. The reciprocal limit is stated in terms of
the ordinary variance of the actual mean-one offspring law. -/
theorem critical_offspring_reciprocal_defect_limit
    (ν : Measure ℕ) [IsProbabilityMeasure ν] (hmean : offspring_mean ν = 1)
    (hvar : 0 < ProbabilityTheory.variance (fun k : ℕ => (k : ℝ)) ν) :
    Tendsto (fun u => (survival_pgf (fun k => ν.real {k}) u)⁻¹ - u⁻¹)
      (𝓝[Ioc 0 1] 0) (𝓝 (ProbabilityTheory.variance (fun k : ℕ => (k : ℝ)) ν/2)) := by
  have hfinite : offspring_mean ν ≠ ∞ := by rw [hmean]; simp
  have hmean' := ENNReal.hasSum_toReal hfinite
  rw [← ENNReal.tsum_toReal_eq (f := fun k : ℕ => (k:ℝ≥0∞) * ν {k})
    (fun k => ENNReal.mul_ne_top (ENNReal.natCast_ne_top k) (measure_ne_top ν {k}))] at hmean'
  change HasSum (fun k : ℕ => ((k:ℝ≥0∞)*ν {k}).toReal) (offspring_mean ν).toReal at hmean'
  have hm : HasSum (fun k : ℕ => ν.real {k} * (k : ℝ)) 1 := by
    simpa [hmean,ENNReal.toReal_mul,Measure.real,mul_comm] using hmean'
  have h2 := (ENNReal.hasSum_toReal (positive_count_variance_second_moment_finite ν hvar)).summable
  have hsecond : Summable (fun k : ℕ => ν.real {k} * (k:ℝ)^2) := by
    simpa [ENNReal.toReal_mul,ENNReal.toReal_pow,Measure.real,mul_comm] using h2
  rw [← critical_variance_eq_variance ν hmean]
  exact critical_reciprocal_defect_limit (fun _ => measureReal_nonneg)
    (offspring_mass_hasSum ν) hm hsecond

section IndependentLabels
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Probability measure conditioned on actual survival to generation n;
positivity of that event ensures that this is a probability law. -/
noncomputable def generation_survival_measure (X : Label → Ω → ℕ) (n : ℕ) : Measure Ω :=
  ProbabilityTheory.cond μ (branching_empty_event X n)ᶜ

theorem generation_survival_measure_isProbability (X : Label → Ω → ℕ) (n : ℕ)
    (hpos : 0 < branching_survival_probability μ X n) :
    IsProbabilityMeasure (generation_survival_measure μ X n) :=
  cond_isProbabilityMeasure ((measureReal_ne_zero_iff (measure_ne_top _ _)).mp hpos.ne')

/-- The conditioning formula for the actual generation PGF. On the empty
generation the integrand is s^0=1, including s=0. -/
theorem conditioned_generation_pgf
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v)) (n : ℕ)
    {s : ℝ} (hs : s ∈ Icc 0 1) :
    (∫ ω, s ^ generation_size n (fun v => X v ω)
      ∂generation_survival_measure μ X n) =
      (generation_pgf μ X n s - generation_pgf μ X n 0) / branching_survival_probability μ X n := by
  let A := branching_empty_event X n
  let f := fun ω => s ^ generation_size n (fun v => X v ω)
  have hA := measurableSet_branching_empty_event X hm n
  have hmf : Measurable f := (measurable_of_countable fun a : ℕ => s^a).comp
    ((measurable_generation_size n).comp (measurable_pi_lambda _ hm))
  have hfi : Integrable f μ := Integrable.of_bound hmf.aestronglyMeasurable 1
    (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (pow_nonneg hs.1 _)]; exact pow_le_one₀ hs.1 hs.2)
  have h1 : (∫ ω in A, f ω ∂μ) = μ.real A := by
    rw [setIntegral_congr_fun hA (show EqOn f (fun _ => (1:ℝ)) A from fun ω hω => by
      change generation_size n (fun v => X v ω) = 0 at hω
      simp [f,hω]), setIntegral_const, smul_eq_mul, mul_one]
  change (∫ ω, f ω ∂ProbabilityTheory.cond μ Aᶜ) = _
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    setIntegral_compl hA hfi,h1, generation_pgf_at_zero μ X hm n]
  change (μ.real Aᶜ)⁻¹ * (generation_pgf μ X n s - μ.real A) = _
  rw [div_eq_mul_inv,mul_comm]
  rfl

/-- Real-valued population size divided by generation number. The value at
n=0 is harmless because only the n→∞ limit is used. -/
noncomputable def scaled_generation (X : Label → Ω → ℕ) (n : ℕ) (ω : Ω) : ℝ :=
  (generation_size n (fun v => X v ω) : ℝ) / n

omit [IsProbabilityMeasure μ] in
theorem measurable_scaled_generation (X : Label → Ω → ℕ)
    (hm : ∀ v, Measurable (X v)) (n : ℕ) :
    Measurable (scaled_generation X n) :=
  ((measurable_of_countable fun k : ℕ => (k:ℝ)/n).comp
    ((measurable_generation_size n).comp (measurable_pi_lambda _ hm)))

/-- Actual conditional Laplace transform limit of the scaled population.
This proves equation (3.3) in the manuscript for all nonnegative t. -/
theorem branching_critical_conditional_laplace_limit
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν)
    (hmean : offspring_mean ν = 1)
    (hvar : 0 < ProbabilityTheory.variance (fun k : ℕ => (k : ℝ)) ν)
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => ∫ ω, Real.exp (-t * scaled_generation X n ω)
      ∂generation_survival_measure μ X n) atTop
      (𝓝 (1 / (1+(ProbabilityTheory.variance (fun k : ℕ => (k : ℝ)) ν/2)*t))) := by
  let a := ProbabilityTheory.variance (fun k : ℕ => (k : ℝ)) ν/2
  have ha : 0 < a := div_pos hvar (by norm_num)
  let g := survival_pgf (fun k => ν.real {k})
  let u := branching_survival_probability μ X
  let x := fun n : ℕ => 1-Real.exp (-t/n)
  have hsecond := positive_count_variance_second_moment_finite ν hvar
  obtain ⟨hu,_,_⟩ := branching_critical_survival_controls μ ν X hm hi hlaw hmean hsecond hvar
  by_cases h0 : t = 0
  · subst t
    simp only [neg_zero,zero_mul,Real.exp_zero,mul_zero,add_zero,div_one]
    have he : (fun n : ℕ => ∫ _ω : Ω, (1:ℝ) ∂generation_survival_measure μ X n) =
        fun _ => 1 := by
      funext n
      letI := generation_survival_measure_isProbability μ X n (hu n).1
      simp [integral_const,probReal_univ]
    rw [he]
    exact tendsto_const_nhds
  have ht' := lt_of_le_of_ne ht (Ne.symm h0)
  have hx : ∀ᶠ n in atTop, x n ∈ Ioc 0 1 := by
    filter_upwards [Ici_mem_atTop 1] with n hn
    have hn' : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
    have hepos := Real.exp_pos (-t/(n:ℝ))
    have he1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos ht') hn')
    exact ⟨by dsimp [x]; linarith,by dsimp [x]; linarith⟩
  have hni : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have htest : Tendsto (fun n : ℕ => -t/(n:ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hni.const_mul (-t)
  have hxlim : Tendsto x atTop (𝓝 0) := by
    have hc : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa [x,Real.exp_zero] using hc.sub (Real.continuous_exp.continuousAt.tendsto.comp htest)
  have hxscale : Tendsto (fun n : ℕ => (n:ℝ)*x n) atTop (𝓝 t) :=
    exponential_test_point_limit t ht'
  have hg : ∀ y ∈ Ioc (0:ℝ) 1, 0 < g y ∧ g y ≤ y :=
    (critical_offspring_pgf_expansion ν hmean hvar).2
  have hdef : Tendsto (fun y => (g y)⁻¹-y⁻¹) (𝓝[Ioc 0 1] 0) (𝓝 a) :=
    critical_offspring_reciprocal_defect_limit ν hmean hvar
  have hscaled := small_iteration_scaled_limit g x ht' ha hg hx hxlim hxscale hdef
  have hsurv := branching_critical_survival_limit μ ν X hm hi hlaw hmean hvar
  have hsurv' : Tendsto (fun n : ℕ => (n:ℝ)*u n) atTop (𝓝 a⁻¹) := by
    simpa [a,inv_div] using hsurv
  have hnz : a⁻¹ ≠ 0 := inv_ne_zero ha.ne'
  have hratio := hscaled.div hsurv' hnz
  have hconst : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hlim := hconst.sub hratio
  have halg : 1-(t⁻¹+a)⁻¹/a⁻¹ = 1/(1+a*t) := by
    have hpos : 0 < t⁻¹+a := add_pos (inv_pos.mpr ht') ha
    have hp : 0 < 1+a*t := by positivity
    field_simp [ht'.ne',ha.ne',hpos.ne',hp.ne']
    ring
  rw [halg] at hlim
  change Tendsto _ _ (𝓝 (1/(1+a*t)))
  refine hlim.congr' ?_
  filter_upwards [Ici_mem_atTop 1] with n hn
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
  let s := Real.exp (-t/n)
  have hs : s ∈ Icc 0 1 := ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos_of_nonneg ht) hn'.le)⟩
  have heq : (fun ω => Real.exp (-t * scaled_generation X n ω)) =
      (fun ω => s ^ generation_size n (fun v => X v ω)) := by
    funext ω
    dsimp [scaled_generation,s]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [heq,conditioned_generation_pgf μ X hm n hs]
  have hFn := generation_survival_transform_iterate μ ν X hm hi hlaw n hs
  have huEq : u n = 1-generation_pgf μ X n 0 := by
    rw [generation_pgf_at_zero μ X hm n]
    exact branching_survival_probability_eq μ X hm n
  have hxEq : x n = 1-s := rfl
  rw [← hxEq] at hFn
  change 1-((n:ℝ)*g^[n] (x n))/((n:ℝ)*u n) =
    (generation_pgf μ X n s-generation_pgf μ X n 0)/u n
  rw [← hFn]
  have hposu : 0 < u n := (hu n).1
  field_simp [hn'.ne', hposu.ne']
  rw [huEq]
  ring

end IndependentLabels
open scoped Polynomial

/-- Compact real unit interval, used for power-moment convergence. -/
abbrev UnitI := Set.Icc (0 : ℝ) 1

private theorem continuous_unit_integrable (ρ : ProbabilityMeasure UnitI)
    (f : C(UnitI,ℝ)) : Integrable f (ρ : Measure UnitI) :=
  Integrable.of_bound f.continuous.measurable.aestronglyMeasurable ‖f‖
    (ae_of_all _ f.norm_coe_le_norm)

/-- Moment convergence on the compact unit interval implies weak probability
convergence. The polynomial-density argument uses Weierstrass approximation
and the exact probability mass-one bound. -/
theorem unitInterval_power_moments_tendsto
    (ρs : ℕ → ProbabilityMeasure UnitI) (ρ : ProbabilityMeasure UnitI)
    (hm : ∀ k : ℕ, Tendsto
      (fun n => ∫ y : UnitI, (y : ℝ)^k ∂(ρs n : Measure UnitI)) atTop
      (𝓝 (∫ y : UnitI, (y : ℝ)^k ∂(ρ : Measure UnitI)))) :
    Tendsto ρs atTop (𝓝 ρ) := by
  have hpoly (p : ℝ[X]) : Tendsto
      (fun n => ∫ y : UnitI, p.eval (y:ℝ) ∂(ρs n : Measure UnitI)) atTop
        (𝓝 (∫ y : UnitI, p.eval (y:ℝ) ∂(ρ : Measure UnitI))) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      have hi (ρ' : ProbabilityMeasure UnitI) (p : ℝ[X]) :
          Integrable (fun y : UnitI => p.eval (y:ℝ)) (ρ' : Measure UnitI) :=
        continuous_unit_integrable ρ' (p.toContinuousMapOn (Icc 0 1))
      simp_rw [Polynomial.eval_add, integral_add (hi _ p) (hi _ q)]
      exact hp.add hq
    | monomial k c =>
      simp_rw [Polynomial.eval_monomial, integral_const_mul]
      exact (hm k).const_mul c
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  let f' := f.toContinuousMap
  change Tendsto (fun n => ∫ y, f' y ∂(ρs n : Measure UnitI)) atTop
    (𝓝 (∫ y, f' y ∂(ρ : Measure UnitI)))
  rw [Metric.tendsto_nhds]
  intro ε heps
  obtain ⟨p,hp⟩ := exists_polynomial_near_continuousMap 0 1 f' (ε/4) (by positivity)
  let P : C(UnitI,ℝ) := p.toContinuousMapOn (Icc 0 1)
  have hnorm : ‖P-f'‖ < ε/4 := hp
  have herr (ρ' : ProbabilityMeasure UnitI) :
      dist (∫ y, f' y ∂(ρ' : Measure UnitI)) (∫ y, P y ∂(ρ' : Measure UnitI)) ≤ ε/4 := by
    rw [dist_comm,Real.dist_eq,← integral_sub (continuous_unit_integrable ρ' P)
      (continuous_unit_integrable ρ' f'),← Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    have hpoint : ∀ y : UnitI, ‖P y - f' y‖ ≤ ε/4 := fun y =>
      ((P-f').norm_coe_le_norm y).trans hnorm.le
    calc
      (∫ y, ‖P y-f' y‖ ∂(ρ' : Measure UnitI)) ≤ ∫ _ : UnitI, ε/4 ∂(ρ' : Measure UnitI) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
          (integrable_const _) (ae_of_all _ hpoint)
      _ = ε/4 := by simp [integral_const,probReal_univ]
  have hP : Tendsto (fun n => ∫ y, P y ∂(ρs n : Measure UnitI)) atTop
      (𝓝 (∫ y, P y ∂(ρ : Measure UnitI))) := hpoly p
  have hδ := Metric.tendsto_nhds.mp hP (ε/4) (by positivity)
  filter_upwards [hδ] with n hn
  calc
    dist (∫ y, f' y ∂(ρs n : Measure UnitI)) (∫ y, f' y ∂(ρ : Measure UnitI)) ≤
        dist (∫ y, f' y ∂(ρs n : Measure UnitI)) (∫ y, P y ∂(ρs n : Measure UnitI)) +
        dist (∫ y, P y ∂(ρs n : Measure UnitI)) (∫ y, f' y ∂(ρ : Measure UnitI)) :=
      dist_triangle _ _ _
    _ ≤ dist (∫ y, f' y ∂(ρs n : Measure UnitI)) (∫ y, P y ∂(ρs n : Measure UnitI)) +
        (dist (∫ y, P y ∂(ρs n : Measure UnitI)) (∫ y, P y ∂(ρ : Measure UnitI)) +
        dist (∫ y, P y ∂(ρ : Measure UnitI)) (∫ y, f' y ∂(ρ : Measure UnitI))) :=
      add_le_add_right (dist_triangle _ _ _) _
    _ < ε := by
      rw [dist_comm (∫ y, P y ∂(ρ : Measure UnitI)) (∫ y, f' y ∂(ρ : Measure UnitI))]
      linarith [herr (ρs n),herr ρ]

/-- Compact transform exp(-max{x,0}). For our nonnegative population sizes
and the positive exponential law this is just exp(-x). -/
noncomputable def compact_exponential (z : ℝ) : UnitI :=
  ⟨Real.exp (-(max z 0)),⟨(Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _))⟩⟩

theorem measurable_compact_exponential : Measurable compact_exponential :=
  ((Real.continuous_exp.comp (continuous_id.max continuous_const).neg).measurable).subtype_mk

/-- The usual exponential law with positive rate r, transformed to the
compact interval [0,1]. -/
noncomputable def exponential_unit_law (r : ℝ) (hr : 0 < r) : ProbabilityMeasure UnitI :=
  ⟨(expMeasure r).map compact_exponential, by
    letI := isProbabilityMeasure_expMeasure hr
    exact Measure.isProbabilityMeasure_map measurable_compact_exponential.aemeasurable⟩

private theorem exponential_integral_density
    (r : ℝ) (hr : 0 < r) (f : ℝ → ℝ) :
    (∫ z, f z ∂expMeasure r) = r * (∫ z in Ioi 0, Real.exp (-(r*z))*f z) := by
  change (∫ z : ℝ, f z ∂volume.withDensity (exponentialPDF r)) = _
  have hme : Measurable (exponentialPDF r) := (measurable_exponentialPDFReal r).ennreal_ofReal
  have hfin : ∀ᵐ z ∂(volume : Measure ℝ), exponentialPDF r z < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hme hfin]
  have heq : (fun z : ℝ => (exponentialPDF r z).toReal • f z) =
      (Ici (0:ℝ)).indicator (fun z => r*(Real.exp (-(r*z))*f z)) := by
    funext z
    by_cases hz : 0 ≤ z
    · rw [Set.indicator_of_mem (show z ∈ Ici (0:ℝ) from hz),exponentialPDF_of_nonneg hz,
        ENNReal.toReal_ofReal (mul_nonneg hr.le (Real.exp_pos _).le),smul_eq_mul,mul_assoc]
    · have hz' : z < 0 := lt_of_not_ge hz
      rw [exponentialPDF_of_neg hz',ENNReal.toReal_zero,zero_smul,
        Set.indicator_of_notMem (show z ∉ Ici (0:ℝ) from hz)]
  rw [heq,integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi,integral_const_mul]

/-- Laplace transform of the actual rate-r exponential law at every
nonnegative t, not just the nonnegative integers. -/
theorem exponential_law_laplace (r : ℝ) (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) :
    (∫ z, Real.exp (-t*z) ∂expMeasure r) = r/(r+t) := by
  rw [exponential_integral_density r hr]
  have heq : (fun z => Real.exp (-(r*z))*Real.exp (-t*z)) =
      (fun z => Real.exp (-(r+t)*z)) := by
    funext z
    rw [← Real.exp_add]
    congr 1
    ring
  rw [heq,integral_exp_mul_Ioi (by linarith)]
  simp only [mul_zero,Real.exp_zero,neg_div]
  field_simp [show r+t ≠ 0 from (add_pos_of_pos_of_nonneg hr ht).ne']

/-- Expected value of the actual exponential law is the inverse rate.
Use the standard Gamma integral at shape two. -/
theorem exponential_law_mean (r : ℝ) (hr : 0 < r) :
    (∫ z, z ∂expMeasure r) = r⁻¹ := by
  rw [exponential_integral_density r hr]
  have hgamma := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := r) (by norm_num) hr
  have hG : Real.Gamma 2 = 1 := by
    norm_num [show (2:ℝ) = (1:ℕ)+1 by norm_num, Real.Gamma_nat_eq_factorial]
  have hpow : (1/r)^(2 : ℝ) = (1/r)^2 := by
    rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  norm_num [hG, hpow, Real.rpow_one] at hgamma
  simp_rw [mul_comm (Real.exp _) _]
  rw [hgamma]
  field_simp [hr.ne']

private theorem exponential_ae_nonneg (r : ℝ) (hr : 0 < r) :
    ∀ᵐ z ∂expMeasure r, 0 ≤ z := by
  letI := isProbabilityMeasure_expMeasure hr
  rw [ae_iff]
  have hreal : (expMeasure r).real (Iic 0) = 0 := by
    rw [← cdf_eq_real, cdf_expMeasure_eq hr]
    simp
  have h0 := (ENNReal.toReal_eq_zero_iff _).mp hreal |>.resolve_right (measure_ne_top _ _)
  apply le_antisymm _ (zero_le _)
  rw [← h0]
  exact measure_mono fun z hz => le_of_lt (lt_of_not_ge hz)

/-- Exact moments of the compact transform of the exponential law,
obtained from its proved Laplace transform. -/
theorem exponential_unit_law_moment (r : ℝ) (hr : 0 < r) (k : ℕ) :
    (∫ y : UnitI, (y:ℝ)^k ∂(exponential_unit_law r hr : Measure UnitI)) = r/(r+k) := by
  change (∫ y : UnitI, (y:ℝ)^k ∂(expMeasure r).map compact_exponential) = _
  have hm : Measurable (fun y : UnitI => (y:ℝ)^k) := measurable_subtype_coe.pow_const _
  rw [integral_map measurable_compact_exponential.aemeasurable hm.aestronglyMeasurable]
  calc
    (∫ z : ℝ, (compact_exponential z : ℝ)^k ∂expMeasure r) =
      ∫ z, Real.exp (-(k:ℝ)*z) ∂expMeasure r := by
        apply integral_congr_ae
        filter_upwards [exponential_ae_nonneg r hr] with z hz
        change Real.exp (-(max z 0))^k = _
        rw [max_eq_left hz,← Real.exp_nat_mul]
        congr 1
        ring
    _ = _ := exponential_law_laplace r hr (Nat.cast_nonneg _)

/-- The compact transform reverses thresholds on the real nonnegative axis.
The truncation in the definition gives a total map even for negative input. -/
theorem compact_exponential_preimage_Ici {x : ℝ} (hx : 0 ≤ x) :
    compact_exponential ⁻¹' Ici (compact_exponential x) = Iic x := by
  ext z
  change Real.exp (-(max x 0)) ≤ Real.exp (-(max z 0)) ↔ z ≤ x
  rw [Real.exp_le_exp,neg_le_neg_iff,max_eq_left hx,max_le_iff]
  simp [hx]

theorem exponential_unit_law_Ici (r : ℝ) (hr : 0 < r) {x : ℝ} (hx : 0 ≤ x) :
    (exponential_unit_law r hr : Measure UnitI).real (Ici (compact_exponential x)) =
      1 - Real.exp (-(r*x)) := by
  change ((expMeasure r).map compact_exponential).real (Ici (compact_exponential x)) = _
  rw [Measure.real,map_apply measurable_compact_exponential measurableSet_Ici,
    compact_exponential_preimage_Ici hx]
  letI := isProbabilityMeasure_expMeasure hr
  rw [← measureReal_def, ← cdf_eq_real, cdf_expMeasure_eq hr]
  simp [hx]

/-- Transformed exponential probability law gives zero mass to the boundary
of every tested threshold (including the endpoint threshold at x=0). -/
theorem exponential_unit_law_threshold_frontier_null
    (r : ℝ) (hr : 0 < r) {x : ℝ} (hx : 0 ≤ x) :
    (exponential_unit_law r hr : Measure UnitI) (frontier (Ici (compact_exponential x))) = 0 := by
  apply le_antisymm _ (zero_le _)
  calc
    (exponential_unit_law r hr : Measure UnitI) (frontier (Ici (compact_exponential x))) ≤
      (exponential_unit_law r hr : Measure UnitI) {compact_exponential x} :=
        measure_mono (frontier_Ici_subset _)
    _ = 0 := by
      change (expMeasure r).map compact_exponential {compact_exponential x} = 0
      rw [map_apply measurable_compact_exponential (MeasurableSet.singleton _)]
      letI := isProbabilityMeasure_expMeasure hr
      by_cases h0 : x = 0
      · subst x
        have hpre : compact_exponential ⁻¹' ({compact_exponential 0} : Set UnitI) = Iic 0 := by
          ext z
          change compact_exponential z = compact_exponential 0 ↔ z ≤ 0
          rw [Subtype.ext_iff]
          change Real.exp (-(max z 0)) = Real.exp (-(max 0 0)) ↔ z ≤ 0
          rw [Real.exp_injective.eq_iff,max_self,neg_inj]
          simp
        rw [hpre]
        have h := cdf_expMeasure_eq hr 0
        simp only [le_refl,if_true,mul_zero,neg_zero,Real.exp_zero,sub_self] at h
        have hreal : (expMeasure r).real (Iic 0) = 0 := (cdf_eq_real _ _).symm.trans h
        exact (ENNReal.toReal_eq_zero_iff _).mp hreal |>.resolve_right (measure_ne_top _ _)
      · have hx' := lt_of_le_of_ne hx (Ne.symm h0)
        have hpre : compact_exponential ⁻¹' ({compact_exponential x} : Set UnitI) = {x} := by
          ext z
          change compact_exponential z = compact_exponential x ↔ z = x
          rw [Subtype.ext_iff]
          change Real.exp (-(max z 0)) = Real.exp (-(max x 0)) ↔ z = x
          rw [Real.exp_injective.eq_iff,max_eq_left hx,neg_inj]
          constructor
          · intro h
            rcases le_total z 0 with hz | hz
            · rw [max_eq_right hz] at h
              exact (h0 h.symm).elim
            · rwa [max_eq_left hz] at h
          · rintro rfl
            exact max_eq_left hx
        rw [hpre]
        haveI : NoAtoms (expMeasure r) := by
          change NoAtoms (volume.withDensity (exponentialPDF r))
          infer_instance
        exact measure_singleton x

section IndependentLabels
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

omit [MeasurableSpace Ω] in
theorem scaled_generation_nonneg (X : Label → Ω → ℕ) (n : ℕ) (ω : Ω) :
    0 ≤ scaled_generation X n ω := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- The actual survival-conditioned generation size transformed into the
compact interval [0,1]. -/
noncomputable def generation_unit_law (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (n : ℕ) (hpos : 0 < branching_survival_probability μ X n) : ProbabilityMeasure UnitI :=
  ⟨(generation_survival_measure μ X n).map (fun ω => compact_exponential (scaled_generation X n ω)),
    by
      letI := generation_survival_measure_isProbability μ X n hpos
      exact Measure.isProbabilityMeasure_map
        (measurable_compact_exponential.comp (measurable_scaled_generation X hm n)).aemeasurable⟩

theorem generation_unit_law_moment (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (n k : ℕ) (hpos : 0 < branching_survival_probability μ X n) :
    (∫ y : UnitI, (y:ℝ)^k ∂(generation_unit_law μ X hm n hpos : Measure UnitI)) =
      ∫ ω, Real.exp (-(k:ℝ)*scaled_generation X n ω) ∂generation_survival_measure μ X n := by
  change (∫ y : UnitI, (y:ℝ)^k ∂(generation_survival_measure μ X n).map
    (compact_exponential ∘ scaled_generation X n)) = _
  have hmY := measurable_compact_exponential.comp (measurable_scaled_generation X hm n)
  have hmP : Measurable (fun y : UnitI => (y:ℝ)^k) := measurable_subtype_coe.pow_const _
  rw [integral_map hmY.aemeasurable hmP.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [] with ω
  change Real.exp (-(max (scaled_generation X n ω) 0))^k = _
  rw [max_eq_left (scaled_generation_nonneg X n ω),← Real.exp_nat_mul]
  congr 1
  ring

/-- The conditional compact law converges weakly to the transformed
exponential measure, using all integer moments of the rigorously
derived Laplace-transform limit. -/
theorem branching_critical_compact_law_tendsto
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν)
    (hmean : offspring_mean ν = 1)
    (hvar : 0 < ProbabilityTheory.variance (fun k : ℕ => (k : ℝ)) ν)
    (hp : ∀ n, 0 < branching_survival_probability μ X n) :
    let a := ProbabilityTheory.variance (fun k : ℕ => (k : ℝ)) ν/2
    Tendsto (fun n => generation_unit_law μ X hm n (hp n)) atTop
      (𝓝 (exponential_unit_law a⁻¹ (inv_pos.mpr (div_pos hvar (by norm_num))))) := by
  dsimp only
  let a := ProbabilityTheory.variance (fun k : ℕ => (k : ℝ)) ν/2
  have ha : 0 < a := div_pos hvar (by norm_num)
  apply unitInterval_power_moments_tendsto
  intro k
  simp_rw [generation_unit_law_moment μ X hm, exponential_unit_law_moment]
  have h := branching_critical_conditional_laplace_limit μ ν X hm hi hlaw hmean hvar
    (show (0:ℝ) ≤ k from Nat.cast_nonneg _)
  change Tendsto _ _ (𝓝 (a⁻¹ / (a⁻¹+k)))
  have heq : 1/(1+a*(k:ℝ)) = a⁻¹/(a⁻¹+k) := by
    have h1 : 0 < 1+a*(k:ℝ) := by positivity
    have h2 : 0 < a⁻¹+(k:ℝ) := add_pos_of_pos_of_nonneg (inv_pos.mpr ha) (Nat.cast_nonneg _)
    field_simp [ha.ne',h1.ne',h2.ne']
  rw [← heq]
  exact h

/-- The actual survival-conditional distribution function is the upper tail
of the compact probability law at the reversed exponential threshold. -/
theorem generation_unit_law_Ici (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (n : ℕ) (hpos : 0 < branching_survival_probability μ X n)
    {x : ℝ} (hx : 0 ≤ x) :
    (generation_unit_law μ X hm n hpos : Measure UnitI).real (Ici (compact_exponential x)) =
      (generation_survival_measure μ X n).real {ω | scaled_generation X n ω ≤ x} := by
  change ((generation_survival_measure μ X n).map
    (compact_exponential ∘ scaled_generation X n)).real (Ici (compact_exponential x)) = _
  rw [Measure.real, map_apply (measurable_compact_exponential.comp
    (measurable_scaled_generation X hm n)) measurableSet_Ici]
  have he : (compact_exponential ∘ scaled_generation X n) ⁻¹' Ici (compact_exponential x) =
      {ω | scaled_generation X n ω ≤ x} := by
    rw [preimage_comp,compact_exponential_preimage_Ici hx]
    rfl
  rw [he]
  rfl

/-- Yaglom's critical conditional size limit for the actual IID labeled
family in the book. No bound on the count support and no third moment is
assumed. This is equation (3.2) for every x≥0. -/
theorem branching_critical_yaglom
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν)
    (hmean : offspring_mean ν = 1)
    (hvar : 0 < ProbabilityTheory.variance (fun k : ℕ => (k : ℝ)) ν)
    {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ => (generation_survival_measure μ X n).real
      {ω | scaled_generation X n ω ≤ x}) atTop
      (𝓝 (1-Real.exp (-x/(ProbabilityTheory.variance (fun k : ℕ => (k : ℝ)) ν/2)))) := by
  let a := ProbabilityTheory.variance (fun k : ℕ => (k : ℝ)) ν/2
  have ha : 0 < a := div_pos hvar (by norm_num)
  have hsecond := positive_count_variance_second_moment_finite ν hvar
  have hp : ∀ n, 0 < branching_survival_probability μ X n :=
    fun n => ((branching_critical_survival_controls μ ν X hm hi hlaw hmean hsecond hvar).1 n).1
  let ρs := fun n => generation_unit_law μ X hm n (hp n)
  let ρ := exponential_unit_law a⁻¹ (inv_pos.mpr ha)
  have hw : Tendsto ρs atTop (𝓝 ρ) :=
    branching_critical_compact_law_tendsto μ ν X hm hi hlaw hmean hvar hp
  have hnull : (ρ : Measure UnitI) (frontier (Ici (compact_exponential x))) = 0 :=
    exponential_unit_law_threshold_frontier_null a⁻¹ (inv_pos.mpr ha) hx
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hw hnull
  have hReal := (ENNReal.tendsto_toReal (measure_ne_top (ρ : Measure UnitI)
    (Ici (compact_exponential x)))).comp h
  change Tendsto (fun n => (ρs n : Measure UnitI).real (Ici (compact_exponential x))) atTop
    (𝓝 ((ρ : Measure UnitI).real (Ici (compact_exponential x)))) at hReal
  simp_rw [ρs, generation_unit_law_Ici μ X hm _ _ hx] at hReal
  dsimp [ρ] at hReal
  rw [exponential_unit_law_Ici _ _ hx] at hReal
  simpa [a,div_eq_mul_inv,mul_comm] using hReal

end IndependentLabels
end MathLibrary.Probability.BranchingProcesses
