import MathLibrary.Probability.BranchingProcesses.CompoundPoissonSemigroup
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

open Set Filter Finset MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped BigOperators NNReal ENNReal Topology

namespace MathLibrary.Probability.BranchingProcesses

/-- The exponential law is strictly positive almost surely. -/
theorem nn_exponential_zero_mass (r : ℝ) (hr : 0 < r) :
    nn_exponential r {0} = 0 := by
  letI := isProbabilityMeasure_expMeasure hr
  have hz : (expMeasure r).real (Iic 0) = 0 := by
    rw [← cdf_eq_real,cdf_expMeasure_eq hr]
    simp
  have hzero := ((ENNReal.toReal_eq_zero_iff _).mp hz).resolve_right (measure_ne_top _ _)
  rw [nn_exponential,Measure.map_apply measurable_real_toNNReal (measurableSet_singleton _)]
  apply measure_mono_null _ hzero
  intro y hy
  have hy0 : Real.toNNReal y = 0 := hy
  exact Real.toNNReal_eq_zero.mp hy0

/-- The sum of strictly positive jumps can vanish only for an empty sum.
The finite-product calculation also includes an empty collection. -/
theorem iid_nonnegative_sum_zero_mass (P : Measure ℝ≥0) [IsProbabilityMeasure P]
    (n : ℕ) :
    iid_nonnegative_sum_law P n {0} = (P {0})^n := by
  rw [iid_nonnegative_sum_law,Measure.map_apply
    (Finset.measurable_sum _ fun i _ => measurable_pi_apply i) (measurableSet_singleton _)]
  have he : (fun x : Fin n → ℝ≥0 => ∑ i,x i) ⁻¹' {0} =
      univ.pi (fun _ : Fin n => ({0}:Set ℝ≥0)) := by
    ext x
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_pi,Set.mem_univ,true_implies]
    exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => zero_le (x i)).trans (by simp)
  rw [he,Measure.pi_pi]
  simp

theorem compound_exponential_zero_mass (rho : ℝ≥0) (r : ℝ) (hr : 0 < r) :
    (compound_exponential_law rho r).real {0} = Real.exp (-(rho:ℝ)) := by
  letI := nn_exponential_probability r hr
  rw [Measure.real,compound_exponential_law,Measure.sum_apply _ (measurableSet_singleton _)]
  simp_rw [Measure.smul_apply,smul_eq_mul,iid_nonnegative_sum_zero_mass,
    nn_exponential_zero_mass r hr]
  rw [tsum_eq_single 0]
  · simp [← poissonPMFReal_ofReal_eq_poissonPMF,poissonPMFReal, (Real.exp_pos _).le]
  · intro n hn
    simp [zero_pow hn]

/-- Laplace convergence determines actual weak convergence of probability
laws on the nonnegative reals (not merely their compact transforms).
Use the topological embedding and closed-set Portmanteau criterion. -/
theorem nn_compact_exp_isEmbedding : Topology.IsEmbedding nn_compact_exp := by
  have h1 : Topology.IsEmbedding (fun x : ℝ≥0 => -(x:ℝ)) :=
    (Homeomorph.neg ℝ).isEmbedding.comp Topology.IsEmbedding.subtypeVal
  have h2 := Real.isOpenEmbedding_exp.isEmbedding.comp h1
  apply Topology.IsEmbedding.of_comp nn_compact_exp_continuous continuous_subtype_val
  convert h2 using 1
  funext x
  change Real.exp (-(max (x:ℝ) 0)) = Real.exp (-(x:ℝ))
  exact congrArg Real.exp (congrArg Neg.neg (max_eq_left (show 0 ≤ (x:ℝ) from x.2)))

private theorem nn_compact_law_real_moment (P : ProbabilityMeasure ℝ≥0) (j : ℕ) :
    ∫ y : UnitI, (y:ℝ)^j ∂(nn_compact_law (P:Measure ℝ≥0) : Measure UnitI) =
      ∫ z, nn_laplace_test (j:ℝ≥0) z ∂(P:Measure ℝ≥0) := by
  change ∫ y : UnitI, (y:ℝ)^j ∂(P:Measure ℝ≥0).map nn_compact_exp = _
  rw [integral_map nn_compact_exp_continuous.measurable.aemeasurable
    (continuous_subtype_val.pow j).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [] with z
  change Real.exp (-(max (z:ℝ) 0))^j = Real.exp (-(j:ℝ)*z)
  have hz : max (z:ℝ) 0 = (z:ℝ) := max_eq_left z.2
  rw [hz,← Real.exp_nat_mul]
  congr 1
  ring

theorem nn_probability_tendsto_of_laplace (P : ℕ → ProbabilityMeasure ℝ≥0)
    (Q : ProbabilityMeasure ℝ≥0)
    (h : ∀ j : ℕ, Tendsto
      (fun n => ∫ z, nn_laplace_test (j:ℝ≥0) z ∂(P n:Measure ℝ≥0)) atTop
      (𝓝 (∫ z, nn_laplace_test (j:ℝ≥0) z ∂(Q:Measure ℝ≥0)))) :
    Tendsto P atTop (𝓝 Q) := by
  have hc : Tendsto (fun n => nn_compact_law (P n:Measure ℝ≥0)) atTop
      (𝓝 (nn_compact_law (Q:Measure ℝ≥0))) := by
    apply unitInterval_power_moments_tendsto
    intro j
    simp_rw [nn_compact_law_real_moment]
    exact h j
  apply tendsto_of_forall_isClosed_limsup_le'
  intro A hA
  have hpre : nn_compact_exp ⁻¹' closure (nn_compact_exp '' A) = A := by
    rw [← nn_compact_exp_isEmbedding.closure_eq_preimage_closure_image,hA.closure_eq]
  have hmap (p : ProbabilityMeasure ℝ≥0) :
      (nn_compact_law (p:Measure ℝ≥0) : Measure UnitI) (closure (nn_compact_exp '' A)) =
        (p:Measure ℝ≥0) A := by
    change (p:Measure ℝ≥0).map nn_compact_exp _ = _
    rw [Measure.map_apply nn_compact_exp_continuous.measurable isClosed_closure.measurableSet,hpre]
  have hh := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hc
    (isClosed_closure (s := nn_compact_exp '' A))
  simp_rw [hmap] at hh
  exact hh

/-- Compound powers for variable integer numbers of independent roots,
including the regime with limiting exponent zero. -/
theorem many_ancestor_power_limit (k : ℕ → ℕ) (g : ℕ → ℝ) (x c : ℝ)
    (hk : Tendsto (fun n => (k n:ℝ)/n) atTop (𝓝 x))
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*g n) atTop (𝓝 c))
    (hpos : ∀ᶠ n in atTop, 0 < 1+g n) :
    Tendsto (fun n => (1+g n)^(k n)) atTop (𝓝 (Real.exp (x*c))) := by
  have hl := Real.tendsto_nat_mul_log_one_add_of_tendsto hg
  have hh := hk.mul hl
  refine (Real.continuous_exp.continuousAt.tendsto.comp hh).congr' ?_
  filter_upwards [hpos,eventually_ne_atTop (0:ℕ)] with n hp hn
  have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  change Real.exp (((k n:ℝ)/n)*((n:ℝ)*Real.log (1+g n))) = _
  rw [show ((k n:ℝ)/n)*((n:ℝ)*Real.log (1+g n)) =
    (k n:ℝ)*Real.log (1+g n) by field_simp]
  rw [Real.exp_nat_mul,Real.exp_log hp]

section AbstractForest

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem measurable_external_scaled_generation
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v)) (m n : ℕ) :
    Measurable (fun ω => (generation_size m (fun v => X v ω):ℝ≥0)/n) :=
  (measurable_of_countable fun k : ℕ => (k:ℝ≥0)/n).comp
    ((measurable_generation_size m).comp (measurable_pi_lambda _ hm))

/-- Actual single-root population count at generation m, divided by an
external scale n. The nonnegative real law is its measurable pushforward. -/
noncomputable def external_scale_generation_law
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v)) (m n : ℕ) :
    ProbabilityMeasure ℝ≥0 :=
  ⟨μ.map (fun ω => (generation_size m (fun v => X v ω):ℝ≥0)/n),
    Measure.isProbabilityMeasure_map
      (measurable_external_scaled_generation X hm m n).aemeasurable⟩

theorem external_scale_generation_laplace (X : Label → Ω → ℕ)
    (hm : ∀ v, Measurable (X v)) (m n : ℕ) (ell : ℝ≥0) :
    (∫ z, nn_laplace_test ell z ∂(external_scale_generation_law μ X hm m n:Measure ℝ≥0)) =
      generation_pgf μ X m (Real.exp (-(ell:ℝ)/n)) := by
  change (∫ z, nn_laplace_test ell z ∂μ.map (fun ω =>
    (generation_size m (fun v => X v ω):ℝ≥0)/n)) = _
  rw [integral_map (measurable_external_scaled_generation X hm m n).aemeasurable
    (continuous_nn_laplace_test ell).aestronglyMeasurable]
  unfold generation_pgf
  apply integral_congr_ae
  filter_upwards [] with ω
  unfold nn_laplace_test
  push_cast
  rw [← Real.exp_nat_mul]
  congr 1
  ring

theorem external_scale_generation_zero_mass (X : Label → Ω → ℕ)
    (hm : ∀ v, Measurable (X v)) (m n : ℕ) (hn : n ≠ 0) :
    (external_scale_generation_law μ X hm m n:Measure ℝ≥0).real {0} =
      1-branching_survival_probability μ X m := by
  change (μ.map (fun ω => (generation_size m (fun v => X v ω):ℝ≥0)/n)).real {0} = _
  rw [Measure.real,Measure.map_apply
    (measurable_external_scaled_generation X hm m n)
    (measurableSet_singleton _)]
  have he : (fun ω => (generation_size m (fun v => X v ω):ℝ≥0)/n) ⁻¹' {0} =
      branching_empty_event X m := by
    ext ω
    simp [branching_empty_event,empty_generation,hn]
  rw [he,branching_survival_probability_eq μ X hm]
  simp [Measure.real]

/-- k independent generation populations; the product of their original
label spaces can equivalently be pushed forward coordinatewise. -/
noncomputable def external_scale_forest_law
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v)) (k m n : ℕ) :
    ProbabilityMeasure ℝ≥0 :=
  ⟨iid_nonnegative_sum_law (external_scale_generation_law μ X hm m n:Measure ℝ≥0) k,
    iid_nonnegative_sum_probability _ _⟩

/-- The finite law is exactly the pushforward of the independent original
root label spaces; it is not an assumption of independence of totals. -/
theorem external_scale_forest_law_eq_label_product
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v)) (k m n : ℕ) :
    (external_scale_forest_law μ X hm k m n:Measure ℝ≥0) =
      (Measure.pi (fun _ : Fin k => μ)).map
        (fun ω : Fin k → Ω => ∑ i, (generation_size m (fun v => X v (ω i)):ℝ≥0)/n) := by
  change (Measure.pi (fun _ : Fin k => μ.map (fun ω =>
    (generation_size m (fun v => X v ω):ℝ≥0)/n))).map
      (fun z : Fin k → ℝ≥0 => ∑ i,z i) = _
  have hm' := measurable_external_scaled_generation X hm m n
  have he := Measure.pi_map_pi (μ := fun _ : Fin k => μ)
    (f := fun _ : Fin k => fun ω => (generation_size m (fun v => X v ω):ℝ≥0)/n)
    (fun _ => hm'.aemeasurable)
  rw [← he]
  have hmprod : Measurable (fun ω : Fin k → Ω => fun i =>
      (generation_size m (fun v => X v (ω i)):ℝ≥0)/n) :=
    measurable_pi_lambda _ fun i => hm'.comp (measurable_pi_apply i)
  exact Measure.map_map (Finset.measurable_sum _ fun i _ => measurable_pi_apply i) hmprod

theorem external_scale_forest_laplace (X : Label → Ω → ℕ)
    (hm : ∀ v, Measurable (X v)) (k m n : ℕ) (ell : ℝ≥0) :
    (∫ z, nn_laplace_test ell z ∂(external_scale_forest_law μ X hm k m n:Measure ℝ≥0)) =
      (generation_pgf μ X m (Real.exp (-(ell:ℝ)/n)))^k := by
  change (∫ z, nn_laplace_test ell z ∂iid_nonnegative_sum_law
    (external_scale_generation_law μ X hm m n:Measure ℝ≥0) k) = _
  rw [iid_nonnegative_sum_real_laplace,external_scale_generation_laplace μ X hm]

theorem external_scale_forest_zero_mass (X : Label → Ω → ℕ)
    (hm : ∀ v, Measurable (X v)) (k m n : ℕ) (hn : n ≠ 0) :
    (external_scale_forest_law μ X hm k m n:Measure ℝ≥0).real {0} =
      (1-branching_survival_probability μ X m)^k := by
  change (iid_nonnegative_sum_law (external_scale_generation_law μ X hm m n:Measure ℝ≥0) k).real {0} = _
  rw [Measure.real,iid_nonnegative_sum_zero_mass,ENNReal.toReal_pow,
    ← Measure.real,external_scale_generation_zero_mass μ X hm m n hn]

/-- Forest zero-event equality with the original, unnormalized integer
generation total on the independent original root spaces. -/
theorem external_scale_forest_zero_eq_original_event
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v)) (k m n : ℕ) (hn : n ≠ 0) :
    (external_scale_forest_law μ X hm k m n:Measure ℝ≥0).real {0} =
      (Measure.pi (fun _ : Fin k => μ)).real {ω : Fin k → Ω |
        ∑ i, generation_size m (fun v => X v (ω i)) = 0} := by
  have hmsum : Measurable (fun ω : Fin k → Ω =>
      ∑ i, (generation_size m (fun v => X v (ω i)):ℝ≥0)/n) :=
    Finset.measurable_sum _ fun i _ =>
      (measurable_external_scaled_generation X hm m n).comp (measurable_pi_apply i)
  rw [external_scale_forest_law_eq_label_product μ X hm,Measure.real,Measure.map_apply hmsum
    (measurableSet_singleton _),Measure.real]
  congr 2
  ext ω
  simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_setOf_eq]
  constructor
  · intro h
    apply (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Nat.zero_le _).mpr
    intro i hi
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun (_ : Fin k) _ => zero_le _)).mp h i hi
    simpa [hn] using hz
  · intro h
    apply (Finset.sum_eq_zero_iff_of_nonneg fun (_ : Fin k) _ => zero_le _).mpr
    intro i hi
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Nat.zero_le _).mp h i hi
    simp [hz]

/-- Conditional PGF evaluated at an external scale, with the actual
conditional probability measure, not an assumed transform model. -/
theorem external_generation_pgf_identity
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v)) (m n : ℕ)
    (hpos : 0 < branching_survival_probability μ X m) (ell : ℝ≥0) :
    generation_pgf μ X m (Real.exp (-(ell:ℝ)/n)) =
      1 + branching_survival_probability μ X m *
        ((∫ ω, Real.exp (-(ell:ℝ)*(generation_size m (fun v => X v ω):ℝ)/n)
          ∂generation_survival_measure μ X m)-1) := by
  let s := Real.exp (-(ell:ℝ)/n)
  have hs : s ∈ Icc (0:ℝ) 1 :=
    ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ell.2) (Nat.cast_nonneg _))⟩
  have h := conditioned_generation_pgf μ X hm m hs
  rw [generation_pgf_at_zero μ X hm] at h
  have hu := branching_survival_probability_eq μ X hm m
  have heq : (fun ω => s ^ generation_size m (fun v => X v ω)) =
      fun ω => Real.exp (-(ell:ℝ)*(generation_size m (fun v => X v ω):ℝ)/n) := by
    funext ω
    dsimp [s]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [heq] at h
  have h' := (eq_div_iff hpos.ne').mp h
  change generation_pgf μ X m s = _
  linarith [h',hu]

/-- An elementary monotone-parameter squeeze. The fixed-parameter limits
hold on the positive half-line, and the target is continuous there. -/
private theorem antitone_parameter_tendsto
    (F : ℕ → ℝ → ℝ) (L : ℝ → ℝ) (q : ℕ → ℝ) {q0 : ℝ}
    (hq0 : 0 < q0) (hq : Tendsto q atTop (𝓝 q0))
    (hF : ∀ n, Antitone (F n)) (hf : ∀ a > 0, Tendsto (fun n => F n a) atTop (𝓝 (L a)))
    (hL : ContinuousAt L q0) :
    Tendsto (fun n => F n (q n)) atTop (𝓝 (L q0)) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    have hnear : ∀ᶠ q' in 𝓝 q0, b < L q' := hL (Ioi_mem_nhds hb)
    obtain ⟨a,ha1,ha2⟩ := (frequently_gt_nhds q0).and_eventually hnear |>.exists
    have hapos := hq0.trans ha1
    filter_upwards [hq.eventually_lt_const ha1,(hf a hapos).eventually_const_lt ha2] with n hn hlow
    exact hlow.trans_le (hF n hn.le)
  · intro b hb
    have hnear : ∀ᶠ q' in 𝓝 q0, L q' < b := hL (Iio_mem_nhds hb)
    have hpositive : ∀ᶠ q' in 𝓝 q0, 0 < q' := Ioi_mem_nhds hq0
    obtain ⟨a,ha1,ha2,ha3⟩ := (frequently_lt_nhds q0).and_eventually
      (hnear.and hpositive) |>.exists
    filter_upwards [hq.eventually_const_lt ha1,(hf a ha3).eventually_lt_const ha2] with n hn hu
    exact (hF n hn.le).trans_lt hu

private theorem antitone_parameter_tendsto_all
    (F : ℕ → ℝ → ℝ) (L : ℝ → ℝ) (q : ℕ → ℝ) {q0 : ℝ}
    (hq : Tendsto q atTop (𝓝 q0))
    (hF : ∀ n, Antitone (F n)) (hf : ∀ a, Tendsto (fun n => F n a) atTop (𝓝 (L a)))
    (hL : ContinuousAt L q0) :
    Tendsto (fun n => F n (q n)) atTop (𝓝 (L q0)) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    have hnear : ∀ᶠ q' in 𝓝 q0, b < L q' := hL (Ioi_mem_nhds hb)
    obtain ⟨a,ha1,ha2⟩ := (frequently_gt_nhds q0).and_eventually hnear |>.exists
    filter_upwards [hq.eventually_lt_const ha1,(hf a).eventually_const_lt ha2] with n hn hlow
    exact hlow.trans_le (hF n hn.le)
  · intro b hb
    have hnear : ∀ᶠ q' in 𝓝 q0, L q' < b := hL (Iio_mem_nhds hb)
    obtain ⟨a,ha1,ha2⟩ := (frequently_lt_nhds q0).and_eventually hnear |>.exists
    filter_upwards [hq.eventually_const_lt ha1,(hf a).eventually_lt_const ha2] with n hn hu
    exact (hF n hn.le).trans_lt hu

private theorem scaled_index_tendsto (m : ℕ → ℕ) {t : ℝ} (ht : 0 < t)
    (hm : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 t)) :
    Tendsto m atTop atTop := by
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  have ht' := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_pos ht hm
  refine ht'.congr' ?_
  filter_upwards [eventually_ne_atTop (0:ℕ)] with n hn
  have hnr : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  field_simp

section Critical

variable (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν)
    (hmean : offspring_mean ν = 1)
    (hvar : 0 < ProbabilityTheory.variance (fun k : ℕ => (k : ℝ)) ν)

include hm hi hlaw hmean hvar

local notation "a" => (ProbabilityTheory.variance (fun k : ℕ => (k:ℝ)) ν/2)

/-- Survival asymptotic at generation m_n with external time scale n. -/
theorem moving_generation_survival_limit (m : ℕ → ℕ) {t : ℝ} (ht : 0 < t)
    (hmt : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 t)) :
    Tendsto (fun n : ℕ => (n:ℝ)*branching_survival_probability μ X (m n)) atTop
      (𝓝 (1/(a*t))) := by
  have hma := scaled_index_tendsto m ht hmt
  have h := (branching_critical_survival_limit μ ν X hm hi hlaw hmean hvar).comp hma
  have h' := h.div hmt ht.ne'
  have hav : 0 < a := div_pos hvar (by norm_num)
  have he : (2 / ProbabilityTheory.variance (fun k : ℕ => (k:ℝ)) ν)/t = 1/(a*t) := by
    field_simp [hvar.ne',ht.ne']
  rw [he] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_ne_atTop (0:ℕ),hma.eventually (eventually_ne_atTop (0:ℕ))] with n hn hmn
  have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  have hmR : (m n:ℝ) ≠ 0 := by exact_mod_cast hmn
  change ((m n:ℝ)*branching_survival_probability μ X (m n))/((m n:ℝ)/n) = _
  field_simp

/-- The actual conditional population at the moving generation, divided
by the external n scale, has the exponential Laplace limit of mean at. -/
theorem moving_generation_conditional_laplace_limit (m : ℕ → ℕ)
    {t : ℝ} (ht : 0 < t)
    (hmt : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 t)) (ell : ℝ≥0) :
    Tendsto (fun n : ℕ => ∫ ω,
      Real.exp (-(ell:ℝ)*(generation_size (m n) (fun v => X v ω):ℝ)/n)
        ∂generation_survival_measure μ X (m n)) atTop (𝓝 (1/(1+a*t*(ell:ℝ)))) := by
  have hma := scaled_index_tendsto m ht hmt
  have ha : 0 < a := div_pos hvar (by norm_num)
  have hpos : ∀ n, 0 < branching_survival_probability μ X n :=
    fun n => ((branching_critical_survival_controls μ ν X hm hi hlaw hmean
      (positive_count_variance_second_moment_finite ν hvar) hvar).1 n).1
  by_cases he0 : ell = 0
  · subst ell
    simp only [NNReal.coe_zero,neg_zero,zero_mul,zero_div,Real.exp_zero,mul_zero,add_zero,div_one]
    apply tendsto_const_nhds.congr
    intro n
    letI := generation_survival_measure_isProbability μ X (m n) (hpos (m n))
    simp [integral_const,probReal_univ]
  have hepos : 0 < (ell:ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr he0)
  let F := fun (n : ℕ) (q : ℝ) => ∫ ω,
    Real.exp (-(max q 0)*scaled_generation X (m n) ω) ∂generation_survival_measure μ X (m n)
  let L := fun q : ℝ => 1/(1+a*q)
  let q := fun n : ℕ => (ell:ℝ)*((m n:ℝ)/n)
  have hq : Tendsto q atTop (𝓝 ((ell:ℝ)*t)) := hmt.const_mul (ell:ℝ)
  have hF' : ∀ n, Antitone (F n) := by
    intro n b c hbc
    dsimp [F]
    letI := generation_survival_measure_isProbability μ X (m n) (hpos (m n))
    have hfi (d : ℝ) (hd : 0 ≤ d) :
        Integrable (fun ω => Real.exp (-d*scaled_generation X (m n) ω))
          (generation_survival_measure μ X (m n)) := by
      apply Integrable.of_bound ((Real.continuous_exp.measurable.comp
        ((measurable_scaled_generation X hm (m n)).const_mul (-d))).aestronglyMeasurable) 1
      exact ae_of_all _ fun ω => by
        change ‖Real.exp (-d*scaled_generation X (m n) ω)‖ ≤ 1
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr hd) (scaled_generation_nonneg X _ _))
    apply integral_mono (hfi (max c 0) (le_max_right _ _)) (hfi (max b 0) (le_max_right _ _))
    intro ω
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (max_le_max_right 0 hbc))
      (scaled_generation_nonneg X _ _))
  have hlim (b : ℝ) (hb : 0 < b) :
      Tendsto (fun n => F n b) atTop (𝓝 (L b)) := by
    simpa [F,L,max_eq_left hb.le,Function.comp_def] using
      (branching_critical_conditional_laplace_limit μ ν X hm hi hlaw hmean hvar hb.le).comp hma
  have hL : ContinuousAt L ((ell:ℝ)*t) := by
    dsimp [L]
    exact continuousAt_const.div (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
      (by positivity)
  have h := antitone_parameter_tendsto F L q (mul_pos hepos ht) hq hF' hlim hL
  have heL : L ((ell:ℝ)*t) = 1/(1+a*t*(ell:ℝ)) := by dsimp [L]; ring_nf
  rw [heL] at h
  refine h.congr' ?_
  filter_upwards [hma.eventually (eventually_ne_atTop (0:ℕ))] with n hmn
  have hmR : (m n:ℝ) ≠ 0 := by exact_mod_cast hmn
  dsimp [F,q]
  apply integral_congr_ae
  filter_upwards [] with ω
  have hqnonneg : 0 ≤ (ell:ℝ)*((m n:ℝ)/n) := by positivity
  rw [max_eq_left hqnonneg]
  congr 1
  unfold scaled_generation
  field_simp

/-- First-order defect of the actual generation PGF at external scale n. -/
theorem moving_generation_pgf_defect_limit (m : ℕ → ℕ)
    {t : ℝ} (ht : 0 < t) (hmt : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 t))
    (ell : ℝ≥0) :
    Tendsto (fun n : ℕ => (n:ℝ) *
      (generation_pgf μ X (m n) (Real.exp (-(ell:ℝ)/n))-1)) atTop
      (𝓝 (-(ell:ℝ)/(1+a*t*(ell:ℝ)))) := by
  have hs := moving_generation_survival_limit μ ν X hm hi hlaw hmean hvar m ht hmt
  have hc := moving_generation_conditional_laplace_limit μ ν X hm hi hlaw hmean hvar m ht hmt ell
  have h := hs.mul (hc.sub_const 1)
  have ha : 0 < a := div_pos hvar (by norm_num)
  have hj : (1/(a*t))*(1/(1+a*t*(ell:ℝ))-1) = -(ell:ℝ)/(1+a*t*(ell:ℝ)) := by
    field_simp [ha.ne',ht.ne',show 1+a*t*(ell:ℝ) ≠ 0 from ne_of_gt (by positivity)]
    ring
  rw [hj] at h
  apply h.congr
  intro n
  have hp := ((branching_critical_survival_controls μ ν X hm hi hlaw hmean
    (positive_count_variance_second_moment_finite ν hvar) hvar).1 (m n)).1
  rw [external_generation_pgf_identity μ X hm (m n) n hp ell]
  ring

/-- Equation (6.4), at every fixed nonnegative Laplace parameter. -/
theorem moving_generation_log_pgf_limit (m : ℕ → ℕ)
    {t : ℝ} (ht : 0 < t) (hmt : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 t))
    (ell : ℝ≥0) :
    Tendsto (fun n : ℕ => -(n:ℝ) *
      Real.log (generation_pgf μ X (m n) (Real.exp (-(ell:ℝ)/n)))) atTop
      (𝓝 ((ell:ℝ)/(1+a*t*(ell:ℝ)))) := by
  have h := (Real.tendsto_nat_mul_log_one_add_of_tendsto
    (moving_generation_pgf_defect_limit μ ν X hm hi hlaw hmean hvar m ht hmt ell)).neg
  simp only [neg_div,neg_neg] at h
  refine h.congr ?_
  intro n
  dsimp
  ring_nf

omit [IsProbabilityMeasure ν] hi hlaw hmean hvar in
private theorem generation_pgf_positive (m n : ℕ) (ell : ℝ≥0) :
    0 < generation_pgf μ X m (Real.exp (-(ell:ℝ)/n)) := by
  unfold generation_pgf
  have hme := ((measurable_of_countable fun j : ℕ => (Real.exp (-(ell:ℝ)/n))^j).comp
    ((measurable_generation_size m).comp (measurable_pi_lambda _ hm)))
  have hfi : Integrable (fun ω => (Real.exp (-(ell:ℝ)/n)) ^
      generation_size m (fun v => X v ω)) μ := by
    apply Integrable.of_bound hme.aestronglyMeasurable 1
    filter_upwards [] with ω
    change ‖(Real.exp (-(ell:ℝ)/n))^_‖ ≤ 1
    rw [Real.norm_of_nonneg (pow_nonneg (Real.exp_pos _).le _)]
    exact pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ell.2) (Nat.cast_nonneg _)))
  rw [integral_pos_iff_support_of_nonneg (fun _ => pow_nonneg (Real.exp_pos _).le _) hfi]
  have he : Function.support (fun ω : Ω => (Real.exp (-(ell:ℝ)/n)) ^
      generation_size m (fun v => X v ω)) = univ := by
    ext ω
    simp [Function.mem_support,pow_ne_zero _ (Real.exp_ne_zero _)]
  rw [he,measure_univ]
  norm_num

/-- The log-PGF limit remains valid under arbitrary converging nonnegative
Laplace parameters ell_n→ell, including ell=0. This is the last assertion
of equation (6.4), rather than only a fixed-parameter special case. -/
theorem moving_generation_variable_log_pgf_limit (m : ℕ → ℕ)
    {t : ℝ} (ht : 0 < t) (hmt : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 t))
    (ell : ℕ → ℝ≥0) (ell0 : ℝ≥0)
    (hell : Tendsto (fun n => (ell n:ℝ)) atTop (𝓝 (ell0:ℝ))) :
    Tendsto (fun n : ℕ => -(n:ℝ) *
      Real.log (generation_pgf μ X (m n) (Real.exp (-(ell n:ℝ)/n)))) atTop
      (𝓝 ((ell0:ℝ)/(1+a*t*(ell0:ℝ)))) := by
  let F := fun (n : ℕ) (q : ℝ) =>
    (n:ℝ)*Real.log (generation_pgf μ X (m n) (Real.exp (-(max q 0)/n)))
  let L := fun q : ℝ => -(max q 0)/(1+a*t*(max q 0))
  have hA : 0 < a := div_pos hvar (by norm_num)
  have hF : ∀ n, Antitone (F n) := by
    intro n b c hbc
    let B : ℝ≥0 := ⟨max b 0, le_max_right _ _⟩
    let C : ℝ≥0 := ⟨max c 0, le_max_right _ _⟩
    have hBC : B ≤ C := max_le_max_right 0 hbc
    have hpC := generation_pgf_positive μ X hm (m n) n C
    have hmP := external_scale_generation_laplace μ X hm (m n) n
    have hle : generation_pgf μ X (m n) (Real.exp (-(C:ℝ)/n)) ≤
        generation_pgf μ X (m n) (Real.exp (-(B:ℝ)/n)) := by
      rw [← hmP C,← hmP B]
      apply integral_mono (integrable_nn_laplace_test _ _) (integrable_nn_laplace_test _ _)
      intro z
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right (neg_le_neg (show (B:ℝ) ≤ (C:ℝ) from hBC)) z.2
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hpC hle) (Nat.cast_nonneg _)
  have hL : ContinuousAt L (ell0:ℝ) := by
    dsimp [L]
    apply ContinuousAt.div ((continuous_id.max continuous_const).neg.continuousAt)
      (continuousAt_const.add (continuousAt_const.mul (continuous_id.max continuous_const).continuousAt))
    exact ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (mul_nonneg hA.le ht.le) (le_max_right _ _)))
  have hf (q : ℝ) : Tendsto (fun n => F n q) atTop (𝓝 (L q)) := by
    let Q : ℝ≥0 := ⟨max q 0,le_max_right _ _⟩
    have h := (moving_generation_log_pgf_limit μ ν X hm hi hlaw hmean hvar m ht hmt Q).neg
    simpa [F,L,Q,neg_mul,neg_neg,neg_div] using h
  have h := (antitone_parameter_tendsto_all F L (fun n => (ell n:ℝ)) hell hF hf hL).neg
  simpa [F,L,max_eq_left (show (0:ℝ) ≤ (ell0:ℝ) from ell0.2),
    fun n => max_eq_left (show (0:ℝ) ≤ (ell n:ℝ) from (ell n).2),neg_mul,neg_neg,neg_div]
    using h

/-- Actual finite forest Laplace transforms converge with moving root
count and generation count. x=0 is included. -/
theorem critical_forest_laplace_limit (k m : ℕ → ℕ) {x t : ℝ≥0}
    (ht : 0 < t)
    (hk : Tendsto (fun n => (k n:ℝ)/n) atTop (𝓝 (x:ℝ)))
    (hmt : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 (t:ℝ))) (ell : ℝ≥0) :
    Tendsto (fun n : ℕ => ∫ z, nn_laplace_test ell z
      ∂(external_scale_forest_law μ X hm (k n) (m n) n:Measure ℝ≥0)) atTop
      (𝓝 (Real.exp (-(x:ℝ)*(ell:ℝ)/(1+a*(t:ℝ)*(ell:ℝ))))) := by
  have h := many_ancestor_power_limit k
    (fun n => generation_pgf μ X (m n) (Real.exp (-(ell:ℝ)/n))-1) (x:ℝ)
    (-(ell:ℝ)/(1+a*(t:ℝ)*(ell:ℝ))) hk
    (moving_generation_pgf_defect_limit μ ν X hm hi hlaw hmean hvar m
      (show 0 < (t:ℝ) by exact_mod_cast ht) hmt ell) (Eventually.of_forall fun n => by
        dsimp
        have hp := generation_pgf_positive μ X hm (m n) n ell
        linarith)
  have he : (x:ℝ)*(-(ell:ℝ)/(1+a*(t:ℝ)*(ell:ℝ))) =
      -(x:ℝ)*(ell:ℝ)/(1+a*(t:ℝ)*(ell:ℝ)) := by ring
  rw [he] at h
  refine h.congr ?_
  intro n
  rw [external_scale_forest_laplace μ X hm]
  simp

/-- The actual finite zero-probability converges to the compound Poisson
zero atom, by the discrete independent-root event and power limit, not
by incorrectly taking a closed-set atom limit from weak convergence. -/
theorem critical_forest_zero_mass_limit (k m : ℕ → ℕ) {x t : ℝ≥0}
    (ht : 0 < t)
    (hk : Tendsto (fun n => (k n:ℝ)/n) atTop (𝓝 (x:ℝ)))
    (hmt : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 (t:ℝ))) :
    Tendsto (fun n : ℕ => (external_scale_forest_law μ X hm (k n) (m n) n:Measure ℝ≥0).real {0})
      atTop (𝓝 (Real.exp (-(x:ℝ)/(a*(t:ℝ))))) := by
  have htR : 0 < (t:ℝ) := by exact_mod_cast ht
  have hs := moving_generation_survival_limit μ ν X hm hi hlaw hmean hvar m htR hmt
  have hmA := scaled_index_tendsto m htR hmt
  have hu := (branching_critical_survival_controls μ ν X hm hi hlaw hmean
    (positive_count_variance_second_moment_finite ν hvar) hvar).2.2.comp hmA
  have hpos : ∀ᶠ n in atTop, 0 < 1+(-branching_survival_probability μ X (m n)) := by
    filter_upwards [hu.eventually_lt_const (by norm_num : (0:ℝ)<1)] with n hn
    change branching_survival_probability μ X (m n) < 1 at hn
    linarith
  have hs' : Tendsto (fun n : ℕ => (n:ℝ)*(-branching_survival_probability μ X (m n))) atTop
      (𝓝 (-(1/(a*(t:ℝ))))) := by simpa [mul_neg] using hs.neg
  have h := many_ancestor_power_limit k _ (x:ℝ) _ hk hs' hpos
  have he : (x:ℝ)*(-(1/(a*(t:ℝ)))) = -(x:ℝ)/(a*(t:ℝ)) := by ring
  rw [he] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop (0:ℕ)] with n hn
  rw [external_scale_forest_zero_mass μ X hm _ _ _ hn]
  congr 1

/-- The unnormalized integer population zero event itself has the claimed
limit on the product of independent original roots, with a different
finite number of initial roots for each external scale n. -/
theorem critical_original_forest_zero_limit (k m : ℕ → ℕ) {x t : ℝ≥0}
    (ht : 0 < t)
    (hk : Tendsto (fun n => (k n:ℝ)/n) atTop (𝓝 (x:ℝ)))
    (hmt : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 (t:ℝ))) :
    Tendsto (fun n : ℕ => (Measure.pi (fun _ : Fin (k n) => μ)).real
      {ω : Fin (k n) → Ω | ∑ i, generation_size (m n) (fun v => X v (ω i)) = 0})
      atTop (𝓝 (Real.exp (-(x:ℝ)/(a*(t:ℝ))))) := by
  refine (critical_forest_zero_mass_limit μ ν X hm hi hlaw hmean hvar k m ht hk hmt).congr' ?_
  filter_upwards [eventually_ne_atTop (0:ℕ)] with n hn
  exact external_scale_forest_zero_eq_original_event μ X hm (k n) (m n) n hn

noncomputable def critical_forest_limit_law (x t : ℝ≥0) :
    ProbabilityMeasure ℝ≥0 :=
  ⟨branching_transition ⟨a, (div_pos hvar (by norm_num)).le⟩ t x,
    branching_transition_probability _ _ _ (show 0 < (⟨a, (div_pos hvar (by norm_num)).le⟩:ℝ≥0)
      from div_pos hvar (by norm_num))⟩

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] hm hi hlaw hmean in
/-- Laplace readout of the actual total-scale limiting measure. -/
theorem critical_forest_limit_laplace (x t ell : ℝ≥0) :
    ∫ y, nn_laplace_test ell y ∂(critical_forest_limit_law ν hvar x t:Measure ℝ≥0) =
      Real.exp (-(x:ℝ)*(ell:ℝ)/(1+a*(t:ℝ)*(ell:ℝ))) := by
  let A : ℝ≥0 := ⟨a,(div_pos hvar (by norm_num)).le⟩
  have hA : 0 < A := div_pos hvar (by norm_num)
  change ∫ y, nn_laplace_test ell y ∂branching_transition A t x = _
  letI := branching_transition_probability A t x hA
  have h := branching_transition_laplace A t x ell hA
  rw [nn_laplace_eq_ofReal_integral] at h
  rw [← ENNReal.toReal_ofReal (integral_nonneg fun y => nn_laplace_test_nonneg _ y),h,
    ENNReal.toReal_ofReal (nn_laplace_test_nonneg _ _)]
  unfold nn_laplace_test branching_v
  push_cast
  congr 1
  dsimp [A]
  ring

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] hm hi hlaw hmean in
/-- Exact mass at zero of the actual limiting law (positive t). -/
theorem critical_forest_limit_zero_mass (x t : ℝ≥0) (ht : 0 < t) :
    (critical_forest_limit_law ν hvar x t:Measure ℝ≥0).real {0} =
      Real.exp (-(x:ℝ)/(a*(t:ℝ))) := by
  let A : ℝ≥0 := ⟨a,(div_pos hvar (by norm_num)).le⟩
  have hA : 0 < A := div_pos hvar (by norm_num)
  change (branching_transition A t x).real {0} = _
  rw [branching_transition,if_neg ht.ne',compound_exponential_zero_mass]
  · push_cast
    simp [A,neg_div]
  · exact inv_pos.mpr (mul_pos (div_pos hvar (by norm_num)) (by exact_mod_cast ht))

/-- True weak convergence of the total scaled population to the actual
Poisson-counted IID exponential sum distribution. -/
theorem critical_forest_total_weak_limit (k m : ℕ → ℕ) {x t : ℝ≥0}
    (ht : 0 < t)
    (hk : Tendsto (fun n => (k n:ℝ)/n) atTop (𝓝 (x:ℝ)))
    (hmt : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 (t:ℝ))) :
    Tendsto (fun n => external_scale_forest_law μ X hm (k n) (m n) n) atTop
      (𝓝 (critical_forest_limit_law ν hvar x t)) := by
  apply nn_probability_tendsto_of_laplace
  intro j
  rw [critical_forest_limit_laplace ν hvar]
  exact critical_forest_laplace_limit μ ν X hm hi hlaw hmean hvar k m ht hk hmt (j:ℝ≥0)

end Critical
end AbstractForest
end MathLibrary.Probability.BranchingProcesses
