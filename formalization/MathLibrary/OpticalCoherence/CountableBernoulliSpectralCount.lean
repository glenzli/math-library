import MathLibrary.OpticalCoherence.BinomialCountVariance
import MathLibrary.OpticalCoherence.GeometricModeEnergy

open MeasureTheory ProbabilityTheory Filter Set unitInterval
open scoped ENNReal NNReal Topology ProbabilityTheory unitInterval
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

/-- Math Workspace anchor: h-6ac78e641bf50b40。真实可数独立 Bernoulli 谱计数矩。 -/
structure IndependentBernoulliSpectrum {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (X:ℕ→Ω→ℝ) (p:ℕ→ℝ) : Prop where
  measurable : ∀ j,Measurable (X j)
  binary : ∀ j ω,X j ω=0 ∨ X j ω=1
  p_nonneg : ∀ j,0≤p j
  p_le_one : ∀ j,p j≤1
  mean : ∀ j,(∫ ω,X j ω ∂μ)=p j
  independent : iIndepFun X μ

/-- Math Workspace anchor: h-6ac78e641bf50b40。真实可数独立 Bernoulli 谱计数矩。 -/
def bernoulliSpectralVariance (p:ℕ→ℝ) (j:ℕ) : ℝ := p j*(1-p j)

/-- Math Workspace anchor: h-6ac78e641bf50b40。真实可数独立 Bernoulli 谱计数矩。 -/
def bernoulliSpectralPartial {Ω:Type*} (X:ℕ→Ω→ℝ) (J:ℕ) (ω:Ω) : ℝ :=
  ∑ j∈Finset.range J,X j ω

/-- Math Workspace anchor: h-6ac78e641bf50b40。真实可数独立 Bernoulli 谱计数矩。 -/
def bernoulliSpectralTotal {Ω:Type*} (X:ℕ→Ω→ℝ) (ω:Ω) : ℝ :=
  ∑' j,X j ω

/-- Math Workspace anchor: h-6ac78e641bf50b40。真实可数独立 Bernoulli 谱计数矩。 -/
def bernoulliSpectralTotalENN {Ω:Type*} (X:ℕ→Ω→ℝ) (ω:Ω) : ℝ≥0∞ :=
  ∑' j,ENNReal.ofReal (X j ω)

/-- Math Workspace anchor: h-a495573851e0269b。真实可数独立 Bernoulli 谱计数矩。 -/
theorem bernoulli_tail_tsum_tendsto_zero {f:ℕ→ℝ} (hf:Summable f) :
    Tendsto (fun m=>∑' j,f (j+m)) atTop (𝓝 0) := by
  have he(m:ℕ):(∑' j,f (j+m))=(∑' j,f j)-(∑ j∈Finset.range m,f j):=by
    linarith [hf.sum_add_tsum_nat_add m]
  simp_rw [he]
  have hc:Tendsto (fun _ : ℕ=>∑' j,f j) atTop (𝓝 (∑' j,f j)):=tendsto_const_nhds
  simpa using hc.sub hf.hasSum.tendsto_sum_nat

section General
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
variable {X:ℕ→Ω→ℝ} {p:ℕ→ℝ} (h:IndependentBernoulliSpectrum μ X p)
include h

omit [IsProbabilityMeasure μ] in
/-- Math Workspace anchor: h-6ac78e641bf50b40。真实可数独立 Bernoulli 谱计数矩。 -/
theorem bernoulli_spectral_coordinate_nonneg (j:ℕ) (ω:Ω) : 0≤X j ω :=
  (h.binary j ω).elim (fun e=>e ▸ le_rfl) (fun e=>e ▸ zero_le_one)

omit [IsProbabilityMeasure μ] in
/-- Math Workspace anchor: h-6ac78e641bf50b40。真实可数独立 Bernoulli 谱计数矩。 -/
theorem bernoulli_spectral_coordinate_sq (j:ℕ) (ω:Ω) : X j ω^2=X j ω := by
  rcases h.binary j ω with e|e <;> rw [e] <;> norm_num

omit [IsProbabilityMeasure μ] in
/-- Math Workspace anchor: h-6ac78e641bf50b40。真实可数独立 Bernoulli 谱计数矩。 -/
theorem bernoulli_spectral_coordinate_probability (j:ℕ) :
    μ.real {ω|X j ω=1}=p j := by
  have hs:MeasurableSet {ω|X j ω=1}:= (h.measurable j) (measurableSet_singleton 1)
  have he:X j=Set.indicator {ω|X j ω=1} (1:Ω→ℝ):=by
    funext ω
    rcases h.binary j ω with e|e <;> simp [e]
  have hi:=h.mean j
  rw [he,integral_indicator_one hs] at hi
  exact hi

/-- Math Workspace anchor: h-6ac78e641bf50b40。真实可数独立 Bernoulli 谱计数矩。 -/
theorem bernoulli_spectral_coordinate_memLp (j:ℕ) : MemLp (X j) 2 μ := by
  apply (memLp_two_iff_integrable_sq (h.measurable j).aestronglyMeasurable).mpr
  apply Integrable.of_bound ((h.measurable j).pow_const 2).aestronglyMeasurable 1
  exact Eventually.of_forall fun ω=>by
    rcases h.binary j ω with e|e <;> simp [e]

/-- Math Workspace anchor: h-6ac78e641bf50b40。真实可数独立 Bernoulli 谱计数矩。 -/
theorem bernoulli_spectral_coordinate_variance (j:ℕ) :
    Var[X j;μ]=bernoulliSpectralVariance p j := by
  rw [variance_eq_sub (bernoulli_spectral_coordinate_memLp h j)]
  simp only [Pi.pow_apply,bernoulli_spectral_coordinate_sq h,h.mean,bernoulliSpectralVariance]
  ring

omit [IsProbabilityMeasure μ] in
/-- Math Workspace anchor: h-6ac78e641bf50b40。真实可数独立 Bernoulli 谱计数矩。 -/
theorem bernoulli_spectral_variance_nonneg (j:ℕ) : 0≤bernoulliSpectralVariance p j :=
  mul_nonneg (h.p_nonneg j) (sub_nonneg.mpr (h.p_le_one j))

omit [IsProbabilityMeasure μ] in
/-- Math Workspace anchor: h-6ac78e641bf50b40。真实可数独立 Bernoulli 谱计数矩。 -/
theorem bernoulli_spectral_variance_summable (hp:Summable p) :
    Summable (bernoulliSpectralVariance p) := by
  apply Summable.of_nonneg_of_le (bernoulli_spectral_variance_nonneg h) _ hp
  intro j
  unfold bernoulliSpectralVariance
  nlinarith [sq_nonneg (p j)]

omit [IsProbabilityMeasure μ] in
/-- Math Workspace anchor: h-6ac78e641bf50b40。真实可数独立 Bernoulli 谱计数矩。 -/
theorem bernoulli_spectral_partial_measurable (J:ℕ) :
    Measurable (bernoulliSpectralPartial X J) :=
  Finset.measurable_sum _ fun j _=>h.measurable j

omit [IsProbabilityMeasure μ] in
/-- Math Workspace anchor: h-6ac78e641bf50b40。真实可数独立 Bernoulli 谱计数矩。 -/
theorem bernoulli_spectral_partial_nonneg (J:ℕ) (ω:Ω) :
    0≤bernoulliSpectralPartial X J ω :=
  Finset.sum_nonneg fun j _=>bernoulli_spectral_coordinate_nonneg h j ω

omit [IsProbabilityMeasure μ] in
/-- Math Workspace anchor: h-6ac78e641bf50b40。真实可数独立 Bernoulli 谱计数矩。 -/
theorem bernoulli_spectral_partial_monotone (ω:Ω) :
    Monotone (fun J=>bernoulliSpectralPartial X J ω) := by
  intro j k hjk
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hjk)
    (fun i _ _=>bernoulli_spectral_coordinate_nonneg h i ω)

/-- Math Workspace anchor: h-6ac78e641bf50b40。真实可数独立 Bernoulli 谱计数矩。 -/
theorem bernoulli_spectral_partial_memLp (J:ℕ) : MemLp (bernoulliSpectralPartial X J) 2 μ := by
  apply (memLp_two_iff_integrable_sq (bernoulli_spectral_partial_measurable h J).aestronglyMeasurable).mpr
  apply Integrable.of_bound ((bernoulli_spectral_partial_measurable h J).pow_const 2).aestronglyMeasurable ((J:ℝ)^2)
  exact Eventually.of_forall fun ω=>by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀ (bernoulli_spectral_partial_nonneg h J ω) _ 2
    unfold bernoulliSpectralPartial
    calc
      _≤∑ _∈Finset.range J,(1:ℝ):=Finset.sum_le_sum (fun j _=>(h.binary j ω).elim (fun e=>e ▸ zero_le_one) (fun e=>e ▸ le_rfl))
      _=(J:ℝ):=by simp

/-- Math Workspace anchor: h-6ac78e641bf50b40。真实可数独立 Bernoulli 谱计数矩。 -/
theorem bernoulli_spectral_partial_mean (J:ℕ) :
    (∫ ω,bernoulliSpectralPartial X J ω ∂μ)=∑ j∈Finset.range J,p j := by
  unfold bernoulliSpectralPartial
  rw [integral_finset_sum _ (fun j _=>(bernoulli_spectral_coordinate_memLp h j).integrable (by norm_num))]
  simp_rw [h.mean]

/-- Math Workspace anchor: h-6ac78e641bf50b40。真实可数独立 Bernoulli 谱计数矩。 -/
theorem bernoulli_spectral_partial_variance (J:ℕ) :
    Var[bernoulliSpectralPartial X J;μ]=∑ j∈Finset.range J,bernoulliSpectralVariance p j := by
  have heq:bernoulliSpectralPartial X J=∑ j∈Finset.range J,X j:=by ext ω;simp [bernoulliSpectralPartial]
  rw [heq,IndepFun.variance_sum (fun i _=>bernoulli_spectral_coordinate_memLp h i)
    (fun i _ j _ hij=>h.independent.indepFun hij)]
  simp_rw [bernoulli_spectral_coordinate_variance h]

/-- Math Workspace anchor: h-6ac78e641bf50b40。真实可数独立 Bernoulli 谱计数矩。 -/
theorem bernoulli_spectral_partial_second (J:ℕ) :
    (∫ ω,(bernoulliSpectralPartial X J ω)^2 ∂μ)=
      (∑ j∈Finset.range J,bernoulliSpectralVariance p j)+(∑ j∈Finset.range J,p j)^2 := by
  have he:=bernoulli_spectral_partial_variance h J
  rw [variance_eq_sub (bernoulli_spectral_partial_memLp h J),bernoulli_spectral_partial_mean h J] at he
  change (∫ ω,(bernoulliSpectralPartial X J ω)^2 ∂μ)-_=_ at he
  linarith

/-- Math Workspace anchor: h-6ac78e641bf50b40。真实可数独立 Bernoulli 谱计数矩。 -/
theorem bernoulli_spectral_lintegral_total (hp:Summable p) :
    (∫⁻ ω,bernoulliSpectralTotalENN X ω ∂μ)=ENNReal.ofReal (∑' j,p j) := by
  unfold bernoulliSpectralTotalENN
  rw [lintegral_tsum (fun j=>(h.measurable j).aemeasurable.ennreal_ofReal),
    ENNReal.ofReal_tsum_of_nonneg h.p_nonneg hp]
  congr 1
  funext j
  rw [←ofReal_integral_eq_lintegral_ofReal ((bernoulli_spectral_coordinate_memLp h j).integrable (by norm_num))
    (Eventually.of_forall (bernoulli_spectral_coordinate_nonneg h j)),h.mean]

/-- Math Workspace anchor: h-6ac78e641bf50b40。真实可数独立 Bernoulli 谱计数矩。 -/
theorem bernoulli_spectral_total_summable_ae (hp:Summable p) :
    ∀ᵐ ω ∂μ,Summable (fun j=>X j ω) := by
  have hF:AEMeasurable (bernoulliSpectralTotalENN X) μ:=
    AEMeasurable.ennreal_tsum (fun j=>(h.measurable j).aemeasurable.ennreal_ofReal)
  have hfin:(∫⁻ ω,bernoulliSpectralTotalENN X ω ∂μ)≠∞:=by
    rw [bernoulli_spectral_lintegral_total h hp];exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' hF hfin] with ω hω
  let f:ℕ→NNReal:=fun j=>⟨X j ω,bernoulli_spectral_coordinate_nonneg h j ω⟩
  have he:(∑' j,(f j:ℝ≥0∞))=bernoulliSpectralTotalENN X ω:=by
    unfold bernoulliSpectralTotalENN
    congr 1
    funext j
    exact ENNReal.ofReal_coe_nnreal.symm
  change Summable (fun j=>(f j:ℝ))
  exact ENNReal.tsum_coe_ne_top_iff_summable_coe.mp (he ▸ hω.ne)

/-- Math Workspace anchor: h-6ac78e641bf50b40。真实可数独立 Bernoulli 谱计数矩。 -/
theorem bernoulli_spectral_finitely_many_successes (hp:Summable p) :
    ∀ᵐ ω ∂μ,∃ m:ℕ,∀ j≥m,X j ω=0 := by
  filter_upwards [bernoulli_spectral_total_summable_ae h hp] with ω hω
  obtain ⟨m,hm⟩:=Metric.tendsto_atTop.mp hω.tendsto_atTop_zero (1/2) (by norm_num)
  refine ⟨m,fun j hj=>?_⟩
  rcases h.binary j ω with e|e
  · exact e
  · have hh:=hm j hj
    rw [e,Real.dist_eq] at hh
    norm_num at hh

/-- Math Workspace anchor: h-6ac78e641bf50b40。真实可数独立 Bernoulli 谱计数矩。 -/
theorem bernoulli_spectral_integer_total_ae (hp:Summable p) :
    ∀ᵐ ω ∂μ,∃ m:ℕ,bernoulliSpectralTotal X ω=(m:ℝ) := by
  filter_upwards [bernoulli_spectral_finitely_many_successes h hp] with ω hω
  obtain ⟨N,hN⟩:=hω
  refine ⟨((Finset.range N).filter (fun j=>X j ω=1)).card,?_⟩
  unfold bernoulliSpectralTotal
  rw [tsum_eq_sum (s:=Finset.range N) (fun j hj=>hN j (by simpa using hj))]
  have he(j:ℕ):X j ω=(if X j ω=1 then 1 else 0):=by rcases h.binary j ω with e|e <;> simp [e]
  calc
    _=∑ j∈Finset.range N,(if X j ω=1 then (1:ℝ) else 0):=Finset.sum_congr rfl (fun j _=>he j)
    _=_:=Finset.sum_boole _ _

/-- Math Workspace anchor: h-6ac78e641bf50b40。真实可数独立 Bernoulli 谱计数矩。 -/
theorem bernoulli_spectral_total_ae_ennreal (hp:Summable p) :
    (fun ω=>ENNReal.ofReal (bernoulliSpectralTotal X ω))=ᵐ[μ]bernoulliSpectralTotalENN X := by
  filter_upwards [bernoulli_spectral_total_summable_ae h hp] with ω hω
  exact ENNReal.ofReal_tsum_of_nonneg (fun j=>bernoulli_spectral_coordinate_nonneg h j ω) hω

/-- Math Workspace anchor: h-6ac78e641bf50b40。真实可数独立 Bernoulli 谱计数矩。 -/
theorem bernoulli_spectral_total_aemeasurable (hp:Summable p) :
    AEMeasurable (bernoulliSpectralTotal X) μ := by
  have hF:AEMeasurable (bernoulliSpectralTotalENN X) μ:=
    AEMeasurable.ennreal_tsum (fun j=>(h.measurable j).aemeasurable.ennreal_ofReal)
  refine hF.ennreal_toReal.congr ?_
  filter_upwards [bernoulli_spectral_total_ae_ennreal h hp] with ω hω
  rw [←hω]
  exact ENNReal.toReal_ofReal (show 0≤bernoulliSpectralTotal X ω from tsum_nonneg (fun j=>bernoulli_spectral_coordinate_nonneg h j ω))

/-- Math Workspace anchor: h-6ac78e641bf50b40。真实可数独立 Bernoulli 谱计数矩。 -/
theorem bernoulli_spectral_total_integrable (hp:Summable p) :
    Integrable (bernoulliSpectralTotal X) μ := by
  have hn:∀ ω,0≤bernoulliSpectralTotal X ω:=fun ω=>tsum_nonneg (fun j=>bernoulli_spectral_coordinate_nonneg h j ω)
  refine ⟨(bernoulli_spectral_total_aemeasurable h hp).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hn),
    lintegral_congr_ae (bernoulli_spectral_total_ae_ennreal h hp),bernoulli_spectral_lintegral_total h hp]
  exact ENNReal.ofReal_lt_top

/-- Math Workspace anchor: h-6ac78e641bf50b40。真实可数独立 Bernoulli 谱计数矩。 -/
theorem bernoulli_spectral_total_mean (hp:Summable p) :
    (∫ ω,bernoulliSpectralTotal X ω ∂μ)=∑' j,p j := by
  have hn:∀ ω,0≤bernoulliSpectralTotal X ω:=fun ω=>tsum_nonneg (fun j=>bernoulli_spectral_coordinate_nonneg h j ω)
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hn) (bernoulli_spectral_total_integrable h hp).aestronglyMeasurable,
    lintegral_congr_ae (bernoulli_spectral_total_ae_ennreal h hp),bernoulli_spectral_lintegral_total h hp,
    ENNReal.toReal_ofReal (tsum_nonneg h.p_nonneg)]

/-- Math Workspace anchor: h-6ac78e641bf50b40。真实可数独立 Bernoulli 谱计数矩。 -/
theorem bernoulli_spectral_partial_tendsto (hp:Summable p) :
    ∀ᵐ ω ∂μ,Tendsto (fun J=>bernoulliSpectralPartial X J ω) atTop (𝓝 (bernoulliSpectralTotal X ω)) := by
  filter_upwards [bernoulli_spectral_total_summable_ae h hp] with ω hω
  exact hω.hasSum.tendsto_sum_nat

/-- Math Workspace anchor: h-6ac78e641bf50b40。真实可数独立 Bernoulli 谱计数矩。 -/
theorem bernoulli_spectral_lintegral_second (hp:Summable p) :
    (∫⁻ ω,ENNReal.ofReal ((bernoulliSpectralTotal X ω)^2) ∂μ)=
      ENNReal.ofReal ((∑' j,bernoulliSpectralVariance p j)+(∑' j,p j)^2) := by
  let f:=fun J ω=>ENNReal.ofReal ((bernoulliSpectralPartial X J ω)^2)
  let F:=fun ω=>ENNReal.ofReal ((bernoulliSpectralTotal X ω)^2)
  have hlim:Tendsto (fun J=>∫⁻ ω,f J ω ∂μ) atTop (𝓝 (∫⁻ ω,F ω ∂μ)):=by
    apply lintegral_tendsto_of_tendsto_of_monotone
    · exact fun J=>((bernoulli_spectral_partial_measurable h J).pow_const 2).aemeasurable.ennreal_ofReal
    · exact Eventually.of_forall fun ω i j hij=>ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (bernoulli_spectral_partial_nonneg h i ω)
        (bernoulli_spectral_partial_monotone h ω hij) 2)
    · filter_upwards [bernoulli_spectral_partial_tendsto h hp] with ω hω
      exact (ENNReal.continuous_ofReal.tendsto _).comp (hω.pow 2)
  have hlim':Tendsto (fun J=>∫⁻ ω,f J ω ∂μ) atTop
       (𝓝 (ENNReal.ofReal ((∑' j,bernoulliSpectralVariance p j)+(∑' j,p j)^2))) := by
    have hs:=((bernoulli_spectral_variance_summable h hp).hasSum.tendsto_sum_nat).add (hp.hasSum.tendsto_sum_nat.pow 2)
    have hc:∀ J,(∫⁻ ω,f J ω ∂μ)=ENNReal.ofReal
        ((∑ j∈Finset.range J,bernoulliSpectralVariance p j)+(∑ j∈Finset.range J,p j)^2):=by
      intro J
      unfold f
      rw [←ofReal_integral_eq_lintegral_ofReal
        ((memLp_two_iff_integrable_sq (bernoulli_spectral_partial_measurable h J).aestronglyMeasurable).mp
          (bernoulli_spectral_partial_memLp h J)) (Eventually.of_forall (fun ω=>sq_nonneg _)),
        bernoulli_spectral_partial_second h J]
    simp_rw [hc]
    exact (ENNReal.continuous_ofReal.tendsto _).comp hs
  exact tendsto_nhds_unique hlim hlim'

/-- Math Workspace anchor: h-6ac78e641bf50b40。真实可数独立 Bernoulli 谱计数矩。 -/
theorem bernoulli_spectral_total_memLp (hp:Summable p) :
    MemLp (bernoulliSpectralTotal X) 2 μ := by
  apply (memLp_two_iff_integrable_sq (bernoulli_spectral_total_aemeasurable h hp).aestronglyMeasurable).mpr
  refine ⟨((bernoulli_spectral_total_aemeasurable h hp).pow_const 2).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun ω=>sq_nonneg (bernoulliSpectralTotal X ω))),
    bernoulli_spectral_lintegral_second h hp]
  exact ENNReal.ofReal_lt_top

/-- Math Workspace anchor: h-6ac78e641bf50b40。真实可数独立 Bernoulli 谱计数矩。 -/
theorem bernoulli_spectral_total_second (hp:Summable p) :
    (∫ ω,(bernoulliSpectralTotal X ω)^2 ∂μ)=
      (∑' j,bernoulliSpectralVariance p j)+(∑' j,p j)^2 := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun ω=>sq_nonneg (bernoulliSpectralTotal X ω)))
    ((memLp_two_iff_integrable_sq (bernoulli_spectral_total_aemeasurable h hp).aestronglyMeasurable).mp
      (bernoulli_spectral_total_memLp h hp)).aestronglyMeasurable,
    bernoulli_spectral_lintegral_second h hp,ENNReal.toReal_ofReal
      (add_nonneg (tsum_nonneg (bernoulli_spectral_variance_nonneg h)) (sq_nonneg _))]

/-- Math Workspace anchor: h-6ac78e641bf50b40。真实可数独立 Bernoulli 谱计数矩。 -/
theorem bernoulli_spectral_total_variance (hp:Summable p) :
    Var[bernoulliSpectralTotal X;μ]=∑' j,bernoulliSpectralVariance p j := by
  rw [variance_eq_sub (bernoulli_spectral_total_memLp h hp)]
  simp only [Pi.pow_apply,bernoulli_spectral_total_second h hp,bernoulli_spectral_total_mean h hp,add_sub_cancel_right]

/-- Math Workspace anchor: h-6ac78e641bf50b40。真实可数独立 Bernoulli 谱计数矩。 -/
theorem bernoulli_spectral_source_prop331 (hp:Summable p) :
    (∀ᵐ ω ∂μ,bernoulliSpectralTotalENN X ω<∞) ∧
    (∀ᵐ ω ∂μ,∃ n:ℕ,bernoulliSpectralTotal X ω=(n:ℝ)) ∧
    (∫ ω,bernoulliSpectralTotal X ω ∂μ)=∑' j,p j ∧
    Var[bernoulliSpectralTotal X;μ]=∑' j,bernoulliSpectralVariance p j := by
  refine ⟨?_,bernoulli_spectral_integer_total_ae h hp,bernoulli_spectral_total_mean h hp,
    bernoulli_spectral_total_variance h hp⟩
  filter_upwards [bernoulli_spectral_total_ae_ennreal h hp] with ω hω
  rw [←hω]
  exact ENNReal.ofReal_lt_top

omit [IsProbabilityMeasure μ] in
/-- Math Workspace anchor: h-a495573851e0269b。真实可数独立 Bernoulli 谱计数矩。 -/
theorem bernoulli_spectral_shift_family (m:ℕ) :
    IndependentBernoulliSpectrum μ (fun j=>X (j+m)) (fun j=>p (j+m)) where
  measurable j:=h.measurable (j+m)
  binary j ω:=h.binary (j+m) ω
  p_nonneg j:=h.p_nonneg (j+m)
  p_le_one j:=h.p_le_one (j+m)
  mean j:=h.mean (j+m)
  independent:=h.independent.precomp (fun _ _ e=>Nat.add_right_cancel e)

/-- Math Workspace anchor: h-a495573851e0269b。真实可数独立 Bernoulli 谱计数矩。 -/
theorem bernoulli_spectral_tail_ae (hp:Summable p) (m:ℕ) :
    (fun ω=>bernoulliSpectralTotal X ω-bernoulliSpectralPartial X m ω)=ᵐ[μ]
      bernoulliSpectralTotal (fun j=>X (j+m)) := by
  filter_upwards [bernoulli_spectral_total_summable_ae h hp] with ω hω
  have he:=hω.sum_add_tsum_nat_add m
  unfold bernoulliSpectralTotal bernoulliSpectralPartial
  linarith

/-- Math Workspace anchor: h-a495573851e0269b。真实可数独立 Bernoulli 谱计数矩。 -/
theorem bernoulli_spectral_tail_second (hp:Summable p) (m:ℕ) :
    (∫ ω,(bernoulliSpectralTotal X ω-bernoulliSpectralPartial X m ω)^2 ∂μ)=
      (∑' j,bernoulliSpectralVariance p (j+m))+(∑' j,p (j+m))^2 := by
  have he: (fun ω=>(bernoulliSpectralTotal X ω-bernoulliSpectralPartial X m ω)^2)=ᵐ[μ]
      fun ω=>(bernoulliSpectralTotal (fun j=>X (j+m)) ω)^2 := by
    filter_upwards [bernoulli_spectral_tail_ae h hp m] with ω hω
    rw [hω]
  rw [integral_congr_ae he,bernoulli_spectral_total_second (bernoulli_spectral_shift_family h m)
    ((summable_nat_add_iff m).mpr hp)]
  rfl

/-- Math Workspace anchor: h-a495573851e0269b。真实可数独立 Bernoulli 谱计数矩。 -/
theorem bernoulli_spectral_source_ex332 (hp:Summable p) :
    (∀ m,(∫ ω,(bernoulliSpectralTotal X ω-bernoulliSpectralPartial X (m+1) ω)^2 ∂μ)=
      (∑' j,bernoulliSpectralVariance p (j+(m+1)))+(∑' j,p (j+(m+1)))^2) ∧
    Tendsto (fun m=>∫ ω,(bernoulliSpectralTotal X ω-bernoulliSpectralPartial X (m+1) ω)^2 ∂μ)
      atTop (𝓝 0) := by
  refine ⟨fun m=>bernoulli_spectral_tail_second h hp (m+1),?_⟩
  simp_rw [bernoulli_spectral_tail_second h hp]
  have ht:= (bernoulli_tail_tsum_tendsto_zero (bernoulli_spectral_variance_summable h hp)).add
    ((bernoulli_tail_tsum_tendsto_zero hp).pow 2)
  have ht':Tendsto (fun m=>(∑' j,bernoulliSpectralVariance p (j+m))+(∑' j,p (j+m))^2) atTop (𝓝 0):=by simpa using ht
  exact ht'.comp (tendsto_add_atTop_nat 1)

/-- Math Workspace anchor: h-6ac78e641bf50b40。真实可数独立 Bernoulli 谱计数矩。 -/
theorem bernoulli_spectral_total_ncard_ae (hp:Summable p) :
    ∀ᵐ ω ∂μ,({j|X j ω=1}:Set ℕ).Finite ∧
      bernoulliSpectralTotal X ω=((({j|X j ω=1}:Set ℕ).ncard):ℝ) := by
  filter_upwards [bernoulli_spectral_finitely_many_successes h hp] with ω hω
  obtain ⟨N,hN⟩:=hω
  have heq:({j|X j ω=1}:Set ℕ)=(↑((Finset.range N).filter (fun j=>X j ω=1)):Set ℕ):=by
    ext j
    simp only [Set.mem_setOf_eq,Finset.mem_coe,Finset.mem_filter,Finset.mem_range]
    refine ⟨fun he=>⟨?_,he⟩,And.right⟩
    by_contra hlt
    rw [hN j (Nat.le_of_not_gt hlt)] at he
    norm_num at he
  rw [heq,Set.ncard_coe_finset]
  refine ⟨Finset.finite_toSet _,?_⟩
  unfold bernoulliSpectralTotal
  rw [tsum_eq_sum (s:=Finset.range N) (fun j hj=>hN j (by simpa using hj))]
  calc
    _=∑ j∈Finset.range N,(if X j ω=1 then (1:ℝ) else 0):=Finset.sum_congr rfl
       (fun j _=>(h.binary j ω).elim (fun e=>by simp [e]) (fun e=>by simp [e]))
    _=_:=Finset.sum_boole _ _

end General

/-- Math Workspace anchor: h-6ac78e641bf50b40。真实可数独立 Bernoulli 谱计数矩。 -/
def spectralBernoulliProduct (p:ℕ→I) : Measure (ℕ→Prop) :=
  Measure.infinitePi (fun j=>actualBinomialMarginal 1 (p j) 0)

/-- Math Workspace anchor: h-6ac78e641bf50b40。真实可数独立 Bernoulli 谱计数矩。 -/
instance spectral_bernoulli_product_prob (p:ℕ→I) : IsProbabilityMeasure (spectralBernoulliProduct p) := by
  unfold spectralBernoulliProduct
  infer_instance

/-- Math Workspace anchor: h-6ac78e641bf50b40。真实可数独立 Bernoulli 谱计数矩。 -/
def spectralBernoulliCoordinate (j:ℕ) (ω:ℕ→Prop) : ℝ :=
  bernoulliPropValue (ω j)

/-- Math Workspace anchor: h-6ac78e641bf50b40。真实可数独立 Bernoulli 谱计数矩。 -/
theorem spectral_bernoulli_product_mean (p:ℕ→I) (j:ℕ) :
    (∫ ω,spectralBernoulliCoordinate j ω ∂spectralBernoulliProduct p)=(p j:ℝ) := by
  unfold spectralBernoulliCoordinate spectralBernoulliProduct
  rw [← integral_map (measurable_pi_apply j).aemeasurable bernoulli_prop_value_measurable.aestronglyMeasurable,
    Measure.infinitePi_map_eval]
  exact actual_binomial_marginal_value_mean 1 (p j) 0 (by decide)

/-- Math Workspace anchor: h-6ac78e641bf50b40。真实可数独立 Bernoulli 谱计数矩。 -/
theorem spectral_bernoulli_actual_family (p:ℕ→I) :
    IndependentBernoulliSpectrum (spectralBernoulliProduct p) spectralBernoulliCoordinate (fun j=>(p j:ℝ)) where
  measurable j:=bernoulli_prop_value_measurable.comp (measurable_pi_apply j)
  binary j ω:=by unfold spectralBernoulliCoordinate bernoulliPropValue;split <;> simp
  p_nonneg j:=(p j).2.1
  p_le_one j:=(p j).2.2
  mean j:=spectral_bernoulli_product_mean p j
  independent:=by
    unfold spectralBernoulliCoordinate spectralBernoulliProduct
    exact iIndepFun_infinitePi (fun _=>bernoulli_prop_value_measurable)

end MathLibrary.OpticalCoherence
