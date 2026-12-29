import MathLibrary.OpticalCoherence.CountableBernoulliSpectralCount
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology ProbabilityTheory BigOperators
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

/-- Math Workspace anchor: h-45c4b5da679410c1。真实可数 Bernoulli 生成函数与系数。 -/
def bernoulliSpectralPartialNat {Ω:Type*} (X:ℕ→Ω→ℝ) (J:ℕ) (ω:Ω) : ℕ :=
  ((Finset.range J).filter (fun j=>X j ω=1)).card

/-- Math Workspace anchor: h-45c4b5da679410c1。真实可数 Bernoulli 生成函数与系数。 -/
def bernoulliSpectralTotalNat {Ω:Type*} (X:ℕ→Ω→ℝ) (ω:Ω) : ℕ :=
  ⌊bernoulliSpectralTotal X ω⌋₊

/-- Math Workspace anchor: h-45c4b5da679410c1。真实可数 Bernoulli 生成函数与系数。 -/
def bernoulliSpectralPGF {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) (X:ℕ→Ω→ℝ) (z:ℂ) : ℂ :=
  ∫ ω,z^bernoulliSpectralTotalNat X ω ∂μ

/-- Math Workspace anchor: h-45c4b5da679410c1。真实可数 Bernoulli 生成函数与系数。 -/
def bernoulliFredholmProduct (p:ℕ→ℝ) (z:ℂ) : ℂ :=
  ∏' j,(1+(z-1)*(p j:ℂ))

section General
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
variable {X:ℕ→Ω→ℝ} {p:ℕ→ℝ} (h:IndependentBernoulliSpectrum μ X p)
include h

omit [IsProbabilityMeasure μ] in
/-- Math Workspace anchor: h-45c4b5da679410c1。真实可数 Bernoulli 生成函数与系数。 -/
theorem bernoulli_partial_nat_cast (J:ℕ) (ω:Ω) :
    (bernoulliSpectralPartialNat X J ω:ℝ)=bernoulliSpectralPartial X J ω := by
  unfold bernoulliSpectralPartialNat bernoulliSpectralPartial
  rw [←Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro j _
  rcases h.binary j ω with e|e <;> simp [e]

omit [IsProbabilityMeasure μ] in
/-- Math Workspace anchor: h-45c4b5da679410c1。真实可数 Bernoulli 生成函数与系数。 -/
theorem bernoulli_partial_nat_measurable (J:ℕ) : Measurable (bernoulliSpectralPartialNat X J) := by
  have he:bernoulliSpectralPartialNat X J=fun ω=>⌊bernoulliSpectralPartial X J ω⌋₊:=by
    funext ω
    rw [←bernoulli_partial_nat_cast h J ω,Nat.floor_natCast]
  rw [he]
  exact Nat.measurable_floor.comp (bernoulli_spectral_partial_measurable h J)

/-- Math Workspace anchor: h-45c4b5da679410c1。真实可数 Bernoulli 生成函数与系数。 -/
theorem bernoulli_total_nat_aemeasurable (hp:Summable p) :
    AEMeasurable (bernoulliSpectralTotalNat X) μ :=
  Nat.measurable_floor.comp_aemeasurable (bernoulli_spectral_total_aemeasurable h hp)

omit [IsProbabilityMeasure μ] in
/-- Math Workspace anchor: h-45c4b5da679410c1。真实可数 Bernoulli 生成函数与系数。 -/
theorem bernoulli_partial_nat_monotone (ω:Ω) :
    Monotone (fun J=>bernoulliSpectralPartialNat X J ω) := by
  intro i j hij
  exact_mod_cast (show (bernoulliSpectralPartialNat X i ω:ℝ)≤(bernoulliSpectralPartialNat X j ω:ℝ) from by
    rw [bernoulli_partial_nat_cast h i ω,bernoulli_partial_nat_cast h j ω]
    exact bernoulli_spectral_partial_monotone h ω hij)

/-- Math Workspace anchor: h-45c4b5da679410c1。真实可数 Bernoulli 生成函数与系数。 -/
theorem bernoulli_partial_nat_le_total_ae (hp:Summable p) (J:ℕ) :
    ∀ᵐ ω ∂μ,bernoulliSpectralPartialNat X J ω≤bernoulliSpectralTotalNat X ω := by
  filter_upwards [bernoulli_spectral_total_summable_ae h hp] with ω hω
  unfold bernoulliSpectralTotalNat
  have he:bernoulliSpectralPartialNat X J ω=⌊bernoulliSpectralPartial X J ω⌋₊:=by
    rw [←bernoulli_partial_nat_cast h J ω,Nat.floor_natCast]
  rw [he]
  exact Nat.floor_mono (hω.sum_le_tsum _ (fun j _=>bernoulli_spectral_coordinate_nonneg h j ω))

/-- Math Workspace anchor: h-45c4b5da679410c1。真实可数 Bernoulli 生成函数与系数。 -/
theorem bernoulli_partial_nat_eventually_total (hp:Summable p) :
    ∀ᵐ ω ∂μ,∀ᶠ J in atTop,bernoulliSpectralPartialNat X J ω=bernoulliSpectralTotalNat X ω := by
  filter_upwards [bernoulli_spectral_finitely_many_successes h hp] with ω hω
  obtain ⟨M,hM⟩:=hω
  refine eventually_atTop.mpr ⟨M,fun J hJ=>?_⟩
  have he:bernoulliSpectralTotal X ω=bernoulliSpectralPartial X J ω:=by
    unfold bernoulliSpectralTotal bernoulliSpectralPartial
    exact tsum_eq_sum (fun j hj=>hM j (hJ.trans (by simpa using hj)))
  unfold bernoulliSpectralTotalNat
  rw [he,←bernoulli_partial_nat_cast h J ω,Nat.floor_natCast]

/-- Math Workspace anchor: h-45c4b5da679410c1。真实可数 Bernoulli 生成函数与系数。 -/
theorem bernoulli_total_nat_eq_ncard_ae (hp:Summable p) :
    ∀ᵐ ω ∂μ,({j|X j ω=1}:Set ℕ).Finite ∧
      bernoulliSpectralTotalNat X ω=({j|X j ω=1}:Set ℕ).ncard := by
  filter_upwards [bernoulli_spectral_total_ncard_ae h hp] with ω hω
  exact ⟨hω.1,by unfold bernoulliSpectralTotalNat;rw [hω.2,Nat.floor_natCast]⟩

omit [IsProbabilityMeasure μ] in
/-- Math Workspace anchor: h-45c4b5da679410c1。真实可数 Bernoulli 生成函数与系数。 -/
theorem bernoulli_partial_nat_power_product (J:ℕ) (ω:Ω) (z:ℂ) :
    z^bernoulliSpectralPartialNat X J ω=
      ∏ j∈Finset.range J,(1+(z-1)*(X j ω:ℂ)) := by
  unfold bernoulliSpectralPartialNat
  rw [←Finset.prod_const]
  rw [Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro j _
  rcases h.binary j ω with e|e <;> simp [e]

/-- Math Workspace anchor: h-45c4b5da679410c1。真实可数 Bernoulli 生成函数与系数。 -/
theorem bernoulli_complex_coordinate_mean (j:ℕ) (z:ℂ) :
    (∫ ω,1+(z-1)*(X j ω:ℂ) ∂μ)=1+(z-1)*(p j:ℂ) := by
  have hi:(∫ ω,(X j ω:ℂ) ∂μ)=(p j:ℂ):=by
    change (∫ ω,Complex.ofRealCLM (X j ω) ∂μ)=_
    rw [Complex.ofRealCLM.integral_comp_comm ((bernoulli_spectral_coordinate_memLp h j).integrable (by norm_num)),
      h.mean]
    rfl
  rw [integral_add (integrable_const _) (((bernoulli_spectral_coordinate_memLp h j).integrable (by norm_num)).ofReal.const_mul _),
    integral_const]
  have he:=integral_const_mul (μ:=μ) (z-1) (fun ω=> (X j ω:ℂ))
  calc
    _=μ.real univ • (1:ℂ)+(z-1)*(∫ ω,(X j ω:ℂ) ∂μ):=congrArg (fun t:ℂ=>μ.real univ • (1:ℂ)+t) he
    _=_:=by rw [hi];simp

/-- Math Workspace anchor: h-45c4b5da679410c1。真实可数 Bernoulli 生成函数与系数。 -/
theorem bernoulli_partial_pgf (J:ℕ) (z:ℂ) :
    (∫ ω,z^bernoulliSpectralPartialNat X J ω ∂μ)=
      ∏ j∈Finset.range J,(1+(z-1)*(p j:ℂ)) := by
  let F:=fun j ω=>1+(z-1)*(X j ω:ℂ)
  have hm(j:ℕ):Measurable (F j):=measurable_const.add (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (h.measurable j)))
  have hi:iIndepFun F μ:=h.independent.comp (fun _ x=>1+(z-1)*(x:ℂ))
    (fun _=>measurable_const.add (measurable_const.mul Complex.continuous_ofReal.measurable))
  have heq: (fun ω=>z^bernoulliSpectralPartialNat X J ω)=fun ω=>∏ j∈Finset.range J,F j ω:=by
    funext ω
    exact bernoulli_partial_nat_power_product h J ω z
  rw [heq]
  have hprod:=(hi.restrict (Finset.range J)).integral_fun_prod_eq_prod_integral (fun j=>(hm j).aestronglyMeasurable)
  have hp':(∫ ω,∏ j∈Finset.range J,F j ω ∂μ)=∏ j∈Finset.range J,∫ ω,F j ω ∂μ:=by
    simp only [Finset.restrict] at hprod
    rw [←Finset.prod_coe_sort]
    convert hprod using 1
    congr 1
    funext ω
    exact (Finset.prod_coe_sort (Finset.range J) (fun j=>F j ω)).symm
  rw [hp']
  apply Finset.prod_congr rfl
  intro j _
  unfold F
  exact bernoulli_complex_coordinate_mean h j z

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] h in
/-- Math Workspace anchor: h-45c4b5da679410c1。真实可数 Bernoulli 生成函数与系数。 -/
theorem bernoulli_partial_nat_bound (J:ℕ) (ω:Ω) :
    bernoulliSpectralPartialNat X J ω≤J := by
  unfold bernoulliSpectralPartialNat
  simpa using Finset.card_filter_le (Finset.range J) (fun j=>X j ω=1)

/-- Math Workspace anchor: h-45c4b5da679410c1。真实可数 Bernoulli 生成函数与系数。 -/
theorem bernoulli_partial_real_power_integrable (J:ℕ) (R:ℝ) :
    Integrable (fun ω=>R^bernoulliSpectralPartialNat X J ω) μ := by
  apply Integrable.of_bound ((measurable_of_countable (fun n:ℕ=>R^n)).comp (bernoulli_partial_nat_measurable h J)).aestronglyMeasurable
    ((max 1 |R|)^J)
  exact Eventually.of_forall fun ω=>by
    change ‖R^bernoulliSpectralPartialNat X J ω‖≤(max 1 |R|)^J
    rw [Real.norm_eq_abs,abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) (le_max_right 1 _) _).trans
      (pow_le_pow_right₀ (le_max_left 1 _) (bernoulli_partial_nat_bound (X:=X) J ω))

/-- Math Workspace anchor: h-45c4b5da679410c1。真实可数 Bernoulli 生成函数与系数。 -/
theorem bernoulli_partial_real_pgf (J:ℕ) (R:ℝ) :
    (∫ ω,R^bernoulliSpectralPartialNat X J ω ∂μ)=
      ∏ j∈Finset.range J,(1+(R-1)*p j) := by
  have hc:=bernoulli_partial_pgf h J (R:ℂ)
  have he:(fun ω=>(R:ℂ)^bernoulliSpectralPartialNat X J ω)=fun ω=>Complex.ofRealCLM (R^bernoulliSpectralPartialNat X J ω):=by
    funext ω
    simp
  rw [he,Complex.ofRealCLM.integral_comp_comm (bernoulli_partial_real_power_integrable h J R)] at hc
  have hf:(∏ j∈Finset.range J,(1+((R:ℂ)-1)*(p j:ℂ)))=
      ((∏ j∈Finset.range J,(1+(R-1)*p j):ℝ):ℂ):=by push_cast;rfl
  rw [hf] at hc
  exact Complex.ofReal_inj.mp hc

/-- Math Workspace anchor: h-45c4b5da679410c1。真实可数 Bernoulli 生成函数与系数。 -/
theorem bernoulli_partial_real_pgf_upper (J:ℕ) (R:ℝ) (hR:0≤R) :
    (∫ ω,R^bernoulliSpectralPartialNat X J ω ∂μ)≤
      Real.exp ((R-1)*(∑ j∈Finset.range J,p j)) := by
  rw [bernoulli_partial_real_pgf h J R,Finset.mul_sum,Real.exp_sum]
  apply Finset.prod_le_prod
  · intro j _
    nlinarith [mul_nonneg hR (h.p_nonneg j),h.p_le_one j]
  · intro j _
    simpa [add_comm] using Real.add_one_le_exp ((R-1)*p j)

/-- Math Workspace anchor: h-45c4b5da679410c1。真实可数 Bernoulli 生成函数与系数。 -/
theorem bernoulli_total_real_power_lintegral_le (hp:Summable p) (R:ℝ) (hR:1≤R) :
    (∫⁻ ω,ENNReal.ofReal (R^bernoulliSpectralTotalNat X ω) ∂μ)≤
      ENNReal.ofReal (Real.exp ((R-1)*(∑' j,p j))) := by
  let f:=fun J ω=>ENNReal.ofReal (R^bernoulliSpectralPartialNat X J ω)
  let F:=fun ω=>ENNReal.ofReal (R^bernoulliSpectralTotalNat X ω)
  have ht:Tendsto (fun J=>∫⁻ ω,f J ω ∂μ) atTop (𝓝 (∫⁻ ω,F ω ∂μ)):=by
    apply lintegral_tendsto_of_tendsto_of_monotone
    · intro J
      exact ((measurable_of_countable (fun n:ℕ=>R^n)).comp (bernoulli_partial_nat_measurable h J)).aemeasurable.ennreal_ofReal
    · exact Eventually.of_forall fun ω i j hij=>ENNReal.ofReal_le_ofReal
        (pow_le_pow_right₀ hR (bernoulli_partial_nat_monotone h ω hij))
    · filter_upwards [bernoulli_partial_nat_eventually_total h hp] with ω he
      exact tendsto_const_nhds.congr' (he.mono fun J hJ=>by simp [f,F,hJ])
  apply le_of_tendsto' ht
  intro J
  change (∫⁻ ω,ENNReal.ofReal (R^bernoulliSpectralPartialNat X J ω) ∂μ)≤_
  rw [←ofReal_integral_eq_lintegral_ofReal (bernoulli_partial_real_power_integrable h J R)
    (Eventually.of_forall fun ω=>pow_nonneg (by linarith) _)]
  apply ENNReal.ofReal_le_ofReal
  apply (bernoulli_partial_real_pgf_upper h J R (by linarith)).trans
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hp.sum_le_tsum _ (fun j _=>h.p_nonneg j)) (by linarith))

/-- Math Workspace anchor: h-45c4b5da679410c1。真实可数 Bernoulli 生成函数与系数。 -/
theorem bernoulli_total_real_power_integrable (hp:Summable p) (R:ℝ) (hR:1≤R) :
    Integrable (fun ω=>R^bernoulliSpectralTotalNat X ω) μ := by
  refine ⟨((measurable_of_countable (fun n:ℕ=>R^n)).comp_aemeasurable
    (bernoulli_total_nat_aemeasurable h hp)).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω=>pow_nonneg (by linarith) _)]
  exact (bernoulli_total_real_power_lintegral_le h hp R hR).trans_lt ENNReal.ofReal_lt_top

/-- Math Workspace anchor: h-45c4b5da679410c1。真实可数 Bernoulli 生成函数与系数。 -/
theorem bernoulli_total_complex_power_integrable (hp:Summable p) (z:ℂ) :
    Integrable (fun ω=>z^bernoulliSpectralTotalNat X ω) μ := by
  let R:=max 1 ‖z‖
  apply (bernoulli_total_real_power_integrable h hp R (le_max_left _ _)).mono'
    ((measurable_of_countable (fun n:ℕ=>z^n)).comp_aemeasurable
      (bernoulli_total_nat_aemeasurable h hp)).aestronglyMeasurable
  exact Eventually.of_forall fun ω=>by
    change ‖z^bernoulliSpectralTotalNat X ω‖≤R^bernoulliSpectralTotalNat X ω
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 _) _

/-- Math Workspace anchor: h-45c4b5da679410c1。真实可数 Bernoulli 生成函数与系数。 -/
theorem bernoulli_partial_pgf_tendsto (hp:Summable p) (z:ℂ) :
    Tendsto (fun J=>∫ ω,z^bernoulliSpectralPartialNat X J ω ∂μ) atTop
      (𝓝 (bernoulliSpectralPGF μ X z)) := by
  let R:=max 1 ‖z‖
  apply tendsto_integral_of_dominated_convergence (fun ω=>R^bernoulliSpectralTotalNat X ω)
  · exact fun J=>((measurable_of_countable (fun n:ℕ=>z^n)).comp (bernoulli_partial_nat_measurable h J)).aestronglyMeasurable
  · exact bernoulli_total_real_power_integrable h hp R (le_max_left _ _)
  · intro J
    filter_upwards [bernoulli_partial_nat_le_total_ae h hp J] with ω hω
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 _) _).trans
      (pow_le_pow_right₀ (le_max_left 1 _) hω)
  · filter_upwards [bernoulli_partial_nat_eventually_total h hp] with ω hω
    exact tendsto_const_nhds.congr' (hω.mono fun J he=>congrArg (fun n:ℕ=>z^n) he.symm)

omit [IsProbabilityMeasure μ] in
/-- Math Workspace anchor: h-45c4b5da679410c1。真实可数 Bernoulli 生成函数与系数。 -/
theorem bernoulli_fredholm_factors_summable (hp:Summable p) (z:ℂ) :
    Summable (fun j=>‖(z-1)*(p j:ℂ)‖) := by
  simp_rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (h.p_nonneg _)]
  exact hp.mul_left ‖z-1‖

/-- Math Workspace anchor: h-45c4b5da679410c1。真实可数 Bernoulli 生成函数与系数。 -/
theorem bernoulli_pgf_fredholm (hp:Summable p) (z:ℂ) :
    bernoulliSpectralPGF μ X z=bernoulliFredholmProduct p z := by
  have hlim:=bernoulli_partial_pgf_tendsto h hp z
  simp_rw [bernoulli_partial_pgf h] at hlim
  have hprod:=(multipliable_one_add_of_summable (bernoulli_fredholm_factors_summable h hp z)).hasProd.tendsto_prod_nat
  exact tendsto_nhds_unique hlim hprod


/-- Math Workspace anchor: h-45c4b5da679410c1。真实可数 Bernoulli 生成函数与系数。 -/
theorem bernoulli_total_real_pgf_upper (hp:Summable p) (R:ℝ) (hR:1≤R) :
    (∫ ω,R^bernoulliSpectralTotalNat X ω ∂μ)≤
      Real.exp ((R-1)*(∑' j,p j)) := by
  have hlim:=bernoulli_total_real_power_lintegral_le h hp R hR
  rw [←ofReal_integral_eq_lintegral_ofReal (bernoulli_total_real_power_integrable h hp R hR)
    (Eventually.of_forall fun ω=>pow_nonneg (by linarith) _)] at hlim
  exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _)).mp hlim

omit [IsProbabilityMeasure μ] in
/-- Math Workspace anchor: h-45c4b5da679410c1。真实可数 Bernoulli 生成函数与系数。 -/
theorem bernoulli_fredholm_uniform_on_compact (hp:Summable p) (K:Set ℂ) (hK:IsCompact K) :
    HasProdUniformlyOn (fun j z=>1+(z-1)*(p j:ℂ)) (bernoulliFredholmProduct p) K := by
  obtain ⟨r,hr⟩:=(Metric.isBounded_iff_subset_ball (0:ℂ)).mp hK.isBounded
  let B:=max r 0+1
  have hs:Summable (fun j=>B*p j):=hp.mul_left B
  apply Summable.hasProdUniformlyOn_nat_one_add hK hs
  · exact Eventually.of_forall fun j z hz=>by
      have hb:=hr hz
      have hn:‖z‖<r:=by simpa [Metric.mem_ball,dist_zero_right] using hb
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (h.p_nonneg j)]
      apply mul_le_mul_of_nonneg_right _ (h.p_nonneg j)
      have hh:=norm_sub_le z 1
      simp only [norm_one] at hh
      exact hh.trans (by dsimp [B];linarith [le_max_left r 0])
  · intro j
    exact ((continuous_id.sub continuous_const).mul continuous_const).continuousOn

end General

/-- Math Workspace anchor: h-45c4b5da679410c1。真实可数 Bernoulli 生成函数与系数。 -/
def bernoulliSpectralLaw {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) (X:ℕ→Ω→ℝ) : Measure ℕ :=
  μ.map (bernoulliSpectralTotalNat X)

/-- Math Workspace anchor: h-45c4b5da679410c1。真实可数 Bernoulli 生成函数与系数。 -/
def bernoulliSpectralMass {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) (X:ℕ→Ω→ℝ) (m:ℕ) : ℝ :=
  (bernoulliSpectralLaw μ X).real {m}

section GeneralMore
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
variable {X:ℕ→Ω→ℝ} {p:ℕ→ℝ} (h:IndependentBernoulliSpectrum μ X p)
include h

/-- Math Workspace anchor: h-45c4b5da679410c1。真实可数 Bernoulli 生成函数与系数。 -/
theorem bernoulli_spectral_mass_actual (hp:Summable p) (m:ℕ) :
    bernoulliSpectralMass μ X m=μ.real {ω|bernoulliSpectralTotalNat X ω=m} := by
  unfold bernoulliSpectralMass bernoulliSpectralLaw Measure.real
  rw [Measure.map_apply_of_aemeasurable (bernoulli_total_nat_aemeasurable h hp) (measurableSet_singleton _)]
  rfl

omit h [IsProbabilityMeasure μ] in
/-- Math Workspace anchor: h-45c4b5da679410c1。真实可数 Bernoulli 生成函数与系数。 -/
theorem bernoulli_spectral_mass_nonneg (m:ℕ) : 0≤bernoulliSpectralMass μ X m :=
  ENNReal.toReal_nonneg

/-- Math Workspace anchor: h-45c4b5da679410c1。真实可数 Bernoulli 生成函数与系数。 -/
theorem bernoulli_spectral_law_power_integrable (hp:Summable p) (z:ℂ) :
    Integrable (fun n:ℕ=>z^n) (bernoulliSpectralLaw μ X) :=
  (integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
    (bernoulli_total_nat_aemeasurable h hp)).mpr (bernoulli_total_complex_power_integrable h hp z)

/-- Math Workspace anchor: h-45c4b5da679410c1。真实可数 Bernoulli 生成函数与系数。 -/
theorem bernoulli_spectral_pgf_hasSum (hp:Summable p) (z:ℂ) :
    HasSum (fun m:ℕ=>(bernoulliSpectralMass μ X m:ℂ)*z^m) (bernoulliSpectralPGF μ X z) := by
  let ν:=bernoulliSpectralLaw μ X
  have hi:Integrable (fun n:ℕ=>z^n) ν:=bernoulli_spectral_law_power_integrable h hp z
  have hi':Integrable (fun n:ℕ=>z^n) (Measure.sum fun m:ℕ=>ν {m} • Measure.dirac m):=by
    rw [Measure.sum_smul_dirac]
    exact hi
  have he(m:ℕ):(∫ n:ℕ,z^n ∂(ν {m} • Measure.dirac m))=(bernoulliSpectralMass μ X m:ℂ)*z^m:=by
    rw [integral_smul_measure,integral_dirac]
    change (ν {m}).toReal • z^m=(bernoulliSpectralMass μ X m:ℂ)*z^m
    rfl
  have hs:=hasSum_integral_measure hi'
  simp_rw [he] at hs
  rw [Measure.sum_smul_dirac] at hs
  unfold ν bernoulliSpectralLaw at hs
  rw [integral_map (bernoulli_total_nat_aemeasurable h hp) (measurable_of_countable _).aestronglyMeasurable] at hs
  exact hs

/-- Math Workspace anchor: h-45c4b5da679410c1。真实可数 Bernoulli 生成函数与系数。 -/
theorem bernoulli_fredholm_coefficients_hasSum (hp:Summable p) (z:ℂ) :
    HasSum (fun m:ℕ=>(bernoulliSpectralMass μ X m:ℂ)*z^m) (bernoulliFredholmProduct p z) := by
  rw [←bernoulli_pgf_fredholm h hp z]
  exact bernoulli_spectral_pgf_hasSum h hp z

/-- Math Workspace anchor: h-45c4b5da679410c1。真实可数 Bernoulli 生成函数与系数。 -/
theorem bernoulli_fredholm_powerSeries (hp:Summable p) :
    HasFPowerSeriesOnBall (bernoulliFredholmProduct p)
      (FormalMultilinearSeries.ofScalars ℂ (fun m=>(bernoulliSpectralMass μ X m:ℂ))) 0 ∞ := by
  let c:=fun m=>(bernoulliSpectralMass μ X m:ℂ)
  let S:=FormalMultilinearSeries.ofScalars ℂ c
  have hrad:S.radius=∞:=by
    apply S.radius_eq_top_of_summable_norm
    intro r
    have hs:Summable (fun m=>‖c m*((r:ℝ):ℂ)^m‖):=
      (bernoulli_fredholm_coefficients_hasSum h hp ((r:ℝ):ℂ)).summable.norm
    convert hs using 1
    funext m
    change ‖S m‖*(r:ℝ)^m=‖c m*((r:ℝ):ℂ)^m‖
    rw [norm_mul,norm_pow]
    have he:‖((r:ℝ):ℂ)‖=(r:ℝ):=by
      rw [Complex.norm_real,Real.norm_eq_abs]
      exact abs_of_nonneg (NNReal.coe_nonneg r)
    rw [he]
    exact congrArg (fun x:ℝ=>x*(r:ℝ)^m) (FormalMultilinearSeries.ofScalars_norm ℂ c m)
  refine ⟨by rw [hrad],by simp,?_⟩
  intro y hy
  rw [zero_add]
  simpa [S,c,FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,mul_comm] using
    bernoulli_fredholm_coefficients_hasSum h hp y

/-- Math Workspace anchor: h-45c4b5da679410c1。真实可数 Bernoulli 生成函数与系数。 -/
theorem bernoulli_fredholm_entire (hp:Summable p) :
    AnalyticOnNhd ℂ (bernoulliFredholmProduct p) Set.univ := by
  have he:Metric.eball (0:ℂ) ∞=Set.univ:=by ext z;simp
  rw [←he]
  exact (bernoulli_fredholm_powerSeries h hp).analyticOnNhd

/-- Math Workspace anchor: h-45c4b5da679410c1。真实可数 Bernoulli 生成函数与系数。 -/
theorem bernoulli_pgf_zero_mass (hp:Summable p) :
    bernoulliSpectralPGF μ X 0=(bernoulliSpectralMass μ X 0:ℂ) := by
  unfold bernoulliSpectralPGF
  let ν:=bernoulliSpectralLaw μ X
  have hi:(∫ n:ℕ,(0:ℂ)^n ∂ν)=(∫ ω,(0:ℂ)^bernoulliSpectralTotalNat X ω ∂μ):=
    integral_map (bernoulli_total_nat_aemeasurable h hp) (measurable_of_countable _).aestronglyMeasurable
  rw [←hi]
  have he:(fun n:ℕ=>(0:ℂ)^n)=Set.indicator ({0}:Set ℕ) (fun _=>(1:ℂ)):=by
    funext n
    cases n <;> simp
  rw [he,integral_indicator_const _ (measurableSet_singleton _)]
  change ν.real {0} • (1:ℂ)= (bernoulliSpectralMass μ X 0:ℂ)
  simp [bernoulliSpectralMass,ν]

omit [IsProbabilityMeasure μ] in
/-- Math Workspace anchor: h-45c4b5da679410c1。真实可数 Bernoulli 生成函数与系数。 -/
theorem bernoulli_fredholm_zero_ne_zero (hp:Summable p) (hstrict:∀ j,p j<1) :
    bernoulliFredholmProduct p 0≠0 := by
  unfold bernoulliFredholmProduct
  apply tprod_one_add_ne_zero_of_summable _ (bernoulli_fredholm_factors_summable h hp 0)
  intro j hj
  have hr:=congrArg Complex.re hj
  simp at hr
  linarith [hstrict j]

/-- Math Workspace anchor: h-45c4b5da679410c1。真实可数 Bernoulli 生成函数与系数。 -/
theorem bernoulli_zero_mass_positive (hp:Summable p) (hstrict:∀ j,p j<1) :
    0<bernoulliSpectralMass μ X 0 := by
  have he:=bernoulli_pgf_fredholm h hp 0
  rw [bernoulli_pgf_zero_mass h hp] at he
  have hz:=bernoulli_fredholm_zero_ne_zero h hp hstrict
  exact lt_of_le_of_ne (bernoulli_spectral_mass_nonneg (μ:=μ) (X:=X) 0) (fun hzero=>hz (by rw [←he,←hzero,Complex.ofReal_zero]))

/-- Math Workspace anchor: h-45c4b5da679410c1。真实可数 Bernoulli 生成函数与系数。 -/
theorem bernoulli_zero_mass_upper (hp:Summable p) :
    bernoulliSpectralMass μ X 0≤Real.exp (-(∑' j,p j)) := by
  have hc:=bernoulli_partial_pgf_tendsto h hp 0
  have ht: Tendsto (fun J=>(∫ ω,(0:ℂ)^bernoulliSpectralPartialNat X J ω ∂μ).re)
      atTop (𝓝 (bernoulliSpectralMass μ X 0)) := by
    have he:=(Complex.continuous_re.tendsto _).comp hc
    rw [bernoulli_pgf_zero_mass h hp] at he
    exact he
  have hb(J:ℕ):(∫ ω,(0:ℂ)^bernoulliSpectralPartialNat X J ω ∂μ).re=
      (∫ ω,(0:ℝ)^bernoulliSpectralPartialNat X J ω ∂μ):=by
    rw [bernoulli_partial_pgf h J 0,bernoulli_partial_real_pgf h J 0]
    have equ:(∏ j∈Finset.range J,(1+((0:ℂ)-1)*(p j:ℂ)))=
      ((∏ j∈Finset.range J,(1+((0:ℝ)-1)*p j):ℝ):ℂ):=by push_cast;rfl
    rw [equ,Complex.ofReal_re]
  simp_rw [hb] at ht
  have hlim:Tendsto (fun J=>Real.exp (-(∑ j∈Finset.range J,p j))) atTop
        (𝓝 (Real.exp (-(∑' j,p j)))):=
    (Real.continuous_exp.tendsto _).comp hp.hasSum.tendsto_sum_nat.neg
  apply le_of_tendsto_of_tendsto ht hlim
  exact Eventually.of_forall fun J=>by simpa using bernoulli_partial_real_pgf_upper h J 0 (by norm_num)

/-- Math Workspace anchor: h-45c4b5da679410c1。真实可数 Bernoulli 生成函数与系数。 -/
theorem bernoulli_spectral_source_thm332 (hp:Summable p) (hstrict:∀ j,p j<1) :
    (∀ z,bernoulliSpectralPGF μ X z=bernoulliFredholmProduct p z) ∧
    (∀ z,HasSum (fun m:ℕ=>(bernoulliSpectralMass μ X m:ℂ)*z^m) (bernoulliFredholmProduct p z)) ∧
    AnalyticOnNhd ℂ (bernoulliFredholmProduct p) Set.univ ∧
    0<bernoulliSpectralMass μ X 0 ∧
    bernoulliSpectralMass μ X 0≤Real.exp (-(∑' j,p j)) :=
  ⟨bernoulli_pgf_fredholm h hp,bernoulli_fredholm_coefficients_hasSum h hp,bernoulli_fredholm_entire h hp,
    bernoulli_zero_mass_positive h hp hstrict,bernoulli_zero_mass_upper h hp⟩

end GeneralMore

open unitInterval
open scoped unitInterval

/-- Math Workspace anchor: h-b34d881a7648b23b。真实可数 Bernoulli 生成函数与系数。 -/
def threeSpectralProbReal (j:ℕ) : ℝ :=
  if j=0 then 1/2 else if j=1 then 1/3 else if j=2 then 1/4 else 0

/-- Math Workspace anchor: h-b34d881a7648b23b。真实可数 Bernoulli 生成函数与系数。 -/
def threeSpectralProb (j:ℕ) : I :=
  ⟨threeSpectralProbReal j,by
    unfold threeSpectralProbReal
    split <;> try norm_num
    split <;> try norm_num
    split <;> norm_num⟩

/-- Math Workspace anchor: h-b34d881a7648b23b。真实可数 Bernoulli 生成函数与系数。 -/
theorem three_spectral_prob_zero (j:ℕ) (hj:3≤j) : threeSpectralProbReal j=0 := by
  unfold threeSpectralProbReal
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]

/-- Math Workspace anchor: h-b34d881a7648b23b。真实可数 Bernoulli 生成函数与系数。 -/
theorem three_spectral_prob_summable : Summable threeSpectralProbReal :=
  summable_of_ne_finset_zero (s:=Finset.range 3) (fun j hj=>three_spectral_prob_zero j (by simpa using hj))

/-- Math Workspace anchor: h-b34d881a7648b23b。真实可数 Bernoulli 生成函数与系数。 -/
theorem three_spectral_family :
    IndependentBernoulliSpectrum (spectralBernoulliProduct threeSpectralProb) spectralBernoulliCoordinate threeSpectralProbReal :=
  spectral_bernoulli_actual_family threeSpectralProb

/-- Math Workspace anchor: h-b34d881a7648b23b。真实可数 Bernoulli 生成函数与系数。 -/
theorem three_spectral_product_explicit (z:ℂ) :
    bernoulliFredholmProduct threeSpectralProbReal z=(1/2+z/2)*(2/3+z/3)*(3/4+z/4) := by
  unfold bernoulliFredholmProduct
  rw [tprod_eq_prod (s:=Finset.range 3) (fun j hj=>by
    rw [three_spectral_prob_zero j (by simpa using hj),Complex.ofReal_zero,mul_zero,add_zero])]
  simp [Finset.prod_range_succ,threeSpectralProbReal]
  ring

/-- Math Workspace anchor: h-b34d881a7648b23b。真实可数 Bernoulli 生成函数与系数。 -/
def threeSpectralCoeff (m:ℕ) : ℂ :=
  if m=0 then 1/4 else if m=1 then 11/24 else if m=2 then 1/4 else if m=3 then 1/24 else 0

/-- Math Workspace anchor: h-b34d881a7648b23b。真实可数 Bernoulli 生成函数与系数。 -/
theorem three_spectral_coeff_zero (m:ℕ) (hm:4≤m) : threeSpectralCoeff m=0 := by
  unfold threeSpectralCoeff
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]

/-- Math Workspace anchor: h-b34d881a7648b23b。真实可数 Bernoulli 生成函数与系数。 -/
theorem three_spectral_explicit_powerSeries :
    HasFPowerSeriesOnBall (bernoulliFredholmProduct threeSpectralProbReal)
      (FormalMultilinearSeries.ofScalars ℂ threeSpectralCoeff) 0 ∞ := by
  let S:=FormalMultilinearSeries.ofScalars ℂ threeSpectralCoeff
  have hr:S.radius=∞:=by
    apply S.radius_eq_top_of_eventually_eq_zero
    refine eventually_atTop.mpr ⟨4,fun m hm=>?_⟩
    change FormalMultilinearSeries.ofScalars ℂ threeSpectralCoeff m=0
    rw [←norm_eq_zero,FormalMultilinearSeries.ofScalars_norm,three_spectral_coeff_zero m hm,norm_zero]
  refine ⟨by rw [hr],by simp,?_⟩
  intro z hz
  rw [zero_add,three_spectral_product_explicit]
  simp only [FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul]
  have he:(∑ m∈Finset.range 4,(threeSpectralCoeff m)*z^m)=(1/2+z/2)*(2/3+z/3)*(3/4+z/4):=by
    simp [Finset.sum_range_succ,threeSpectralCoeff]
    ring
  have hs:HasSum (fun m=>threeSpectralCoeff m*z^m) (∑ m∈Finset.range 4,threeSpectralCoeff m*z^m):=
    hasSum_sum_of_ne_finset_zero (s:=Finset.range 4) (f:=fun m=>threeSpectralCoeff m*z^m)
    (fun m hm=>by
      change threeSpectralCoeff m*z^m=0
      rw [three_spectral_coeff_zero m (by simpa using hm),zero_mul])
  rw [he] at hs
  simpa [mul_comm] using hs

/-- Math Workspace anchor: h-b34d881a7648b23b。真实可数 Bernoulli 生成函数与系数。 -/
theorem three_spectral_actual_coefficients (m:ℕ) :
    (bernoulliSpectralMass (spectralBernoulliProduct threeSpectralProb) spectralBernoulliCoordinate m:ℂ)=threeSpectralCoeff m := by
  have h1:=bernoulli_fredholm_powerSeries three_spectral_family three_spectral_prob_summable
  have h2:=three_spectral_explicit_powerSeries
  have he:=h1.hasFPowerSeriesAt.eq_formalMultilinearSeries h2.hasFPowerSeriesAt
  have hval:=congrArg (fun S:FormalMultilinearSeries ℂ ℂ ℂ=>S m (fun _=>(1:ℂ))) he
  simpa [FormalMultilinearSeries.ofScalars_apply_eq] using hval

/-- Math Workspace anchor: h-b34d881a7648b23b。真实可数 Bernoulli 生成函数与系数。 -/
theorem three_spectral_actual_mean :
    (∫ ω,bernoulliSpectralTotal spectralBernoulliCoordinate ω ∂spectralBernoulliProduct threeSpectralProb)=(13/12:ℝ) := by
  rw [bernoulli_spectral_total_mean three_spectral_family three_spectral_prob_summable,
    tsum_eq_sum (s:=Finset.range 3) (fun j hj=>three_spectral_prob_zero j (by simpa using hj))]
  norm_num [threeSpectralProbReal,Finset.sum_range_succ]

/-- Math Workspace anchor: h-b34d881a7648b23b。真实可数 Bernoulli 生成函数与系数。 -/
theorem three_spectral_actual_variance :
    Var[bernoulliSpectralTotal spectralBernoulliCoordinate;spectralBernoulliProduct threeSpectralProb]=(95/144:ℝ) := by
  rw [bernoulli_spectral_total_variance three_spectral_family three_spectral_prob_summable,
    tsum_eq_sum (s:=Finset.range 3) (fun j hj=>by
      unfold bernoulliSpectralVariance
      rw [three_spectral_prob_zero j (by simpa using hj),zero_mul])]
  norm_num [bernoulliSpectralVariance,threeSpectralProbReal,Finset.sum_range_succ]

/-- Math Workspace anchor: h-b34d881a7648b23b。真实可数 Bernoulli 生成函数与系数。 -/
theorem three_spectral_source_ex331 :
    (∀ z,bernoulliSpectralPGF (spectralBernoulliProduct threeSpectralProb) spectralBernoulliCoordinate z=
      (1/2+z/2)*(2/3+z/3)*(3/4+z/4)) ∧
    bernoulliSpectralMass (spectralBernoulliProduct threeSpectralProb) spectralBernoulliCoordinate 0=1/4 ∧
    bernoulliSpectralMass (spectralBernoulliProduct threeSpectralProb) spectralBernoulliCoordinate 3=1/24 ∧
    (∫ ω,bernoulliSpectralTotal spectralBernoulliCoordinate ω ∂spectralBernoulliProduct threeSpectralProb)=13/12 ∧
    Var[bernoulliSpectralTotal spectralBernoulliCoordinate;spectralBernoulliProduct threeSpectralProb]=95/144 := by
  refine ⟨fun z=>(bernoulli_pgf_fredholm three_spectral_family three_spectral_prob_summable z).trans
    (three_spectral_product_explicit z),?_,?_,three_spectral_actual_mean,three_spectral_actual_variance⟩
  · have he:=congrArg Complex.re (three_spectral_actual_coefficients 0)
    norm_num [threeSpectralCoeff] at he
    exact he
  · have he:=congrArg Complex.re (three_spectral_actual_coefficients 3)
    norm_num [threeSpectralCoeff] at he
    exact he


open scoped Matrix ComplexOrder
/-- Math Workspace anchor: h-b34d881a7648b23b。真实可数 Bernoulli 生成函数与系数。 -/
def threeSpectralDiagonal : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal (fun j=>(threeSpectralProbReal j.val:ℂ))

/-- Math Workspace anchor: h-b34d881a7648b23b。真实可数 Bernoulli 生成函数与系数。 -/
theorem three_spectral_diagonal_positive_contraction :
    threeSpectralDiagonal.PosDef ∧ (1-threeSpectralDiagonal).PosDef := by
  constructor
  · unfold threeSpectralDiagonal
    rw [Matrix.posDef_diagonal_iff]
    intro i
    rw [Complex.pos_iff]
    fin_cases i <;> norm_num [threeSpectralProbReal]
  · unfold threeSpectralDiagonal
    rw [←Matrix.diagonal_one,Matrix.diagonal_sub,Matrix.posDef_diagonal_iff]
    intro i
    rw [Complex.pos_iff]
    fin_cases i <;> norm_num [threeSpectralProbReal]

/-- Math Workspace anchor: h-b34d881a7648b23b。真实可数 Bernoulli 生成函数与系数。 -/
theorem three_spectral_diagonal_eigenbasis (i:Fin 3) :
    threeSpectralDiagonal *ᵥ (Pi.single i (1:ℂ):Fin 3→ℂ) =
      (threeSpectralProbReal i.val:ℂ) • (Pi.single i (1:ℂ):Fin 3→ℂ) := by
  funext j
  rw [threeSpectralDiagonal,Matrix.mulVec_diagonal]
  by_cases hij:j=i
  · subst j
    simp
  · simp [Pi.single_eq_of_ne hij]

end MathLibrary.OpticalCoherence
