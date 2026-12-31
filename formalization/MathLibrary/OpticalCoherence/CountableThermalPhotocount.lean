import MathLibrary.OpticalCoherence.PhotocountGeneratingFunction
import MathLibrary.OpticalCoherence.SingleModePhotocount
import MathLibrary.OpticalCoherence.EqualModePhotocountDistribution
import MathLibrary.OpticalCoherence.FiniteCubeMomentUniqueness
import Mathlib.MeasureTheory.Function.Floor

open MeasureTheory ProbabilityTheory Set Filter InnerProductSpace
open scoped ENNReal NNReal ProbabilityTheory Topology BigOperators

noncomputable section
namespace MathLibrary.OpticalCoherence

/-- Probability generating functions on `[0,1]` distinguish count laws.
The powers of `exp(-k)` give all moments of a compactly supported law. -/
theorem photocountPGF_determines (ρ ν : Measure ℕ) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
    (h : ∀ z : ℝ, z ∈ Icc (0 : ℝ) 1 → photocountPGF ρ z = photocountPGF ν z) : ρ = ν := by
  let e (k : ℕ) : FiniteIntensityCube Unit := fun _ =>
    ⟨Real.exp (-(k : ℝ)), ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _))⟩⟩
  have he : Measurable e := Measurable.of_discrete
  letI : IsProbabilityMeasure (ρ.map e) := Measure.isProbabilityMeasure_map he.aemeasurable
  letI : IsProbabilityMeasure (ν.map e) := Measure.isProbabilityMeasure_map he.aemeasurable
  have hPush : ρ.map e = ν.map e := by
    apply finite_cube_moments_determine
    intro a
    have hm : StronglyMeasurable (fun y : FiniteIntensityCube Unit => ∏ i, (y i : ℝ) ^ a i) := by
      have hf : (fun y : FiniteIntensityCube Unit => ∏ i, (y i : ℝ) ^ a i) = cubeMonomial a :=
        funext fun y => (cube_monomial_apply a y).symm
      rw [hf]
      exact (cubeMonomial a).continuous.stronglyMeasurable
    rw [integral_map he.aemeasurable hm.aestronglyMeasurable,
      integral_map he.aemeasurable hm.aestronglyMeasurable]
    have hv (k : ℕ) : (∏ i, (e k i : ℝ) ^ a i) = (Real.exp (-(a () : ℝ))) ^ k := by
      simp only [Fintype.prod_unique, e, ← Real.exp_nat_mul]
      congr 1
      ring
    simp_rw [hv]
    exact h _ ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _))⟩
  have hInj : Function.Injective e := by
    intro a b hab
    have hh : Real.exp (-(a : ℝ)) = Real.exp (-(b : ℝ)) := congrArg (fun x => (x () : ℝ)) hab
    exact_mod_cast neg_inj.mp (Real.exp_injective hh)
  apply Measure.ext_of_singleton
  intro k
  have hOne := congrArg (fun μ : Measure (FiniteIntensityCube Unit) => μ {e k}) hPush
  change ρ.map e {e k} = ν.map e {e k} at hOne
  rw [Measure.map_apply he (measurableSet_singleton _), Measure.map_apply he (measurableSet_singleton _)] at hOne
  have hPre : e ⁻¹' {e k} = {k} := by
    ext j
    exact ⟨fun hJ => hInj hJ, fun hJ => congrArg e hJ⟩
  simpa only [hPre] using hOne

section CountableModes

variable {ι : Type*} [Countable ι]

/-- Independent thermal modal counts, with the one-mode laws given by
actual Gaussian illumination and conditional Poisson detection. -/
def independentThermalCounts (w : ι → ℝ) : Measure (ι → ℕ) :=
  Measure.infinitePi (fun i => singleModePhotocountLaw (w i))

instance independentThermalCounts_prob (w : ι → ℝ) : IsProbabilityMeasure (independentThermalCounts w) := by
  letI (i : ι) : IsProbabilityMeasure (singleModePhotocountLaw (w i)) := by unfold singleModePhotocountLaw; infer_instance
  unfold independentThermalCounts
  infer_instance

/-- The total of the modal counts. The sum is finite almost surely for
summable mean rates, so the integer part recovers the exact sum. -/
def thermalModalCountTotal (p : ι → ℕ) : ℕ := Nat.floor ((∑' i, (p i : ENNReal)).toReal)

theorem thermalModalCountTotal_measurable : Measurable (thermalModalCountTotal : (ι → ℕ) → ℕ) :=
  Nat.measurable_floor.comp ((Measurable.ennreal_tsum fun i =>
    (Measurable.of_discrete : Measurable (fun k : ℕ => (k : ENNReal))).comp (measurable_pi_apply i)).ennreal_toReal)

/-- The actual law of the sum of independent thermal counts. -/
def independentThermalTotalLaw (w : ι → ℝ) : Measure ℕ :=
  (independentThermalCounts w).map thermalModalCountTotal

instance independentThermalTotalLaw_prob (w : ι → ℝ) : IsProbabilityMeasure (independentThermalTotalLaw w) :=
  Measure.isProbabilityMeasure_map thermalModalCountTotal_measurable.aemeasurable

omit [Countable ι] in
theorem independentThermalCounts_independent (w : ι → ℝ) :
    iIndepFun (fun i (p : ι → ℕ) => p i) (independentThermalCounts w) := by
  letI (i : ι) : IsProbabilityMeasure (singleModePhotocountLaw (w i)) := by unfold singleModePhotocountLaw; infer_instance
  exact iIndepFun_infinitePi (fun _ : ι => measurable_id)

omit [Countable ι] in
theorem independentThermalCounts_marginal (w : ι → ℝ) (i : ι) :
    (independentThermalCounts w).map (fun p => p i) = singleModePhotocountLaw (w i) := by
  letI (i : ι) : IsProbabilityMeasure (singleModePhotocountLaw (w i)) := by unfold singleModePhotocountLaw; infer_instance
  exact Measure.infinitePi_map_eval _ _

private theorem singleMode_count_lintegral (m : ℝ) (hm : 0 < m) :
    (∫⁻ k : ℕ, (k : ENNReal) ∂singleModePhotocountLaw m) = ENNReal.ofReal m := by
  have hMean := (singleModePhotocount_exercise m hm).2.1
  have hInt : Integrable (fun k : ℕ => (k : ℝ)) (singleModePhotocountLaw m) := by
    by_contra hn
    change (∫ k : ℕ, (k : ℝ) ∂singleModePhotocountLaw m) = m at hMean
    rw [integral_undef hn] at hMean
    exact hm.ne' hMean.symm
  have h := ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun k : ℕ => Nat.cast_nonneg k)
  simpa only [hMean, ENNReal.ofReal_natCast] using h.symm

/-- Only finitely many of the independent geometric counts are nonzero
almost surely when the modal means have a finite sum. -/
theorem independentThermalCounts_finiteSupport (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hs : Summable w) :
    ∀ᵐ p ∂independentThermalCounts w, (Function.support p).Finite := by
  have hK : Measurable (fun p : ι → ℕ => ∑' i, (p i : ENNReal)) :=
    Measurable.ennreal_tsum (fun i => (Measurable.of_discrete : Measurable (fun k : ℕ => (k : ENNReal))).comp
      (measurable_pi_apply i))
  have hSum : (∫⁻ p : ι → ℕ, ∑' i, (p i : ENNReal) ∂independentThermalCounts w) = ENNReal.ofReal (∑' i, w i) := by
    have hCoordinate (i : ι) : AEMeasurable (fun p : ι → ℕ => (p i : ENNReal)) (independentThermalCounts w) :=
      ((Measurable.of_discrete : Measurable (fun k : ℕ => (k : ENNReal))).comp
        (measurable_pi_apply i)).aemeasurable
    rw [lintegral_tsum hCoordinate, ENNReal.ofReal_tsum_of_nonneg (fun i => (hw i).le) hs]
    apply tsum_congr
    intro i
    have hM := lintegral_map (Measurable.of_discrete : Measurable (fun k : ℕ => (k : ENNReal))) (measurable_pi_apply i)
      (μ := independentThermalCounts w)
    rw [independentThermalCounts_marginal w i, singleMode_count_lintegral (w i) (hw i)] at hM
    exact hM.symm
  have hFinite : (∫⁻ p : ι → ℕ, ∑' i, (p i : ENNReal) ∂independentThermalCounts w) ≠ ∞ := by
    rw [hSum]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' hK.aemeasurable hFinite] with p hp
  have hNear := (ENNReal.tendsto_cofinite_zero_of_tsum_ne_top hp.ne).eventually (Iio_mem_nhds (by norm_num : (0 : ENNReal) < 1))
  have hZero : ∀ᶠ i in cofinite, p i = 0 := hNear.mono fun i hi => by
    have hlt : (p i : ENNReal) < 1 := hi
    have hnat : p i < 1 := by exact_mod_cast hlt
    omega
  simpa only [Filter.eventually_cofinite, Function.mem_support] using hZero

omit [Countable ι] in
private theorem thermalModalCountTotal_eventually (p : ι → ℕ) (hp : (Function.support p).Finite) :
    ∀ᶠ F : Finset ι in atTop, (∑ i ∈ F, p i) = thermalModalCountTotal p := by
  classical
  filter_upwards [eventually_ge_atTop hp.toFinset] with F hF
  have hZero (i : ι) (hi : i ∉ F) : (p i : ENNReal) = 0 := by
    by_contra hne
    apply hi
    apply hF
    simpa only [hp.mem_toFinset, Function.mem_support] using (show p i ≠ 0 from by exact_mod_cast hne)
  unfold thermalModalCountTotal
  rw [tsum_eq_sum hZero, ENNReal.toReal_sum (fun i _ => ENNReal.natCast_ne_top (p i))]
  simp only [ENNReal.toReal_natCast, ← Nat.cast_sum, Nat.floor_natCast]

private theorem toNNReal_energy_transform (μ : Measure ℝ) (hAE : ∀ᵐ x ∂μ, 0 ≤ x) (z : ℝ) :
    (∫ x : NNReal, Real.exp ((x : ℝ) * (z - 1)) ∂μ.map Real.toNNReal) =
      ∫ x, Real.exp ((z - 1) * x) ∂μ := by
  rw [integral_map continuous_real_toNNReal.measurable.aemeasurable (by fun_prop)]
  apply integral_congr_ae
  change (fun x : ℝ => Real.exp (((Real.toNNReal x : NNReal) : ℝ) * (z - 1))) =ᵐ[μ]
    (fun x => Real.exp ((z - 1) * x))
  filter_upwards [hAE] with x hx
  rw [Real.coe_toNNReal _ hx, mul_comm x]

private theorem singleMode_energy_pgf_factor (m z : ℝ) (hm : 0 < m) (hz : z ≤ 1) :
    (∫ x, Real.exp ((z - 1) * x) ∂modeEnergyMeasure m) = (1 + m * (1 - z))⁻¹ := by
  rw [mode_energy_exponential m hm,
    exponential_actual_mgf (1 / m) (z - 1) (one_div_pos.mpr hm) (by linarith [one_div_pos.mpr hm])]
  have hc : 0 < 1 + m * (1 - z) := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hm.le (sub_nonneg.mpr hz))
  have hDen : 1 / m - (z - 1) = (1 + m * (1 - z)) / m := by
    field_simp [hm.ne']
    ring
  rw [hDen]
  field_simp [hm.ne', hc.ne']

private theorem singleMode_pgf_geom (m z : ℝ) (hm : 0 < m) (hz : z ∈ Icc (0 : ℝ) 1) :
    photocountPGF (singleModePhotocountLaw m) z = (1 + m * (1 - z))⁻¹ := by
  have hAE : ∀ᵐ x ∂modeEnergyMeasure m, 0 ≤ x := by
    unfold modeEnergyMeasure
    rw [ae_map_iff mode_squared_radius_measurable.aemeasurable (measurableSet_Ici : MeasurableSet (Ici (0 : ℝ)))]
    exact Eventually.of_forall fun p => add_nonneg (sq_nonneg p.1) (sq_nonneg p.2)
  unfold singleModePhotocountLaw
  rw [mixedPoisson_pgf_energy _ z hz.1, singleModePhotocountRate,
    toNNReal_energy_transform _ hAE z, singleMode_energy_pgf_factor m z hm hz.2]

private theorem equalMode_energy_pgf_factor (m z : ℝ) (hm : 0 < m) (hz : z ≤ 1) (n : ℕ) :
    (∫ x, Real.exp ((z - 1) * x) ∂equalModeEnergyMeasure m n) = ((1 + m * (1 - z))⁻¹) ^ (n + 1) := by
  induction n with
  | zero => simpa only [equalModeEnergyMeasure, zero_add, pow_one] using singleMode_energy_pgf_factor m z hm hz
  | succ n ih =>
    letI : IsProbabilityMeasure (equalModeEnergyMeasure m n) := equal_mode_energy_probability m hm n
    rw [equal_mode_energy_succ_actual, integral_map (by fun_prop) (by fun_prop)]
    have hMul (p : ℝ × ℝ) : Real.exp ((z - 1) * (p.1 + p.2)) =
        Real.exp ((z - 1) * p.1) * Real.exp ((z - 1) * p.2) := by rw [mul_add, Real.exp_add]
    simp_rw [hMul]
    rw [integral_prod_mul (fun x : ℝ => Real.exp ((z - 1) * x)) (fun x : ℝ => Real.exp ((z - 1) * x)),
      ih, singleMode_energy_pgf_factor m z hm hz]
    exact (pow_succ _ _).symm

private theorem equalBrightness_pgf (u : ℝ) (hu : 0 < u) (n : ℕ) (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) :
    let m := ((n + 1 : ℕ) : ℝ) * u
    let hm : 0 < m := mul_pos (by positivity) hu
    photocountPGF (equalBrightnessPhotocountLaw m hm n) z = ((1 + u * (1 - z))⁻¹) ^ (n + 1) := by
  let m := ((n + 1 : ℕ) : ℝ) * u
  have hm : 0 < m := mul_pos (by positivity) hu
  have hRate : m / ((n + 1 : ℕ) : ℝ) = u := by
    dsimp [m]
    exact mul_div_cancel_left₀ u (by positivity : (((n + 1 : ℕ) : ℝ)) ≠ 0)
  have hAE : ∀ᵐ x ∂equalModeEnergyMeasure u n, 0 ≤ x := by
    have hMeas : Measurable (equalModePdf n u) := by
      unfold equalModePdf
      exact Measurable.ite (measurableSet_Ici : MeasurableSet (Ici (0 : ℝ))) (by fun_prop) measurable_const
    rw [equal_mode_energy_density u hu n, ae_withDensity_iff hMeas.ennreal_ofReal]
    exact Eventually.of_forall fun x hx => by
      by_contra h
      simp [equalModePdf, h] at hx
  letI : IsProbabilityMeasure (equalBrightnessPhotocountRate m n) := by
    unfold equalBrightnessPhotocountRate
    rw [hRate]
    letI := equal_mode_energy_probability u hu n
    exact Measure.isProbabilityMeasure_map continuous_real_toNNReal.measurable.aemeasurable
  change photocountPGF (equalBrightnessPhotocountLaw m hm n) z = _
  unfold equalBrightnessPhotocountLaw
  rw [mixedPoisson_pgf_energy _ z hz.1, equalBrightnessPhotocountRate, hRate,
    toNNReal_energy_transform _ hAE z, equalMode_energy_pgf_factor u z hu hz.2]

theorem independentThermalTotal_pgf_tendsto (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hs : Summable w)
    (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun F : Finset ι => ∏ i ∈ F, (1 + w i * (1 - z))⁻¹) atTop
      (𝓝 (photocountPGF (independentThermalTotalLaw w) z)) := by
  let μ := independentThermalCounts w
  let X (i : ι) (p : ι → ℕ) := z ^ p i
  have hMeas : Measurable (fun k : ℕ => z ^ k) := Measurable.of_discrete
  have hIndep : iIndepFun X μ :=
    (independentThermalCounts_independent w).comp (fun _ k => z ^ k) (fun _ => hMeas)
  have hX (i : ι) : AEStronglyMeasurable (X i) μ :=
    (hMeas.comp (measurable_pi_apply i)).aestronglyMeasurable
  have hFin (F : Finset ι) :
      (∫ p : ι → ℕ, z ^ (∑ i ∈ F, p i) ∂μ) = ∏ i ∈ F, (1 + w i * (1 - z))⁻¹ := by
    have hprod := (hIndep.restrict F).integral_fun_prod_eq_prod_integral (fun i => hX i)
    have hMul : (∫ p, ∏ i ∈ F, X i p ∂μ) = ∏ i ∈ F, ∫ p, X i p ∂μ := by
      simp only [Finset.restrict] at hprod
      rw [← Finset.prod_coe_sort]
      convert hprod using 1
      congr 1
      funext p
      exact (Finset.prod_coe_sort F (fun i => X i p)).symm
    simp_rw [← Finset.prod_pow_eq_pow_sum]
    change (∫ p, ∏ i ∈ F, X i p ∂μ) = _
    rw [hMul]
    apply Finset.prod_congr rfl
    intro i _
    change (∫ p : ι → ℕ, z ^ p i ∂independentThermalCounts w) = _
    rw [← integral_map (measurable_pi_apply i).aemeasurable hMeas.aestronglyMeasurable,
      independentThermalCounts_marginal]
    exact singleMode_pgf_geom (w i) z (hw i) hz
  simp_rw [← hFin]
  unfold photocountPGF independentThermalTotalLaw
  rw [integral_map thermalModalCountTotal_measurable.aemeasurable
    (Measurable.of_discrete : Measurable (fun k : ℕ => z ^ k)).aestronglyMeasurable]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
  · exact Eventually.of_forall fun F => (by fun_prop : Measurable (fun p : ι → ℕ => z ^ (∑ i ∈ F, p i))).aestronglyMeasurable
  · exact Eventually.of_forall fun F => Eventually.of_forall fun p => by
      rw [Real.norm_of_nonneg (pow_nonneg hz.1 _)]
      exact pow_le_one₀ hz.1 hz.2
  · exact integrable_const _
  · filter_upwards [independentThermalCounts_finiteSupport w hw hs] with p hp
    apply tendsto_const_nhds.congr'
    exact (thermalModalCountTotal_eventually p hp).mono fun _ h => congrArg (fun k => z ^ k) h.symm

/-- Math Workspace anchor: h-c529a6289610d4e5.
Proposition 14.1. The actual optically driven count law is a sum of
independent geometric counts, with almost surely finite support. -/
theorem hilbertThermalPhotocount_independent_geometric_source
    {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (b : HilbertBasis ι ℂ H)
    {A : Ω → H} (hA : ProperHilbertGaussian μ A) (lam : ι → ℝ)
    (he : ∀ i, covariance μ A (b i) = (lam i : ℂ) • b i) (η : NNReal) (hη : 0 < η) :
    let w (i : PositiveMode lam) := (η : ℝ) * lam i
    iIndepFun (fun i (p : PositiveMode lam → ℕ) => p i) (independentThermalCounts w) ∧
    (∀ i k, ((independentThermalCounts w).map (fun p => p i)).real {k} =
      (1 + w i)⁻¹ * (w i / (1 + w i)) ^ k) ∧
    (∀ᵐ p ∂independentThermalCounts w, (Function.support p).Finite) ∧
    hilbertPhotocountLaw hA η = independentThermalTotalLaw w := by
  let w (i : PositiveMode lam) := (η : ℝ) * lam i
  have hW (i : PositiveMode lam) : 0 < w i := mul_pos (show 0 < (η : ℝ) from hη) i.property
  have hSum : Summable w := (eigen_positive_mode_trace b hA lam he).1.mul_left _
  refine ⟨independentThermalCounts_independent w, ?_, independentThermalCounts_finiteSupport w hW hSum, ?_⟩
  · intro i k
    rw [independentThermalCounts_marginal]
    exact singleModePhotocount_geometric (w i) (hW i) k
  · letI : IsProbabilityMeasure (hilbertPhotocountLaw hA η) := by unfold hilbertPhotocountLaw; infer_instance
    apply photocountPGF_determines
    intro z hz
    have hs : 0 ≤ (η : ℝ) * (1 - z) := mul_nonneg η.coe_nonneg (sub_nonneg.mpr hz.2)
    have hSpec := eigen_positive_laplace_hasProd b hA lam he ((η : ℝ) * (1 - z)) hs
    change Tendsto (fun F : Finset (PositiveMode lam) => ∏ i ∈ F, (1 + ((η : ℝ) * (1 - z)) * lam i)⁻¹)
      atTop (𝓝 (∫ ω, Real.exp (-((η : ℝ) * (1 - z)) * ‖A ω‖ ^ 2) ∂μ)) at hSpec
    have hFactor (i : PositiveMode lam) : (η : ℝ) * (1 - z) * lam i = w i * (1 - z) := by
      unfold w
      ring
    simp_rw [hFactor] at hSpec
    rw [← (hilbertPhotocount_pgf_source b hA lam he η z hz).1] at hSpec
    exact tendsto_nhds_unique hSpec (independentThermalTotal_pgf_tendsto w hW hSum z hz)

/-- Math Workspace anchor: h-c529a6289610d4e5.
The equal-rate clause of Proposition 14.1 applies to the same actual
Hilbert-field count law, via the previously established equal-mode mass law. -/
theorem hilbertThermalPhotocount_equal_geometric_source
    {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (b : HilbertBasis ι ℂ H) {A : Ω → H}
    (hA : ProperHilbertGaussian μ A) (lam : ι → ℝ) (he : ∀ i, covariance μ A (b i) = (lam i : ℂ) • b i)
    (η : NNReal) [Fintype (PositiveMode lam)] (n : ℕ) (hn : Fintype.card (PositiveMode lam) = n + 1)
    (u : ℝ) (hu : 0 < u) (hRates : ∀ i : PositiveMode lam, (η : ℝ) * lam i = u) (k : ℕ) :
    (hilbertPhotocountLaw hA η).real {k} =
      (Nat.choose (n + k) n : ℝ) / (1 + u) ^ (n + 1) * (u / (1 + u)) ^ k := by
  let m := ((n + 1 : ℕ) : ℝ) * u
  have hm : 0 < m := mul_pos (by positivity) hu
  have hRate : m / ((n + 1 : ℕ) : ℝ) = u := by
    dsimp [m]
    exact mul_div_cancel_left₀ u (by positivity : (((n + 1 : ℕ) : ℝ)) ≠ 0)
  letI : IsProbabilityMeasure (hilbertPhotocountLaw hA η) := by unfold hilbertPhotocountLaw; infer_instance
  letI : IsProbabilityMeasure (equalBrightnessPhotocountLaw m hm n) := by unfold equalBrightnessPhotocountLaw; infer_instance
  have hLaw : hilbertPhotocountLaw hA η = equalBrightnessPhotocountLaw m hm n := by
    apply photocountPGF_determines
    intro z hz
    rw [(hilbertPhotocount_pgf_source b hA lam he η z hz).2, tprod_fintype]
    simp_rw [hRates]
    rw [Finset.prod_const, Finset.card_univ, hn]
    exact (equalBrightness_pgf u hu n z hz).symm
  rw [hLaw]
  have hMass := equalModePhotocountDistribution_source m hm n k
  dsimp only at hMass
  rwa [hRate] at hMass

end CountableModes

end MathLibrary.OpticalCoherence
