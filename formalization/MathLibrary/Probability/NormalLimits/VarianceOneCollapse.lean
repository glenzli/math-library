import MathLibrary.Probability.NormalLimits.StandardizedBinomial

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace MathLibrary.Probability.NormalLimits

open MathLibrary.Probability.DiscreteDistributions
open MathLibrary.Probability.WeakConvergence

private abbrev sampleSize (n : ℕ) : ℝ := ((n+2 : ℕ) : ℝ)

private theorem sampleSize_ge_two (n : ℕ) : 2 ≤ sampleSize n := by
  simp only [sampleSize, Nat.cast_add, Nat.cast_ofNat]
  linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem sampleSize_pos (n : ℕ) : 0 < sampleSize n :=
  lt_of_lt_of_le (by norm_num) (sampleSize_ge_two n)

/-- The rare success parameter is the inverse square of the sample size, with sizes from two. -/
noncomputable def quadraticRareProbability (n : ℕ) : ℝ≥0 :=
  ⟨1/(sampleSize n)^2, by positivity⟩

private theorem quadratic_prob_le_half (n : ℕ) : (quadraticRareProbability n : ℝ) ≤ 1/2 := by
  change 1/(sampleSize n)^2 ≤ (1/2 : ℝ)
  have h := sampleSize_ge_two n
  have hsq : 0 < (sampleSize n)^2 := by nlinarith
  rw [div_le_iff₀ hsq]
  nlinarith

private theorem quadratic_prob_le_one (n : ℕ) : quadraticRareProbability n ≤ 1 := by
  rw [← NNReal.coe_le_coe, NNReal.coe_one]
  exact (quadratic_prob_le_half n).trans (by norm_num)

/-- The actual rare-event count law at sample size n+2. -/
noncomputable def quadraticRareCountLaw (n : ℕ) : Measure (Fin (n+2+1)) :=
  (PMF.binomial (quadraticRareProbability n) (quadratic_prob_le_one n) (n+2)).toMeasure

instance (n : ℕ) : IsProbabilityMeasure (quadraticRareCountLaw n) := by
  unfold quadraticRareCountLaw
  infer_instance

private theorem quadratic_mean (n : ℕ) :
    sampleSize n * (quadraticRareProbability n : ℝ) = 1/sampleSize n := by
  change sampleSize n*(1/(sampleSize n)^2) = 1/sampleSize n
  field_simp [(sampleSize_pos n).ne']

private abbrev countValue {n : ℕ} (k : Fin (n+2+1)) : ℝ := (k.val : ℝ)

/-- The centered standardized count uses the exact mean and variance of the rare binomial law. -/
noncomputable def quadraticReadout (n : ℕ) : Fin (n+2+1) → ℝ :=
  standardizedCount (quadraticRareProbability n : ℝ) (n+2)

theorem quadratic_readout_formula (n : ℕ) (k : Fin (n+2+1)) :
    quadraticReadout n k =
      ((k.val : ℝ)-1/sampleSize n) /
        Real.sqrt ((1/sampleSize n)*(1-1/(sampleSize n)^2)) := by
  rw [quadraticReadout, standardizedCount, quadratic_mean]
  rfl

private theorem quadratic_defect_pos (n : ℕ) : 0 < 1-(quadraticRareProbability n : ℝ) := by
  linarith [quadratic_prob_le_half n]

private theorem quadratic_scale_comparison (n : ℕ) :
    Real.sqrt ((1/sampleSize n)*(1-(quadraticRareProbability n : ℝ))) =
      Real.sqrt (sampleSize n*(1-(quadraticRareProbability n : ℝ)))/sampleSize n := by
  let N := sampleSize n
  let q := 1-(quadraticRareProbability n : ℝ)
  have hN : 0 < N := sampleSize_pos n
  have hq : 0 < q := quadratic_defect_pos n
  change Real.sqrt ((1/N)*q) = Real.sqrt (N*q)/N
  apply (Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).mpr
  rw [div_mul_div_comm, Real.mul_self_sqrt (by positivity : 0 ≤ N*q)]
  field_simp [hN.ne']

/-- On the zero-count outcome the standardized readout is an explicit vanishing value. -/
theorem quadratic_zero_readout (n : ℕ) :
    quadraticReadout n (0 : Fin (n+2+1)) =
      -1/Real.sqrt (sampleSize n*(1-(quadraticRareProbability n : ℝ))) := by
  rw [quadratic_readout_formula]
  have hN := sampleSize_pos n
  have hq := quadratic_defect_pos n
  have hs : 0 < Real.sqrt (sampleSize n*(1-(quadraticRareProbability n : ℝ))) :=
    Real.sqrt_pos.mpr (mul_pos hN hq)
  simp only [Fin.val_zero, Nat.cast_zero]
  change (0-1/sampleSize n) /
      Real.sqrt ((1/sampleSize n)*(1-(quadraticRareProbability n : ℝ))) = _
  rw [quadratic_scale_comparison]
  field_simp [hN.ne',hs.ne']
  ring

private theorem sampleSize_atTop : Tendsto sampleSize atTop atTop :=
  (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 2)

theorem quadratic_zero_readout_limit :
    Tendsto (fun n : ℕ => quadraticReadout n (0 : Fin (n+2+1))) atTop (𝓝 0) := by
  have hLower := sampleSize_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 1/2)
  have hProd : Tendsto (fun n : ℕ => sampleSize n*(1-(quadraticRareProbability n : ℝ))) atTop atTop :=
    tendsto_atTop_mono (fun n => by
      rw [mul_comm (1/2 : ℝ)]
      apply mul_le_mul_of_nonneg_left _ (sampleSize_pos n).le
      linarith [quadratic_prob_le_half n]) hLower
  have h := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hProd)
  simpa only [Function.comp_def, neg_zero, quadratic_zero_readout, neg_div, one_div] using h.neg

section Coupling

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : (n : ℕ) → Ω → Fin (n+2+1)}

private theorem count_memLp_at {f : Ω → ℝ} (hf : Measurable f) (M : ℝ)
    (hM : ∀ ω, ‖f ω‖ ≤ M) {r : ℝ≥0∞} : MemLp f r μ :=
  (memLp_top_of_bound hf.aestronglyMeasurable M (Eventually.of_forall hM)).mono_exponent le_top

omit [IsProbabilityMeasure μ] in
private theorem quadratic_coupled_count_moments (n : ℕ) (hX : Measurable (X n))
    (hLaw : μ.map (X n) = quadraticRareCountLaw n) :
    (∫ ω, countValue (X n ω) ∂μ) = 1/sampleSize n ∧
      Var[fun ω => countValue (X n ω); μ] =
        (1/sampleSize n)*(1-(quadraticRareProbability n : ℝ)) := by
  have h := binomial_count_moments (quadratic_prob_le_one n) (n+2)
  change (∫ k, countValue k ∂quadraticRareCountLaw n) =
      sampleSize n*(quadraticRareProbability n : ℝ) ∧
    Var[countValue; quadraticRareCountLaw n] =
      sampleSize n*(quadraticRareProbability n : ℝ)*(1-(quadraticRareProbability n : ℝ)) at h
  have hc : Measurable (@countValue n) := Measurable.of_discrete
  rw [← hLaw, integral_map hX.aemeasurable hc.aestronglyMeasurable,
    variance_map hc.aemeasurable hX.aemeasurable, quadratic_mean] at h
  exact h

private theorem countValue_memLp (n : ℕ) (hX : Measurable (X n)) {r : ℝ≥0∞} :
    MemLp (fun ω => countValue (X n ω)) r μ := by
  have hf : Measurable (fun ω => countValue (X n ω)) :=
    (Measurable.of_discrete (f := @countValue n)).comp hX
  apply count_memLp_at (μ := μ) hf (sampleSize n)
  intro ω
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast Nat.le_of_lt_succ (X n ω).isLt

/-- The real probability of at least one success is bounded by the first moment. -/
theorem quadratic_nonzero_probability_bound (n : ℕ) (hX : Measurable (X n))
    (hLaw : μ.map (X n) = quadraticRareCountLaw n) :
    μ.real {ω | X n ω ≠ 0} ≤ 1/sampleSize n := by
  have hInt : Integrable (fun ω => countValue (X n ω)) μ :=
    memLp_one_iff_integrable.mp (countValue_memLp n hX)
  have hNonneg : 0 ≤ᵐ[μ] fun ω => countValue (X n ω) :=
    Eventually.of_forall fun _ => Nat.cast_nonneg _
  have h := mul_meas_ge_le_integral_of_nonneg hNonneg hInt (1 : ℝ)
  rw [one_mul, (quadratic_coupled_count_moments n hX hLaw).1] at h
  refine (measureReal_mono ?_).trans h
  intro ω hω
  have h1 : 1 ≤ (X n ω).val := Nat.one_le_iff_ne_zero.mpr (fun hz => hω (Fin.ext hz))
  exact_mod_cast h1

/-- For a sequence on any common probability space, standardization preserves variance one
even though the readouts converge in probability to zero. -/
theorem quadratic_readout_tendstoInMeasure (hX : ∀ n, Measurable (X n))
    (hLaw : ∀ n, μ.map (X n) = quadraticRareCountLaw n) :
    TendstoInMeasure μ (fun n ω => quadraticReadout n (X n ω)) atTop (fun _ => (0 : ℝ)) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have hAtZero : ∀ᶠ n in atTop, |quadraticReadout n (0 : Fin (n+2+1))| < ε := by
    simpa only [Real.dist_eq, sub_zero] using (Metric.tendsto_nhds.mp quadratic_zero_readout_limit) ε hε
  have hBound : ∀ᶠ n in atTop,
      μ.real {ω | ε ≤ ‖quadraticReadout n (X n ω)-0‖} ≤ 1/sampleSize n := by
    filter_upwards [hAtZero] with n hn
    refine (measureReal_mono ?_).trans (quadratic_nonzero_probability_bound n (hX n) (hLaw n))
    intro ω hω hz
    change ε ≤ ‖quadraticReadout n (X n ω)-(0 : ℝ)‖ at hω
    have h : ε ≤ |quadraticReadout n (0 : Fin (n+2+1))| := by
      simpa only [hz, sub_zero, Real.norm_eq_abs] using hω
    exact (not_le_of_gt hn) h
  have hUpper : Tendsto (fun n => (1 : ℝ)/sampleSize n) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp sampleSize_atTop
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (Eventually.of_forall fun _ => measureReal_nonneg) hBound

theorem quadratic_readout_dirac_limit (hX : ∀ n, Measurable (X n))
    (hLaw : ∀ n, μ.map (X n) = quadraticRareCountLaw n) :
    CdfConverges (fun n => standardizedBinomial (quadraticRareProbability n)
      (quadratic_prob_le_one n) (n+2)) atTop
      ⟨Measure.dirac 0, Measure.dirac.isProbabilityMeasure⟩ := by
  have hm (n : ℕ) : Measurable (fun ω => quadraticReadout n (X n ω)) :=
    Measurable.of_discrete.comp (hX n)
  have h := cdfConverges_of_tendstoInMeasure (fun n => (hm n).aemeasurable)
    (measurable_const (a := (0 : ℝ))).aemeasurable (quadratic_readout_tendstoInMeasure hX hLaw)
  have hMap (n : ℕ) : μ.map (fun ω => quadraticReadout n (X n ω)) =
      (standardizedBinomial (quadraticRareProbability n) (quadratic_prob_le_one n) (n+2) : Measure ℝ) := by
    rw [show (fun ω => quadraticReadout n (X n ω)) = quadraticReadout n ∘ X n from rfl,
      ← Measure.map_map Measurable.of_discrete (hX n), hLaw n]
    rfl
  have hConst : μ.map (fun _ => (0 : ℝ)) = Measure.dirac 0 := by
    rw [Measure.map_const, measure_univ, one_smul]
  intro x hx
  simpa only [hMap, hConst] using h x (by simpa only [hConst] using hx)

theorem quadratic_readout_mean_variance (n : ℕ) (hX : Measurable (X n))
    (hLaw : μ.map (X n) = quadraticRareCountLaw n) :
    (∫ ω, quadraticReadout n (X n ω) ∂μ) = 0 ∧
      Var[fun ω => quadraticReadout n (X n ω); μ] = 1 := by
  let C := fun ω => countValue (X n ω)
  let a := (1 : ℝ)/sampleSize n
  let v := a*(1-(quadraticRareProbability n : ℝ))
  let d := Real.sqrt v
  have hv : 0 < v := mul_pos (by dsimp [a]; positivity [sampleSize_pos n]) (quadratic_defect_pos n)
  have hd : 0 < d := Real.sqrt_pos.mpr hv
  have hSquared : d^2 = v := Real.sq_sqrt hv.le
  have hReadout : (fun ω => quadraticReadout n (X n ω)) = fun ω => d⁻¹*(C ω-a) := by
    funext ω
    rw [quadratic_readout_formula]
    exact div_eq_inv_mul _ _
  have hC : MemLp C 2 μ := countValue_memLp n hX
  have hInt := hC.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hMoments := quadratic_coupled_count_moments n hX hLaw
  rw [hReadout]
  constructor
  · rw [integral_const_mul, integral_sub hInt (integrable_const a), integral_const,
      probReal_univ, one_smul, hMoments.1]
    change d⁻¹*(a-a) = 0
    ring
  · rw [variance_const_mul, variance_sub_const hC.aestronglyMeasurable, hMoments.2]
    change d⁻¹^2*v = 1
    rw [inv_pow, hSquared, inv_mul_cancel₀ hv.ne']

/-- All of the second moment is one, while the contribution of the increasingly common
zero-count event tends to zero. -/
theorem quadratic_second_moment (n : ℕ) (hX : Measurable (X n))
    (hLaw : μ.map (X n) = quadraticRareCountLaw n) :
    (∫ ω, (quadraticReadout n (X n ω))^2 ∂μ) = 1 := by
  let Z : Ω → ℝ := fun ω => quadraticReadout n (X n ω)
  let a := (1 : ℝ)/sampleSize n
  let d := Real.sqrt (a*(1-(quadraticRareProbability n : ℝ)))
  have hZ : MemLp Z 2 μ := by
    have hC : MemLp (fun ω => countValue (X n ω)) 2 μ := countValue_memLp n hX
    have hScaled := (hC.sub (memLp_const a)).const_mul d⁻¹
    have hEq : Z = fun ω => d⁻¹*(countValue (X n ω)-a) := by
      funext ω
      change quadraticReadout n (X n ω) = _
      rw [quadratic_readout_formula]
      exact div_eq_inv_mul _ _
    rw [hEq]
    exact hScaled
  have h := variance_eq_sub hZ
  have hMom := quadratic_readout_mean_variance n hX hLaw
  change Var[Z; μ] = (∫ ω, (quadraticReadout n (X n ω))^2 ∂μ) -
    (∫ ω, quadraticReadout n (X n ω) ∂μ)^2 at h
  change Var[fun ω => quadraticReadout n (X n ω); μ] = _ at h
  simpa only [hMom.2, hMom.1, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] using h.symm

omit [IsProbabilityMeasure μ] in
theorem quadratic_zero_event_contribution (n : ℕ) (hX : Measurable (X n)) :
    (∫ ω in {ω | X n ω = 0}, (quadraticReadout n (X n ω))^2 ∂μ) =
      μ.real {ω | X n ω = 0}*(quadraticReadout n (0 : Fin (n+2+1)))^2 := by
  let s := {ω | X n ω = 0}
  have hs : MeasurableSet s := hX (measurableSet_singleton (0 : Fin (n+2+1)))
  calc
    _ = ∫ _ in s, (quadraticReadout n (0 : Fin (n+2+1)))^2 ∂μ := by
      apply setIntegral_congr_fun hs
      intro ω hω
      change X n ω = 0 at hω
      change (quadraticReadout n (X n ω))^2 = (quadraticReadout n (0 : Fin (n+2+1)))^2
      rw [hω]
    _ = _ := by rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul]

theorem quadratic_zero_event_contribution_limit (hX : ∀ n, Measurable (X n)) :
    Tendsto (fun n : ℕ => ∫ ω in {ω | X n ω = 0}, (quadraticReadout n (X n ω))^2 ∂μ)
      atTop (𝓝 0) := by
  have h := quadratic_zero_readout_limit.pow 2
  have hUpper : Tendsto (fun n : ℕ => (quadraticReadout n (0 : Fin (n+2+1)))^2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (Eventually.of_forall ?_) (Eventually.of_forall ?_)
  · intro n
    rw [quadratic_zero_event_contribution n (hX n)]
    positivity
  · intro n
    rw [quadratic_zero_event_contribution n (hX n)]
    exact mul_le_of_le_one_left (sq_nonneg _) measureReal_le_one

end Coupling

end MathLibrary.Probability.NormalLimits
