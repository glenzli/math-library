import MathLibrary.OpticalCoherence.MixedPoissonFactorialMoments
import MathLibrary.OpticalCoherence.GeneralModeCumulants

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal ProbabilityTheory Topology

noncomputable section
namespace MathLibrary.OpticalCoherence

/-- Total variation distance in the source convention, over all count events. -/
def photocountTVDistance (ρ ν : Measure ℕ) : ℝ :=
  ⨆ S : Set ℕ, |ρ.real S - ν.real S|

private theorem probability_event_le_one (ρ : Measure ℕ) [IsProbabilityMeasure ρ] (S : Set ℕ) : ρ.real S ≤ 1 :=
  (measureReal_mono (μ := ρ) (subset_univ S)).trans_eq probReal_univ

private theorem photocountTVDistance_nonneg (ρ ν : Measure ℕ) [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure ν] : 0 ≤ photocountTVDistance ρ ν := by
  have h : BddAbove (range fun S : Set ℕ => |ρ.real S - ν.real S|) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨S, rfl⟩
    exact abs_le.mpr ⟨by linarith [probability_event_le_one ν S, measureReal_nonneg (μ := ρ) (s := S)],
      by linarith [probability_event_le_one ρ S, measureReal_nonneg (μ := ν) (s := S)]⟩
  exact (abs_nonneg _).trans (le_ciSup h (∅ : Set ℕ))

private theorem poisson_event_measurable (S : Set ℕ) :
    Measurable (fun a : NNReal => poissonMeasure a S) := by
  classical
  simp only [poissonMeasure, PMF.toMeasure_apply_eq_tsum]
  apply Measurable.ennreal_tsum
  intro n
  by_cases hn : n ∈ S
  · simpa only [indicator_of_mem hn, ← poissonPMFReal_ofReal_eq_poissonPMF] using
      (poisson_kernel_measurable n).ennreal_ofReal
  · simpa only [indicator_of_notMem hn] using (measurable_const (a := (0 : ENNReal)))

private theorem mixedPoisson_event_mass (μ : Measure NNReal) [IsProbabilityMeasure μ] (S : Set ℕ) :
    (mixedPoissonMeasure μ).real S = ∫ a : NNReal, (poissonMeasure a).real S ∂μ := by
  classical
  have hLin : mixedPoissonMeasure μ S = ∫⁻ a : NNReal, poissonMeasure a S ∂μ := by
    simp only [mixedPoissonMeasure, poissonMeasure, PMF.toMeasure_apply_eq_tsum]
    have hm (n : ℕ) : Measurable (fun a : NNReal => S.indicator (poissonPMF a) n) := by
      by_cases hn : n ∈ S
      · simpa only [indicator_of_mem hn, ← poissonPMFReal_ofReal_eq_poissonPMF] using
          (poisson_kernel_measurable n).ennreal_ofReal
      · simpa only [indicator_of_notMem hn] using (measurable_const (a := (0 : ENNReal)))
    rw [lintegral_tsum (fun n => (hm n).aemeasurable)]
    apply tsum_congr
    intro n
    by_cases hn : n ∈ S
    · simp only [indicator_of_mem hn]
      exact lintegral_congr fun a => poissonPMFReal_ofReal_eq_poissonPMF a n
    · simp only [indicator_of_notMem hn, lintegral_zero]
  rw [measureReal_def, hLin]
  exact (integral_toReal (poisson_event_measurable S).aemeasurable
    (Eventually.of_forall fun a => measure_lt_top (poissonMeasure a) S)).symm

private theorem poisson_event_integrable (μ : Measure NNReal) [IsProbabilityMeasure μ] (S : Set ℕ) :
    Integrable (fun a : NNReal => (poissonMeasure a).real S) μ := by
  refine (integrable_const (1 : ℝ)).mono' (poisson_event_measurable S).ennreal_toReal.aestronglyMeasurable ?_
  exact Eventually.of_forall fun a => by
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact probability_event_le_one (poissonMeasure a) S

private theorem poisson_event_domination {a b : NNReal} (hab : a ≤ b) (S : Set ℕ) :
    Real.exp (-((b : ℝ) - (a : ℝ))) * (poissonMeasure a).real S ≤ (poissonMeasure b).real S := by
  classical
  let e := Real.exp (-((b : ℝ) - (a : ℝ)))
  have he : 0 ≤ e := (Real.exp_pos _).le
  have hMass (n : ℕ) : ENNReal.ofReal e * poissonPMF a n ≤ poissonPMF b n := by
    simp only [← poissonPMFReal_ofReal_eq_poissonPMF, ← ENNReal.ofReal_mul he]
    apply ENNReal.ofReal_le_ofReal
    unfold poissonPMFReal
    rw [← mul_div_assoc, ← mul_assoc, show e * Real.exp (-(a : ℝ)) = Real.exp (-(b : ℝ)) by
      dsimp only [e]; rw [← Real.exp_add]; congr 1; ring]
    have hab' : (a : ℝ) ≤ (b : ℝ) := hab
    gcongr
  have h : ENNReal.ofReal e * poissonMeasure a S ≤ poissonMeasure b S := by
    simp only [poissonMeasure, PMF.toMeasure_apply_eq_tsum, ← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro n
    by_cases hn : n ∈ S
    · simpa only [indicator_of_mem hn] using hMass n
    · simp [hn]
  have hReal := ENNReal.toReal_mono (measure_ne_top (poissonMeasure b) S) h
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal he] using hReal

private theorem poisson_event_lipschitz (a b : NNReal) (S : Set ℕ) :
    |(poissonMeasure a).real S - (poissonMeasure b).real S| ≤ |(a : ℝ) - (b : ℝ)| := by
  wlog hab : a ≤ b generalizing a b
  · simpa only [abs_sub_comm] using this b a (le_of_not_ge hab)
  have hd : 0 ≤ (b : ℝ) - (a : ℝ) := sub_nonneg.mpr (show (a : ℝ) ≤ (b : ℝ) from hab)
  let e := Real.exp (-((b : ℝ) - (a : ℝ)))
  have he : e ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hd)
  have hLower (s : Set ℕ) : (poissonMeasure a).real s - (poissonMeasure b).real s ≤ 1 - e := by
    have h := poisson_event_domination hab s
    have hBound := mul_le_mul_of_nonneg_left (probability_event_le_one (poissonMeasure a) s) (sub_nonneg.mpr he)
    change e * (poissonMeasure a).real s ≤ (poissonMeasure b).real s at h
    linarith
  have hUpper := hLower Sᶜ
  have hS : MeasurableSet S := (Set.to_countable S).measurableSet
  rw [probReal_compl_eq_one_sub hS, probReal_compl_eq_one_sub hS] at hUpper
  have hAbs : |(poissonMeasure a).real S - (poissonMeasure b).real S| ≤ 1 - e :=
    abs_le.mpr ⟨by linarith, hLower S⟩
  have hE : 1 - e ≤ (b : ℝ) - (a : ℝ) := by
    dsimp only [e]
    linarith [Real.add_one_le_exp (-((b : ℝ) - (a : ℝ)))]
  rw [abs_sub_comm (a : ℝ), abs_of_nonneg hd]
  exact hAbs.trans hE

/-- The mixture bound controls the supremum over every event, not just moments. -/
theorem mixedPoisson_TV_le_mean_deviation (μ : Measure NNReal) [IsProbabilityMeasure μ] (a : NNReal)
    (h : Integrable (fun x : NNReal => (x : ℝ)) μ) :
    photocountTVDistance (mixedPoissonMeasure μ) (poissonMeasure a) ≤ ∫ x : NNReal, |(x : ℝ) - (a : ℝ)| ∂μ := by
  unfold photocountTVDistance
  apply ciSup_le
  intro S
  have hConst : (∫ _ : NNReal, (poissonMeasure a).real S ∂μ) = (poissonMeasure a).real S := by simp
  rw [mixedPoisson_event_mass, ← hConst,
    ← integral_sub (poisson_event_integrable μ S) (integrable_const ((poissonMeasure a).real S))]
  refine abs_integral_le_integral_abs.trans (integral_mono ?_ ((h.sub (integrable_const _)).abs) ?_)
  · exact ((poisson_event_integrable μ S).sub (integrable_const _)).abs
  · exact fun x => poisson_event_lipschitz x a S

/-- The mean deviation from a fixed Poisson rate is bounded by the standard
deviation of the random rate and the discrepancy between the two means. -/
theorem mixedPoisson_TV_le_stddev (μ : Measure NNReal) [IsProbabilityMeasure μ] (a : NNReal)
    (h : MemLp (fun x : NNReal => (x : ℝ)) 2 μ) :
    photocountTVDistance (mixedPoissonMeasure μ) (poissonMeasure a) ≤
      Real.sqrt (Var[fun x : NNReal => (x : ℝ); μ]) + |(∫ x : NNReal, (x : ℝ) ∂μ) - (a : ℝ)| := by
  let r := fun x : NNReal => (x : ℝ)
  let m := ∫ x, r x ∂μ
  let D := fun x : NNReal => |r x - m|
  have hD : MemLp D 2 μ := by
    simpa only [D, r, Real.norm_eq_abs] using (h.sub (memLp_const m)).norm
  have hDInt := hD.integrable (by norm_num)
  have hVariance : Var[r; μ] = ∫ x, (D x) ^ 2 ∂μ := by
    rw [variance_eq_integral h.aestronglyMeasurable.aemeasurable]
    simp only [D, sq_abs, m, r]
  have hConj : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hLp : MemLp D (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hD
  have hB := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) (f := D) (g := fun _ => (1 : ℝ)) hConj
    (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall fun _ => zero_le_one) hLp (memLp_const 1)
  have hStd : (∫ x, D x ∂μ) ≤ Real.sqrt (Var[r; μ]) := by
    rw [hVariance]
    simpa only [mul_one, Real.rpow_two, Real.one_rpow, integral_const, probReal_univ, smul_eq_mul,
      one_mul, one_pow, Real.sqrt_one, ← Real.sqrt_eq_rpow] using hB
  apply (mixedPoisson_TV_le_mean_deviation μ a (h.integrable (by norm_num))).trans
  calc
    (∫ x : NNReal, |(x : ℝ) - (a : ℝ)| ∂μ) ≤ ∫ x, D x + |m - (a : ℝ)| ∂μ := by
      exact integral_mono ((h.integrable (by norm_num)).sub (integrable_const _)).abs
        (hDInt.add (integrable_const _)) (fun x => abs_sub_le (r x) m (a : ℝ))
    _ ≤ _ := by
      rw [integral_add hDInt (integrable_const _)]
      simpa [m, r] using add_le_add_right hStd |m - (a : ℝ)|

section OpticalRate

universe u v
variable {Ω : Type u} [MeasurableSpace Ω] {H : Type v}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The detected Poisson rate, obtained by scaling the actual optical energy. -/
def hilbertPhotocountRate (η : NNReal) (A : Ω → H) (ω : Ω) : NNReal :=
  Real.toNNReal ((η : ℝ) * ‖A ω‖ ^ 2)

omit [CompleteSpace H] [IsProbabilityMeasure μ] in
private theorem hilbertPhotocountRate_aeMeasurable {A : Ω → H} (hA : ProperHilbertGaussian μ A) (η : NNReal) :
    AEMeasurable (hilbertPhotocountRate η A) μ :=
  continuous_real_toNNReal.measurable.comp_aemeasurable
    (aemeasurable_const.mul (hA.memLp.aestronglyMeasurable.norm.aemeasurable.pow_const _))

/-- The actual measured count law, with a proper Gaussian optical exposure. -/
def hilbertPhotocountLaw {A : Ω → H} (hA : ProperHilbertGaussian μ A) (η : NNReal) : Measure ℕ :=
  letI := Measure.isProbabilityMeasure_map (hilbertPhotocountRate_aeMeasurable hA η)
  mixedPoissonMeasure (μ.map (hilbertPhotocountRate η A))

private theorem hilbertPhotocount_rate_moments {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ H)
    {A : Ω → H} (hA : ProperHilbertGaussian μ A) (lam : ι → ℝ)
    (he : ∀ i, covariance μ A (b i) = (lam i : ℂ) • b i) (η : NNReal) :
    let ν := μ.map (hilbertPhotocountRate η A)
    let r := fun x : NNReal => (x : ℝ)
    MemLp r 2 ν ∧ (∫ x, r x ∂ν) = ∑' i : PositiveMode lam, (η : ℝ) * lam i ∧
    Var[r; ν] = ∑' i : PositiveMode lam, ((η : ℝ) * lam i) ^ 2 := by
  let f := hilbertPhotocountRate η A
  let ν := μ.map f
  let r := fun x : NNReal => (x : ℝ)
  let Q := fun ω => ‖A ω‖ ^ 2
  have hf : AEMeasurable f μ := hilbertPhotocountRate_aeMeasurable hA η
  letI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hf
  have hr : r ∘ f = fun ω => (η : ℝ) * Q ω := by
    funext ω
    exact Real.coe_toNNReal _ (mul_nonneg η.coe_nonneg (sq_nonneg _))
  have hQ : MemLp Q 2 μ :=
    memLp_of_mem_interior_integrableExpSet (eigen_energy_integrableExpSet_zero_interior b hA lam he) 2
  have hQlp : MemLp (r ∘ f) 2 μ := hr.symm ▸ hQ.const_smul (η : ℝ)
  have hMean := (eigen_positive_mode_trace b hA lam he).2
  have hVar := (eigen_energy_mean_variance b hA lam he).2.2
  refine ⟨(memLp_map_measure_iff NNReal.continuous_coe.aestronglyMeasurable hf).mpr hQlp, ?_, ?_⟩
  · change (∫ x, r x ∂μ.map f) = _
    rw [integral_map hf NNReal.continuous_coe.aestronglyMeasurable]
    change (∫ x, (r ∘ f) x ∂μ) = _
    rw [hr, integral_const_mul, tsum_mul_left]
    exact congrArg (fun y : ℝ => (η : ℝ) * y) hMean.symm
  · change Var[r; μ.map f] = _
    rw [variance_map NNReal.continuous_coe.measurable.aemeasurable hf, hr, variance_const_mul]
    simp_rw [mul_pow, tsum_mul_left]
    exact congrArg (fun y : ℝ => (η : ℝ) ^ 2 * y) hVar

end OpticalRate

/-- Math Workspace anchor: h-0feba4629f6efa4d.
Theorem 14.2. For actual Gaussian optical exposures with no dominant modal
rate, convergence of the means gives total variation convergence of the counts. -/
theorem weakModePhotocountLimit_source
    {Ω H ι : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, NormedAddCommGroup (H n)]
    [∀ n, InnerProductSpace ℂ (H n)] [∀ n, CompleteSpace (H n)] [∀ n, Countable (ι n)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (A : (n : ℕ) → Ω n → H n) (hA : ∀ n, ProperHilbertGaussian (μ n) (A n))
    (b : (n : ℕ) → HilbertBasis (ι n) ℂ (H n)) (lam : (n : ℕ) → ι n → ℝ)
    (he : ∀ n i, covariance (μ n) (A n) (b n i) = (lam n i : ℂ) • b n i)
    (η : ℕ → NNReal) (m : NNReal)
    (hMean : Tendsto (fun n => ∑' i : PositiveMode (lam n), (η n : ℝ) * lam n i) atTop (𝓝 (m : ℝ)))
    (hWeak : Tendsto (fun n => sSup (insert 0 (range fun i : PositiveMode (lam n) => (η n : ℝ) * lam n i)))
      atTop (𝓝 (0 : ℝ))) :
    let P (n : ℕ) := hilbertPhotocountLaw (hA n) (η n)
    (∀ n : ℕ, photocountTVDistance (P n) (poissonMeasure m) ≤
      Real.sqrt (∑' i : PositiveMode (lam n), ((η n : ℝ) * lam n i) ^ 2) +
        |(∑' i : PositiveMode (lam n), (η n : ℝ) * lam n i) - (m : ℝ)|) ∧
    Tendsto (fun n => photocountTVDistance (P n) (poissonMeasure m)) atTop (𝓝 0) := by
  let w (n : ℕ) (i : PositiveMode (lam n)) : ℝ := (η n : ℝ) * lam n i
  let M (n : ℕ) : ℝ := ∑' i, w n i
  let L (n : ℕ) : ℝ := sSup (insert 0 (range (w n)))
  let P (n : ℕ) := hilbertPhotocountLaw (hA n) (η n)
  have hNonneg (n : ℕ) (i : PositiveMode (lam n)) : 0 ≤ w n i :=
    mul_nonneg (η n).coe_nonneg i.property.le
  have hSum (n : ℕ) : Summable (w n) := ((eigen_positive_mode_trace (b n) (hA n) (lam n) (he n)).1).mul_left _
  have hBounded (n : ℕ) : BddAbove (insert 0 (range (w n))) := by
    refine ⟨M n, ?_⟩
    rintro _ (hz | ⟨i, rfl⟩)
    · rw [hz]
      exact tsum_nonneg (hNonneg n)
    · exact (hSum n).le_tsum i (fun j _ => hNonneg n j)
  have hL (n : ℕ) (i : PositiveMode (lam n)) : w n i ≤ L n :=
    le_csSup (hBounded n) (mem_insert_of_mem _ (mem_range_self i))
  have hV (n : ℕ) : (∑' i, w n i ^ 2) ≤ L n * M n := by
    have hle (i : PositiveMode (lam n)) : w n i ^ 2 ≤ L n * w n i := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (hL n i) (hNonneg n i)
    have hRight := (hSum n).mul_left (L n)
    have hSq := Summable.of_nonneg_of_le (fun i => sq_nonneg (w n i)) hle hRight
    rw [← tsum_mul_left]
    exact hSq.tsum_le_tsum hle hRight
  have hTV (n : ℕ) : photocountTVDistance (P n) (poissonMeasure m) ≤
      Real.sqrt (∑' i, w n i ^ 2) + |M n - (m : ℝ)| := by
    let ν := (μ n).map (hilbertPhotocountRate (η n) (A n))
    letI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (hilbertPhotocountRate_aeMeasurable (hA n) (η n))
    obtain ⟨hLp, hM, hVariance⟩ := hilbertPhotocount_rate_moments (b n) (hA n) (lam n) (he n) (η n)
    have h := mixedPoisson_TV_le_stddev ν m hLp
    change photocountTVDistance (P n) (poissonMeasure m) ≤ _ at h
    rw [hM, hVariance] at h
    exact h
  refine ⟨hTV, ?_⟩
  have hPos (n : ℕ) : 0 ≤ photocountTVDistance (P n) (poissonMeasure m) := by
    letI := Measure.isProbabilityMeasure_map (hilbertPhotocountRate_aeMeasurable (hA n) (η n))
    exact photocountTVDistance_nonneg (mixedPoissonMeasure ((μ n).map (hilbertPhotocountRate (η n) (A n)))) _
  have hW : Tendsto L atTop (𝓝 0) := hWeak
  have hM : Tendsto M atTop (𝓝 (m : ℝ)) := hMean
  have hLim : Tendsto (fun n => Real.sqrt (L n * M n) + |M n - (m : ℝ)|) atTop (𝓝 0) := by
    simpa using ((hW.mul hM).sqrt.add (hM.sub_const (m : ℝ)).abs)
  exact squeeze_zero hPos (fun n => (hTV n).trans (add_le_add (Real.sqrt_le_sqrt (hV n)) le_rfl)) hLim

end MathLibrary.OpticalCoherence
