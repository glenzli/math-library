import MathLibrary.OpticalCoherence.TwoDetectorIntensityMoments
import Mathlib.Probability.ConditionalProbability

open MeasureTheory ProbabilityTheory Filter Set
open scoped ComplexConjugate ProbabilityTheory Topology

noncomputable section
namespace MathLibrary.OpticalCoherence

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Uniform Lebesgue probability on the rectangular exposure window. -/
def rectangularExposureMeasure (T : ℝ) : Measure ℝ :=
  ProbabilityTheory.cond volume (Icc 0 T)

theorem rectangularExposureMeasure_probability {T : ℝ} (hT : 0 < T) :
    IsProbabilityMeasure (rectangularExposureMeasure T) := by
  unfold rectangularExposureMeasure
  have hmass : volume (Icc 0 T) = ENNReal.ofReal T := by rw [Real.volume_Icc, sub_zero]
  exact cond_isProbabilityMeasure_of_finite
    (by rw [hmass, ENNReal.ofReal_ne_zero_iff]; exact hT)
    (by rw [hmass]; exact ENNReal.ofReal_ne_top)

/-- The actual time-averaged intensity over the window. -/
def rectangularExposureIntensity (T : ℝ) (E : ℝ × Ω → ℂ) (ω : Ω) : ℝ :=
  ∫ t : ℝ, ‖E (t, ω)‖ ^ 2 ∂rectangularExposureMeasure T

omit [MeasurableSpace Ω] in
theorem rectangularExposureIntensity_eq_interval {T : ℝ} (hT : 0 < T)
    (E : ℝ × Ω → ℂ) (ω : Ω) :
    rectangularExposureIntensity T E ω = (1 / T) * ∫ t in (0 : ℝ)..T, ‖E (t, ω)‖ ^ 2 := by
  rw [rectangularExposureIntensity, rectangularExposureMeasure, ProbabilityTheory.cond,
    Real.volume_Icc, sub_zero, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hT.le, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hT.le, one_div, smul_eq_mul]

private theorem exposure_integrable_prod_of_bounded_means {ν : Measure ℝ} [IsFiniteMeasure ν]
    [IsFiniteMeasure μ] {Y : ℝ × Ω → ℝ} (hY : Measurable Y)
    (hYpos : ∀ p, 0 ≤ Y p) (hsections : ∀ t, Integrable (fun ω => Y (t, ω)) μ)
    {M : ℝ} (hbound : ∀ t, ∫ ω, Y (t, ω) ∂μ ≤ M) : Integrable Y (ν.prod μ) := by
  refine (integrable_prod_iff hY.aestronglyMeasurable).mpr
    ⟨Eventually.of_forall hsections, (integrable_const M).mono' ?_ ?_⟩
  · exact hY.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  · filter_upwards [] with t
    simp_rw [Real.norm_of_nonneg (hYpos _)]
    rw [Real.norm_of_nonneg (integral_nonneg (fun ω => hYpos (t, ω)))]
    exact hbound t

private theorem exposure_mean_and_square {ν : Measure ℝ} [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ] {Y : ℝ × Ω → ℝ} (hY : Measurable Y) (hL : MemLp Y 2 (ν.prod μ)) :
    let Q : Ω → ℝ := fun ω => ∫ t : ℝ, Y (t, ω) ∂ν
    MemLp Q 2 μ ∧
      (∫ ω, Q ω ∂μ) = ∫ t : ℝ, ∫ ω, Y (t, ω) ∂μ ∂ν ∧
      (∫ ω, Q ω ^ 2 ∂μ) = ∫ t : ℝ, ∫ s : ℝ, ∫ ω, Y (t, ω) * Y (s, ω) ∂μ ∂ν ∂ν := by
  let Q : Ω → ℝ := fun ω => ∫ t : ℝ, Y (t, ω) ∂ν
  have hQmeas : StronglyMeasurable Q := hY.stronglyMeasurable.integral_prod_left'
  have hYsq : Integrable (fun p => Y p ^ 2) (ν.prod μ) := hL.integrable_sq
  have hJensen : ∀ᵐ ω ∂μ, Q ω ^ 2 ≤ ∫ t : ℝ, Y (t, ω) ^ 2 ∂ν := by
    filter_upwards [hYsq.prod_left_ae] with ω hω
    have hsec : Measurable (fun t : ℝ => Y (t, ω)) :=
      hY.comp (measurable_id.prodMk measurable_const)
    have hsec₂ := (memLp_two_iff_integrable_sq hsec.aestronglyMeasurable).mpr hω
    have hv := variance_nonneg (fun t : ℝ => Y (t, ω)) ν
    rw [variance_eq_sub hsec₂] at hv
    exact sub_nonneg.mp hv
  have hQsq : Integrable (fun ω => Q ω ^ 2) μ := by
    refine hYsq.integral_prod_right.mono' (hQmeas.aestronglyMeasurable.pow 2) ?_
    exact hJensen.mono fun ω hω => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hω
  have hQ₂ := (memLp_two_iff_integrable_sq hQmeas.aestronglyMeasurable).mpr hQsq
  have hY₁ : Integrable Y (ν.prod μ) := hL.integrable (by norm_num)
  refine ⟨hQ₂, (integral_integral_swap (f := fun t ω => Y (t, ω)) hY₁).symm, ?_⟩
  have hYQ : Integrable (fun p => Y p * Q p.2) (ν.prod μ) :=
    hL.integrable_mul (hQ₂.comp_snd ν)
  have hpair (t : ℝ) (ht : MemLp (fun ω => Y (t, ω)) 2 μ) :
      Integrable (fun p : ℝ × Ω => Y (t, p.2) * Y p) (ν.prod μ) :=
    (ht.comp_snd ν).integrable_mul hL
  calc
    _ = ∫ ω, ∫ t : ℝ, Y (t, ω) * Q ω ∂ν ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun ω => (pow_two (Q ω)).trans (integral_mul_const (Q ω) _).symm
    _ = ∫ t : ℝ, ∫ ω, Y (t, ω) * Q ω ∂μ ∂ν := (integral_integral_swap (f := fun t ω => Y (t, ω) * Q ω) hYQ).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hYsq.prod_right_ae] with t ht
      have hsec : Measurable (fun ω => Y (t, ω)) :=
        hY.comp (measurable_const.prodMk measurable_id)
      have h₂ := (memLp_two_iff_integrable_sq hsec.aestronglyMeasurable).mpr ht
      calc
        _ = ∫ ω, ∫ s : ℝ, Y (t, ω) * Y (s, ω) ∂ν ∂μ := by
          apply integral_congr_ae
          exact Eventually.of_forall fun ω => (integral_const_mul (Y (t, ω)) _).symm
        _ = _ := (integral_integral_swap (f := fun s ω => Y (t, ω) * Y (s, ω)) (hpair t h₂)).symm

private theorem gaussianExposure_stationaryDegree_measurable {E : ℝ × Ω → ℂ}
    (hE : Measurable E) {I : ℝ} (hI : 0 < I) {g : ℝ → ℂ}
    (hK : ∀ s t, cross μ (fun ω => E (s, ω)) (fun ω => E (t, ω)) = (I : ℂ) * g (t - s)) :
    [IsProbabilityMeasure μ] → Measurable g := by
  intro
  let U : ℝ × Ω → ℂ := fun p => conj (E (0, p.2)) * E p
  have hU : Measurable U :=
    (Complex.continuous_conj.measurable.comp (hE.comp (measurable_const.prodMk measurable_snd))).mul hE
  have h : g = fun t => (∫ ω, U (t, ω) ∂μ) / (I : ℂ) := by
    funext t
    change g t = cross μ (fun ω => E (0, ω)) (fun ω => E (t, ω)) / (I : ℂ)
    rw [hK, sub_zero]
    exact ((div_eq_iff (Complex.ofReal_ne_zero.mpr hI.ne')).mpr (mul_comm _ _)).symm
  rw [h]
  exact hU.stronglyMeasurable.integral_prod_right'.measurable.div_const _

private theorem gaussianExposure_degree_norm_le {E : ℝ × Ω → ℂ}
    (hGauss : ∀ s t, HasGaussianLaw (fun ω => (E (s, ω), E (t, ω))) μ)
    {I : ℝ} (hI : 0 < I) {g : ℝ → ℂ}
    (hpow : ∀ t, intensity μ (fun ω => E (t, ω)) = I)
    (hK : ∀ s t, cross μ (fun ω => E (s, ω)) (fun ω => E (t, ω)) = (I : ℂ) * g (t - s))
    (t : ℝ) : ‖g t‖ ≤ 1 := by
  have hx (r : ℝ) : HasGaussianLaw (fun ω => E (r, ω)) μ :=
    (hGauss r r).map (ContinuousLinearMap.fst ℝ ℂ ℂ)
  have h := coherence_bound (hx 0).memLp_two (hx t).memLp_two
  rw [hK, sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hI, hpow, hpow,
    ← pow_two] at h
  have hle := (sq_le_sq₀ (mul_nonneg hI.le (norm_nonneg (g t))) hI.le).mp h
  by_contra! hn
  nlinarith only [hle, mul_pos hI (sub_pos.mpr hn)]

private theorem boundedCorrelation_integrable {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {g : ℝ → ℂ} (hg : Measurable g) (hbounded : ∀ τ, ‖g τ‖ ≤ 1) (t : ℝ) :
    Integrable (fun s => ‖g (s - t)‖ ^ 2) ν :=
  (integrable_const (1 : ℝ)).mono'
    (((hg.comp (measurable_id.sub measurable_const)).norm.pow_const 2).aestronglyMeasurable)
    (Eventually.of_forall fun s => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [hbounded (s - t), norm_nonneg (g (s - t))])

private theorem rectangularGaussianExposure_probability_average [IsProbabilityMeasure μ]
    {E : ℝ × Ω → ℂ} (hE : Measurable E)
    (hG : ∀ s t, HasGaussianLaw (fun ω => (E (s, ω), E (t, ω))) μ)
    (h₀ : ∀ t, ∫ ω, E (t, ω) ∂μ = 0)
    (hJ : ∀ s t, opticalPseudoCorrelation μ (fun ω => E (s, ω)) (fun ω => E (t, ω)) = 0)
    {I T : ℝ} (hI : 0 < I) (hT : 0 < T)
    (hpow : ∀ t, intensity μ (fun ω => E (t, ω)) = I) {g : ℝ → ℂ}
    (hK : ∀ s t, cross μ (fun ω => E (s, ω)) (fun ω => E (t, ω)) = (I : ℂ) * g (t - s)) :
    MemLp (rectangularExposureIntensity T E) 2 μ ∧
      (∫ ω, rectangularExposureIntensity T E ω ∂μ) = I ∧
      Var[rectangularExposureIntensity T E; μ] / I ^ 2 =
        ∫ t : ℝ, ∫ s : ℝ, ‖g (s - t)‖ ^ 2 ∂rectangularExposureMeasure T ∂rectangularExposureMeasure T := by
  let ν := rectangularExposureMeasure T
  letI : IsProbabilityMeasure ν := rectangularExposureMeasure_probability hT
  let Y : ℝ × Ω → ℝ := fun p => ‖E p‖ ^ 2
  let Q : Ω → ℝ := rectangularExposureIntensity T E
  have hY : Measurable Y := hE.norm.pow_const 2
  have hZ (t : ℝ) : HasGaussianLaw (fun ω => E (t, ω)) μ :=
    (hG t t).map (ContinuousLinearMap.fst ℝ ℂ ℂ)
  have hY₂ (t : ℝ) : MemLp (fun ω => Y (t, ω)) 2 μ := gaussianInstantaneousIntensity_memLp (hZ t)
  have hm (t : ℝ) : ∫ ω, Y (t, ω) ∂μ = I := hpow t
  have hs (t : ℝ) : ∫ ω, Y (t, ω) ^ 2 ∂μ = 2 * I ^ 2 := by
    have hv := properGaussianIntensity_variance (hZ t) (h₀ t) (hJ t t)
    change Var[fun ω => Y (t, ω); μ] = intensity μ (fun ω => E (t, ω)) ^ 2 at hv
    rw [variance_eq_sub (hY₂ t), hpow t] at hv
    change (∫ ω, Y (t, ω) ^ 2 ∂μ) - (∫ ω, Y (t, ω) ∂μ) ^ 2 = I ^ 2 at hv
    rw [hm t] at hv
    linarith
  have hYY : Integrable (fun p => Y p ^ 2) (ν.prod μ) :=
    exposure_integrable_prod_of_bounded_means (hY.pow_const 2) (fun p => sq_nonneg (Y p))
      (fun t => (hY₂ t).integrable_sq) (fun t => (hs t).le)
  have hYL := (memLp_two_iff_integrable_sq hY.aestronglyMeasurable).mpr hYY
  obtain ⟨hQ₂, hQm, hQs⟩ := exposure_mean_and_square hY hYL
  have hMean : ∫ ω, Q ω ∂μ = I := by
    calc
      _ = ∫ t : ℝ, ∫ ω, Y (t, ω) ∂μ ∂ν := hQm
      _ = _ := by simp [hm]

  have hF (t s : ℝ) : (∫ ω, Y (t, ω) * Y (s, ω) ∂μ) =
      I ^ 2 + I ^ 2 * ‖g (s - t)‖ ^ 2 := by
    have hc := centeredComplexGaussian_intensity_covariance (hG t s) (h₀ t) (h₀ s)
    change cov[(fun ω => Y (t, ω)), (fun ω => Y (s, ω)); μ] = _ at hc
    rw [covariance_eq_sub (hY₂ t) (hY₂ s), hJ t s, hK t s, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hI] at hc
    change (∫ ω, Y (t, ω) * Y (s, ω) ∂μ) - (∫ ω, Y (t, ω) ∂μ) *
        (∫ ω, Y (s, ω) ∂μ) = _ at hc
    rw [hm t, hm s] at hc
    simp only [mul_pow, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] at hc
    nlinarith only [hc]
  have hg := gaussianExposure_stationaryDegree_measurable hE hI hK
  have hb := gaussianExposure_degree_norm_le hG hI hpow hK
  let K (t : ℝ) : ℝ := ∫ s : ℝ, ‖g (s - t)‖ ^ 2 ∂ν
  have hKM : StronglyMeasurable K :=
    (((hg.comp (measurable_snd.sub measurable_fst)).norm.pow_const 2).stronglyMeasurable :
      StronglyMeasurable (fun p : ℝ × ℝ => ‖g (p.2 - p.1)‖ ^ 2)).integral_prod_right'
  have hKint : Integrable K ν := by
    refine (integrable_const (1 : ℝ)).mono' hKM.aestronglyMeasurable ?_
    filter_upwards [] with t
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    calc
      _ ≤ ∫ s : ℝ, (1 : ℝ) ∂ν :=
        integral_mono (boundedCorrelation_integrable hg hb t) (integrable_const 1) fun s => by
          nlinarith [hb (s - t), norm_nonneg (g (s - t))]
      _ = _ := by simp
  have hQSquare : (∫ ω, Q ω ^ 2 ∂μ) = I ^ 2 + I ^ 2 * ∫ t : ℝ, K t ∂ν := by
    calc
      _ = ∫ t : ℝ, ∫ s : ℝ, ∫ ω, Y (t, ω) * Y (s, ω) ∂μ ∂ν ∂ν := hQs
      _ = ∫ t : ℝ, (I ^ 2 + I ^ 2 * K t) ∂ν := by
        apply integral_congr_ae
        filter_upwards [] with t
        simp_rw [hF]
        calc
          _ = (∫ s : ℝ, I ^ 2 ∂ν) + ∫ s : ℝ, I ^ 2 * ‖g (s - t)‖ ^ 2 ∂ν :=
            integral_add (integrable_const _) ((boundedCorrelation_integrable hg hb t).const_mul _)
          _ = _ := by
            rw [integral_const_mul]
            simp [K]
      _ = _ := by
        rw [integral_add (integrable_const _) (hKint.const_mul _), integral_const_mul]
        simp
  change MemLp Q 2 μ at hQ₂
  refine ⟨hQ₂, hMean, ?_⟩
  change Var[Q; μ] / I ^ 2 = ∫ t : ℝ, K t ∂ν
  rw [variance_eq_sub hQ₂, hMean]
  change ((∫ ω, Q ω ^ 2 ∂μ) - I ^ 2) / I ^ 2 = _
  rw [hQSquare]
  apply (div_eq_iff (pow_ne_zero 2 hI.ne')).mpr
  ring

private theorem exposure_window_overlap_mass (T τ : ℝ) :
    (volume : Measure ℝ).real (Icc 0 T ∩ Icc (-τ) (T - τ)) = max (T - |τ|) 0 := by
  have hlen : min T (T - τ) - max 0 (-τ) = T - |τ| := by
    rcases le_total 0 τ with hτ | hτ
    · rw [abs_of_nonneg hτ, min_eq_right (by linarith), max_eq_left (by linarith), sub_zero]
    · rw [abs_of_nonpos hτ, min_eq_left (by linarith), max_eq_right (by linarith)]
  rw [Measure.real, Icc_inter_Icc, Real.volume_Icc]
  change (ENNReal.ofReal (min T (T - τ) - max 0 (-τ))).toReal = _
  rw [hlen, ENNReal.toReal_ofReal']

private theorem exposure_window_difference_raw {T : ℝ} {f : ℝ → ℝ}
    (hf : Measurable f) (hn : ∀ u, 0 ≤ f u) (hb : ∀ u, f u ≤ 1) :
    (∫ t : ℝ in Icc 0 T, ∫ s : ℝ in Icc 0 T, f (s - t)) =
      ∫ τ : ℝ, max (T - |τ|) 0 * f τ := by
  let J := Icc (0 : ℝ) T
  let D : Set (ℝ × ℝ) := {p | p.1 ∈ J ∧ p.2 + p.1 ∈ J}
  let G : ℝ × ℝ → ℝ := D.indicator (fun p => f p.2)
  have hJ : MeasurableSet J := measurableSet_Icc
  have hD : MeasurableSet D :=
    (hJ.preimage measurable_fst).inter (hJ.preimage (measurable_snd.add measurable_fst))
  have hSub : D ⊆ J ×ˢ Icc (-T) T := by
    rintro ⟨t, τ⟩ ⟨ht, hτt⟩
    have ht₁ := ht.1
    have ht₂ := ht.2
    have hτt₁ := hτt.1
    have hτt₂ := hτt.2
    exact ⟨ht, ⟨by linarith, by linarith⟩⟩
  let vol : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume
  have hRect : vol (J ×ˢ Icc (-T) T) ≠ ⊤ := by
    change ((volume : Measure ℝ).prod volume) (J ×ˢ Icc (-T) T) ≠ ⊤
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top (by simp [J, Real.volume_Icc]) (by simp [Real.volume_Icc])
  have hFin : vol D ≠ ⊤ := ne_top_of_le_ne_top hRect (measure_mono hSub)
  have h1 : Integrable (D.indicator fun _ => (1 : ℝ)) vol :=
    (integrableOn_const (C := (1 : ℝ)) hFin).integrable_indicator hD
  have hG : Integrable G vol := by
    refine h1.mono' ((hf.comp measurable_snd).indicator hD).aestronglyMeasurable ?_
    filter_upwards [] with p
    by_cases hp : p ∈ D <;> simp [G, hp, Real.norm_of_nonneg (hn _), hb]
  have hrow (t : ℝ) :
      (J.indicator (fun t => ∫ s : ℝ in J, f (s - t))) t = ∫ τ : ℝ, G (t, τ) := by
    by_cases ht : t ∈ J
    · rw [indicator_of_mem ht, ← integral_indicator hJ]
      calc
        _ = ∫ τ : ℝ, J.indicator (fun s => f (s - t)) (τ + t) :=
          (integral_add_right_eq_self (J.indicator (fun s => f (s - t))) t).symm
        _ = _ := by
          congr with τ
          simp only [G, D, mem_setOf_eq, ht, true_and, indicator_apply, add_sub_cancel_right]
    · rw [indicator_of_notMem ht]
      simp only [G, D, mem_setOf_eq, ht, false_and, indicator_of_notMem, not_false_eq_true, integral_zero]
  have hcol (τ : ℝ) :
      (∫ t : ℝ, G (t, τ)) = max (T - |τ|) 0 * f τ := by
    let Jτ := J ∩ Icc (-τ) (T - τ)
    have hJτ : MeasurableSet Jτ := hJ.inter measurableSet_Icc
    have hpoint (t : ℝ) : G (t, τ) = Jτ.indicator (fun _ => f τ) t := by
      have h : t + τ ∈ Icc 0 T ↔ t ∈ Icc (-τ) (T - τ) := by
        simp only [mem_Icc]
        constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩
      simp only [G, D, Jτ, indicator_apply, mem_setOf_eq, mem_inter_iff]
      have h' : τ + t ∈ J ↔ t ∈ Icc (-τ) (T - τ) := by simpa only [add_comm τ t] using h
      simp only [h']
    simp_rw [hpoint]
    rw [integral_indicator_const _ hJτ, smul_eq_mul]
    exact congrArg (fun u : ℝ => u * f τ) (exposure_window_overlap_mass T τ)
  calc
    _ = ∫ t : ℝ, J.indicator (fun t => ∫ s : ℝ in J, f (s - t)) t := (integral_indicator hJ).symm
    _ = ∫ t : ℝ, ∫ τ : ℝ, G (t, τ) := integral_congr_ae (Eventually.of_forall hrow)
    _ = ∫ τ : ℝ, ∫ t : ℝ, G (t, τ) := integral_integral_swap (f := fun t τ => G (t, τ)) hG
    _ = _ := integral_congr_ae (Eventually.of_forall hcol)

private theorem exposure_triangle_even {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : Measurable f) (hn : ∀ u, 0 ≤ f u) (hb : ∀ u, f u ≤ 1) (he : Function.Even f) :
    (∫ τ : ℝ, max (T - |τ|) 0 * f τ) = 2 * ∫ τ in (0 : ℝ)..T, (T - τ) * f τ := by
  let g := fun τ : ℝ => (T - |τ|) * f τ
  have hpoint (τ : ℝ) : max (T - |τ|) 0 * f τ = (Icc (-T) T).indicator g τ := by
    by_cases h : |τ| ≤ T
    · have hp : τ ∈ Icc (-T) T := abs_le.mp h
      simp [indicator_of_mem hp, g, max_eq_left (sub_nonneg.mpr h)]
    · have hp : τ ∉ Icc (-T) T := mt abs_le.mpr h
      simp [indicator_of_notMem hp, max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]
  have hInt : IntegrableOn g (Icc (-T) T) := by
    refine (integrableOn_const (C := T) (by simp [Real.volume_Icc]) :
      IntegrableOn (fun _ : ℝ => T) (Icc (-T) T)).mono'
        ((measurable_const.sub measurable_abs).mul hf).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    have hpos : 0 ≤ T - |τ| := sub_nonneg.mpr (abs_le.mpr hτ)
    rw [Real.norm_of_nonneg (mul_nonneg hpos (hn τ))]
    exact (mul_le_of_le_one_right hpos (hb τ)).trans (sub_le_self _ (abs_nonneg _))
  have hL : IntervalIntegrable g volume (-T) 0 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (neg_nonpos.mpr hT.le)).mpr
      (hInt.mono_set fun u hu => ⟨hu.1.le, hu.2.trans hT.le⟩)
  have hR : IntervalIntegrable g volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr
      (hInt.mono_set fun u hu => ⟨(neg_nonpos.mpr hT.le).trans hu.1.le, hu.2⟩)
  have hneg : (∫ τ in (-T)..(0 : ℝ), g τ) = ∫ τ in (0 : ℝ)..T, g τ := by
    have h := intervalIntegral.integral_comp_neg (f := g) (a := 0) (b := T)
    have hh (τ : ℝ) : f (-τ) = f τ := he τ
    simpa only [g, abs_neg, hh, neg_zero] using h.symm
  have hright : (∫ τ in (0 : ℝ)..T, g τ) = ∫ τ in (0 : ℝ)..T, (T - τ) * f τ := by
    apply intervalIntegral.integral_congr
    intro τ hτ
    rw [uIcc_of_le hT.le] at hτ
    simp only [g, abs_of_nonneg hτ.1]
  simp_rw [hpoint]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -T ≤ T),
    ← intervalIntegral.integral_add_adjacent_intervals hL hR, hneg, hright]
  ring

private theorem exposure_window_triangle {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : Measurable f) (hn : ∀ u, 0 ≤ f u) (hb : ∀ u, f u ≤ 1) (he : Function.Even f) :
    (∫ t : ℝ, ∫ s : ℝ, f (s - t) ∂rectangularExposureMeasure T ∂rectangularExposureMeasure T) =
      2 / T ^ 2 * ∫ τ in (0 : ℝ)..T, (T - τ) * f τ := by
  have hmass : volume (Icc 0 T) = ENNReal.ofReal T := by rw [Real.volume_Icc, sub_zero]
  simp only [rectangularExposureMeasure, ProbabilityTheory.cond, hmass, integral_smul_measure,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal hT.le, smul_eq_mul, integral_const_mul]
  rw [exposure_window_difference_raw hf hn hb, exposure_triangle_even hT hf hn hb he]
  ring

private theorem gaussianExposure_degree_at_zero {E : ℝ × Ω → ℂ} {I : ℝ} (hI : 0 < I)
    {g : ℝ → ℂ} (hpow : ∀ t, intensity μ (fun ω => E (t, ω)) = I)
    (hK : ∀ s t, cross μ (fun ω => E (s, ω)) (fun ω => E (t, ω)) = (I : ℂ) * g (t - s)) :
    g 0 = 1 := by
  have h := hK 0 0
  rw [sub_self, cross_self, hpow 0] at h
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hI.ne')
    (h.symm.trans (mul_one (I : ℂ)).symm)

private theorem gaussianExposure_degree_conjugate {E : ℝ × Ω → ℂ} {I : ℝ} (hI : 0 < I)
    {g : ℝ → ℂ}
    (hK : ∀ s t, cross μ (fun ω => E (s, ω)) (fun ω => E (t, ω)) = (I : ℂ) * g (t - s))
    (τ : ℝ) : g (-τ) = conj (g τ) := by
  have hswap : cross μ (fun ω => E (0, ω)) (fun ω => E (-τ, ω)) =
      conj (cross μ (fun ω => E (-τ, ω)) (fun ω => E (0, ω))) := by
    calc
      _ = ∫ ω, conj (conj (E (-τ, ω)) * E (0, ω)) ∂μ := by
        simp only [cross, map_mul, starRingEnd_self_apply, mul_comm]
      _ = _ := integral_conj
  rw [hK, hK, sub_zero, zero_sub, neg_neg, map_mul, Complex.conj_ofReal] at hswap
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hI.ne') hswap

/-- Math Workspace anchor: h-8328aa22966cd426. Actual Gaussian exposure with rectangular-window weighting. -/
theorem rectangularGaussianExposure_variance [IsProbabilityMeasure μ]
    {E : ℝ × Ω → ℂ} (hE : Measurable E)
    (hG : ∀ s t, HasGaussianLaw (fun ω => (E (s, ω), E (t, ω))) μ)
    (h₀ : ∀ t, ∫ ω, E (t, ω) ∂μ = 0)
    (hJ : ∀ s t, opticalPseudoCorrelation μ (fun ω => E (s, ω)) (fun ω => E (t, ω)) = 0)
    {I T : ℝ} (hI : 0 < I) (hT : 0 < T)
    (hpow : ∀ t, intensity μ (fun ω => E (t, ω)) = I) {g : ℝ → ℂ}
    (hK : ∀ s t, cross μ (fun ω => E (s, ω)) (fun ω => E (t, ω)) = (I : ℂ) * g (t - s)) :
    MemLp (rectangularExposureIntensity T E) 2 μ ∧
      (∫ ω, rectangularExposureIntensity T E ω ∂μ) = I ∧
      Var[rectangularExposureIntensity T E; μ] / I ^ 2 =
        (2 / T ^ 2) * ∫ τ in (0 : ℝ)..T, (T - τ) * ‖g τ‖ ^ 2 := by
  have ⟨hL, hm, hv⟩ := rectangularGaussianExposure_probability_average hE hG h₀ hJ hI hT hpow hK
  refine ⟨hL, hm, hv.trans ?_⟩
  apply exposure_window_triangle hT (f := fun τ => ‖g τ‖ ^ 2)
  · exact (gaussianExposure_stationaryDegree_measurable hE hI hK).norm.pow_const 2
  · exact fun _ => sq_nonneg _
  · intro τ
    have hb := gaussianExposure_degree_norm_le hG hI hpow hK τ
    nlinarith [norm_nonneg (g τ)]
  · intro τ
    change ‖g (-τ)‖ ^ 2 = ‖g τ‖ ^ 2
    rw [gaussianExposure_degree_conjugate hI hK, Complex.norm_conj]


private theorem exposure_triangle_scale {T : ℝ} (hT : 0 < T) (f : ℝ → ℝ) :
    (2 / T ^ 2) * (∫ u in (0 : ℝ)..T, (T - u) * f u) =
      2 * ∫ u in (0 : ℝ)..1, (1 - u) * f (T * u) := by
  have h := intervalIntegral.integral_comp_mul_left
    (f := fun u : ℝ => (T - u) * f u) (a := 0) (b := 1) hT.ne'
  simp only [mul_zero, mul_one, smul_eq_mul] at h
  have he (u : ℝ) : (T - T * u) * f (T * u) = T * ((1 - u) * f (T * u)) := by ring
  simp_rw [he] at h
  rw [intervalIntegral.integral_const_mul] at h
  have hq : (∫ u in (0 : ℝ)..1, (1 - u) * f (T * u)) =
      (∫ u in (0 : ℝ)..T, (T - u) * f u) / T ^ 2 := by
    apply (eq_div_iff (pow_ne_zero 2 hT.ne')).mpr
    calc
      _ = T * (T * ∫ u in (0 : ℝ)..1, (1 - u) * f (T * u)) := by ring
      _ = T * (T⁻¹ * ∫ u in (0 : ℝ)..T, (T - u) * f u) := congrArg (T * ·) h
      _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul]
  rw [hq]
  ring

private theorem exposure_triangle_short {f : ℝ → ℝ} (hf : Measurable f) (hcont : ContinuousAt f 0)
    (h₀ : f 0 = 1) (hn : ∀ t, 0 ≤ f t) (hb : ∀ t, f t ≤ 1) :
    Tendsto (fun T : ℝ => (2 / T ^ 2) * ∫ t in (0 : ℝ)..T, (T - t) * f t)
      (𝓝[Set.Ioi 0] 0) (𝓝 1) := by
  let ρ := (volume : Measure ℝ).restrict (Ioc 0 1)
  let H (T u : ℝ) := (1 - u) * f (T * u)
  have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) ρ := integrableOn_const (by simp [Real.volume_Ioc])
  have ht : Tendsto (fun T : ℝ => ∫ u : ℝ, H T u ∂ρ)
      (𝓝[Set.Ioi 0] 0) (𝓝 (∫ u : ℝ, (1 - u) ∂ρ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) ?_ ?_ h1 ?_
    · refine Eventually.of_forall fun T => ?_
      exact ((measurable_const.sub measurable_id).mul
        (hf.comp (measurable_const.mul measurable_id))).aestronglyMeasurable
    · refine Eventually.of_forall fun T => ?_
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc 0 1) measurableSet_Ioc] with u hu
      have hlo : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
      have hhi : 1 - u ≤ 1 := sub_le_self _ hu.1.le
      change ‖(1 - u) * f (T * u)‖ ≤ 1
      rw [Real.norm_of_nonneg (mul_nonneg hlo (hn _))]
      exact (mul_le_of_le_one_right hlo (hb _)).trans hhi
    · filter_upwards [] with u
      have hTowards : Tendsto (fun T : ℝ => T * u) (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
        have hcontU : Continuous (fun T : ℝ => T * u) := continuous_id.mul continuous_const
        simpa using (hcontU.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      have hc : Tendsto (fun _ : ℝ => 1 - u) (𝓝[Set.Ioi 0] 0) (𝓝 (1 - u)) := tendsto_const_nhds
      simpa only [H, h₀, mul_one] using hc.mul (hcont.tendsto.comp hTowards)
  have hv : (∫ u : ℝ, (1 - u) ∂ρ) = 1 / 2 := by
    change (∫ u : ℝ in Ioc 0 1, (1 - u)) = 1 / 2
    rw [← intervalIntegral.integral_of_le zero_le_one]
    calc
      _ = (∫ u in (0 : ℝ)..1, (1 : ℝ)) - ∫ u in (0 : ℝ)..1, u :=
        intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
          (continuous_id.intervalIntegrable _ _)
      _ = _ := by rw [intervalIntegral.integral_const, integral_id]; norm_num
  have hscaled : Tendsto (fun T : ℝ => 2 * ∫ u : ℝ, H T u ∂ρ) (𝓝[Set.Ioi 0] 0) (𝓝 1) := by
    rw [hv] at ht
    simpa using ht.const_mul 2
  refine hscaled.congr' ?_
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with T hT
  rw [exposure_triangle_scale hT f]
  rw [intervalIntegral.integral_of_le zero_le_one]

private theorem exposure_triangle_rescale_long {T : ℝ} (hT : 0 < T) (f : ℝ → ℝ) :
    T * ((2 / T ^ 2) * ∫ τ in (0 : ℝ)..T, (T - τ) * f τ) =
      2 * ∫ τ : ℝ in Ici 0, max (1 - τ / T) 0 * f τ := by
  let ρ := (volume : Measure ℝ).restrict (Ici 0)
  have he : (∫ τ : ℝ, max (1 - τ / T) 0 * f τ ∂ρ) =
      (∫ τ in (0 : ℝ)..T, (T - τ) * f τ) / T := by
    calc
      _ = ∫ τ : ℝ, (Icc 0 T).indicator (fun u => ((T - u) * f u) / T) τ ∂ρ := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ici 0) measurableSet_Ici] with u hu
        by_cases hut : u ≤ T
        · rw [indicator_of_mem (show u ∈ Icc 0 T from ⟨hu, hut⟩),
            max_eq_left (sub_nonneg.mpr ((div_le_iff₀ hT).mpr (by simpa using hut)))]
          field_simp
        · rw [indicator_of_notMem (fun hm => hut hm.2),
            max_eq_right (sub_nonpos.mpr ((le_div_iff₀ hT).mpr (by simpa using (le_of_not_ge hut)))),
            zero_mul]
      _ = ∫ τ : ℝ in Icc 0 T, ((T - τ) * f τ) / T := by
        rw [integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc]
        have hset : Icc (0 : ℝ) T ∩ Ici 0 = Icc 0 T := inter_eq_left.mpr (fun a ha => ha.1)
        rw [hset]
      _ = _ := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT.le]
        simp only [div_eq_mul_inv, intervalIntegral.integral_mul_const]
  rw [he]
  field_simp

private theorem exposure_triangle_long {f : ℝ → ℝ} (hf : Measurable f) (hn : ∀ τ, 0 ≤ f τ)
    (hIntegrable : IntegrableOn f (Ici 0)) :
    Tendsto (fun T : ℝ => T * ((2 / T ^ 2) * ∫ τ in (0 : ℝ)..T, (T - τ) * f τ))
      atTop (𝓝 (2 * ∫ τ : ℝ in Ici 0, f τ)) := by
  let ρ := (volume : Measure ℝ).restrict (Ici 0)
  let H (T τ : ℝ) := max (1 - τ / T) 0 * f τ
  have ht : Tendsto (fun T : ℝ => ∫ τ : ℝ, H T τ ∂ρ) atTop (𝓝 (∫ τ : ℝ, f τ ∂ρ)) := by
    refine tendsto_integral_filter_of_dominated_convergence f ?_ ?_ hIntegrable ?_
    · refine Eventually.of_forall fun T => ?_
      have hmeas : Measurable (H T) :=
        ((measurable_const.sub (measurable_id.div_const T)).max measurable_const).mul hf
      exact hmeas.aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ici 0) measurableSet_Ici] with τ hτ
      change ‖max (1 - τ / T) 0 * f τ‖ ≤ f τ
      rw [Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (hn τ))]
      exact mul_le_of_le_one_left (hn τ) (max_le (sub_le_self _ (div_nonneg hτ hT.le)) zero_le_one)
    · filter_upwards [] with τ
      have hdiv : Tendsto (fun T : ℝ => τ / T) atTop (𝓝 0) := by
        simpa only [div_eq_mul_inv, mul_zero] using (tendsto_inv_atTop_zero.const_mul τ)
      have hc₁ : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
      have hc₀ : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
      have hcf : Tendsto (fun _ : ℝ => f τ) atTop (𝓝 (f τ)) := tendsto_const_nhds
      simpa only [H, sub_zero, max_eq_left zero_le_one, one_mul] using
        ((hc₁.sub hdiv).max hc₀).mul hcf
  refine (ht.const_mul 2).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  exact (exposure_triangle_rescale_long hT f).symm

/-- Math Workspace anchor: h-8328aa22966cd426. Short exposures tend to the instantaneous relative variance. -/
theorem rectangularGaussianExposure_short [IsProbabilityMeasure μ]
    {E : ℝ × Ω → ℂ} (hE : Measurable E)
    (hG : ∀ s t, HasGaussianLaw (fun ω => (E (s, ω), E (t, ω))) μ)
    (h₀ : ∀ t, ∫ ω, E (t, ω) ∂μ = 0)
    (hJ : ∀ s t, opticalPseudoCorrelation μ (fun ω => E (s, ω)) (fun ω => E (t, ω)) = 0)
    {I : ℝ} (hI : 0 < I) (hpow : ∀ t, intensity μ (fun ω => E (t, ω)) = I) {g : ℝ → ℂ}
    (hK : ∀ s t, cross μ (fun ω => E (s, ω)) (fun ω => E (t, ω)) = (I : ℂ) * g (t - s))
    (hcont : ContinuousAt g 0) :
    Tendsto (fun T : ℝ => Var[rectangularExposureIntensity T E; μ] / I ^ 2)
      (𝓝[Set.Ioi 0] 0) (𝓝 1) := by
  have hg := gaussianExposure_stationaryDegree_measurable hE hI hK
  have hb := gaussianExposure_degree_norm_le hG hI hpow hK
  have hg₀ := gaussianExposure_degree_at_zero hI hpow hK
  have ht := exposure_triangle_short (f := fun τ => ‖g τ‖ ^ 2) (hg.norm.pow_const 2)
    (hcont.norm.pow 2) (by change ‖g 0‖ ^ 2 = 1; rw [hg₀, norm_one, one_pow]) (fun _ => sq_nonneg _)
    (fun τ => by nlinarith [hb τ, norm_nonneg (g τ)])
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with T hT
  exact (rectangularGaussianExposure_variance hE hG h₀ hJ hI hT hpow hK).2.2.symm

/-- Math Workspace anchor: h-8328aa22966cd426. The long-exposure limit under integrable squared coherence. -/
theorem rectangularGaussianExposure_long [IsProbabilityMeasure μ]
    {E : ℝ × Ω → ℂ} (hE : Measurable E)
    (hG : ∀ s t, HasGaussianLaw (fun ω => (E (s, ω), E (t, ω))) μ)
    (h₀ : ∀ t, ∫ ω, E (t, ω) ∂μ = 0)
    (hJ : ∀ s t, opticalPseudoCorrelation μ (fun ω => E (s, ω)) (fun ω => E (t, ω)) = 0)
    {I : ℝ} (hI : 0 < I) (hpow : ∀ t, intensity μ (fun ω => E (t, ω)) = I) {g : ℝ → ℂ}
    (hK : ∀ s t, cross μ (fun ω => E (s, ω)) (fun ω => E (t, ω)) = (I : ℂ) * g (t - s))
    (hint : IntegrableOn (fun τ : ℝ => ‖g τ‖ ^ 2) (Ici 0)) :
    Tendsto (fun T : ℝ => T * (Var[rectangularExposureIntensity T E; μ] / I ^ 2))
      atTop (𝓝 (2 * ∫ τ : ℝ in Ici 0, ‖g τ‖ ^ 2)) := by
  have hg := gaussianExposure_stationaryDegree_measurable hE hI hK
  have ht := exposure_triangle_long (hg.norm.pow_const 2) (fun _ => sq_nonneg _) hint
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  exact congrArg (T * ·) (rectangularGaussianExposure_variance hE hG h₀ hJ hI hT hpow hK).2.2.symm

end MathLibrary.OpticalCoherence
