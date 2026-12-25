import MathLibrary.Probability.ContinuousDistributions.DensityCDF

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace MathLibrary.Probability.ContinuousDistributions

noncomputable section

open Classical

/-- The mixed law has two endpoint atoms and one half of the uniform density on the interior. -/
def endpointAtomMixture : Measure ℝ :=
  ENNReal.ofReal (1/4 : ℝ) • Measure.dirac 0 + ENNReal.ofReal (1/2 : ℝ) • volume.restrict (Ioo 0 1) +
    ENNReal.ofReal (1/4 : ℝ) • Measure.dirac 1

instance endpointAtomMixture_probability : IsProbabilityMeasure endpointAtomMixture := by
  constructor
  simp only [endpointAtomMixture, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ,
    Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private theorem endpointAtomMixture_event {A : Set ℝ} (hA : MeasurableSet A) :
    endpointAtomMixture.real A = (1/4) * (if (0 : ℝ) ∈ A then 1 else 0) +
      (1/2) * (volume : Measure ℝ).real (A ∩ Ioo 0 1) + (1/4) * (if (1 : ℝ) ∈ A then 1 else 0) := by
  have hAtom (t : ℝ) : (ENNReal.ofReal (1/4 : ℝ) • Measure.dirac t) A ≠ ∞ := by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hPart : (ENNReal.ofReal (1/2 : ℝ) • (volume : Measure ℝ).restrict (Ioo 0 1)) A ≠ ∞ := by
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hA]
    apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    have hf : (volume : Measure ℝ) (Ioo 0 1) < ∞ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
    exact ((measure_mono inter_subset_right).trans_lt hf).ne
  have hSum : (ENNReal.ofReal (1/4 : ℝ) • Measure.dirac 0 +
      ENNReal.ofReal (1/2 : ℝ) • (volume : Measure ℝ).restrict (Ioo 0 1) : Measure ℝ) A ≠ ∞ := by
    rw [Measure.add_apply]
    exact ENNReal.add_ne_top.mpr ⟨hAtom 0,hPart⟩
  rw [endpointAtomMixture, measureReal_add_apply hSum (hAtom 1), measureReal_add_apply (hAtom 0) hPart]
  simp only [measureReal_def, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by norm_num : 0 ≤ (1/4 : ℝ)), ENNReal.toReal_ofReal (by norm_num : 0 ≤ (1/2 : ℝ)),
    Measure.dirac_apply' _ hA, Measure.restrict_apply hA, Set.indicator_apply, Pi.one_apply]
  split_ifs <;> norm_num

/-- This CDF has the precise two jumps and the interior slope from the exercise. -/
theorem endpointAtomMixture_cdf (t : ℝ) :
    cdf endpointAtomMixture t = if t < 0 then 0 else if t < 1 then 1/4 + t/2 else 1 := by
  rw [cdf_eq_real, endpointAtomMixture_event measurableSet_Iic]
  have he : (volume : Measure ℝ).real (Iic t ∩ Ioo 0 1) = max (min 1 t) 0 := by
    rw [measureReal_def, inter_comm, measure_congr (Ioo_ae_eq_Ioc.inter EventuallyEq.rfl), Ioc_inter_Iic,
      Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal']
  rw [he]
  simp only [mem_Iic]
  by_cases hz : t < 0
  · rw [if_pos hz, if_neg (not_le.mpr hz), if_neg (by linarith : ¬ 1 ≤ t),
      min_eq_right (by linarith : t ≤ 1), max_eq_right hz.le]
    ring
  · rw [if_neg hz, if_pos (le_of_not_gt hz)]
    by_cases ho : t < 1
    · rw [if_pos ho, if_neg (not_le.mpr ho), min_eq_right ho.le, max_eq_left (le_of_not_gt hz)]
      ring
    · rw [if_neg ho, if_pos (le_of_not_gt ho), min_eq_left (le_of_not_gt ho), max_eq_left zero_le_one]
      norm_num

/-- Any probability law with the specified CDF is this same mixed law. -/
theorem endpointAtomMixture_unique (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : ∀ t : ℝ, cdf μ t = if t < 0 then 0 else if t < 1 then 1/4 + t/2 else 1) :
    μ = endpointAtomMixture := by
  have hCDF : cdf μ = cdf endpointAtomMixture := by
    ext t
    rw [h,endpointAtomMixture_cdf]
  rw [← measure_cdf μ, hCDF, measure_cdf]

/-- Exactly one quarter of the mass is at each jump and one half is strictly in between. -/
theorem endpointAtomMixture_event_masses :
    endpointAtomMixture.real {0} = 1/4 ∧ endpointAtomMixture.real {1} = 1/4 ∧
      endpointAtomMixture.real (Ioo 0 1) = 1/2 := by
  rw [endpointAtomMixture_event (measurableSet_singleton 0),
    endpointAtomMixture_event (measurableSet_singleton 1), endpointAtomMixture_event measurableSet_Ioo]
  have hs (t : ℝ) : (volume : Measure ℝ).real ({t} ∩ Ioo 0 1) = 0 := by
    have hn : (volume : Measure ℝ) ({t} ∩ Ioo 0 1) = 0 := measure_mono_null inter_subset_left (measure_singleton t)
    rw [measureReal_def, hn, ENNReal.toReal_zero]
  rw [hs,hs,inter_self, measureReal_def, Real.volume_Ioo]
  norm_num [mem_Ioo]

/-- The interior derivative is one half, and both exterior derivatives are zero. -/
theorem endpointAtomMixture_cdf_derivatives (t : ℝ) :
    (t < 0 → HasDerivAt (cdf endpointAtomMixture) 0 t) ∧
    (t ∈ Ioo 0 1 → HasDerivAt (cdf endpointAtomMixture) (1/2) t) ∧
    (1 < t → HasDerivAt (cdf endpointAtomMixture) 0 t) := by
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
  · apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with x (hx : x < 0)
    rw [endpointAtomMixture_cdf, if_pos hx]
  · have hD : HasDerivAt (fun x : ℝ => (1/4) + x/2) (1/2) t :=
      ((hasDerivAt_id t).div_const (2 : ℝ)).const_add _
    apply hD.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds h.1 h.2] with x (hx : 0 < x ∧ x < 1)
    rw [endpointAtomMixture_cdf, if_neg hx.1.not_gt, if_pos hx.2]
  · apply (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with x (hx : 1 < x)
    rw [endpointAtomMixture_cdf, if_neg (by linarith : ¬ x < 0), if_neg hx.not_gt]

/-- Neither endpoint is a continuity point, and the actual law has no Lebesgue density. -/
theorem endpointAtomMixture_jumps_and_no_density (f : ℝ → ℝ) :
    ¬ ContinuousAt (cdf endpointAtomMixture) 0 ∧ ¬ ContinuousAt (cdf endpointAtomMixture) 1 ∧
    endpointAtomMixture ≠ (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (f x)) := by
  obtain ⟨h0,h1,_⟩ := endpointAtomMixture_event_masses
  have ha (t : ℝ) (ht : endpointAtomMixture.real {t} = 1/4) : endpointAtomMixture {t} ≠ 0 := by
    intro hz
    rw [measureReal_def, hz, ENNReal.toReal_zero] at ht
    norm_num at ht
  refine ⟨fun h => ha 0 h0 ((cdf_continuousAt_iff_no_point_mass _ 0).mp h),
    fun h => ha 1 h1 ((cdf_continuousAt_iff_no_point_mass _ 1).mp h),?_⟩
  intro h
  apply ha 0 h0
  rw [h,measure_singleton]

/-- Filling in the missing derivative values cannot change its total mass, which is one half. -/
theorem endpointAtomMixture_derivative_mass (g : ℝ → ℝ)
    (hg : ∀ x ≠ (0 : ℝ), x ≠ 1 → g x = deriv (cdf endpointAtomMixture) x) :
    (∫⁻ x, ENNReal.ofReal (g x)) = 1/2 := by
  have hAe : (fun x => ENNReal.ofReal (g x)) =ᵐ[(volume : Measure ℝ)]
      (Ioo (0 : ℝ) 1).indicator (fun _ => (1/2 : ℝ≥0∞)) := by
    filter_upwards [(volume : Measure ℝ).ae_ne 0,(volume : Measure ℝ).ae_ne 1] with x h0 h1
    rw [hg x h0 h1]
    obtain ⟨hA,hB,hC⟩ := endpointAtomMixture_cdf_derivatives x
    by_cases hneg : x < 0
    · rw [(hA hneg).deriv, ENNReal.ofReal_zero, Set.indicator_of_notMem (fun hx => (not_lt_of_ge hneg.le) hx.1)]
    · by_cases hlt : x < 1
      · have hx : x ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne (le_of_not_gt hneg) h0.symm,hlt⟩
        rw [(hB hx).deriv, Set.indicator_of_mem hx, ENNReal.ofReal_div_of_pos (by norm_num : 0 < (2 : ℝ))]
        norm_num
      · have hgt : 1 < x := lt_of_le_of_ne (le_of_not_gt hlt) h1.symm
        rw [(hC hgt).deriv, ENNReal.ofReal_zero, Set.indicator_of_notMem (fun hx => hlt hx.2)]
  rw [lintegral_congr_ae hAe, lintegral_indicator measurableSet_Ioo, lintegral_const,
    Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]

end

end MathLibrary.Probability.ContinuousDistributions
