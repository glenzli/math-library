import MathLibrary.MeasureIntegration.Scheffe
import MathLibrary.MeasureIntegration.TotalVariation
import Mathlib.MeasureTheory.Integral.Layercake

/-! # Probability densities and the consequences of Scheffé's lemma -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace MathLibrary.MeasureIntegration

variable {α : Type*} [MeasurableSpace α] {η : Measure α}

private theorem real_measure_with_density_apply {f : α → ℝ}
    (hf : Integrable f η) (hf0 : 0 ≤ᵐ[η] f) {s : Set α} (hs : MeasurableSet s) :
    (η.withDensity (fun x => ENNReal.ofReal (f x))).real s = ∫ x in s, f x ∂η := by
  rw [Measure.real, withDensity_apply _ hs]
  exact (integral_eq_lintegral_of_nonneg_ae
    (ae_restrict_of_ae hf0) hf.aestronglyMeasurable.restrict).symm

private theorem probability_with_density_of_integral_one {f : α → ℝ}
    (hf : Integrable f η) (hf0 : 0 ≤ᵐ[η] f)
    (hMass : (∫ x, f x ∂η) = 1) :
    IsProbabilityMeasure (η.withDensity (fun x => ENNReal.ofReal (f x))) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf hf0, hMass, ENNReal.ofReal_one]

private theorem event_tv_with_density_bounds {f g : α → ℝ}
    (hf : Integrable f η) (hg : Integrable g η)
    (hf0 : 0 ≤ᵐ[η] f) (hg0 : 0 ≤ᵐ[η] g) :
    let P := η.withDensity (fun x => ENNReal.ofReal (f x))
    let Q := η.withDensity (fun x => ENNReal.ofReal (g x))
    0 ≤ event_tv_distance P Q ∧ event_tv_distance P Q ≤ ∫ x, |f x - g x| ∂η := by
  let P := η.withDensity (fun x => ENNReal.ofReal (f x))
  let Q := η.withDensity (fun x => ENNReal.ofReal (g x))
  let values : Set ℝ := {r | ∃ s, MeasurableSet s ∧ r = |P.real s - Q.real s|}
  have hzero : 0 ∈ values := ⟨∅, MeasurableSet.empty, by simp⟩
  have hupper : ∀ r ∈ values, r ≤ ∫ x, |f x - g x| ∂η := by
    rintro _ ⟨s, hs, rfl⟩
    rw [real_measure_with_density_apply hf hf0 hs, real_measure_with_density_apply hg hg0 hs,
      ← integral_sub hf.restrict hg.restrict]
    calc
      _ ≤ ∫ x in s, |f x - g x| ∂η := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (μ := η.restrict s) (fun x => f x - g x)
      _ ≤ _ := setIntegral_le_integral (hf.sub hg).abs (ae_of_all _ fun x => abs_nonneg _)
  change 0 ≤ sSup values ∧ sSup values ≤ _
  exact ⟨le_csSup ⟨_, hupper⟩ hzero, csSup_le ⟨0, hzero⟩ hupper⟩

/-- Math Workspace anchor: h-4f94b000df6168af
Nonnegative densities of mass one give probability measures, and either Scheffé convergence
hypothesis implies convergence of those measures in the event total variation distance. -/
theorem scheffe_probability_densities_total_variation {f : ℕ → α → ℝ} {g : α → ℝ}
    (hf : ∀ n, Integrable (f n) η) (hg : Integrable g η)
    (hf0 : ∀ n, 0 ≤ᵐ[η] f n) (hg0 : 0 ≤ᵐ[η] g)
    (hfMass : ∀ n, (∫ x, f n x ∂η) = 1) (hgMass : (∫ x, g x ∂η) = 1)
    (hconv : (∀ᵐ x ∂η, Tendsto (fun n => f n x) atTop (𝓝 (g x))) ∨
      TendstoInMeasure η f atTop g) :
    let P := fun n => η.withDensity (fun x => ENNReal.ofReal (f n x))
    let Q := η.withDensity (fun x => ENNReal.ofReal (g x))
    (∀ n, IsProbabilityMeasure (P n)) ∧ IsProbabilityMeasure Q ∧
      Tendsto (fun n => event_tv_distance (P n) Q) atTop (𝓝 0) := by
  have hmass : Tendsto (fun n => ∫ x, f n x ∂η) atTop (𝓝 (∫ x, g x ∂η)) := by
    simp only [hfMass, hgMass]
    exact tendsto_const_nhds
  have hL1 : Tendsto (fun n => ∫ x, |f n x - g x| ∂η) atTop (𝓝 0) := by
    rcases hconv with hae | hm
    · exact scheffe_of_tendsto_ae hf hg hf0 hg0 hae hmass
    · exact scheffe_of_tendsto_in_measure hf hg hf0 hg0 hm hmass
  refine ⟨fun n => probability_with_density_of_integral_one (hf n) (hf0 n) (hfMass n),
    probability_with_density_of_integral_one hg hg0 hgMass, ?_⟩
  exact squeeze_zero (fun n => (event_tv_with_density_bounds (hf n) hg (hf0 n) hg0).1)
    (fun n => (event_tv_with_density_bounds (hf n) hg (hf0 n) hg0).2) hL1

private theorem probability_real_apply_le_one (P : Measure α) [IsProbabilityMeasure P]
    (A : Set α) : P.real A ≤ 1 :=
  (measureReal_mono (subset_univ A)).trans_eq probReal_univ

private theorem abs_probability_event_gap_le_event_tv (P Q : Measure α)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {A : Set α} (hA : MeasurableSet A) :
    |P.real A - Q.real A| ≤ event_tv_distance P Q := by
  unfold event_tv_distance
  refine le_csSup ?_ ⟨A, hA, rfl⟩
  refine ⟨1, ?_⟩
  rintro _ ⟨B, _, rfl⟩
  have hP := probability_real_apply_le_one P B
  have hQ := probability_real_apply_le_one Q B
  have hP0 := measureReal_nonneg (μ := P) (s := B)
  have hQ0 := measureReal_nonneg (μ := Q) (s := B)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem event_tv_probability_zero (P : Measure ℝ) [IsProbabilityMeasure P] :
    event_tv_distance P 0 = 1 := by
  let values : Set ℝ := {r | ∃ A : Set ℝ, MeasurableSet A ∧ r = |P.real A - (0 : Measure ℝ).real A|}
  have hOne : (1 : ℝ) ∈ values := ⟨univ, MeasurableSet.univ, by simp [Measure.real]⟩
  have hupper : ∀ r ∈ values, r ≤ 1 := by
    rintro _ ⟨A, _, rfl⟩
    have hA := probability_real_apply_le_one P A
    have hz : (0 : Measure ℝ).real A = 0 := by simp [Measure.real]
    rwa [hz, sub_zero, abs_of_nonneg measureReal_nonneg]
  change sSup values = 1
  exact (csSup_le ⟨1, hOne⟩ hupper).antisymm (le_csSup ⟨1, hupper⟩ hOne)

/-- Math Workspace anchor: h-4f94b000df6168af
The unit interval densities translated by natural numbers tend pointwise to zero.
Their masses and their L¹ distances to zero remain one. The associated probability
measures stay at total variation distance one from the zero measure. -/
theorem moving_unit_interval_densities_lose_mass :
    (∀ x : ℝ, Tendsto (fun n : ℕ => unit_interval_indicator n x) atTop (𝓝 0)) ∧
      (∀ n : ℕ,
        let P := volume.withDensity (fun x => ENNReal.ofReal (unit_interval_indicator n x))
        Integrable (unit_interval_indicator n) volume ∧
          (∫ x, unit_interval_indicator n x) = 1 ∧
          (∫ x, |unit_interval_indicator n x|) = 1 ∧
          IsProbabilityMeasure P ∧ event_tv_distance P 0 = 1) := by
  constructor
  · intro x
    obtain ⟨N, hN⟩ := exists_nat_gt x
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hOut : x ∉ Icc (n : ℝ) ((n : ℝ) + 1) := fun hx => (hN.trans_le hn').not_ge hx.1
    exact (indicator_of_notMem hOut (1 : ℝ → ℝ)).symm
  · intro n
    let P := volume.withDensity (fun x => ENNReal.ofReal (unit_interval_indicator n x))
    have hvol : volume (Icc (n : ℝ) ((n : ℝ) + 1)) = 1 := by
      rw [Real.volume_Icc, show (n : ℝ) + 1 - (n : ℝ) = 1 by ring, ENNReal.ofReal_one]
    have hInt : Integrable (unit_interval_indicator n) volume := by
      rw [unit_interval_indicator, integrable_indicator_iff measurableSet_Icc]
      exact integrableOn_const (by rw [hvol]; exact ENNReal.one_ne_top)
    have hNonneg (x : ℝ) : 0 ≤ unit_interval_indicator n x :=
      indicator_nonneg (fun _ _ => zero_le_one) x
    have hMass : (∫ x, unit_interval_indicator n x) = 1 := by
      rw [unit_interval_indicator, integral_indicator_one measurableSet_Icc, Measure.real,
        hvol, ENNReal.toReal_one]
    have hAbs : (∫ x, |unit_interval_indicator n x|) = 1 := by
      rw [← hMass]
      exact integral_congr_ae (ae_of_all _ fun x => abs_of_nonneg (hNonneg x))
    have hProb : IsProbabilityMeasure P :=
      probability_with_density_of_integral_one hInt (ae_of_all _ hNonneg) hMass
    letI := hProb
    exact ⟨hInt, hMass, hAbs, hProb, event_tv_probability_zero P⟩

/-- Math Workspace anchor: h-4f94b000df6168af
The laws with translated unit interval densities have no probability limit in total variation. -/
theorem moving_unit_interval_laws_have_no_tv_limit :
    ¬ ∃ Q : Measure ℝ, IsProbabilityMeasure Q ∧
      Tendsto (fun n : ℕ => event_tv_distance
        (volume.withDensity (fun x => ENNReal.ofReal (unit_interval_indicator n x))) Q)
        atTop (𝓝 0) := by
  let P (n : ℕ) := volume.withDensity (fun x => ENNReal.ofReal (unit_interval_indicator n x))
  rintro ⟨Q, hQ, ht⟩
  letI := hQ
  change Tendsto (fun n => event_tv_distance (P n) Q) atTop (𝓝 0) at ht
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 ht).2 (1 / 2) (by norm_num))
  letI : IsProbabilityMeasure (P N) :=
    (moving_unit_interval_densities_lose_mass.2 N).2.2.2.1
  letI : IsProbabilityMeasure (P (N + 2)) :=
    (moving_unit_interval_densities_lose_mass.2 (N + 2)).2.2.2.1
  have hRestrict (n : ℕ) :
      P n = volume.restrict (Icc (n : ℝ) ((n : ℝ) + 1)) := by
    have hfun : (fun x => ENNReal.ofReal (unit_interval_indicator n x)) =
        (Icc (n : ℝ) ((n : ℝ) + 1)).indicator (1 : ℝ → ℝ≥0∞) := by
      funext x
      by_cases hx : x ∈ Icc (n : ℝ) ((n : ℝ) + 1)
      · simp only [unit_interval_indicator, indicator_of_mem hx, Pi.one_apply, ENNReal.ofReal_one]
      · simp only [unit_interval_indicator, indicator_of_notMem hx, ENNReal.ofReal_zero]
    change volume.withDensity (fun x => ENNReal.ofReal (unit_interval_indicator n x)) = _
    rw [hfun, withDensity_indicator_one measurableSet_Icc]
  let A : Set ℝ := Icc (N : ℝ) ((N : ℝ) + 1)
  have hA : MeasurableSet A := measurableSet_Icc
  have hOne : (P N).real A = 1 := by
    rw [hRestrict, measureReal_restrict_apply_self, Measure.real, Real.volume_Icc,
      show (N : ℝ) + 1 - (N : ℝ) = 1 by ring, ENNReal.ofReal_one, ENNReal.toReal_one]
  have hZero : (P (N + 2)).real A = 0 := by
    have hDisjoint : A ∩ Icc ((N + 2 : ℕ) : ℝ) (((N + 2 : ℕ) : ℝ) + 1) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hNear, hFar⟩
      have h₁ : x ≤ (N : ℝ) + 1 := hNear.2
      have h₂ : ((N + 2 : ℕ) : ℝ) ≤ x := hFar.1
      norm_num at h₂
      linarith
    rw [hRestrict, measureReal_restrict_apply hA, hDisjoint, measureReal_empty]
  have hnear := abs_lt.mp ((abs_probability_event_gap_le_event_tv (P N) Q hA).trans_lt
    (hN _ le_rfl))
  have hfar := abs_lt.mp ((abs_probability_event_gap_le_event_tv (P (N + 2)) Q hA).trans_lt
    (hN _ (by omega)))
  rw [hOne] at hnear
  rw [hZero] at hfar
  linarith [hnear.2, hfar.1]

/-- Math Workspace anchor: h-4f94b000df6168af
Normalized event total variation bounds the difference of expectations of unit-bounded
measurable real tests. -/
theorem abs_integral_sub_integral_le_two_mul_event_tv_distance
    {α : Type*} [MeasurableSpace α] (P Q : Measure α)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {g : α → ℝ}
    (hg : Measurable g) (hbound : ∀ x, |g x| ≤ 1) :
    |(∫ x, g x ∂P) - (∫ x, g x ∂Q)| ≤ 2 * event_tv_distance P Q := by
  let shifted : α → ℝ := fun x ↦ g x + 1
  let tail (R : Measure α) (t : ℝ) : ℝ := R.real {x | t ≤ shifted x}
  let I : Set ℝ := Ioc 0 2
  have hshifted : Measurable shifted := hg.add measurable_const
  have hrange (x : α) : shifted x ∈ Icc 0 2 := by
    obtain ⟨hlo, hhi⟩ := abs_le.mp (hbound x)
    exact ⟨by dsimp [shifted]; linarith, by dsimp [shifted]; linarith⟩
  have hlayer (R : Measure α) [IsProbabilityMeasure R] :
      (∫ x, g x ∂R) + 1 = ∫ t in I, tail R t := by
    have hg_int : Integrable g R :=
      Integrable.of_mem_Icc (-1) 1 hg.aemeasurable
        (Eventually.of_forall fun x ↦ abs_le.mp (hbound x))
    have hshift_int : Integrable shifted R := hg_int.add (integrable_const 1)
    have hshift_integral : (∫ x, shifted x ∂R) = (∫ x, g x ∂R) + 1 := by
      dsimp [shifted]
      rw [integral_add hg_int (integrable_const 1), integral_const, probReal_univ, one_smul]
    exact hshift_integral.symm.trans (hshift_int.integral_eq_integral_Ioc_meas_le
      (Eventually.of_forall fun x ↦ (hrange x).1) (Eventually.of_forall fun x ↦ (hrange x).2))
  have hvol : (volume : Measure ℝ) I = ENNReal.ofReal 2 := by
    dsimp [I]
    rw [Real.volume_Ioc, sub_zero]
  have hfinite : (volume : Measure ℝ) I < ∞ := by
    rw [hvol]
    exact ENNReal.ofReal_lt_top
  have hlength : (volume : Measure ℝ).real I = 2 := by
    rw [measureReal_def, hvol, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2)]
  letI : IsFiniteMeasure ((volume : Measure ℝ).restrict I) :=
    ⟨by rwa [Measure.restrict_apply_univ]⟩
  have htail (R : Measure α) [IsProbabilityMeasure R] :
      Integrable (tail R) ((volume : Measure ℝ).restrict I) := by
    have ht_meas : Measurable (tail R) := by
      refine Antitone.measurable ?_
      intro a b hab
      exact measureReal_mono (fun _ hx ↦ hab.trans hx)
    exact Integrable.of_mem_Icc 0 1 ht_meas.aemeasurable
      (Eventually.of_forall fun t ↦ ⟨measureReal_nonneg, probability_real_apply_le_one R {x | t ≤ shifted x}⟩)
  have htail_bound (t : ℝ) (_ : t ∈ I) :
      ‖tail P t - tail Q t‖ ≤ event_tv_distance P Q := by
    rw [Real.norm_eq_abs]
    exact abs_probability_event_gap_le_event_tv P Q (measurableSet_le measurable_const hshifted)
  have h := norm_setIntegral_le_of_norm_le_const hfinite htail_bound
  rw [hlength, Real.norm_eq_abs, integral_sub (htail P) (htail Q), ← hlayer P, ← hlayer Q] at h
  have hcancel : (∫ x, g x ∂P) + 1 - ((∫ x, g x ∂Q) + 1) =
      (∫ x, g x ∂P) - (∫ x, g x ∂Q) := by linarith
  rwa [hcancel, mul_comm (event_tv_distance P Q) (2 : ℝ)] at h

end MathLibrary.MeasureIntegration
