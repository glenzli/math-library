import MathLibrary.Probability.WeakConvergence.CdfLimits
import Mathlib.Probability.Distributions.Uniform

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace MathLibrary.Probability.WeakConvergence

open MathLibrary.Probability.ContinuousDistributions

noncomputable section

/-- The three possible readings are minus one, zero and one, with equal input weights. -/
def threePointReading (i : Fin 3) : ℝ := (i.val : ℝ) - 1

def threePointInput : Measure (Fin 3) := (PMF.uniformOfFintype (Fin 3)).toMeasure

instance threePointInput_probability : IsProbabilityMeasure threePointInput := by
  unfold threePointInput
  infer_instance

/-- Index zero denotes the first positive index in the exercise. -/
def alternatingShift (n : ℕ) : ℝ := (-1 : ℝ)^(n+1) / ((n : ℝ)+1)

def shiftedThreePoint (n : ℕ) (i : Fin 3) : ℝ := threePointReading i + alternatingShift n

private theorem input_singleton (i : Fin 3) : threePointInput {i} = ENNReal.ofReal (1/3 : ℝ) := by
  rw [threePointInput, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply, Fintype.card_fin]
  simp only [Nat.cast_ofNat]
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 3), ENNReal.ofReal_one,
    ENNReal.ofReal_ofNat, one_div]

private theorem input_singleton_real (i : Fin 3) : threePointInput.real {i} = 1/3 := by
  rw [measureReal_def, input_singleton, ENNReal.toReal_ofReal (by norm_num)]

private theorem readout_cdf (f : Fin 3 → ℝ) (t : ℝ) :
    cdf (threePointInput.map f) t = threePointInput.real {i | f i ≤ t} := by
  letI : IsProbabilityMeasure (threePointInput.map f) :=
    Measure.isProbabilityMeasure_map Measurable.of_discrete.aemeasurable
  rw [cdf_eq_real, map_measureReal_apply Measurable.of_discrete measurableSet_Iic]
  rfl

private theorem shift_abs (n : ℕ) : |alternatingShift n| = 1/((n : ℝ)+1) := by
  rw [alternatingShift, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]

private theorem shift_abs_tendsto : Tendsto (fun n : ℕ => |alternatingShift n|) atTop (𝓝 0) := by
  simp_rw [shift_abs]
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
    (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)

/-- The limiting CDF is discontinuous precisely at the three possible readings. -/
theorem threePointReading_continuous_iff (t : ℝ) :
    ContinuousAt (cdf (threePointInput.map threePointReading)) t ↔ t ∉ range threePointReading := by
  letI : IsProbabilityMeasure (threePointInput.map threePointReading) :=
    Measure.isProbabilityMeasure_map Measurable.of_discrete.aemeasurable
  rw [cdf_continuousAt_iff_no_point_mass, Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
  constructor
  · rintro hNull ⟨i,hi⟩
    have hSet : ({i} : Set (Fin 3)) ⊆ threePointReading ⁻¹' {t} := by
      intro j hj
      rw [mem_singleton_iff.mp hj]
      exact hi
    have hMass := measure_mono (μ := threePointInput) hSet
    rw [input_singleton, hNull] at hMass
    exact (not_le_of_gt (ENNReal.ofReal_pos.mpr (by norm_num))) hMass
  · intro ht
    have hSet : threePointReading ⁻¹' {t} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact ht ⟨i,hi⟩
    rw [hSet, measure_empty]

/-- Continuity of the target CDF excludes each of the three actual atoms. At any such
threshold the finite list of comparisons eventually has no changed answer. -/
theorem shiftedThreePoint_eventually_cdf_equal {t : ℝ}
    (ht : ContinuousAt (cdf (threePointInput.map threePointReading)) t) :
    ∀ᶠ n in atTop, cdf (threePointInput.map (shiftedThreePoint n)) t =
      cdf (threePointInput.map threePointReading) t := by
  have htOutside := (threePointReading_continuous_iff t).mp ht
  have hNe (i : Fin 3) : threePointReading i ≠ t := fun hi => htOutside ⟨i,hi⟩
  have hAll : ∀ᶠ n in atTop, ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      |alternatingShift n| < |threePointReading i - t| := by
    apply (eventually_all_finset _).mpr
    intro i _
    exact shift_abs_tendsto.eventually (Iio_mem_nhds (abs_pos.mpr (sub_ne_zero.mpr (hNe i))))
  filter_upwards [hAll] with n hn
  have hSets : {i | shiftedThreePoint n i ≤ t} = {i | threePointReading i ≤ t} := by
    ext i
    have hNear := hn i (Finset.mem_univ i)
    simp only [mem_setOf_eq, shiftedThreePoint]
    rcases lt_or_gt_of_ne (hNe i) with hLt | hGt
    · rw [abs_of_neg (sub_neg.mpr hLt), abs_lt] at hNear
      exact iff_of_true (by linarith [hNear.2]) hLt.le
    · rw [abs_of_pos (sub_pos.mpr hGt), abs_lt] at hNear
      exact iff_of_false (by linarith [hNear.1]) (not_le.mpr hGt)
  rw [readout_cdf, readout_cdf, hSets]

theorem shiftedThreePoint_cdfConverges :
    CdfConverges (fun n => ⟨threePointInput.map (shiftedThreePoint n),
      Measure.isProbabilityMeasure_map Measurable.of_discrete.aemeasurable⟩) atTop
    ⟨threePointInput.map threePointReading, Measure.isProbabilityMeasure_map Measurable.of_discrete.aemeasurable⟩ := by
  intro t ht
  apply tendsto_const_nhds.congr'
  filter_upwards [shiftedThreePoint_eventually_cdf_equal ht] with n hn
  exact hn.symm

private theorem shift_between (n : ℕ) (hn : 0 < n) : -1 < alternatingShift n ∧ alternatingShift n < 1 := by
  apply abs_lt.mp
  rw [shift_abs]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_lt_iff₀ (by positivity)]
  linarith

private theorem zero_cdf_positive {n : ℕ} (hn : 0 < n) (hShift : 0 < alternatingShift n) :
    cdf (threePointInput.map (shiftedThreePoint n)) 0 = 1/3 := by
  rw [readout_cdf]
  have hSet : {i : Fin 3 | shiftedThreePoint n i ≤ 0} = {0} := by
    ext i
    have ⟨hLow,hHigh⟩ := shift_between n hn
    fin_cases i <;> simp [shiftedThreePoint,threePointReading] <;> linarith
  rw [hSet, input_singleton_real]

private theorem zero_cdf_negative {n : ℕ} (hn : 0 < n) (hShift : alternatingShift n < 0) :
    cdf (threePointInput.map (shiftedThreePoint n)) 0 = 2/3 := by
  rw [readout_cdf]
  have hSet : {i : Fin 3 | shiftedThreePoint n i ≤ 0} = {0} ∪ {1} := by
    ext i
    have ⟨hLow,hHigh⟩ := shift_between n hn
    fin_cases i <;> simp [shiftedThreePoint,threePointReading] <;> linarith
  rw [hSet, measureReal_union (by simp) (measurableSet_singleton _),
    input_singleton_real, input_singleton_real]
  norm_num

/-- Even exercise indices give one third at zero; odd indices after the first give two thirds. -/
theorem shiftedThreePoint_zero_subsequences (k : ℕ) :
    cdf (threePointInput.map (shiftedThreePoint (2*k+1))) 0 = 1/3 ∧
      cdf (threePointInput.map (shiftedThreePoint (2*k+2))) 0 = 2/3 := by
  constructor
  · apply zero_cdf_positive (by omega)
    have hp : (-1 : ℝ)^(2*k+1+1) = 1 := by
      rw [show 2*k+1+1 = 2*(k+1) by omega, pow_mul]
      norm_num
    rw [alternatingShift, hp]
    positivity
  · apply zero_cdf_negative (by omega)
    have hp : (-1 : ℝ)^(2*k+2+1) = -1 := by
      rw [show 2*k+2+1 = 2*(k+1)+1 by omega, pow_succ _ (2*(k+1)), pow_mul]
      norm_num
    rw [alternatingShift, hp]
    exact div_neg_of_neg_of_pos (by norm_num) (by positivity)

theorem shiftedThreePoint_zero_no_limit (l : ℝ) :
    ¬ Tendsto (fun n => cdf (threePointInput.map (shiftedThreePoint n)) 0) atTop (𝓝 l) := by
  intro h
  have ha : Tendsto (fun k : ℕ => 2*k+1) atTop atTop :=
    tendsto_atTop_mono (fun k => by dsimp only [id]; omega) tendsto_id
  have hb : Tendsto (fun k : ℕ => 2*k+2) atTop atTop :=
    tendsto_atTop_mono (fun k => by dsimp only [id]; omega) tendsto_id
  have hA := h.comp ha
  have hB := h.comp hb
  simp only [Function.comp_def, (shiftedThreePoint_zero_subsequences _).1] at hA
  simp only [Function.comp_def, (shiftedThreePoint_zero_subsequences _).2] at hB
  have hFirst : (1/3 : ℝ) = l := tendsto_nhds_unique tendsto_const_nhds hA
  have hSecond : (2/3 : ℝ) = l := tendsto_nhds_unique tendsto_const_nhds hB
  have hUnequal := hFirst.trans hSecond.symm
  norm_num at hUnequal

end
end MathLibrary.Probability.WeakConvergence
