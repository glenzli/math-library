import MathLibrary.GeometricMeasureTheory.BiasedCantor.BiasedCantorPrefixes
import MathLibrary.GeometricMeasureTheory.CantorGeometry.CantorCylinders

namespace MathLibrary.GeometricMeasureTheory

open Filter MeasureTheory Set MathLibrary.Analysis.Whitney
open scoped ENNReal Topology

/-- The actual ternary series sends each half-open parameter cell to its
Cantor cylinder, keeping zero and two as the ternary digits. -/
noncomputable def cantorBiasedMap (p u : ℝ) : ℝ :=
  Real.ofDigits (fun j => cond (cantorBiasedBits p u j) (2 : Fin 3) 0)

/-- The ternary series uses the actual recursively selected bits.

Math Workspace anchor: h-2304b2ff6b8eee84
-/
theorem cantorBiasedMap_eq_tsum (p u : ℝ) :
    cantorBiasedMap p u = ∑' j : ℕ, (2 * ((cantorBiasedBits p u j).toNat : ℝ)) / 3 ^ (j+1) := by
  unfold cantorBiasedMap Real.ofDigits
  congr 1
  funext j
  cases h : cantorBiasedBits p u j <;> norm_num [Real.ofDigitsTerm, h, Bool.toNat, div_eq_mul_inv]

private theorem cantorBiasedMap_mem_cantorSet (p u : ℝ) : cantorBiasedMap p u ∈ cantorSet :=
  ofDigits_bool_to_fin_three_mem_cantorSet (cantorBiasedBits p u)

theorem measurable_cantorBiasedMap (p : ℝ) : Measurable (cantorBiasedMap p) :=
  (continuous_subtype_val.comp cantorSetHomeomorphNatToBool.symm.continuous).measurable.comp
    (measurable_cantorBiasedBits p)

/-- Push forward the Lebesgue measure of the half-open unit parameter interval.

Math Workspace anchor: h-2304b2ff6b8eee84
-/
noncomputable def biasedCantorProbability (p : ℝ) : Measure ℝ :=
  (volume.restrict (Ico (0 : ℝ) 1)).map (cantorBiasedMap p)

instance instIsProbabilityMeasureBiasedCantorProbability (p : ℝ) :
    IsProbabilityMeasure (biasedCantorProbability p) := by
  letI : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Ico 0 1)) := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Ico]
    norm_num⟩
  exact Measure.isProbabilityMeasure_map (measurable_cantorBiasedMap p).aemeasurable

theorem biasedCantorProbability_cantorSet_compl (p : ℝ) :
    biasedCantorProbability p cantorSetᶜ = 0 := by
  rw [biasedCantorProbability,
    Measure.map_apply (measurable_cantorBiasedMap p) isClosed_cantorSet.measurableSet.compl]
  have he : cantorBiasedMap p ⁻¹' cantorSetᶜ = ∅ := by
    ext u
    simp [cantorBiasedMap_mem_cantorSet]
  rw [he, measure_empty]

/-- The resulting probability has mass one on the standard Cantor set.

Math Workspace anchor: h-2304b2ff6b8eee84
-/
theorem biasedCantorProbability_cantorSet (p : ℝ) : biasedCantorProbability p cantorSet = 1 := by
  rw [← inter_univ cantorSet, inter_comm,
    measure_inter_conull (biasedCantorProbability_cantorSet_compl p), measure_univ]

/-- The preimage on the half-open parameter interval is the exact variable-length cell
of the same word.

Math Workspace anchor: h-2304b2ff6b8eee84
-/
theorem cantorBiasedMap_retainedInterval_preimage {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (w : List Bool) :
    cantorBiasedMap p ⁻¹' cantorRetainedInterval w ∩ Ico (0 : ℝ) 1 =
      cantorBiasedParameterInterval p w := by
  rw [← cantorBiasedBits_prefix_preimage hp w]
  ext u
  exact and_congr (cantor_ofDigits_mem_retained_interval_iff (cantorBiasedBits p u) w) Iff.rfl

/-- A retained interval has the actual product mass of its word.

Math Workspace anchor: h-2304b2ff6b8eee84
-/
theorem biasedCantorProbability_retainedInterval {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (w : List Bool) :
    biasedCantorProbability p (cantorRetainedInterval w) = ENNReal.ofReal (cantorBiasedWordWeight p w) := by
  have hBorel : MeasurableSet (cantorRetainedInterval w) := measurableSet_Icc
  rw [biasedCantorProbability, Measure.map_apply (measurable_cantorBiasedMap p) hBorel,
    Measure.restrict_apply (measurable_cantorBiasedMap p hBorel),
    cantorBiasedMap_retainedInterval_preimage hp, volume_cantorBiasedParameterInterval]

/-- The portion of the retained interval in the Cantor set has the same mass.

Math Workspace anchor: h-2304b2ff6b8eee84
-/
theorem biasedCantorProbability_cylinder {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (w : List Bool) :
    biasedCantorProbability p (cantorSet ∩ cantorRetainedInterval w) =
      ENNReal.ofReal (cantorBiasedWordWeight p w) := by
  rw [inter_comm, measure_inter_conull (biasedCantorProbability_cantorSet_compl p),
    biasedCantorProbability_retainedInterval hp]

/-- Left and right Cantor children receive exactly p and 1-p of their parent's mass.

Math Workspace anchor: h-2304b2ff6b8eee84
-/
theorem biasedCantorProbability_cylinder_children {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (w : List Bool) :
    biasedCantorProbability p (cantorSet ∩ cantorRetainedInterval (w ++ [false])) =
      ENNReal.ofReal p * biasedCantorProbability p (cantorSet ∩ cantorRetainedInterval w) ∧
    biasedCantorProbability p (cantorSet ∩ cantorRetainedInterval (w ++ [true])) =
      ENNReal.ofReal (1 - p) * biasedCantorProbability p (cantorSet ∩ cantorRetainedInterval w) := by
  simp only [biasedCantorProbability_cylinder hp, cantorBiasedWordWeight_append, cantorBiasedWordWeight,
    cantorBiasedWeight, Bool.cond_false, Bool.cond_true, mul_one]
  rw [ENNReal.ofReal_mul (cantorBiasedWordWeight_pos hp w).le,
    ENNReal.ofReal_mul (cantorBiasedWordWeight_pos hp w).le]
  exact ⟨mul_comm _ _, mul_comm _ _⟩

/-- The larger of the two relative weights. -/
noncomputable def cantorMaxWeight (p : ℝ) : ℝ := max p (1 - p)

theorem cantorMaxWeight_mem_Ioo {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) : cantorMaxWeight p ∈ Ioo (0 : ℝ) 1 :=
  ⟨hp.1.trans_le (le_max_left ..), max_lt hp.2 (by linarith only [hp.1])⟩

/-- Each level-word mass is at most the corresponding power of the heavier weight.

Math Workspace anchor: h-2304b2ff6b8eee84
-/
theorem cantorBiasedWordWeight_le_max_pow {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (w : List Bool) :
    cantorBiasedWordWeight p w ≤ (cantorMaxWeight p)^w.length := by
  induction w with
  | nil => simp [cantorBiasedWordWeight]
  | cons d w ih =>
    have hOneBit : cantorBiasedWeight p d ≤ cantorMaxWeight p := by
      cases d
      · exact le_max_left ..
      · exact le_max_right ..
    simpa only [cantorBiasedWordWeight, List.length_cons, pow_succ'] using
      mul_le_mul hOneBit ih (cantorBiasedWordWeight_pos hp w).le (cantorMaxWeight_mem_Ioo hp).1.le

/-- The concrete probability has no point masses.

Math Workspace anchor: h-2304b2ff6b8eee84
-/
theorem biasedCantorProbability_singleton {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    biasedCantorProbability p {x} = 0 := by
  by_cases hx : x ∈ cantorSet
  · have hBound (n : ℕ) : biasedCantorProbability p {x} ≤ ENNReal.ofReal ((cantorMaxWeight p)^n) := by
      have hLevel : x ∈ preCantorSet n := mem_iInter.1 hx n
      rw [preCantorSet_eq_word_intervals] at hLevel
      obtain ⟨w, hw, hxw⟩ := hLevel
      calc
        _ ≤ biasedCantorProbability p (cantorRetainedInterval w) := measure_mono (singleton_subset_iff.2 hxw)
        _ = _ := biasedCantorProbability_retainedInterval hp w
        _ ≤ _ := ENNReal.ofReal_le_ofReal (by rw [← hw]; exact cantorBiasedWordWeight_le_max_pow hp w)
    have hLimit : Tendsto (fun n : ℕ => (cantorMaxWeight p)^n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (cantorMaxWeight_mem_Ioo hp).1.le (cantorMaxWeight_mem_Ioo hp).2
    have hENN : Tendsto (fun n : ℕ => ENNReal.ofReal ((cantorMaxWeight p)^n)) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp hLimit
    exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hENN hBound) bot_le
  · exact nonpos_iff_eq_zero.1 ((measure_mono (singleton_subset_iff.2 hx)).trans_eq
      (biasedCantorProbability_cantorSet_compl p))

end MathLibrary.GeometricMeasureTheory
