import MathLibrary.GeometricMeasureTheory.CantorMass.DyadicWordMass
import MathLibrary.GeometricMeasureTheory.CantorGeometry.CantorCylinders

namespace MathLibrary.GeometricMeasureTheory

open Filter MeasureTheory Set MathLibrary.Analysis.Whitney
open scoped ENNReal Topology

/-- The textbook map converts the half-open dyadic parameter's bits to ternary digits zero and two. -/
noncomputable def cantorDyadicMap (u : ℝ) : ℝ :=
  Real.ofDigits (fun j => cond (cantorDyadicBits u j) (2 : Fin 3) 0)

/-- The exact ternary series of the selected bits.

Math Workspace anchor: h-4a52d8c016d7c59b
-/
theorem cantorDyadicMap_eq_tsum (u : ℝ) :
    cantorDyadicMap u = ∑' j : ℕ, (2 * ((cantorDyadicBits u j).toNat : ℝ)) / 3 ^ (j + 1) := by
  unfold cantorDyadicMap Real.ofDigits
  congr 1
  funext j
  cases h : cantorDyadicBits u j <;> norm_num [Real.ofDigitsTerm, h, Bool.toNat, div_eq_mul_inv]

theorem cantorDyadicMap_mem_cantorSet (u : ℝ) : cantorDyadicMap u ∈ cantorSet :=
  ofDigits_bool_to_fin_three_mem_cantorSet (cantorDyadicBits u)

theorem measurable_cantorDyadicMap : Measurable cantorDyadicMap :=
  (continuous_subtype_val.comp cantorSetHomeomorphNatToBool.symm.continuous).measurable.comp
    measurable_cantorDyadicBits

/-- The Borel probability defined by pushing forward Lebesgue measure on the half-open unit interval.

Math Workspace anchor: h-4a52d8c016d7c59b
-/
noncomputable def dyadicCantorProbability : Measure ℝ :=
  (volume.restrict (Ico (0 : ℝ) 1)).map cantorDyadicMap

instance instIsProbabilityMeasureDyadicCantorProbability :
    IsProbabilityMeasure dyadicCantorProbability := by
  letI : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Ico 0 1)) := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Ico]
    norm_num⟩
  exact Measure.isProbabilityMeasure_map measurable_cantorDyadicMap.aemeasurable

theorem dyadicCantorProbability_cantorSet_compl : dyadicCantorProbability cantorSetᶜ = 0 := by
  rw [dyadicCantorProbability,
    Measure.map_apply measurable_cantorDyadicMap isClosed_cantorSet.measurableSet.compl]
  have he : cantorDyadicMap ⁻¹' cantorSetᶜ = ∅ := by
    ext u
    simp [cantorDyadicMap_mem_cantorSet]
  rw [he, measure_empty]

/-- The actual Cantor set has full mass.

Math Workspace anchor: h-4a52d8c016d7c59b
-/
theorem dyadicCantorProbability_cantorSet : dyadicCantorProbability cantorSet = 1 := by
  rw [← inter_univ cantorSet, inter_comm,
    measure_inter_conull dyadicCantorProbability_cantorSet_compl, measure_univ]

/-- The preimage of a retained ternary interval in the half-open parameter domain
is exactly the corresponding dyadic interval, including its left endpoint only.

Math Workspace anchor: h-4a52d8c016d7c59b
-/
theorem cantorDyadicMap_retainedInterval_preimage (w : List Bool) :
    cantorDyadicMap ⁻¹' cantorRetainedInterval w ∩ Ico (0 : ℝ) 1 =
      cantorDyadicWordInterval w := by
  rw [← cantorDyadicBits_prefix_preimage w]
  ext u
  exact and_congr (cantor_ofDigits_mem_retained_interval_iff (cantorDyadicBits u) w) Iff.rfl

/-- The closed retained interval has its prescribed positive mass.

Math Workspace anchor: h-4a52d8c016d7c59b
-/
theorem dyadicCantorProbability_retainedInterval (w : List Bool) :
    dyadicCantorProbability (cantorRetainedInterval w) = (1 / 2 : ℝ≥0∞) ^ w.length := by
  have hmeas : MeasurableSet (cantorRetainedInterval w) := measurableSet_Icc
  rw [dyadicCantorProbability, Measure.map_apply measurable_cantorDyadicMap hmeas,
    Measure.restrict_apply (measurable_cantorDyadicMap hmeas),
    cantorDyadicMap_retainedInterval_preimage, volume_cantorDyadicWordInterval]

/-- The cylinder in the Cantor set has the same mass as its retained interval.

Math Workspace anchor: h-4a52d8c016d7c59b
-/
theorem dyadicCantorProbability_cylinder (w : List Bool) :
    dyadicCantorProbability (cantorSet ∩ cantorRetainedInterval w) =
      (1 / 2 : ℝ≥0∞) ^ w.length := by
  rw [inter_comm, measure_inter_conull dyadicCantorProbability_cantorSet_compl,
    dyadicCantorProbability_retainedInterval]

private theorem exists_cantorRetainedInterval (n : ℕ) {x : ℝ} (hx : x ∈ cantorSet) :
    ∃ w : List Bool, w.length = n ∧ x ∈ cantorRetainedInterval w := by
  have h : x ∈ preCantorSet n := mem_iInter.1 hx n
  rwa [preCantorSet_eq_word_intervals] at h

/-- Every point has mass zero.

Math Workspace anchor: h-4a52d8c016d7c59b
-/
theorem dyadicCantorProbability_singleton (x : ℝ) : dyadicCantorProbability {x} = 0 := by
  by_cases hx : x ∈ cantorSet
  · have hBound (n : ℕ) : dyadicCantorProbability {x} ≤ (1 / 2 : ℝ≥0∞) ^ n := by
      obtain ⟨w, hw, hxw⟩ := exists_cantorRetainedInterval n hx
      calc
        dyadicCantorProbability {x} ≤ dyadicCantorProbability (cantorRetainedInterval w) :=
          measure_mono (singleton_subset_iff.2 hxw)
        _ = (1 / 2 : ℝ≥0∞) ^ n := by rw [dyadicCantorProbability_retainedInterval, hw]
    have hT := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (1 / 2 : ℝ≥0∞) < 1)
    exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hT hBound) bot_le
  · exact nonpos_iff_eq_zero.1 ((measure_mono (singleton_subset_iff.2 hx)).trans_eq
      dyadicCantorProbability_cantorSet_compl)

instance instNoAtomsDyadicCantorProbability : NoAtoms dyadicCantorProbability :=
  ⟨dyadicCantorProbability_singleton⟩

/-- Every open neighborhood of a Cantor point contains a sufficiently fine
retained interval through that point, so it has strictly positive mass.

Math Workspace anchor: h-4a52d8c016d7c59b
-/
theorem dyadicCantorProbability_pos_open {U : Set ℝ} (hU : IsOpen U) {x : ℝ}
    (hx : x ∈ cantorSet) (hxU : x ∈ U) : 0 < dyadicCantorProbability U := by
  obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.1 hU x hxU
  have hSmall : ∀ᶠ n : ℕ in atTop, (3⁻¹ : ℝ) ^ n < ε :=
    (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num : |(3⁻¹ : ℝ)| < 1))
      (Iio_mem_nhds hε)
  obtain ⟨n, hn⟩ := hSmall.exists
  obtain ⟨w, hw, hxw⟩ := exists_cantorRetainedInterval n hx
  have hSub : cantorRetainedInterval w ⊆ U := by
    intro y hy
    apply hBall
    rw [Metric.mem_ball, Real.dist_eq]
    rw [cantor_retained_interval_eq_Icc_digit_sum] at hxw hy
    have hDist : |y - x| ≤ (3⁻¹ : ℝ)^w.length := by
      exact abs_le.2 ⟨by linarith [hxw.2, hy.1], by linarith [hy.2, hxw.1]⟩
    exact hDist.trans_lt (by rwa [hw])
  have hMass := ENNReal.pow_pos (by norm_num : (0 : ℝ≥0∞) < 1 / 2) w.length
  rw [← dyadicCantorProbability_retainedInterval w] at hMass
  exact hMass.trans_le (measure_mono hSub)

end MathLibrary.GeometricMeasureTheory
