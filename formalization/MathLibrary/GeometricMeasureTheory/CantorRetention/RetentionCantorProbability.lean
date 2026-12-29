import MathLibrary.GeometricMeasureTheory.CantorMass.DyadicWordMass
import MathLibrary.GeometricMeasureTheory.CantorRetention.RetentionCantorGeometry

/-!
# The fair dyadic pushforward for arbitrary retention ratios
-/

namespace MathLibrary.GeometricMeasureTheory

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

/-- The weighted series that selects one point by its successive retained ends.

Math Workspace anchor: h-290982d5499652ae
-/
noncomputable def retentionCantorCode (a : ℝ) (bits : ℕ → Bool) : ℝ :=
  ∑' j : ℕ, cond (bits j) (1 - a) 0 * a ^ j

theorem retentionCantorCode_eq_weighted_tsum (a : ℝ) (bits : ℕ → Bool) :
    retentionCantorCode a bits = (1 - a) * ∑' j : ℕ, (cond (bits j) (1 : ℝ) 0) * a ^ j := by
  rw [retentionCantorCode, ← tsum_mul_left]
  congr 1
  funext j
  cases bits j <;> simp

private theorem summable_retentionCantorCode {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    (bits : ℕ → Bool) : Summable (fun j : ℕ => cond (bits j) (1 - a) 0 * a ^ j) := by
  apply Summable.of_nonneg_of_le (f := fun j : ℕ => (1 - a) * a ^ j)
  · intro j
    cases bits j <;> simp [mul_nonneg, sub_nonneg.mpr ha'.le, pow_nonneg ha.le]
  · intro j
    cases bits j <;> simp [mul_nonneg, sub_nonneg.mpr ha'.le, pow_nonneg ha.le]
  · exact (summable_geometric_of_lt_one ha.le ha').mul_left _

theorem retentionCantorCode_mem_unit {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    (bits : ℕ → Bool) : retentionCantorCode a bits ∈ Icc 0 1 := by
  refine ⟨tsum_nonneg (fun j => ?_), ?_⟩
  · cases bits j <;> simp [mul_nonneg, sub_nonneg.mpr ha'.le, pow_nonneg ha.le]
  · calc
      _ ≤ ∑' j : ℕ, (1 - a) * a ^ j := by
        apply (summable_retentionCantorCode ha ha' bits).tsum_le_tsum
        · intro j
          cases bits j <;> simp [mul_nonneg, sub_nonneg.mpr ha'.le, pow_nonneg ha.le]
        · exact (summable_geometric_of_lt_one ha.le ha').mul_left _
      _ = 1 := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one ha.le ha', mul_inv_cancel₀ (sub_pos.mpr ha').ne']

theorem retentionCantorCode_head {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    (bits : ℕ → Bool) :
    retentionCantorCode a bits = cond (bits 0) (1 - a) 0 +
      a * retentionCantorCode a (fun n => bits (n + 1)) := by
  simp only [retentionCantorCode]
  rw [(summable_retentionCantorCode ha ha' bits).tsum_eq_zero_add, pow_zero, mul_one,
    ← tsum_mul_left]
  congr 1
  congr 1
  funext j
  rw [pow_succ]
  ring

theorem retentionCantorCode_mem_prefix {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    (bits : ℕ → Bool) (n : ℕ) :
    retentionCantorCode a bits ∈
      retentionCantorInterval a (List.ofFn (fun i : Fin n => bits i)) := by
  induction n generalizing bits with
  | zero =>
    simpa only [List.ofFn_zero, retentionCantorInterval_nil] using
      retentionCantorCode_mem_unit ha ha' bits
  | succ n ih =>
    rw [List.ofFn_succ, retentionCantorCode_head ha ha' bits]
    exact retentionCantorInterval_cons_image ha (bits 0) _ (ih (fun j => bits (j + 1)))

theorem retentionCantorCode_mem_set {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    (bits : ℕ → Bool) : retentionCantorCode a bits ∈ retentionCantorSet a := by
  refine mem_iInter.2 fun n => ?_
  exact ⟨List.ofFn (fun i : Fin n => bits i), List.length_ofFn,
    retentionCantorCode_mem_prefix ha ha' bits n⟩

/-- A code lies in the prescribed closed interval exactly when its finite
prefix is the corresponding word, including the possible interval endpoints.

Math Workspace anchor: h-290982d5499652ae
-/
theorem retentionCantorCode_mem_interval_iff {a : ℝ} (ha : 0 < a) (ha' : a < 1 / 2)
    (bits : ℕ → Bool) (w : List Bool) :
    retentionCantorCode a bits ∈ retentionCantorInterval a w ↔
      ∀ i : Fin w.length, bits i = w.get i := by
  let v := List.ofFn (fun i : Fin w.length => bits i)
  have hv : v.length = w.length := List.length_ofFn
  have hs : retentionCantorCode a bits ∈ retentionCantorInterval a v :=
    retentionCantorCode_mem_prefix ha (by linarith) bits w.length
  have he : v = w ↔ ∀ i : Fin w.length, bits i = w.get i := by
    constructor
    · intro h i
      have heq := congrArg (fun t : List Bool => t[i.val]?) h
      simpa [v, i.isLt] using heq
    · intro h
      apply List.ext_get hv
      intro j h₁ h₂
      simpa [v] using h ⟨j, h₂⟩
  rw [← he]
  constructor
  · intro h
    by_contra hne
    have hgap := retentionCantorInterval_separation ha ha' hv hne hs h
    rw [dist_self] at hgap
    exact (not_le_of_gt (mul_pos (by linarith) (pow_pos ha _))) hgap
  · intro h
    simpa only [h] using hs

/-- The parameter map uses the same half-open dyadic convention as the
standard Cantor construction.

Math Workspace anchor: h-290982d5499652ae
-/
noncomputable def retentionCantorParameterMap (a u : ℝ) : ℝ :=
  retentionCantorCode a (cantorDyadicBits u)

theorem measurable_retentionCantorParameterMap {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    Measurable (retentionCantorParameterMap a) := by
  refine measurable_of_tendsto_metrizable
    (f := fun n u => ∑ j ∈ Finset.range n, cond (cantorDyadicBits u j) (1 - a) 0 * a ^ j)
    (fun n => Finset.measurable_fun_sum _ (fun j _ => ?_)) (tendsto_pi_nhds.2 (fun u => ?_))
  · have h : Measurable (fun b : Bool => cond b (1 - a) 0) := measurable_of_countable _
    exact (h.comp ((measurable_pi_apply j).comp measurable_cantorDyadicBits)).mul_const _
  · exact (summable_retentionCantorCode ha ha' (cantorDyadicBits u)).hasSum.tendsto_sum_nat

/-- The probability is the pushforward of Lebesgue measure restricted to
the half-open unit interval.

Math Workspace anchor: h-290982d5499652ae
-/
noncomputable def retentionCantorProbability (a : ℝ) : Measure ℝ :=
  (volume.restrict (Ico (0 : ℝ) 1)).map (retentionCantorParameterMap a)

theorem isProbabilityMeasure_retentionCantorProbability {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    IsProbabilityMeasure (retentionCantorProbability a) := by
  letI : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Ico 0 1)) := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Ico]
    norm_num⟩
  exact Measure.isProbabilityMeasure_map (measurable_retentionCantorParameterMap ha ha').aemeasurable

theorem retentionCantorProbability_compl {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    retentionCantorProbability a (retentionCantorSet a)ᶜ = 0 := by
  rw [retentionCantorProbability, Measure.map_apply (measurable_retentionCantorParameterMap ha ha')
    (isClosed_retentionCantorSet a).measurableSet.compl]
  have he : retentionCantorParameterMap a ⁻¹' (retentionCantorSet a)ᶜ = ∅ := by
    ext u
    simp [retentionCantorParameterMap, retentionCantorCode_mem_set ha ha']
  rw [he, measure_empty]

/-- The pushforward has full mass on the actual closed set.

Math Workspace anchor: h-290982d5499652ae
-/
theorem retentionCantorProbability_full {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    retentionCantorProbability a (retentionCantorSet a) = 1 := by
  letI := isProbabilityMeasure_retentionCantorProbability ha ha'
  rw [← inter_univ (retentionCantorSet a), inter_comm,
    measure_inter_conull (retentionCantorProbability_compl ha ha'), measure_univ]

theorem retentionCantorParameterMap_interval_preimage {a : ℝ} (ha : 0 < a) (ha' : a < 1 / 2)
    (w : List Bool) :
    retentionCantorParameterMap a ⁻¹' retentionCantorInterval a w ∩ Ico (0 : ℝ) 1 =
      cantorDyadicWordInterval w := by
  rw [← cantorDyadicBits_prefix_preimage w]
  ext u
  exact and_congr (retentionCantorCode_mem_interval_iff ha ha' (cantorDyadicBits u) w) Iff.rfl

/-- Each retained interval has exactly the fair binary prefix mass.

Math Workspace anchor: h-290982d5499652ae
-/
theorem retentionCantorProbability_interval {a : ℝ} (ha : 0 < a) (ha' : a < 1 / 2)
    (w : List Bool) :
    retentionCantorProbability a (retentionCantorInterval a w) = (1 / 2 : ℝ≥0∞) ^ w.length := by
  have hmeas : MeasurableSet (retentionCantorInterval a w) := measurableSet_Icc
  have hmap := measurable_retentionCantorParameterMap ha (by linarith [ha'])
  rw [retentionCantorProbability, Measure.map_apply hmap hmeas,
    Measure.restrict_apply (hmap hmeas),
    retentionCantorParameterMap_interval_preimage ha ha', volume_cantorDyadicWordInterval]

theorem retentionCantorProbability_cylinder {a : ℝ} (ha : 0 < a) (ha' : a < 1 / 2)
    (w : List Bool) :
    retentionCantorProbability a (retentionCantorSet a ∩ retentionCantorInterval a w) =
      (1 / 2 : ℝ≥0∞) ^ w.length := by
  rw [inter_comm, measure_inter_conull (retentionCantorProbability_compl ha (by linarith)),
    retentionCantorProbability_interval ha ha']

theorem retentionCantorProbability_children {a : ℝ} (ha : 0 < a) (ha' : a < 1 / 2)
    (w : List Bool) (d : Bool) :
    retentionCantorProbability a (retentionCantorInterval a (w ++ [d])) =
      retentionCantorProbability a (retentionCantorInterval a w) * (1 / 2 : ℝ≥0∞) := by
  rw [retentionCantorProbability_interval ha ha', retentionCantorProbability_interval ha ha']
  simp [pow_succ]

/-- All points have mass zero, including the endpoints of retained intervals.

Math Workspace anchor: h-290982d5499652ae
-/
theorem retentionCantorProbability_singleton {a : ℝ} (ha : 0 < a) (ha' : a < 1 / 2) (x : ℝ) :
    retentionCantorProbability a {x} = 0 := by
  by_cases hx : x ∈ retentionCantorSet a
  · have hBound (n : ℕ) : retentionCantorProbability a {x} ≤ (1 / 2 : ℝ≥0∞) ^ n := by
      obtain ⟨w, hw, hxw⟩ := retentionCantorSet_subset_level a n hx
      calc
        _ ≤ retentionCantorProbability a (retentionCantorInterval a w) :=
          measure_mono (singleton_subset_iff.2 hxw)
        _ = _ := by rw [retentionCantorProbability_interval ha ha', hw]
    have hT := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (1 / 2 : ℝ≥0∞) < 1)
    exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hT hBound) bot_le
  · exact nonpos_iff_eq_zero.1 ((measure_mono (singleton_subset_iff.2 hx)).trans_eq
      (retentionCantorProbability_compl ha (by linarith)))

end MathLibrary.GeometricMeasureTheory
