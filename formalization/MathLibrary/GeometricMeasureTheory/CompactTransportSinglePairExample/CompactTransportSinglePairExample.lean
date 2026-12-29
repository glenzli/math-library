import MathLibrary.GeometricMeasureTheory.CompactTransportAtomicFlatTheorem.CompactTransportAtomicFlatTheorem

/-! # The exact scaled flat norm of two atoms -/

open Set
open scoped BigOperators ENNReal NNReal

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

variable {E : Type*} [NormedAddCommGroup E]

/-- The single table entry can take exactly the values between zero and the smaller mass. -/
theorem compact_transport_single_pair_feasible_iff (a b : ℝ≥0) (z : Unit → Unit → ℝ) :
    FinitePartialTransportFeasible (fun _ : Unit => (a : ℝ)) (fun _ : Unit => (b : ℝ)) z ↔
      z () () ∈ Icc 0 (min (a : ℝ) (b : ℝ)) := by
  constructor
  · intro h
    exact ⟨h.1 () (), le_min (by simpa using h.2.1 ()) (by simpa using h.2.2 ())⟩
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨⟩ ⟨⟩
      exact h.1
    · rintro ⟨⟩
      simpa using h.2.trans (min_le_left (a : ℝ) (b : ℝ))
    · rintro ⟨⟩
      simpa using h.2.trans (min_le_right (a : ℝ) (b : ℝ))

/-- The original linear cost of the one-entry table. -/
theorem compact_transport_single_pair_matrix_cost (scale : ℝ) (x y : E) (a b : ℝ≥0)
    (z : Unit → Unit → ℝ) :
    compactTransportAtomicMatrixCost scale (fun _ : Unit => x) (fun _ : Unit => y)
      (fun _ => a) (fun _ => b) z = (a : ℝ) + (b : ℝ) - z () () * (2 - scale * dist x y) := by
  simp [compactTransportAtomicMatrixCost]
  ring

private theorem single_pair_saving_max (m r : ℝ) (hm : 0 ≤ m) :
    ∃ t ∈ Icc 0 m, t * r = m * max r 0 ∧ ∀ u ∈ Icc 0 m, u * r ≤ m * max r 0 := by
  by_cases hr : 0 ≤ r
  · refine ⟨m, ⟨hm, le_rfl⟩, ?_, ?_⟩
    · rw [max_eq_left hr]
    · intro u hu
      rw [max_eq_left hr]
      exact mul_le_mul_of_nonneg_right hu.2 hr
  · have hr' := le_of_not_ge hr
    refine ⟨0, ⟨le_rfl, hm⟩, ?_, ?_⟩
    · rw [max_eq_right hr', mul_zero, zero_mul]
    · intro u hu
      rw [max_eq_right hr', mul_zero]
      exact mul_nonpos_of_nonneg_of_nonpos hu.1 hr'

variable [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The ambient zero-current `a[x] − b[y]`. -/
def compactTransportSinglePairCurrent (x y : E) (a b : ℝ≥0) : EuclideanZeroCurrent E :=
  compactTransportAtomicDifference (fun _ : Unit => x) (fun _ : Unit => y) (fun _ => a) (fun _ => b)

theorem compact_transport_single_pair_current_apply (x y : E) (a b : ℝ≥0) (φ : EuclideanZeroTest E) :
    compactTransportSinglePairCurrent x y a b φ = (a : ℝ) * φ x - (b : ℝ) * φ y := by
  rw [compactTransportSinglePairCurrent, compact_transport_atomic_difference_apply]
  simp [compactTransportAtomicContrast]

variable [FiniteDimensional ℝ E]

/-- The one-pair optimum uses the smaller mass when the saving is nonnegative
and zero shipments when the saving is negative.

Math Workspace anchor: h-a116e9c5cdcb4f7a
-/
theorem euclidean_scaled_flat_norm_single_pair (L : ℝ≥0) (hL : 0 < L) (x y : E) (a b : ℝ≥0) :
    let c := (a : ℝ) + (b : ℝ) - min (a : ℝ) (b : ℝ) * max (2 - (L : ℝ) * dist x y) 0
    euclideanScaledFlatNorm L (compactTransportSinglePairCurrent x y a b) = ENNReal.ofReal c ∧
      (euclideanScaledFlatNorm L (compactTransportSinglePairCurrent x y a b)).toReal = c := by
  let m := min (a : ℝ) (b : ℝ)
  let r := 2 - (L : ℝ) * dist x y
  obtain ⟨t, ht, htReward, hMax⟩ := single_pair_saving_max m r (le_min a.coe_nonneg b.coe_nonneg)
  obtain ⟨z, _, hz, _, _, hFlat, hReal, _, hMin, _⟩ :=
    exists_compact_transport_atomic_flat_theorem L hL
      (fun _ : Unit => x) (fun _ : Unit => y) (fun _ => a) (fun _ => b)
  have h0 := hMin (fun _ _ => t) ((compact_transport_single_pair_feasible_iff a b _).mpr ht)
  rw [compact_transport_single_pair_matrix_cost, compact_transport_single_pair_matrix_cost] at h0
  change (a : ℝ) + (b : ℝ) - z () () * r ≤ (a : ℝ) + (b : ℝ) - t * r at h0
  rw [htReward] at h0
  have hCost : compactTransportAtomicMatrixCost L (fun _ : Unit => x) (fun _ : Unit => y)
      (fun _ => a) (fun _ => b) z = (a : ℝ) + (b : ℝ) - m * max r 0 := by
    rw [compact_transport_single_pair_matrix_cost]
    exact le_antisymm h0 (sub_le_sub_left (hMax (z () ())
      ((compact_transport_single_pair_feasible_iff a b z).mp hz)) _)
  exact ⟨hFlat.trans (congrArg ENNReal.ofReal hCost), hReal.trans hCost⟩

section NegativeSaving

variable {I J K : Type*} [Fintype I] [Fintype J]

/-- Removing a strictly negative-reward shipment preserves feasibility and
would strictly improve a maximum if the shipment had positive weight. -/
theorem finite_partial_transport_optimal_entry_zero_of_negative_reward
    {a : I → ℝ} {b : J → ℝ} {w z : I → J → ℝ} (hz : FinitePartialTransportFeasible a b z)
    (hMax : ∀ z', FinitePartialTransportFeasible a b z' →
      finitePartialTransportReward w z' ≤ finitePartialTransportReward w z)
    {i : I} {j : J} (hNegative : w i j < 0) : z i j = 0 := by
  classical
  by_contra hn
  have hPositive : 0 < z i j := lt_of_le_of_ne (hz.1 i j) (fun h => hn h.symm)
  let z' (r : I) (c : J) := if r = i ∧ c = j then 0 else z r c
  have hLe (r : I) (c : J) : z' r c ≤ z r c := by
    by_cases h : r = i ∧ c = j
    · rw [show z' r c = 0 from if_pos h]
      exact hz.1 r c
    · rw [show z' r c = z r c from if_neg h]
  have hFeasible : FinitePartialTransportFeasible a b z' := by
    refine ⟨fun r c => ?_, fun r => ?_, fun c => ?_⟩
    · by_cases h : r = i ∧ c = j
      · rw [show z' r c = 0 from if_pos h]
      · rw [show z' r c = z r c from if_neg h]
        exact hz.1 r c
    · exact (Finset.sum_le_sum fun c _ => hLe r c).trans (hz.2.1 r)
    · exact (Finset.sum_le_sum fun r _ => hLe r c).trans (hz.2.2 c)
  have hWeighted (r : I) (c : J) : w r c * z r c ≤ w r c * z' r c := by
    by_cases h : r = i ∧ c = j
    · rw [show z' r c = 0 from if_pos h, mul_zero]
      have hNeg : w r c ≤ 0 := by
        rw [h.1, h.2]
        exact hNegative.le
      exact mul_nonpos_of_nonpos_of_nonneg hNeg (hz.1 r c)
    · rw [show z' r c = z r c from if_neg h]
  have hStrict : w i j * z i j < w i j * z' i j := by
    rw [show z' i j = 0 from if_pos ⟨rfl, rfl⟩, mul_zero]
    exact mul_neg_of_neg_of_pos hNegative hPositive
  have hRow : (∑ c, w i c * z i c) < ∑ c, w i c * z' i c :=
    Finset.sum_lt_sum (fun c _ => hWeighted i c) ⟨j, Finset.mem_univ j, hStrict⟩
  have hBetter : finitePartialTransportReward w z < finitePartialTransportReward w z' :=
    Finset.sum_lt_sum (fun r _ => Finset.sum_le_sum fun c _ => hWeighted r c)
      ⟨i, Finset.mem_univ i, hRow⟩
  exact (not_lt_of_ge (hMax z' hFeasible)) hBetter

/-- An optimal reward table never ships across a distance greater than the truncation radius. -/
theorem compact_transport_reward_maximizer_avoids_far_entry [MetricSpace K] (L : ℝ≥0) (hL : 0 < L)
    (p : I → K) (q : J → K) {a : I → ℝ} {b : J → ℝ} {z : I → J → ℝ}
    (hz : FinitePartialTransportFeasible a b z)
    (hMax : ∀ z', FinitePartialTransportFeasible a b z' →
      finitePartialTransportReward (fun r c => 2 - (L : ℝ) * dist (p r) (q c)) z' ≤
        finitePartialTransportReward (fun r c => 2 - (L : ℝ) * dist (p r) (q c)) z)
    {i : I} {j : J} (hFar : 2 / (L : ℝ) < dist (p i) (q j)) : z i j = 0 := by
  have hm := (div_lt_iff₀ (NNReal.coe_pos.mpr hL)).mp hFar
  rw [mul_comm] at hm
  exact finite_partial_transport_optimal_entry_zero_of_negative_reward hz hMax (sub_neg.mpr hm)

end NegativeSaving

private abbrev textbookTable (_ _ : Unit) : ℝ := 2

/-- The original example ships two units, paying two for transport and one for unmatched mass. -/
theorem compact_transport_textbook_single_pair_shipment_and_cost :
    FinitePartialTransportFeasible (fun _ : Unit => ((3 : ℝ≥0) : ℝ))
      (fun _ : Unit => ((2 : ℝ≥0) : ℝ)) textbookTable ∧
    (3 : ℝ) + 2 - 2 * (∑ i : Unit, ∑ j : Unit, textbookTable i j) = 1 ∧
    (1 : ℝ) * (∑ i : Unit, ∑ j : Unit, dist (0 : ℝ) 1 * textbookTable i j) = 2 ∧
    compactTransportAtomicMatrixCost 1 (fun _ : Unit => (0 : ℝ)) (fun _ : Unit => 1)
      (fun _ => 3) (fun _ => 2) textbookTable = 3 := by
  refine ⟨(compact_transport_single_pair_feasible_iff 3 2 textbookTable).mpr ?_, ?_, ?_, ?_⟩
  · norm_num [Set.mem_Icc]
  · norm_num
  · norm_num [Real.dist_eq]
  · rw [compact_transport_single_pair_matrix_cost]
    norm_num [Real.dist_eq]

theorem compact_transport_textbook_single_pair_flat_value :
    (euclideanScaledFlatNorm 1 (compactTransportSinglePairCurrent (0 : ℝ) 1 3 2)).toReal = 3 := by
  have h := (euclidean_scaled_flat_norm_single_pair 1 (by norm_num) (0 : ℝ) 1 3 2).2
  norm_num [Real.dist_eq, max_def, min_def] at h
  exact h

end MathLibrary.GeometricMeasureTheory
