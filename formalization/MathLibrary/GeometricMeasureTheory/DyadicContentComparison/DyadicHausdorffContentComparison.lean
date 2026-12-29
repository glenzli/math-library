import MathLibrary.GeometricMeasureTheory.DyadicContentComparison.DyadicCoverReplacement

namespace MathLibrary.GeometricMeasureTheory

open Set Metric MeasureTheory
open scoped ENNReal

/-- Any finite or countable diameter cover can be replaced by a genuine
countable dyadic subcube cover. The individual positive errors for
zero-diameter pieces have total less than the prescribed error.

Math Workspace anchor: h-d45ec8d67ccc514d
-/
theorem exists_countable_dyadicCoverReplacement {d : ℕ} {ι : Type*} [Countable ι] {s : ℝ}
    (hs : 0 < s) (q : DyadicEuclideanCube d) {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : E ⊆ q.cell) (U : ι → Set (EuclideanSpace ℝ (Fin d))) (hCover : E ⊆ ⋃ i, U i)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ V : ℕ → Option (DyadicSubcubeCode d), E ⊆ ⋃ n, dyadicCoverPiece q (V n) ∧
      ∑' n, dyadicCoverCost s q (V n) ≤ dyadicUpperFactor d s * (∑' i, (ediam (U i))^s) + ε := by
  classical
  obtain ⟨δ, hδPos, hδSum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ι
  choose W hWCover hWCost using fun i : ι =>
    exists_dyadicCoverReplacement hs q (U := U i ∩ E) (inter_subset_right.trans hE) (hδPos i)
  let chosen (p : ι × DyadicCoverSlot d) := W p.1 p.2
  obtain ⟨V, hUnion, hTotal⟩ := exists_nat_dyadicCover_of_countable s q chosen
  refine ⟨V, ?_, ?_⟩
  · rw [hUnion]
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hCover hx)
    obtain ⟨a, ha⟩ := mem_iUnion.1 (hWCover i ⟨hi, hx⟩)
    exact mem_iUnion.2 ⟨(i, a), ha⟩
  · rw [hTotal]
    change (∑' p : ι × DyadicCoverSlot d, dyadicCoverCost s q (W p.1 p.2)) ≤ _
    rw [ENNReal.tsum_prod (f := fun i a => dyadicCoverCost s q (W i a))]
    have hEach (i : ι) :
        (∑' a, dyadicCoverCost s q (W i a)) ≤ dyadicUpperFactor d s * (ediam (U i))^s + δ i := by
      rw [tsum_fintype]
      apply (hWCost i).trans
      have hDiam := ENNReal.rpow_le_rpow (ediam_mono (inter_subset_left : U i ∩ E ⊆ U i)) hs.le
      exact add_le_add (mul_le_mul_right hDiam _) le_rfl
    calc
      _ ≤ ∑' i, (dyadicUpperFactor d s * (ediam (U i))^s + δ i) := ENNReal.tsum_le_tsum hEach
      _ = dyadicUpperFactor d s * (∑' i, (ediam (U i))^s) + (∑' i, δ i) := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
      _ ≤ _ := add_le_add le_rfl hδSum.le

private theorem hausdorffContent_eq_inf_of_actual_covers {d : ℕ} {s : ℝ} (hs : 0 < s)
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    hausdorffContent s E =
      ⨅ V : {U : ℕ → Set (EuclideanSpace ℝ (Fin d)) // E ⊆ ⋃ i, U i}, ∑' i, (ediam (V.val i))^s := by
  let m (U : Set (EuclideanSpace ℝ (Fin d))) := ediam U ^ s
  have hExtend : extend (fun U : Set (EuclideanSpace ℝ (Fin d)) =>
      fun _ : ediam U ≤ (⊤ : ℝ≥0∞) => m U) = m := by
    funext U
    simp [extend]
  have hEmpty : m ∅ = 0 := by simp [m, ENNReal.zero_rpow_of_pos hs]
  change OuterMeasure.mkMetric'.pre m ⊤ E = _
  rw [OuterMeasure.mkMetric'.pre, hExtend, OuterMeasure.boundedBy_eq_ofFunction hEmpty,
    OuterMeasure.ofFunction_apply, iInf_subtype']

/-- The upper bound holds for all sets in the fixed half-open root, with the
coefficient `3^d 2^s` and no restriction on the size of the diameter cover.

Math Workspace anchor: h-d45ec8d67ccc514d
-/
theorem dyadicContent_upper_bound {d : ℕ} {s : ℝ} (hs : 0 < s) (q : DyadicEuclideanCube d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : E ⊆ q.cell) :
    dyadicContent s q E ≤ dyadicUpperFactor d s * hausdorffContent s E := by
  letI : Nonempty {U : ℕ → Set (EuclideanSpace ℝ (Fin d)) // E ⊆ ⋃ i, U i} :=
    ⟨⟨fun _ => E, subset_iUnion (fun _ : ℕ => E) 0⟩⟩
  have hFactor : dyadicUpperFactor d s ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [hausdorffContent_eq_inf_of_actual_covers hs E, ENNReal.mul_iInf (fun h => (hFactor h).elim)]
  refine le_iInf fun U => ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨V, hV, hCost⟩ := exists_countable_dyadicCoverReplacement hs q hE U.val U.property (ENNReal.coe_pos.2 hε)
  exact (dyadicContent_le_countableCover s q V hV).trans hCost

/-- The two original content comparisons, with their exact dimension and
exponent constants.

Math Workspace anchor: h-d45ec8d67ccc514d
-/
theorem dyadicContent_compare_hausdorffContent {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    (q : DyadicEuclideanCube d) {E : Set (EuclideanSpace ℝ (Fin d))} (hE : E ⊆ q.cell) :
    ENNReal.ofReal ((d : ℝ)^(-s/2)) * hausdorffContent s E ≤ dyadicContent s q E ∧
    dyadicContent s q E ≤ ENNReal.ofReal ((3 : ℝ)^d * (2 : ℝ)^s) * hausdorffContent s E :=
  ⟨dyadicContent_lower_bound hd hs q E, dyadicContent_upper_bound hs q hE⟩

end MathLibrary.GeometricMeasureTheory
