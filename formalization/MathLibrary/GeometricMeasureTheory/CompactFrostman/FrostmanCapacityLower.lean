import MathLibrary.GeometricMeasureTheory.DyadicContentComparison.DyadicCoverCosts

namespace MathLibrary.GeometricMeasureTheory

open Function MeasureTheory Metric Set
open scoped BigOperators ENNReal

/-- At a positive exponent, content zero forces Hausdorff measure zero.
Sufficiently small total covering cost bounds every individual diameter.

Math Workspace anchor: h-4d74a853257db385
-/
theorem hausdorffMeasure_eq_zero_of_hausdorffContent_eq_zero {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {s : ℝ} (hs : 0 < s) {E : Set X}
    (hContent : hausdorffContent s E = 0) : μH[s] E = 0 := by
  let m (U : Set X) := ediam U ^ s
  have hExtend : extend (fun U : Set X => fun _ : ediam U ≤ (⊤ : ℝ≥0∞) => m U) = m := by
    funext U
    simp [MeasureTheory.extend]
  have hEmpty : m ∅ = 0 := by simp [m,ENNReal.zero_rpow_of_pos hs]
  change OuterMeasure.mkMetric'.pre m ⊤ E = 0 at hContent
  rw [OuterMeasure.mkMetric'.pre,hExtend,OuterMeasure.boundedBy_eq_ofFunction hEmpty,
    OuterMeasure.ofFunction_apply] at hContent
  rw [Measure.hausdorffMeasure_apply]
  apply le_antisymm _ bot_le
  refine iSup₂_le fun r hr => ?_
  let a : ℝ≥0∞ := ⨅ (U : ℕ → Set X) (_ : E ⊆ ⋃ n,U n) (_ : ∀ n, ediam (U n) ≤ r),
    ∑' n, ⨆ _ : (U n).Nonempty, ediam (U n)^s
  change a ≤ 0
  by_contra! ha
  have hSelect : (⨅ (U : ℕ → Set X) (_ : E ⊆ ⋃ i,U i), ∑' i,m (U i)) < min a (r^s) := by
    rw [hContent]
    exact lt_min ha (ENNReal.rpow_pos_of_nonneg hr hs.le)
  obtain ⟨U,hChooseCover⟩ := iInf_lt_iff.1 hSelect
  obtain ⟨hCover,hCost⟩ := iInf_lt_iff.1 hChooseCover
  have hCut (n : ℕ) : ediam (U n) ≤ r := by
    apply ((ENNReal.rpow_lt_rpow_iff hs).1 _).le
    exact (ENNReal.le_tsum n).trans_lt (hCost.trans_le (min_le_right _ _))
  have hA : a ≤ ∑' i,m (U i) :=
    iInf_le_of_le U (iInf_le_of_le hCover (iInf_le_of_le hCut
      (ENNReal.tsum_le_tsum fun _ => iSup_le fun _ => le_rfl)))
  exact (hA.trans_lt (hCost.trans_le (min_le_left _ _))).false

/-- Math Workspace anchor: h-4d74a853257db385
-/
theorem dyadicSubcube_eq_label {d : ℕ} (s : ℝ)
    (q : DyadicEuclideanCube d) (p : DyadicSubcubeCode d) :
    dyadicSubcube q p = (DyadicEuclideanCube.partition s).label p.1 q p.2 := by
  obtain ⟨n,u⟩ := p
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    change Unit ⊕ ((Fin d → Fin 2) × PartitionNode (Fin d → Fin 2) n) at u
    rcases u with ⟨⟩ | ⟨i,u⟩
    · rfl
    · change dyadicSubcube (q.child i) ⟨n,u⟩ =
        (DyadicEuclideanCube.partition s).label n (q.child i) u
      exact ih (q.child i) u

/-- The lower content constant bounds the capacity at every finite depth.

Math Workspace anchor: h-4d74a853257db385
-/
theorem dyadic_capacity_ge_scaled_hausdorffContent {d : ℕ} (hd : 0 < d)
    {s : ℝ} (hs : 0 < s) (q : DyadicEuclideanCube d) {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : E ⊆ q.cell) (N : ℕ) :
    ENNReal.ofReal ((d : ℝ)^(-s/2))*hausdorffContent s E ≤
      ENNReal.ofReal ((DyadicEuclideanCube.partition s).capacity E N q) := by
  classical
  let T := DyadicEuclideanCube.partition (d := d) s
  obtain ⟨pick,hCover,hCost⟩ := T.exists_cover_cost_eq_capacity E N q
  let W (p : PartitionNode (Fin d → Fin 2) N) : Option (DyadicSubcubeCode d) :=
    if pick p then some ⟨N,p⟩ else none
  have hW : E ⊆ ⋃ p, dyadicCoverPiece q (W p) := by
    intro x hx
    obtain ⟨p,hSelect,hxCell⟩ := hCover x ⟨hx,hE hx⟩
    refine mem_iUnion.2 ⟨p,?_⟩
    simpa only [W,hSelect,if_true,dyadicCoverPiece,dyadicSubcube_eq_label s] using hxCell
  calc
    _ ≤ dyadicContent s q E := dyadicContent_lower_bound hd hs q E
    _ ≤ ∑' p, dyadicCoverCost s q (W p) := dyadicContent_le_countableCover s q W hW
    _ = ENNReal.ofReal (T.cost N q pick) := by
      rw [tsum_fintype, FinitePartition.cost,
        ENNReal.ofReal_sum_of_nonneg (fun p _ =>
          ite_nonneg (T.weight_nonneg _) (by norm_num))]
      apply Finset.sum_congr rfl
      intro p _
      by_cases hp : pick p = true
      · simp [W,hp,dyadicCoverCost,dyadicSubcube_eq_label s,T,DyadicEuclideanCube.partition]
      · simp [W,hp,dyadicCoverCost]
    _ = _ := congrArg ENNReal.ofReal hCost

end MathLibrary.GeometricMeasureTheory
