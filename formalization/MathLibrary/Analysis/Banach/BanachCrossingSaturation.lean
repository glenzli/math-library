import MathLibrary.Analysis.Banach.BanachCrossingExceptionalValues
import MathLibrary.Analysis.Banach.StrictCrossingRefinement
import MathLibrary.Analysis.MetricCurveSampling
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

namespace MathLibrary.Analysis

open Set Filter Topology
open scoped ENNReal

private theorem exists_pos_le_finite_family {ι : Type*} [Fintype ι]
    (r : ι → ℝ) (hr : ∀ i, 0 < r i) : ∃ δ > 0, ∀ i, δ ≤ r i := by
  classical
  by_cases hNonempty : Nonempty ι
  · letI := hNonempty
    obtain ⟨i, _, hMin⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
    exact ⟨r i, hr i, fun j => hMin j (Finset.mem_univ j)⟩
  · exact ⟨1, zero_lt_one, fun i => (hNonempty ⟨i⟩).elim⟩

/-- The strict crossing between two distant nodes produces an actual edge
strictly straddling the level, by refining the interval's two-node grid. -/
private theorem exists_crossing_in_node_block {v : ℕ → ℝ} {p q n : ℕ} {y : ℝ}
    (hpq : p < q) (hq : q ≤ n) (hCross : y ∈ uIoo (v p) (v q))
    (hAvoid : ∀ i ∈ Iic n, v i ≠ y) :
    ∃ i ∈ Ico p q, y ∈ uIoo (v i) (v (i + 1)) := by
  let len := q - p
  let shifted (i : ℕ) := v (p + i)
  let twoNodes (i : ℕ) := i * len
  have lenPositive : 0 < len := Nat.sub_pos_of_lt hpq
  have orderedTwo : StrictMonoOn twoNodes (Iic (1 : ℕ)) :=
    fun _ _ _ _ h => Nat.mul_lt_mul_of_pos_right h lenPositive
  have twoBounded (i : ℕ) (hi : i ∈ Iic (1 : ℕ)) : twoNodes i ≤ len := by
    simpa only [twoNodes, one_mul] using (Nat.mul_le_mul hi (le_refl len))
  have shiftedAvoids (i : ℕ) (hi : i ∈ Iic len) : shifted i ≠ y := by
    change i ≤ q - p at hi
    exact hAvoid (p + i) (mem_Iic.mpr (by omega))
  have coarseOne : 1 ≤ strict_crossing_count (shifted ∘ twoNodes) 1 y := by
    apply one_le_encard_iff_nonempty.mpr
    refine ⟨0, Nat.zero_lt_one, ?_⟩
    change y ∈ uIoo (v (p + 0 * len)) (v (p + 1 * len))
    simpa only [zero_mul, add_zero, one_mul, len, Nat.add_sub_of_le hpq.le] using hCross
  have fineOne := coarseOne.trans
    (strict_crossing_count_le_ordered_refinement orderedTwo twoBounded shiftedAvoids)
  have fineNonempty : ({i : ℕ | i < len ∧ y ∈ uIoo (shifted i) (shifted (i + 1))}).Nonempty :=
    one_le_encard_iff_nonempty.mp fineOne
  obtain ⟨i, hi, hBetween⟩ := fineNonempty
  change i < q - p at hi
  refine ⟨p + i, ⟨by omega, by omega⟩, ?_⟩
  simpa only [shifted, Nat.add_assoc] using hBetween

/-- Any prescribed finite number of distinct interior preimages yields at
least that many strict crossings when the grid nodes approximate every point
closely enough and none of the grid nodes has the given level. -/
theorem strict_crossing_count_ge_on_sufficiently_dense_grids
    {f : ℝ → ℝ} {a b y : ℝ} (hf : ContinuousOn f (Icc a b))
    (hLeft : f a ≠ y) (hRight : f b ≠ y)
    (hOutside : y ∉ f '' {t ∈ Ioo a b | IsLocalExtrOn f (Icc a b) t})
    (k : ℕ) (hk : (k : ℕ∞) ≤ ({t ∈ Icc a b | f t = y}).encard) :
    ∃ δ > 0, ∀ grid : MetricCurveGrid a b,
      (∀ x ∈ Icc a b, ∃ i ≤ grid.segmentCount, dist (grid.node i) x < δ) →
      (∀ i ∈ Iic grid.segmentCount, f (grid.node i) ≠ y) →
      (k : ℕ∞) ≤ strict_crossing_count (f ∘ grid.node) grid.segmentCount y := by
  classical
  have univCard : (univ : Set (Fin k)).encard = (k : ℕ∞) := by
    rw [encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  have enoughPoints : (univ : Set (Fin k)).encard ≤ ({t ∈ Icc a b | f t = y}).encard := by
    simpa only [univCard] using hk
  obtain ⟨preimage, hMaps, hInjective⟩ :=
    (finite_univ : (univ : Set (Fin k)).Finite).exists_injOn_of_encard_le enoughPoints
  have hPreimage (i : Fin k) : preimage i ∈ Icc a b ∧ f (preimage i) = y :=
    hMaps (mem_univ i)
  have interior (i : Fin k) : preimage i ∈ Ioo a b := by
    have hi := hPreimage i
    constructor
    · refine lt_of_le_of_ne hi.1.1 (fun h => hLeft ?_)
      simpa only [h] using hi.2
    · refine lt_of_le_of_ne hi.1.2 (fun h => hRight ?_)
      simpa only [← h] using hi.2
  let gap (p : Fin k × Fin k) : ℝ :=
    if p.1 = p.2 then 1 else |preimage p.1 - preimage p.2|
  have gapPositive (p : Fin k × Fin k) : 0 < gap p := by
    by_cases hp : p.1 = p.2
    · simp [gap, hp]
    · simpa only [gap, if_neg hp, abs_pos, sub_ne_zero] using (injOn_univ.mp hInjective).ne hp
  obtain ⟨separation, hSeparation, hGap⟩ := exists_pos_le_finite_family gap gapPositive
  let radius := separation / 3
  let neighborhood (i : Fin k) := Ioo (preimage i - radius) (preimage i + radius)
  have neighborhoodOpen (i : Fin k) : IsOpen (neighborhood i) := isOpen_Ioo
  have centerMem (i : Fin k) : preimage i ∈ neighborhood i := by
    change preimage i - radius < preimage i ∧ preimage i < preimage i + radius
    dsimp [radius]
    constructor <;> linarith
  have neighborhoodsDisjoint {i j : Fin k} (hij : i ≠ j) :
      Disjoint (neighborhood i) (neighborhood j) := by
    refine disjoint_left.mpr fun x hxI hxJ => ?_
    have hDist : separation ≤ |preimage i - preimage j| := by
      simpa only [gap, if_neg hij] using hGap (i, j)
    have hILower : preimage i - radius < x := hxI.1
    have hIUpper : x < preimage i + radius := hxI.2
    have hJLower : preimage j - radius < x := hxJ.1
    have hJUpper : x < preimage j + radius := hxJ.2
    dsimp [radius] at hILower hIUpper hJLower hJUpper
    exact (not_lt_of_ge hDist) (abs_lt.mpr ⟨by linarith, by linarith⟩)
  have signSamples (i : Fin k) :
      ∃ low high : ℝ, low ∈ neighborhood i ∩ Ioo a b ∧ f low < y ∧
        high ∈ neighborhood i ∩ Ioo a b ∧ y < f high := by
    obtain ⟨⟨low, hLowInside, hLow⟩, ⟨high, hHighInside, hHigh⟩⟩ :=
      exists_strict_signs_near_preimage (interior i) (hPreimage i).2 hOutside
        ((neighborhoodOpen i).mem_nhds (centerMem i))
    exact ⟨low, high, hLowInside, hLow, hHighInside, hHigh⟩
  choose low high lowInside lowValue highInside highValue using signSamples
  have stableBall (i : Fin k) (x : ℝ) (hx : x ∈ neighborhood i ∩ Ioo a b)
      {V : Set ℝ} (hV : V ∈ 𝓝 (f x)) :
      ∃ r > 0, Metric.ball x r ⊆ neighborhood i ∩ f ⁻¹' V := by
    have hAt : ContinuousAt f x := hf.continuousAt (Icc_mem_nhds hx.2.1 hx.2.2)
    exact Metric.mem_nhds_iff.mp
      (inter_mem ((neighborhoodOpen i).mem_nhds hx.1) (hAt.preimage_mem_nhds hV))
  choose lowerRadius lowerPos lowerBall using fun i =>
    stableBall i (low i) (lowInside i) (Iio_mem_nhds (lowValue i))
  choose upperRadius upperPos upperBall using fun i =>
    stableBall i (high i) (highInside i) (Ioi_mem_nhds (highValue i))
  obtain ⟨δ, hδ, δBound⟩ := exists_pos_le_finite_family
    (fun i => min (lowerRadius i) (upperRadius i))
    (fun i => lt_min (lowerPos i) (upperPos i))
  refine ⟨δ, hδ, ?_⟩
  intro grid hProximity hAvoid
  have chooseNode (i : Fin k) (x : ℝ) (hx : x ∈ Icc a b)
      {r : ℝ} (hr : δ ≤ r) {V : Set ℝ}
      (hBall : Metric.ball x r ⊆ neighborhood i ∩ f ⁻¹' V) :
      ∃ j ≤ grid.segmentCount, grid.node j ∈ neighborhood i ∧ f (grid.node j) ∈ V := by
    obtain ⟨j, hj, hDist⟩ := hProximity x hx
    exact ⟨j, hj, hBall (Metric.mem_ball.mpr (hDist.trans_le hr))⟩
  choose lowNode lowNodeBound lowNodeInside lowNodeValue using fun i =>
    chooseNode i (low i) (Ioo_subset_Icc_self (lowInside i).2)
      ((δBound i).trans (min_le_left _ _)) (lowerBall i)
  choose highNode highNodeBound highNodeInside highNodeValue using fun i =>
    chooseNode i (high i) (Ioo_subset_Icc_self (highInside i).2)
      ((δBound i).trans (min_le_right _ _)) (upperBall i)
  have nodeBlock (i : Fin k) : ∃ l r : ℕ, l < r ∧ r ≤ grid.segmentCount ∧
      grid.node l ∈ neighborhood i ∧ grid.node r ∈ neighborhood i ∧
      y ∈ uIoo (f (grid.node l)) (f (grid.node r)) := by
    have hLow : f (grid.node (lowNode i)) < y := lowNodeValue i
    have hHigh : y < f (grid.node (highNode i)) := highNodeValue i
    have distinct : lowNode i ≠ highNode i := by
      intro h
      rw [h] at hLow
      exact hHigh.not_ge hLow.le
    rcases lt_or_gt_of_ne distinct with hOrder | hOrder
    · exact ⟨lowNode i, highNode i, hOrder, highNodeBound i, lowNodeInside i, highNodeInside i,
        mem_uIoo_of_lt hLow hHigh⟩
    · exact ⟨highNode i, lowNode i, hOrder, lowNodeBound i, highNodeInside i, lowNodeInside i,
        mem_uIoo_of_gt hLow hHigh⟩
  have crossingInNeighborhood (i : Fin k) : ∃ j < grid.segmentCount,
      y ∈ uIoo (f (grid.node j)) (f (grid.node (j + 1))) ∧ grid.node j ∈ neighborhood i := by
    obtain ⟨l, r, hOrder, rBound, lInside, rInside, hAcross⟩ := nodeBlock i
    obtain ⟨j, hj, hCross⟩ := exists_crossing_in_node_block
      (v := f ∘ grid.node) hOrder rBound hAcross hAvoid
    have jBound := hj.2.trans_le rBound
    have lBefore : grid.node l ≤ grid.node j :=
      grid.ordered.monotoneOn (hOrder.le.trans rBound) jBound.le hj.1
    have rAfter : grid.node j ≤ grid.node r :=
      grid.ordered.monotoneOn jBound.le rBound hj.2.le
    exact ⟨j, jBound, hCross, ⟨lInside.1.trans_le lBefore, rAfter.trans_lt rInside.2⟩⟩
  choose crossing crossingBound crossingSign crossingInside using crossingInNeighborhood
  have crossingsInjective : Function.Injective crossing := by
    intro i j hEqual
    by_contra hNe
    have insideOther : grid.node (crossing i) ∈ neighborhood j := by
      simpa only [hEqual] using crossingInside j
    exact disjoint_left.mp (neighborhoodsDisjoint hNe) (crossingInside i) insideOther
  have crossingMap : MapsTo crossing univ
      {j : ℕ | j < grid.segmentCount ∧ y ∈ uIoo (f (grid.node j)) (f (grid.node (j + 1)))} :=
    fun i _ => ⟨crossingBound i, crossingSign i⟩
  change (k : ℕ∞) ≤ ({j : ℕ | j < grid.segmentCount ∧
    y ∈ uIoo (f (grid.node j)) (f (grid.node (j + 1)))}).encard
  simpa only [univCard] using encard_le_encard_of_injOn crossingMap crossingsInjective.injOn

end MathLibrary.Analysis
