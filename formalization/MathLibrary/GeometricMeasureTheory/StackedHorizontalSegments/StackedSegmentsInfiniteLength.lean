import MathLibrary.GeometricMeasureTheory.StackedHorizontalSegments.StackedHorizontalSegments

namespace MathLibrary.GeometricMeasureTheory

open Function MeasureTheory Metric Set
open scoped ENNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "μ" => (Measure.hausdorffMeasure 1 : Measure Plane)

/-- Every sufficiently small ball at an interior bottom point contains
infinitely many disjoint horizontal segments with the same length r.

Math Workspace anchor: h-afc6d2fdbbcf42b1
-/
theorem stackedHorizontalSegments_small_ball_eq_top {s r : ℝ} (hr : 0 < r)
    (hInterval : Icc (s-r/2) (s+r/2) ⊆ Icc (-1 : ℝ) 1) :
    μ (stackedHorizontalSegments ∩ ball (stackedSegmentPoint 0 s) r) = ∞ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2/r)
  let j (n : ℕ) := N+n+1
  let h (n : ℕ) := stackedSegmentHeight (j n)
  have hj (n : ℕ) : j n ≠ 0 := by dsimp [j]; omega
  have hjPos (n : ℕ) : 0 < (j n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (hj n)
  have hh (n : ℕ) : h n = 1/(j n : ℝ) := if_neg (hj n)
  have hhPos (n : ℕ) : 0 < h n := by rw [hh]; positivity
  have hTiny (n : ℕ) : h n < r/2 := by
    have hNj : (N : ℝ) ≤ (j n : ℝ) := by exact_mod_cast (show N ≤ j n by dsimp [j]; omega)
    have hjMul : 2 < (j n : ℝ)*r := (div_lt_iff₀ hr).1 (hN.trans_le hNj)
    rw [hh, div_lt_iff₀ (hjPos n)]
    nlinarith only [hjMul]
  let T (n : ℕ) := stackedSegmentPoint (h n) '' Icc (s-r/2) (s+r/2)
  have hTmeas (n : ℕ) : MeasurableSet (T n) :=
    (isCompact_Icc.image (isometry_stackedSegmentPoint (h n)).continuous).measurableSet
  have hCover : ⋃ n, T n ⊆ stackedHorizontalSegments ∩ ball (stackedSegmentPoint 0 s) r := by
    refine iUnion_subset fun n z hz => ?_
    rcases hz with ⟨t, ht, rfl⟩
    refine ⟨mem_iUnion.2 ⟨j n, t, hInterval ht, rfl⟩, ?_⟩
    have hHorizontal : |t-s| ≤ r/2 := abs_le.2
      ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
    change dist (stackedSegmentPoint (h n) t) (stackedSegmentPoint 0 s) < r
    calc
      _ ≤ dist (stackedSegmentPoint (h n) t) (stackedSegmentPoint (h n) s) +
          dist (stackedSegmentPoint (h n) s) (stackedSegmentPoint 0 s) := dist_triangle _ _ _
      _ = |t-s| + h n := by
        rw [(isometry_stackedSegmentPoint (h n)).dist_eq, Real.dist_eq,
          stackedSegmentPoint_dist_heights, sub_zero, abs_of_pos (hhPos n)]
      _ < r := by linarith only [hHorizontal, hTiny n]
  have hDisj : Pairwise (Disjoint on T) := by
    intro n k hnk
    refine Set.disjoint_left.2 ?_
    rintro z ⟨x, _, hx⟩ ⟨y, _, hy⟩
    have hEq := congrArg (fun p : Plane => p 1) (hx.trans hy.symm)
    have hHeights : h n = h k := by
      simpa only [(stackedSegmentPoint_coordinates (h n) x).2,
        (stackedSegmentPoint_coordinates (h k) y).2] using hEq
    rw [hh n, hh k, one_div, one_div] at hHeights
    have hIndices : j n = j k := by exact_mod_cast (inv_inj.mp hHeights)
    apply hnk
    dsimp [j] at hIndices
    omega
  have hMeasure (n : ℕ) : μ (T n) = ENNReal.ofReal r := by
    change μ (stackedSegmentPoint (h n) '' Icc (s-r/2) (s+r/2)) = _
    rw [(isometry_stackedSegmentPoint (h n)).hausdorffMeasure_image (Or.inl zero_le_one),
      hausdorffMeasure_real, Real.volume_Icc]
    congr 1
    ring
  have hInf : μ (⋃ n, T n) = ∞ := by
    rw [measure_iUnion hDisj hTmeas]
    simp_rw [hMeasure]
    exact ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.ofReal_pos.mpr hr).ne'
  exact top_unique (hInf ▸ measure_mono hCover)

/-- Every positive-radius ball centered at an interior point of the base
has infinite length on the countably rectifiable set.

Math Workspace anchor: h-afc6d2fdbbcf42b1
-/
theorem stackedHorizontalSegments_ball_eq_top {s r : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1)
    (hr : 0 < r) : μ (stackedHorizontalSegments ∩ ball (stackedSegmentPoint 0 s) r) = ∞ := by
  let ρ := min (min (s+1) (1-s)) r
  have hρ : 0 < ρ := lt_min (lt_min (by linarith only [hs.1]) (by linarith only [hs.2])) hr
  have hA : ρ ≤ s+1 := (min_le_left _ _).trans (min_le_left _ _)
  have hB : ρ ≤ 1-s := (min_le_left _ _).trans (min_le_right _ _)
  have hInterval : Icc (s-ρ/2) (s+ρ/2) ⊆ Icc (-1 : ℝ) 1 :=
    Icc_subset_Icc (by linarith only [hA,hρ]) (by linarith only [hB,hρ])
  have hMon : μ (stackedHorizontalSegments ∩ ball (stackedSegmentPoint 0 s) ρ) ≤
      μ (stackedHorizontalSegments ∩ ball (stackedSegmentPoint 0 s) r) :=
    measure_mono (inter_subset_inter_right stackedHorizontalSegments (ball_subset_ball (min_le_right _ _)))
  rw [stackedHorizontalSegments_small_ball_eq_top hρ hInterval] at hMon
  exact top_unique hMon

/-- The Hausdorff measure restricted to the stack fails the local
finiteness hypothesis at the middle of its base segment.

Math Workspace anchor: h-afc6d2fdbbcf42b1
-/
theorem stackedHorizontalSegments_not_locallyFinite :
    ¬ IsLocallyFiniteMeasure ((μ).restrict stackedHorizontalSegments) := by
  intro h
  let ν := (μ).restrict stackedHorizontalSegments
  letI : IsLocallyFiniteMeasure ν := h
  let x := stackedSegmentPoint 0 0
  obtain ⟨U, hxU, hU, hFin⟩ := ν.exists_isOpen_measure_lt_top x
  obtain ⟨r, hr, hSub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hxU)
  have hInf : ν (ball x r) = ∞ := by
    change ((μ).restrict stackedHorizontalSegments) (ball (stackedSegmentPoint 0 0) r) = ∞
    rw [Measure.restrict_apply measurableSet_ball, inter_comm,
      stackedHorizontalSegments_ball_eq_top (by norm_num : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1) hr]
  exact hFin.not_ge (hInf ▸ measure_mono hSub)

end MathLibrary.GeometricMeasureTheory
