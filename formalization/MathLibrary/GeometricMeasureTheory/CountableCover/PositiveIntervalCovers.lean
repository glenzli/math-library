import Mathlib.Topology.MetricSpace.HausdorffDimension

namespace MathLibrary.GeometricMeasureTheory

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal MeasureTheory

/-- For a positive exponent the singleton cover has zero cost at each cutoff.

Math Workspace anchor: h-40c3cbc83eb9ae2e
-/
theorem hausdorff_pre_countable_eq_zero_of_pos {X : Type*} [EMetricSpace X]
    {E : Set X} (hE : E.Countable) {s : ℝ} (hs : 0 < s) (δ : ℝ≥0∞) :
    OuterMeasure.mkMetric'.pre (fun U : Set X => ediam U ^ s) δ E = 0 := by
  let μ := OuterMeasure.mkMetric'.pre (fun U : Set X => ediam U ^ s) δ
  apply (measure_null_iff_singleton (μ := μ) hE).2
  intro x _
  refine le_antisymm ?_ bot_le
  have hsize : ediam ({x} : Set X) ≤ δ := by simp
  simpa only [ediam_singleton, ENNReal.zero_rpow_of_pos hs] using
    (OuterMeasure.mkMetric'.pre_le (m := fun U : Set X => ediam U ^ s) hsize)

/-- Cover a countable real set by the actual textbook intervals of lengths
`min δ ((ε * (1/2)^(j+1))^(1/s))`. The same lengths work in the open and
closed versions, and both sums of actual diameter powers are at most ε.
The centers enumerate the given set exactly whenever it is nonempty.

Math Workspace anchor: h-40c3cbc83eb9ae2e
-/
theorem countable_exists_positive_interval_covers {E : Set ℝ} (hE : E.Countable)
    {s δ ε : ℝ} (hs : 0 < s) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ q : ℕ → ℝ, (E.Nonempty → range q = E) ∧
      let d (j : ℕ) := min δ ((ε * (1 / 2 : ℝ)^(j + 1))^(1 / s))
      let U (j : ℕ) := Ioo (q j - d j / 2) (q j + d j / 2)
      let K (j : ℕ) := Icc (q j - d j / 2) (q j + d j / 2)
      E ⊆ ⋃ j, U j ∧ E ⊆ ⋃ j, K j ∧
        (∀ j, 0 < d j ∧ d j ≤ δ ∧ ediam (U j) = ENNReal.ofReal (d j) ∧
          ediam (K j) = ENNReal.ofReal (d j)) ∧
        (∑' j, ediam (U j) ^ s) ≤ ENNReal.ofReal ε ∧ (∑' j, ediam (K j) ^ s) ≤ ENNReal.ofReal ε := by
  have hEnumerate : ∃ q : ℕ → ℝ, E ⊆ range q ∧ (E.Nonempty → range q = E) := by
    by_cases hNonempty : E.Nonempty
    · obtain ⟨q, hEq⟩ := hE.exists_eq_range hNonempty
      exact ⟨q, hEq.le, fun _ => hEq.symm⟩
    · exact ⟨fun _ => 0, by simp [not_nonempty_iff_eq_empty.mp hNonempty],
        fun h => (hNonempty h).elim⟩
  obtain ⟨q, hq, hExact⟩ := hEnumerate
  let a (j : ℕ) := ε * (1 / 2 : ℝ)^(j + 1)
  let d (j : ℕ) := min δ ((a j)^(1 / s))
  let U (j : ℕ) := Ioo (q j - d j / 2) (q j + d j / 2)
  let K (j : ℕ) := Icc (q j - d j / 2) (q j + d j / 2)
  have ha (j : ℕ) : 0 < a j := by dsimp only [a]; positivity
  have hd (j : ℕ) : 0 < d j := lt_min hδ (Real.rpow_pos_of_pos (ha j) _)
  have hopen : E ⊆ ⋃ j, U j := by
    intro x hx
    obtain ⟨j, rfl⟩ := hq hx
    exact mem_iUnion.2 ⟨j, ⟨by linarith [hd j], by linarith [hd j]⟩⟩
  have hclosed : E ⊆ ⋃ j, K j := hopen.trans (iUnion_mono fun _ => Ioo_subset_Icc_self)
  have hediam (j : ℕ) :
      ediam (U j) = ENNReal.ofReal (d j) ∧ ediam (K j) = ENNReal.ofReal (d j) := by
    simp only [U, K, Real.ediam_Ioo, Real.ediam_Icc]
    rw [show q j + d j / 2 - (q j - d j / 2) = d j by ring]
    exact ⟨rfl, rfl⟩
  have hgeom : HasSum (fun j : ℕ => (1 / 2 : ℝ)^(j + 1)) 1 := by
    convert ((hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (1 / 2)) using 1
    · ext j
      rw [pow_succ']
    · norm_num
  have hsum : HasSum a ε := by simpa [a] using hgeom.mul_left ε
  have hcost (V : ℕ → Set ℝ) (hV : ∀ j, ediam (V j) = ENNReal.ofReal (d j)) :
      (∑' j, ediam (V j) ^ s) ≤ ENNReal.ofReal ε := by
    calc
      _ ≤ ∑' j, ENNReal.ofReal (a j) := by
        refine ENNReal.tsum_le_tsum fun j => ?_
        rw [hV, ENNReal.ofReal_rpow_of_nonneg (hd j).le hs.le]
        apply ENNReal.ofReal_le_ofReal
        calc
          _ ≤ ((a j) ^ (1 / s)) ^ s :=
            Real.rpow_le_rpow (hd j).le (min_le_right _ _) hs.le
          _ = _ := by
            rw [← Real.rpow_mul (ha j).le, show (1 : ℝ) / s * s = 1 by field_simp,
              Real.rpow_one]
      _ = _ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => (ha j).le) hsum.summable, hsum.tsum_eq]
  exact ⟨q, hExact, hopen, hclosed, fun j => ⟨hd j, min_le_left _ _, hediam j⟩,
    hcost U fun j => (hediam j).1, hcost K fun j => (hediam j).2⟩

/-- The same fixed-scale vanishing can be proved using only positive-length
closed intervals. Each cover in this proof is the closed textbook cover above.

Math Workspace anchor: h-2bd5e8d4c9744105
-/
theorem hausdorff_pre_countable_real_eq_zero_by_intervals {E : Set ℝ} (hE : E.Countable)
    {s : ℝ} (hs : 0 < s) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    OuterMeasure.mkMetric'.pre (fun U : Set ℝ => ediam U ^ s) δ E = 0 := by
  let μ := OuterMeasure.mkMetric'.pre (fun U : Set ℝ => ediam U ^ s) δ
  obtain ⟨r, _, hr0, hrδ⟩ := ENNReal.lt_iff_exists_real_btwn.mp hδ
  have hr := ENNReal.ofReal_pos.mp hr0
  refine le_antisymm ?_ bot_le
  by_contra! hpos
  obtain ⟨e, _, he0, heμ⟩ := ENNReal.lt_iff_exists_real_btwn.mp hpos
  have he := ENNReal.ofReal_pos.mp he0
  obtain ⟨q, _, _, hcover, hgeometry, _, hcost⟩ := countable_exists_positive_interval_covers hE hs hr he
  let d (j : ℕ) := min r ((e * (1 / 2 : ℝ)^(j + 1))^(1 / s))
  let K (j : ℕ) := Icc (q j - d j / 2) (q j + d j / 2)
  have hle : μ E ≤ ENNReal.ofReal e := by
    calc
      _ ≤ μ (⋃ j, K j) := μ.mono hcover
      _ ≤ ∑' j, μ (K j) := measure_iUnion_le _
      _ ≤ ∑' j, ediam (K j) ^ s := by
        refine ENNReal.tsum_le_tsum fun j => OuterMeasure.mkMetric'.pre_le ?_
        have hdiam : ediam (K j) = ENNReal.ofReal (d j) := (hgeometry j).2.2.2
        rw [hdiam]
        exact (ENNReal.ofReal_le_ofReal (hgeometry j).2.1).trans hrδ.le
      _ ≤ _ := hcost
  exact heμ.not_ge hle

end MathLibrary.GeometricMeasureTheory
