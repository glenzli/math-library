import MathLibrary.GeometricMeasureTheory.LipschitzCurveArea.LipschitzCurveAreaMultiplicity

namespace MathLibrary.GeometricMeasureTheory

open Function MeasureTheory Metric Set
open scoped ENNReal

private abbrev Plane := EuclideanSpace ℝ (Fin 2)
local notation "Times" => Icc (-1 : ℝ) 1
local notation "NegativeTimes" => Icc (-1 : ℝ) 0
local notation "PositiveTimes" => Icc (1 / 4 : ℝ) (3 / 4)

private noncomputable abbrev horizontalCoordinate (s : ℝ) : Plane := EuclideanSpace.single 0 s

private theorem isometry_horizontalCoordinate : Isometry horizontalCoordinate := by
  apply Isometry.of_dist_eq
  intro s t
  simp only [horizontalCoordinate, PiLp.dist_single_same]

/-- The actual closed-interval curve `t ↦ (|t|, 0)`. -/
noncomputable def absFoldedArc (t : Times) : Plane := horizontalCoordinate |(t : ℝ)|

/-- The original parameter subset with both of its intervals closed. -/
def absFoldedArcParameterSet : Set ℝ := NegativeTimes ∪ PositiveTimes

/-- The Euclidean horizontal unit segment. -/
def absFoldedArcFullImage : Set Plane := horizontalCoordinate '' Icc (0 : ℝ) 1

/-- The horizontal segment where the second visit occurs. -/
def absFoldedArcDoubleImage : Set Plane := horizontalCoordinate '' PositiveTimes

/-- The actual full fiber cardinality for the prescribed parameter subset. -/
noncomputable def absFoldedArcMultiplicity (y : Plane) : ℝ≥0∞ :=
  (closedCurveFiber absFoldedArc absFoldedArcParameterSet y).encard.toENNReal

theorem absFoldedArc_parameter_subset_interval : absFoldedArcParameterSet ⊆ Times :=
  union_subset (Icc_subset_Icc le_rfl (by norm_num)) (Icc_subset_Icc (by norm_num) (by norm_num))

theorem measurableSet_absFoldedArcParameterSet : MeasurableSet absFoldedArcParameterSet :=
  measurableSet_Icc.union measurableSet_Icc

theorem measurableSet_absFoldedArcImages :
    MeasurableSet absFoldedArcFullImage ∧ MeasurableSet absFoldedArcDoubleImage :=
  ⟨(isCompact_Icc.image isometry_horizontalCoordinate.continuous).measurableSet,
    (isCompact_Icc.image isometry_horizontalCoordinate.continuous).measurableSet⟩

theorem absFoldedArc_lipschitz : LipschitzWith 1 absFoldedArc := by
  have hAbs : LipschitzWith 1 (fun t : ℝ => |t|) := by
    simpa only [Real.norm_eq_abs] using (lipschitzWith_one_norm : LipschitzWith 1 (norm : ℝ → ℝ))
  simpa only [one_mul] using isometry_horizontalCoordinate.lipschitz.comp
    (hAbs.comp (LipschitzWith.subtype_val Times))

/-- The original path has exactly the displayed Euclidean coordinates. -/
theorem absFoldedArc_coordinates (t : Times) :
    absFoldedArc t = WithLp.toLp 2 ![|(t : ℝ)|, 0] := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [absFoldedArc]

private theorem absFoldedArc_negative_image :
    absFoldedArc '' (Subtype.val ⁻¹' NegativeTimes : Set Times) = absFoldedArcFullImage := by
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    change (t : ℝ) ∈ NegativeTimes at ht
    refine ⟨-(t : ℝ), ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
    rw [absFoldedArc, abs_of_nonpos ht.2]
  · rintro ⟨s, hs, rfl⟩
    have ht : -s ∈ Times := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    refine ⟨⟨-s, ht⟩, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
    change horizontalCoordinate |(-s)| = horizontalCoordinate s
    rw [abs_neg, abs_of_nonneg hs.1]

private theorem absFoldedArc_positive_image :
    absFoldedArc '' (Subtype.val ⁻¹' PositiveTimes : Set Times) = absFoldedArcDoubleImage := by
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    change (t : ℝ) ∈ PositiveTimes at ht
    exact ⟨t, ht, by rw [absFoldedArc, abs_of_nonneg (by linarith [ht.1])]⟩
  · rintro ⟨s, hs, rfl⟩
    have ht : s ∈ Times := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    refine ⟨⟨s, ht⟩, hs, ?_⟩
    change horizontalCoordinate |s| = horizontalCoordinate s
    rw [abs_of_nonneg (by linarith [hs.1])]

private theorem absFoldedArc_double_subset_full : absFoldedArcDoubleImage ⊆ absFoldedArcFullImage :=
  image_mono (Icc_subset_Icc (by norm_num) (by norm_num))

/-- The actual image of the selected parameters is the whole horizontal unit segment.

Math Workspace anchor: h-30fef0670e3d4552
-/
theorem absFoldedArc_image_eq :
    absFoldedArc '' (Subtype.val ⁻¹' absFoldedArcParameterSet : Set Times) = absFoldedArcFullImage := by
  rw [absFoldedArcParameterSet, preimage_union, image_union, absFoldedArc_negative_image, absFoldedArc_positive_image]
  exact union_eq_left.mpr absFoldedArc_double_subset_full

private theorem absFoldedArc_negative_injective : InjOn absFoldedArc (Subtype.val ⁻¹' NegativeTimes) := by
  intro t ht s hs hEq
  have ht₀ : (t : ℝ) ≤ 0 := ht.2
  have hs₀ : (s : ℝ) ≤ 0 := hs.2
  have hAbs := isometry_horizontalCoordinate.injective hEq
  rw [abs_of_nonpos ht₀, abs_of_nonpos hs₀] at hAbs
  exact Subtype.ext (neg_injective hAbs)

private theorem absFoldedArc_positive_injective : InjOn absFoldedArc (Subtype.val ⁻¹' PositiveTimes) := by
  intro t ht s hs hEq
  have ht₀ : (1 / 4 : ℝ) ≤ (t : ℝ) := ht.1
  have hs₀ : (1 / 4 : ℝ) ≤ (s : ℝ) := hs.1
  have hAbs := isometry_horizontalCoordinate.injective hEq
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at hAbs
  exact Subtype.ext hAbs

private theorem absFoldedArc_branch_multiplicity {S : Set ℝ}
    (h : InjOn absFoldedArc (Subtype.val ⁻¹' S)) (y : Plane) :
    (closedCurveFiber absFoldedArc S y).encard.toENNReal =
      (absFoldedArc '' (Subtype.val ⁻¹' S)).indicator (fun _ => 1) y := by
  classical
  by_cases hMem : y ∈ absFoldedArc '' (Subtype.val ⁻¹' S)
  · obtain ⟨t, ht, hValue⟩ := hMem
    have hY : y ∈ absFoldedArc '' (Subtype.val ⁻¹' S) := ⟨t, ht, hValue⟩
    have hFiber : closedCurveFiber absFoldedArc S y = {t} := by
      ext s
      constructor
      · intro hs
        exact h hs.1 ht (hs.2.trans hValue.symm)
      · rintro rfl
        exact ⟨ht, hValue⟩
    simp only [hFiber, encard_singleton, indicator_of_mem hY, ENat.toENNReal_one]
  · have hFiber : closedCurveFiber absFoldedArc S y = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr (fun t ht => hMem ⟨t, ht.1, ht.2⟩)
    simp only [hFiber, encard_empty, indicator_of_notMem hMem, ENat.toENNReal_zero]

/-- The pointwise multiplicity is the sum of the two indicators of the real visited segments.

Math Workspace anchor: h-30fef0670e3d4552
-/
theorem absFoldedArc_multiplicity_indicators (y : Plane) :
    absFoldedArcMultiplicity y = absFoldedArcFullImage.indicator (fun _ => 1) y +
      absFoldedArcDoubleImage.indicator (fun _ => 1) y := by
  have hUnion : closedCurveFiber absFoldedArc absFoldedArcParameterSet y =
      closedCurveFiber absFoldedArc NegativeTimes y ∪ closedCurveFiber absFoldedArc PositiveTimes y := by
    ext t
    change (((t : ℝ) ∈ NegativeTimes ∨ (t : ℝ) ∈ PositiveTimes) ∧ absFoldedArc t = y) ↔
      (((t : ℝ) ∈ NegativeTimes ∧ absFoldedArc t = y) ∨ ((t : ℝ) ∈ PositiveTimes ∧ absFoldedArc t = y))
    tauto
  have hDisjoint : Disjoint (closedCurveFiber absFoldedArc NegativeTimes y) (closedCurveFiber absFoldedArc PositiveTimes y) := by
    apply disjoint_left.mpr
    intro t ht hs
    have hNeg : (t : ℝ) ≤ 0 := ht.1.2
    have hPos : (1 / 4 : ℝ) ≤ (t : ℝ) := hs.1.1
    linarith
  rw [absFoldedArcMultiplicity, hUnion, encard_union_eq hDisjoint, ENat.toENNReal_add,
    absFoldedArc_branch_multiplicity absFoldedArc_negative_injective,
    absFoldedArc_branch_multiplicity absFoldedArc_positive_injective,
    absFoldedArc_negative_image, absFoldedArc_positive_image]

/-- The exact count is two on the doubly traversed segment, one on the rest of the image, and zero outside.

Math Workspace anchor: h-30fef0670e3d4552
-/
theorem absFoldedArc_multiplicity_cases (y : Plane) :
    (y ∈ absFoldedArcDoubleImage → absFoldedArcMultiplicity y = 2) ∧
    (y ∈ absFoldedArcFullImage \ absFoldedArcDoubleImage → absFoldedArcMultiplicity y = 1) ∧
    (y ∉ absFoldedArcFullImage → absFoldedArcMultiplicity y = 0) := by
  rw [absFoldedArc_multiplicity_indicators]
  refine ⟨fun hy => ?_, fun hy => ?_, fun hy => ?_⟩
  · simp only [indicator_of_mem (absFoldedArc_double_subset_full hy), indicator_of_mem hy]
    norm_num
  · simp only [indicator_of_mem hy.1, indicator_of_notMem hy.2, add_zero]
  · simp only [indicator_of_notMem hy, indicator_of_notMem (fun h => hy (absFoldedArc_double_subset_full h)), add_zero]

private theorem hausdorffMeasure_horizontal_arc (a b : ℝ) :
    μH[1] (horizontalCoordinate '' Icc a b) = ENNReal.ofReal (b - a) := by
  rw [isometry_horizontalCoordinate.hausdorffMeasure_image (Or.inl zero_le_one), hausdorffMeasure_real, Real.volume_Icc]

/-- The whole image has length one and the portion visited twice has length one half.

Math Workspace anchor: h-30fef0670e3d4552
-/
theorem absFoldedArc_segment_lengths :
    μH[1] (absFoldedArc '' (Subtype.val ⁻¹' absFoldedArcParameterSet : Set Times)) = 1 ∧
      μH[1] absFoldedArcDoubleImage = ENNReal.ofReal (1 / 2) := by
  rw [absFoldedArc_image_eq]
  exact ⟨by rw [absFoldedArcFullImage, hausdorffMeasure_horizontal_arc]; norm_num,
    by rw [absFoldedArcDoubleImage, hausdorffMeasure_horizontal_arc]; norm_num⟩

end MathLibrary.GeometricMeasureTheory
