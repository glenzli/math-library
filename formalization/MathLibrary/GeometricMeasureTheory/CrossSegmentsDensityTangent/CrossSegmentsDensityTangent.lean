import MathLibrary.GeometricMeasureTheory.LipschitzCurveArea.CurveAreaLineCoordinates
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Topology.MetricSpace.HausdorffDistance

namespace MathLibrary.GeometricMeasureTheory

open Filter MeasureTheory MeasureTheory.Measure Metric Set Submodule
open scoped ENNReal InnerProductSpace Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Coordinate-axis inclusion into the Euclidean plane. -/
noncomputable def crossSegmentAxis (i : Fin 2) (t : ℝ) : Plane := EuclideanSpace.single i t

/-- The union of the two closed coordinate segments in the exercise.

Math Workspace anchor: h-ed6edfce987fafca
-/
noncomputable def crossSegments : Set Plane :=
  crossSegmentAxis 0 '' Icc (-1) 1 ∪ crossSegmentAxis 1 '' Icc (-1) 1

private theorem crossSegmentAxis_isometry (i : Fin 2) : Isometry (crossSegmentAxis i) := by
  apply Isometry.of_dist_eq
  intro s t
  exact PiLp.dist_single_same 2 (fun _ : Fin 2 => ℝ) i s t

private theorem crossSegmentAxis_measurableImage (i : Fin 2) {A : Set ℝ}
    (hA : MeasurableSet A) : MeasurableSet (crossSegmentAxis i '' A) :=
  (crossSegmentAxis_isometry i).isClosedEmbedding.measurableEmbedding.measurableSet_image.mpr hA

private theorem crossSegmentAxis_image_measure (i : Fin 2) (A : Set ℝ) :
    normalizedHausdorffMeasure 1 (crossSegmentAxis i '' A) = volume A := by
  rw [normalizedHausdorffMeasure_one_eq_hausdorffMeasure,
    (crossSegmentAxis_isometry i).hausdorffMeasure_image (Or.inl zero_le_one), hausdorffMeasure_real]

private theorem crossSegmentAxis_inter_subset_zero {i j : Fin 2} (hij : i ≠ j) (A B : Set ℝ) :
    (crossSegmentAxis i '' A) ∩ (crossSegmentAxis j '' B) ⊆ ({0} : Set Plane) := by
  rintro x ⟨⟨s, _, rfl⟩, ⟨t, _, h⟩⟩
  have hs := congrArg (fun y : Plane => y i) h
  have hs' : s = 0 := by simpa [crossSegmentAxis, PiLp.single_apply, hij] using hs.symm
  simp [crossSegmentAxis, hs']

private theorem crossSegmentAxis_ball_origin (i : Fin 2) {r : ℝ} (hr : r < 1) :
    (crossSegmentAxis i '' Icc (-1) 1) ∩ ball 0 r = crossSegmentAxis i '' Ioo (-r) r := by
  have hdist (t : ℝ) : dist (crossSegmentAxis i t) (0 : Plane) = |t| := by
    simp [dist_zero_right, crossSegmentAxis, Real.norm_eq_abs]
  ext x
  constructor
  · rintro ⟨⟨t, _, rfl⟩, ht⟩
    rw [mem_ball, hdist, abs_lt] at ht
    exact ⟨t, ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩,
      by rw [mem_ball, hdist, abs_lt]; exact ht⟩

/-- At every radius strictly between zero and one, each axis contributes
length 2r. The shared origin is a null singleton.

Math Workspace anchor: h-ed6edfce987fafca
-/
theorem crossSegments_origin_ball_measure {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    normalizedHausdorffMeasure 1 (crossSegments ∩ ball 0 r) = ENNReal.ofReal (4 * r) := by
  have hNone : normalizedHausdorffMeasure 1 ({0} : Set Plane) = 0 := by
    rw [normalizedHausdorffMeasure_one_eq_hausdorffMeasure]
    exact (noAtoms_hausdorff Plane zero_lt_one).measure_singleton 0
  change normalizedHausdorffMeasure 1
    (((crossSegmentAxis 0 '' Icc (-1) 1) ∪ (crossSegmentAxis 1 '' Icc (-1) 1)) ∩ ball 0 r) = _
  rw [union_inter_distrib_right, crossSegmentAxis_ball_origin 0 hr₁,
    crossSegmentAxis_ball_origin 1 hr₁]
  have hInter : AEDisjoint (normalizedHausdorffMeasure 1)
      (crossSegmentAxis 0 '' Ioo (-r) r) (crossSegmentAxis 1 '' Ioo (-r) r) :=
    measure_mono_null (crossSegmentAxis_inter_subset_zero (by decide : (0 : Fin 2) ≠ 1) _ _) hNone
  rw [measure_union₀ (crossSegmentAxis_measurableImage 1 measurableSet_Ioo).nullMeasurableSet hInter,
    crossSegmentAxis_image_measure, crossSegmentAxis_image_measure, Real.volume_Ioo,
    ← ENNReal.ofReal_add (by linarith : 0 ≤ r - -r) (by linarith : 0 ≤ r - -r)]
  congr 1
  ring

private theorem crossSegmentAxis_other_axis_misses_ball {i j : Fin 2} (hij : i ≠ j)
    {a r : ℝ} (ha : a = -1 ∨ a = 1) (hr : r < 1) :
    (crossSegmentAxis j '' Icc (-1) 1) ∩ ball (crossSegmentAxis i a) r = ∅ := by
  apply eq_empty_iff_forall_notMem.2
  rintro x ⟨⟨t, _, rfl⟩, ht⟩
  have hcoord := PiLp.dist_apply_le (crossSegmentAxis j t) (crossSegmentAxis i a) i
  have hfar : 1 ≤ dist (crossSegmentAxis j t) (crossSegmentAxis i a) := by
    rcases ha with rfl | rfl <;>
      simpa [crossSegmentAxis, PiLp.single_apply, hij, Real.dist_eq] using hcoord
  exact (not_lt_of_ge hfar) ((mem_ball.1 ht).trans hr)

private theorem crossSegmentAxis_ball_endpoint_slice (i : Fin 2) {a r : ℝ}
    (ha : a = -1 ∨ a = 1) (hr : r < 1) :
    (crossSegmentAxis i '' Icc (-1) 1) ∩ ball (crossSegmentAxis i a) r =
      crossSegmentAxis i '' (if a = -1 then Ico (-1) (-1 + r) else Ioc (1 - r) 1) := by
  have hdist (t : ℝ) : dist (crossSegmentAxis i t) (crossSegmentAxis i a) = |t - a| := by
    rw [(crossSegmentAxis_isometry i).dist_eq, Real.dist_eq]
  simp only [← image_inter_preimage, preimage, mem_ball, hdist]
  congr 1
  ext t
  rcases ha with rfl | rfl
  · simp only [mem_inter_iff, mem_Icc, mem_setOf_eq, abs_lt]
    constructor <;> intro ht
    · exact ⟨ht.1.1, by linarith [ht.2.2]⟩
    · exact ⟨⟨ht.1, by linarith [ht.2]⟩, ⟨by linarith [ht.1, ht.2], by linarith [ht.2]⟩⟩
  · simp only [if_neg (by norm_num : ¬ (1 : ℝ) = -1), mem_inter_iff, mem_Icc, mem_setOf_eq,
      abs_lt, mem_Ioc]
    constructor <;> intro ht
    · exact ⟨by linarith [ht.2.1], ht.1.2⟩
    · exact ⟨⟨by linarith [ht.1], ht.2⟩, ⟨by linarith [ht.1], by linarith [ht.1, ht.2]⟩⟩

/-- At each of the four outer endpoints, a sufficiently small open ball
contains exactly one piece of the segment, of length r.

Math Workspace anchor: h-ed6edfce987fafca
-/
theorem crossSegments_endpoint_ball_measure (i : Fin 2) {a r : ℝ}
    (ha : a = -1 ∨ a = 1) (hr : r < 1) :
    normalizedHausdorffMeasure 1 (crossSegments ∩ ball (crossSegmentAxis i a) r) = ENNReal.ofReal r := by
  have hslice :
      crossSegments ∩ ball (crossSegmentAxis i a) r =
        (crossSegmentAxis i '' Icc (-1) 1) ∩ ball (crossSegmentAxis i a) r := by
    unfold crossSegments
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
    rcases hi with rfl | rfl
    · rw [union_inter_distrib_right,
        crossSegmentAxis_other_axis_misses_ball (by decide : (0 : Fin 2) ≠ 1) ha hr, union_empty]
    · rw [union_inter_distrib_right,
        crossSegmentAxis_other_axis_misses_ball (by decide : (1 : Fin 2) ≠ 0) ha hr, empty_union]
  rw [hslice, crossSegmentAxis_ball_endpoint_slice i ha hr, crossSegmentAxis_image_measure]
  rcases ha with rfl | rfl
  · rw [if_pos rfl, Real.volume_Ico]
    congr 1
    ring
  · rw [if_neg (by norm_num : ¬ (1 : ℝ) = -1), Real.volume_Ioc]
    congr 1
    ring

private theorem eventually_pos_lt_one : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < 1 := by
  refine eventually_nhdsWithin_iff.2 ?_
  filter_upwards [eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)] with r hr hr₀
  exact ⟨hr₀, hr⟩

/-- The book's one-sided length-density limit equals two at the origin and
one half at every outer endpoint.

Math Workspace anchor: h-ed6edfce987fafca
-/
theorem crossSegments_density :
    Tendsto (fun r : ℝ => (normalizedHausdorffMeasure 1 (crossSegments ∩ ball 0 r)).toReal /
      (2 * r)) (𝓝[>] 0) (𝓝 2) ∧
    ∀ (i : Fin 2) (a : ℝ), (a = -1 ∨ a = 1) →
      Tendsto (fun r : ℝ => (normalizedHausdorffMeasure 1
        (crossSegments ∩ ball (crossSegmentAxis i a) r)).toReal / (2 * r)) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  constructor
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_pos_lt_one] with r hr
    rw [crossSegments_origin_ball_measure hr.1 hr.2, ENNReal.toReal_ofReal (mul_nonneg (by norm_num) hr.1.le)]
    exact (eq_div_iff (mul_ne_zero (by norm_num) hr.1.ne')).2 (by ring)
  · intro i a ha
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_pos_lt_one] with r hr
    rw [crossSegments_endpoint_ball_measure i ha hr.2, ENNReal.toReal_ofReal hr.1.le]
    exact (eq_div_iff (mul_ne_zero (by norm_num) hr.1.ne')).2 (by ring)

private theorem crossSegments_exists_unit_normal (L : Submodule ℝ Plane)
    (hL : Module.finrank ℝ L = 1) : ∃ u : Plane, u ∈ Lᗮ ∧ ‖u‖ = 1 := by
  have hDimension := L.finrank_add_finrank_orthogonal
  rw [hL, finrank_euclideanSpace_fin] at hDimension
  have hPositive : 0 < Module.finrank ℝ Lᗮ := by omega
  obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hPositive
  have hv' : (v : Plane) ≠ 0 := fun h => hv (Subtype.ext h)
  refine ⟨‖(v : Plane)‖⁻¹ • (v : Plane), Lᗮ.smul_mem _ v.property, ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv')]

private theorem crossSegments_normal_has_large_coordinate {u : Plane} (hu : ‖u‖ = 1) :
    ∃ i : Fin 2, 1 / Real.sqrt 2 ≤ |u i| := by
  have hsquares := EuclideanSpace.norm_sq_eq u
  rw [hu, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs] at hsquares
  let c := 1 / Real.sqrt 2
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hcsquare : c ^ 2 = 1 / 2 := by
    dsimp [c]
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  by_contra! h
  have hsq (i : Fin 2) : |u i| ^ 2 < c ^ 2 := by
    rw [sq_lt_sq, abs_abs, abs_of_nonneg hc]
    exact h i
  linarith [hsq 0, hsq 1]

/-- For each line, one complete punctured axis lies outside every cone of
width less than the reciprocal of the square root of two. The coordinate
of a unit normal yields the direction-independent threshold.

Math Workspace anchor: h-ed6edfce987fafca
-/
theorem crossSegments_axis_outside_narrow_cones (L : Submodule ℝ Plane)
    (hL : Module.finrank ℝ L = 1) :
    ∃ i : Fin 2, ∀ t : ℝ, t ≠ 0 → ∀ α : ℝ, α < 1 / Real.sqrt 2 →
      α * ‖crossSegmentAxis i t‖ < infDist (crossSegmentAxis i t) (L : Set Plane) := by
  obtain ⟨u, hu, hunit⟩ := crossSegments_exists_unit_normal L hL
  obtain ⟨i, hi⟩ := crossSegments_normal_has_large_coordinate hunit
  refine ⟨i, fun t ht α hα => ?_⟩
  have hAbs : 0 < |t| := abs_pos.mpr ht
  have hdist : |t| * |u i| ≤ infDist (crossSegmentAxis i t) (L : Set Plane) := by
    apply (Metric.le_infDist ⟨0, L.zero_mem⟩).2
    intro y hy
    have hProjection : ⟪crossSegmentAxis i t - y, u⟫_ℝ = t * u i := by
      rw [inner_sub_left, inner_right_of_mem_orthogonal hy hu, sub_zero]
      calc
        _ = (starRingEnd ℝ) t * u i := EuclideanSpace.inner_single_left i t u
        _ = _ := rfl
    have hCauchy := abs_real_inner_le_norm (crossSegmentAxis i t - y) u
    simpa only [hProjection, abs_mul, hunit, mul_one, ← dist_eq_norm] using hCauchy
  apply lt_of_lt_of_le _ hdist
  simpa [crossSegmentAxis, Real.norm_eq_abs, mul_comm] using
    mul_lt_mul_of_pos_right (hα.trans_le hi) hAbs

/-- The exact subset of the origin ball that violates the chapter's cone
criterion for the given candidate line and cone width. -/
noncomputable def crossSegmentsOutsideCone (L : Submodule ℝ Plane) (α r : ℝ) : Set Plane :=
  (crossSegments ∩ ball 0 r) \ {y | infDist (y - 0) (L : Set Plane) ≤ α * ‖y - 0‖}

/-- For every candidate line and every permitted narrow width, at least
one punctured axis slice supplies genuine one-dimensional mass 2r outside
the cone in every origin ball of radius below one.

Math Workspace anchor: h-ed6edfce987fafca
-/
theorem crossSegments_cone_complement_measure_lower (L : Submodule ℝ Plane)
    (hL : Module.finrank ℝ L = 1) {α r : ℝ} (hα : α < 1 / Real.sqrt 2)
    (hr₁ : r < 1) :
    ENNReal.ofReal (2 * r) ≤ normalizedHausdorffMeasure 1 (crossSegmentsOutsideCone L α r) := by
  obtain ⟨i, hi⟩ := crossSegments_axis_outside_narrow_cones L hL
  have hSliceMeasure :
      normalizedHausdorffMeasure 1 (crossSegmentAxis i '' (Ioo (-r) r \ {0})) =
        ENNReal.ofReal (2 * r) := by
    rw [crossSegmentAxis_image_measure, measure_diff_null (measure_singleton 0), Real.volume_Ioo]
    congr 1
    ring
  rw [← hSliceMeasure]
  apply measure_mono
  rintro x ⟨t, ht, rfl⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have hParameter : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1.1], by linarith [ht.1.2]⟩
    have hInAxis : crossSegmentAxis i t ∈ crossSegmentAxis i '' Icc (-1 : ℝ) 1 :=
      ⟨t, hParameter, rfl⟩
    have hAxis : i = 0 ∨ i = 1 := by fin_cases i <;> decide
    rcases hAxis with rfl | rfl
    · exact Or.inl hInAxis
    · exact Or.inr hInAxis
  · have hSlice : crossSegmentAxis i t ∈ crossSegmentAxis i '' Ioo (-r) r :=
      ⟨t, ht.1, rfl⟩
    rw [← crossSegmentAxis_ball_origin i hr₁] at hSlice
    exact hSlice.2
  · change ¬ infDist (crossSegmentAxis i t - 0) (L : Set Plane) ≤ α * ‖crossSegmentAxis i t - 0‖
    rw [sub_zero]
    exact not_le_of_gt (hi t (by simpa using ht.2) α hα)

/-- The positive lower density is exactly two, but every one-dimensional
direction fails the required cone limit at all widths below the stated
threshold.

Math Workspace anchor: h-ed6edfce987fafca
-/
theorem crossSegments_no_approximateTangent_origin :
    Filter.liminf (fun r : ℝ =>
      (normalizedHausdorffMeasure 1 (crossSegments ∩ ball 0 r)).toReal / (2 * r)) (𝓝[>] 0) = 2 ∧
    ∀ (L : Submodule ℝ Plane), Module.finrank ℝ L = 1 →
      ∀ α : ℝ, α < 1 / Real.sqrt 2 →
        ¬ Tendsto (fun r : ℝ =>
          (normalizedHausdorffMeasure 1 (crossSegmentsOutsideCone L α r)).toReal / r)
          (𝓝[>] 0) (𝓝 0) := by
  refine ⟨crossSegments_density.1.liminf_eq, ?_⟩
  intro L hL α hα hLimit
  have hLower : ∀ᶠ r : ℝ in 𝓝[>] 0, 2 ≤
      (normalizedHausdorffMeasure 1 (crossSegmentsOutsideCone L α r)).toReal / r := by
    filter_upwards [eventually_pos_lt_one] with r hr
    have hFinite : normalizedHausdorffMeasure 1 (crossSegmentsOutsideCone L α r) ≠ ∞ := by
      apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      rw [← crossSegments_origin_ball_measure hr.1 hr.2]
      apply measure_mono
      exact diff_subset
    have hMass := ENNReal.toReal_mono hFinite
      (crossSegments_cone_complement_measure_lower L hL hα hr.2)
    rw [ENNReal.toReal_ofReal (mul_nonneg (by norm_num) hr.1.le)] at hMass
    exact (le_div_iff₀ hr.1).2 hMass
  have hContradiction : -(0 : ℝ) ≤ -2 :=
    le_of_tendsto hLimit.neg (hLower.mono fun _ hr => neg_le_neg hr)
  norm_num at hContradiction

/-- No one-dimensional subspace satisfies the full cone condition at the
origin. The half-width used here is strictly between zero and one.

Math Workspace anchor: h-b3826fc953a668e9
-/
theorem crossSegments_no_approximateTangent :
    ¬ ∃ L : Submodule ℝ Plane, Module.finrank ℝ L = 1 ∧
      ∀ α ∈ Ioo (0 : ℝ) 1,
        Tendsto (fun r : ℝ =>
          (normalizedHausdorffMeasure 1 (crossSegmentsOutsideCone L α r)).toReal / r)
          (𝓝[>] 0) (𝓝 0) := by
  rintro ⟨L, hL, hCone⟩
  have hSqrt : √(2 : ℝ) < 2 := calc
    _ < √(4 : ℝ) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    _ = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hWidth : (1 / 2 : ℝ) < 1 / √2 := by
    rw [lt_div_iff₀ (Real.sqrt_pos.2 (by norm_num))]
    linarith
  exact crossSegments_no_approximateTangent_origin.2 L hL (1 / 2) hWidth
    (hCone (1 / 2) ⟨by norm_num, by norm_num⟩)

end MathLibrary.GeometricMeasureTheory
