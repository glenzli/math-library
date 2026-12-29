import MathLibrary.GeometricMeasureTheory.Crofton.CroftonAngularAverage
import MathLibrary.GeometricMeasureTheory.CrossSegmentsDensityTangent.CrossSegmentsDensityTangent
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Order.Interval.Set.Infinite

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Real RealInnerProductSpace

namespace MathLibrary.GeometricMeasureTheory

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Each of the two actual closed coordinate segments inside the cross. -/
noncomputable def crofton_cross_axis (i : Fin 2) : Set Plane := crossSegmentAxis i '' Icc (-1) 1

private theorem crofton_cross_axis_projection (u : Plane) (i : Fin 2) (r : ℝ) :
    crofton_projection u (crossSegmentAxis i r) = u i * r := by
  rw [crofton_projection_coordinates]
  fin_cases i <;> simp [crossSegmentAxis]

private theorem crofton_cross_projection_zero (u : Plane) : crofton_projection u 0 = 0 := by
  simp [crofton_projection_coordinates]

private theorem crofton_cross_axis_contains_zero (i : Fin 2) : (0 : Plane) ∈ crofton_cross_axis i :=
  ⟨0, by norm_num, by simp [crossSegmentAxis]⟩

private theorem crofton_cross_axis_subset (i : Fin 2) : crofton_cross_axis i ⊆ crossSegments := by
  fin_cases i
  · exact subset_union_left
  · exact subset_union_right

private theorem crofton_cross_axis_injective (i : Fin 2) : Injective (crossSegmentAxis i) := by
  intro r s h
  simpa [crossSegmentAxis] using congrArg (fun x : Plane => x i) h

private theorem crofton_cross_axis_isometry (i : Fin 2) : Isometry (crossSegmentAxis i) := by
  apply Isometry.of_dist_eq
  intro s t
  exact PiLp.dist_single_same 2 (fun _ : Fin 2 => ℝ) i s t

private theorem crofton_cross_axis_measurable (i : Fin 2) : MeasurableSet (crofton_cross_axis i) :=
  (isCompact_Icc.image (crofton_cross_axis_isometry i).continuous).measurableSet

/-- The actual horizontal and vertical arms share precisely the origin.

Math Workspace anchor: h-06ecf2169037b1cb
-/
theorem crofton_cross_axes_intersection :
    crofton_cross_axis 0 ∩ crofton_cross_axis 1 = ({0} : Set Plane) := by
  ext x
  constructor
  · rintro ⟨⟨r, _, rfl⟩, ⟨s, _, hs⟩⟩
    have hR : r = 0 := by
      simpa [crossSegmentAxis, PiLp.single_apply] using congrArg (fun p : Plane => p 0) hs.symm
    simp [crossSegmentAxis, hR]
  · rintro rfl
    exact ⟨crofton_cross_axis_contains_zero 0, crofton_cross_axis_contains_zero 1⟩

private theorem crofton_cross_projected_interval (c : ℝ) :
    uIcc (-c) c = Icc (-|c|) |c| := by
  rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg hc, uIcc_of_le (by linarith)]
  · rw [abs_of_nonpos hc, uIcc_of_ge (by linarith), neg_neg]

/-- The projection of each true closed arm is the interval with half-width equal to its projection coefficient. -/
theorem crofton_cross_axis_projection_image (u : Plane) (i : Fin 2) :
    crofton_projection u '' crofton_cross_axis i = Icc (-|u i|) |u i| := by
  rw [crofton_cross_axis, image_image]
  simp only [crofton_cross_axis_projection]
  rw [← uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1), image_const_mul_uIcc, mul_neg, mul_one,
    crofton_cross_projected_interval]

private theorem crofton_cross_axis_projection_injOn {u : Plane} {i : Fin 2} (hi : u i ≠ 0) :
    InjOn (crofton_projection u) (crofton_cross_axis i) := by
  rintro _ ⟨a, _, rfl⟩ _ ⟨b, _, rfl⟩ h
  rw [crofton_cross_axis_projection, crofton_cross_axis_projection] at h
  exact congrArg (crossSegmentAxis i) (mul_left_cancel₀ hi h)

private theorem crofton_cross_axis_zero_fiber_nondegenerate {u : Plane} {i : Fin 2} (hi : u i ≠ 0) :
    crofton_line_fiber (crofton_cross_axis i) u 0 = {0} := by
  ext x
  constructor
  · intro hx
    refine mem_singleton_iff.mpr (crofton_cross_axis_projection_injOn hi hx.1
      (crofton_cross_axis_contains_zero i) ?_)
    exact hx.2.trans (crofton_cross_projection_zero u).symm
  · rintro rfl
    exact ⟨crofton_cross_axis_contains_zero i, crofton_cross_projection_zero u⟩

/-- A nondegenerate arm has one point at each offset in its true closed projection interval. -/
theorem crofton_cross_axis_count_nondegenerate {u : Plane} {i : Fin 2} (hi : u i ≠ 0) (t : ℝ) :
    crofton_count (crofton_cross_axis i) u t = (Icc (-|u i|) |u i|).indicator (fun _ => 1) t := by
  by_cases ht : t ∈ Icc (-|u i|) |u i|
  · have hProjection : t ∈ crofton_projection u '' crofton_cross_axis i := by
      rwa [crofton_cross_axis_projection_image]
    obtain ⟨x, hx, hxProj⟩ := hProjection
    have hFiber : crofton_line_fiber (crofton_cross_axis i) u t = {x} := by
      ext y
      constructor
      · intro hy
        exact mem_singleton_iff.mpr (crofton_cross_axis_projection_injOn hi hy.1 hx (hy.2.trans hxProj.symm))
      · rintro rfl
        exact ⟨hx, hxProj⟩
    simp [crofton_count, hFiber, indicator_of_mem ht]
  · have hEmpty : crofton_line_fiber (crofton_cross_axis i) u t = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hx, hproj⟩
      apply ht
      rw [← crofton_cross_axis_projection_image u i]
      exact ⟨x, hx, hproj⟩
    simp [crofton_count, hEmpty, indicator_of_notMem ht]

private theorem crofton_cross_axis_zero_projection {u : Plane} {i : Fin 2} (hi : u i = 0)
    {x : Plane} (hx : x ∈ crofton_cross_axis i) : crofton_projection u x = 0 := by
  obtain ⟨r, _, rfl⟩ := hx
  simp [crofton_cross_axis_projection, hi]

private theorem crofton_cross_axis_zero_fiber_degenerate {u : Plane} {i : Fin 2} (hi : u i = 0) :
    crofton_line_fiber (crofton_cross_axis i) u 0 = crofton_cross_axis i := by
  ext x
  exact ⟨fun hx => hx.1, fun hx => ⟨hx, crofton_cross_axis_zero_projection hi hx⟩⟩

/-- A collapsed arm gives infinitely many points at offset zero and none at every other offset.

Math Workspace anchor: h-06ecf2169037b1cb
-/
theorem crofton_cross_axis_count_degenerate {u : Plane} {i : Fin 2} (hi : u i = 0) (t : ℝ) :
    crofton_count (crofton_cross_axis i) u t = ({0} : Set ℝ).indicator (fun _ => ∞) t := by
  by_cases ht : t = 0
  · subst t
    have hInf : (crofton_cross_axis i).encard = ⊤ := by
      rw [crofton_cross_axis, (crofton_cross_axis_injective i).encard_image]
      exact encard_eq_top_iff.mpr (Icc_infinite (by norm_num : (-1 : ℝ) < 1))
    simp [crofton_count, crofton_cross_axis_zero_fiber_degenerate hi, hInf]
  · have hEmpty : crofton_line_fiber (crofton_cross_axis i) u t = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ hx => ht (hx.2.symm.trans (crofton_cross_axis_zero_projection hi hx.1))
    simp [crofton_count, hEmpty, indicator_of_notMem (fun h => ht (mem_singleton_iff.mp h))]

private theorem crofton_cross_line_fiber_union (u : Plane) (t : ℝ) :
    crofton_line_fiber crossSegments u t =
      crofton_line_fiber (crofton_cross_axis 0) u t ∪ crofton_line_fiber (crofton_cross_axis 1) u t := by
  ext x
  change (_ ∨ _) ∧ _ ↔ (_ ∧ _) ∨ (_ ∧ _)
  tauto

/-- Away from zero offset the two true sets of intersections are disjoint, so their counts add.

Math Workspace anchor: h-06ecf2169037b1cb
-/
theorem crofton_cross_count_offzero (u : Plane) {t : ℝ} (ht : t ≠ 0) :
    crofton_count crossSegments u t =
      crofton_count (crofton_cross_axis 0) u t + crofton_count (crofton_cross_axis 1) u t := by
  have hDisjoint : Disjoint (crofton_line_fiber (crofton_cross_axis 0) u t)
      (crofton_line_fiber (crofton_cross_axis 1) u t) := by
    apply disjoint_left.mpr
    intro x hx hy
    have h : x ∈ crofton_cross_axis 0 ∩ crofton_cross_axis 1 := ⟨hx.1, hy.1⟩
    rw [crofton_cross_axes_intersection, mem_singleton_iff] at h
    have ht' := hx.2
    rw [h, crofton_cross_projection_zero] at ht'
    exact ht ht'.symm
  simp only [crofton_count, crofton_cross_line_fiber_union, encard_union_eq hDisjoint, ENat.toENNReal_add]

private theorem crofton_cross_count_at_zero_infinite {u : Plane} {i : Fin 2} (hi : u i = 0) :
    crofton_count crossSegments u 0 = ∞ := by
  have hSubset : crofton_line_fiber (crofton_cross_axis i) u 0 ⊆ crofton_line_fiber crossSegments u 0 :=
    fun _ hx => ⟨crofton_cross_axis_subset i hx.1, hx.2⟩
  have hInf : (crofton_cross_axis i).encard = ⊤ := by
    rw [crofton_cross_axis, (crofton_cross_axis_injective i).encard_image]
    exact encard_eq_top_iff.mpr (Icc_infinite (by norm_num : (-1 : ℝ) < 1))
  have hLe := encard_le_encard hSubset
  rw [crofton_cross_axis_zero_fiber_degenerate hi, hInf] at hLe
  rw [crofton_count, top_unique hLe, ENat.toENNReal_top]

/-- At zero offset there is exactly one geometric intersection if both projections are nondegenerate.

Math Workspace anchor: h-06ecf2169037b1cb
-/
theorem crofton_cross_count_at_zero (θ : ℝ) :
    crofton_count crossSegments (crofton_normal θ) 0 =
      if Real.cos θ = 0 ∨ Real.sin θ = 0 then ∞ else 1 := by
  by_cases h : Real.cos θ = 0 ∨ Real.sin θ = 0
  · rw [if_pos h]
    rcases h with h | h
    · exact crofton_cross_count_at_zero_infinite (i := 0) h
    · exact crofton_cross_count_at_zero_infinite (i := 1) h
  · rw [if_neg h]
    have hCos : crofton_normal θ 0 ≠ 0 := fun hc => h (Or.inl hc)
    have hSin : crofton_normal θ 1 ≠ 0 := fun hs => h (Or.inr hs)
    simp [crofton_count, crofton_cross_line_fiber_union, crofton_cross_axis_zero_fiber_nondegenerate hCos,
      crofton_cross_axis_zero_fiber_nondegenerate hSin]

/-- Only the two normal directions of the coordinate axes have an infinite fiber, at offset zero.

Math Workspace anchor: h-06ecf2169037b1cb
-/
theorem crofton_cross_count_infinite_iff {θ t : ℝ} (hθ : θ ∈ Ico 0 π) :
    crofton_count crossSegments (crofton_normal θ) t = ∞ ↔ t = 0 ∧ (θ = 0 ∨ θ = π / 2) := by
  have hCos : Real.cos θ = 0 ↔ θ = π / 2 := by
    constructor
    · intro hc
      exact Real.injOn_cos ⟨hθ.1, hθ.2.le⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩
        (hc.trans Real.cos_pi_div_two.symm)
    · rintro rfl
      exact Real.cos_pi_div_two
  have hSin : Real.sin θ = 0 ↔ θ = 0 := by
    constructor
    · intro hs
      by_contra h
      exact (Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hθ.1 (fun he => h he.symm)) hθ.2).ne' hs
    · rintro rfl
      exact Real.sin_zero
  by_cases ht : t = 0
  · subst t
    rw [crofton_cross_count_at_zero]
    have h : Real.cos θ = 0 ∨ Real.sin θ = 0 ↔ θ = 0 ∨ θ = π / 2 := by
      rw [hCos, hSin, or_comm]
    by_cases ha : Real.cos θ = 0 ∨ Real.sin θ = 0
    · simpa [ha] using h.mp ha
    · simp [ha, mt h.mpr ha]
  · have hFinite (i : Fin 2) : crofton_count (crofton_cross_axis i) (crofton_normal θ) t ≠ ∞ := by
      by_cases hi : crofton_normal θ i = 0
      · rw [crofton_cross_axis_count_degenerate hi, indicator_of_notMem (fun h => ht (mem_singleton_iff.mp h))]
        simp
      · rw [crofton_cross_axis_count_nondegenerate hi]
        by_cases h : t ∈ Icc (-|crofton_normal θ i|) |crofton_normal θ i| <;> simp [h]
    rw [crofton_cross_count_offzero _ ht, ENNReal.add_eq_top]
    simp [hFinite, ht]

private theorem crofton_cross_axis_count_measurable (u : Plane) (i : Fin 2) :
    Measurable (crofton_count (crofton_cross_axis i) u) := by
  by_cases hi : u i = 0
  · rw [funext (crofton_cross_axis_count_degenerate hi)]
    exact measurable_const.indicator (measurableSet_singleton 0)
  · rw [funext (crofton_cross_axis_count_nondegenerate hi)]
    exact measurable_const.indicator measurableSet_Icc

/-- The signed-offset integral of one arm counts its full projected width in every direction. -/
theorem crofton_cross_axis_count_lintegral (u : Plane) (i : Fin 2) :
    (∫⁻ t : ℝ, crofton_count (crofton_cross_axis i) u t ∂volume) = 2 * ENNReal.ofReal |u i| := by
  by_cases hi : u i = 0
  · simp_rw [crofton_cross_axis_count_degenerate hi]
    rw [lintegral_indicator_const (measurableSet_singleton (0 : ℝ))]
    simp [hi]
  · simp_rw [crofton_cross_axis_count_nondegenerate hi]
    rw [lintegral_indicator_const measurableSet_Icc, one_mul, Real.volume_Icc,
      show |u i| - -|u i| = 2 * |u i| by ring, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num

/-- The actual cross count differs from the branch sum only on one null offset.

Math Workspace anchor: h-06ecf2169037b1cb
-/
theorem crofton_cross_count_lintegral (θ : ℝ) :
    (∫⁻ t : ℝ, crofton_count crossSegments (crofton_normal θ) t ∂volume) =
      2 * ENNReal.ofReal |Real.cos θ| + 2 * ENNReal.ofReal |Real.sin θ| := by
  have hAe : crofton_count crossSegments (crofton_normal θ) =ᵐ[volume]
      fun t => crofton_count (crofton_cross_axis 0) (crofton_normal θ) t +
               crofton_count (crofton_cross_axis 1) (crofton_normal θ) t := by
    filter_upwards [(volume : Measure ℝ).ae_ne (0 : ℝ)] with t ht
    exact crofton_cross_count_offzero (crofton_normal θ) ht
  rw [lintegral_congr_ae hAe, lintegral_add_left (crofton_cross_axis_count_measurable _ 0),
    crofton_cross_axis_count_lintegral, crofton_cross_axis_count_lintegral,
    crofton_normal_zero_coordinate, crofton_normal_one_coordinate]

private theorem crofton_cross_axis_length (i : Fin 2) :
    normalizedHausdorffMeasure 1 (crofton_cross_axis i) = 2 := by
  rw [normalizedHausdorffMeasure_one_eq_hausdorffMeasure, crofton_cross_axis,
    (crofton_cross_axis_isometry i).hausdorffMeasure_image (Or.inl zero_le_one),
    hausdorffMeasure_real, Real.volume_Icc]
  norm_num

/-- The actual normalized Hausdorff length is four, with the common origin counted only once.

Math Workspace anchor: h-06ecf2169037b1cb
-/
theorem crofton_cross_length : normalizedHausdorffMeasure 1 crossSegments = 4 := by
  have hNull : normalizedHausdorffMeasure 1 ({0} : Set Plane) = 0 := by
    rw [normalizedHausdorffMeasure_one_eq_hausdorffMeasure]
    exact (Measure.noAtoms_hausdorff Plane zero_lt_one).measure_singleton 0
  have hDisjoint : AEDisjoint (normalizedHausdorffMeasure 1) (crofton_cross_axis 0) (crofton_cross_axis 1) := by
    change normalizedHausdorffMeasure 1 (crofton_cross_axis 0 ∩ crofton_cross_axis 1) = 0
    rwa [crofton_cross_axes_intersection]
  change normalizedHausdorffMeasure 1 (crofton_cross_axis 0 ∪ crofton_cross_axis 1) = _
  rw [measure_union₀ (crofton_cross_axis_measurable 1).nullMeasurableSet hDisjoint,
    crofton_cross_axis_length, crofton_cross_axis_length]
  norm_num

/-- The actual double Crofton integral of the cross, with the one-half factor, equals four.

Math Workspace anchor: h-06ecf2169037b1cb
-/
theorem crofton_cross_integral :
    (1 / 2 : ℝ≥0∞) *
      (∫⁻ θ in Ico 0 π, (∫⁻ t : ℝ, crofton_count crossSegments (crofton_normal θ) t ∂volume) ∂volume) = 4 := by
  have hHalf : (1 / 2 : ℝ≥0∞) * 2 = 1 := by
    rw [one_div, ENNReal.inv_mul_cancel (by norm_num) (by simp)]
  simp_rw [crofton_cross_count_lintegral]
  rw [lintegral_add_left (measurable_const.mul Real.continuous_cos.abs.measurable.ennreal_ofReal),
    lintegral_const_mul _ Real.continuous_cos.abs.measurable.ennreal_ofReal,
    lintegral_const_mul _ Real.continuous_sin.abs.measurable.ennreal_ofReal,
    crofton_lintegral_angles_abs_cos, crofton_lintegral_angles_abs_sin,
    ← mul_add, ← mul_assoc, hHalf, one_mul]
  norm_num

/-- The directly evaluated Crofton integral recovers the true Hausdorff length of the cross.

Math Workspace anchor: h-9b3601408d67ac42
-/
theorem crofton_cross_integral_eq_length :
    (1 / 2 : ℝ≥0∞) *
      (∫⁻ θ in Ico 0 π, (∫⁻ t : ℝ, crofton_count crossSegments (crofton_normal θ) t ∂volume) ∂volume) =
      normalizedHausdorffMeasure 1 crossSegments :=
  crofton_cross_integral.trans crofton_cross_length.symm

end MathLibrary.GeometricMeasureTheory
