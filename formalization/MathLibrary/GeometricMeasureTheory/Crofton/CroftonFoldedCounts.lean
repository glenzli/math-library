import MathLibrary.GeometricMeasureTheory.Crofton.CroftonFoldedPath
import MathLibrary.GeometricMeasureTheory.Crofton.CroftonGeometry
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Set.Infinite

open Filter MeasureTheory Set
open scoped ENNReal Real

namespace MathLibrary.GeometricMeasureTheory

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem crofton_folded_projection_axis (θ r : ℝ) :
    crofton_projection (crofton_normal θ) (EuclideanSpace.single 0 r) = Real.cos θ * r := by
  rw [crofton_projection_coordinates]
  simp

/-- The full signed projection interval of the actual closed horizontal path. -/
theorem crofton_folded_projected_image (θ : ℝ) :
    crofton_projection (crofton_normal θ) '' (crofton_folded_curve '' Icc (0 : ℝ) 2) =
      uIcc 0 (Real.cos θ) := by
  rw [crofton_folded_curve_image, image_image]
  simp only [crofton_folded_projection_axis]
  rw [← uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1), image_const_mul_uIcc, mul_zero, mul_one]

/-- Times in the actual closed path domain lying on the actual prescribed line. -/
def crofton_folded_parameter_fiber (θ t : ℝ) : Set ℝ :=
  {s | s ∈ Icc (0 : ℝ) 2 ∧ crofton_projection (crofton_normal θ) (crofton_folded_curve s) = t}

/-- Every actual time in the parameter fiber is counted once, including the infinite case.

Math Workspace anchor: h-2b1a209d372147ab
-/
noncomputable def crofton_folded_parameter_count (θ t : ℝ) : ℝ≥0∞ :=
  (crofton_folded_parameter_fiber θ t).encard.toENNReal

private theorem crofton_folded_div_mem_unit_iff {c t : ℝ} (hc : c ≠ 0) :
    t / c ∈ Icc (0 : ℝ) 1 ↔ t ∈ uIcc 0 c := by
  have h : (c * ·) '' Icc (0 : ℝ) 1 = uIcc 0 c := by
    rw [← uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1), image_const_mul_uIcc, mul_zero, mul_one]
  rw [← h]
  constructor
  · intro hr
    refine ⟨t / c, hr, ?_⟩
    change c * (t / c) = t
    rw [mul_comm, div_mul_cancel₀ _ hc]
  · rintro ⟨r, hr, rfl⟩
    change c * r / c ∈ Icc (0 : ℝ) 1
    rwa [mul_comm, mul_div_cancel_right₀ _ hc]

private theorem crofton_folded_image_fiber_nondegenerate {θ t : ℝ} (hθ : Real.cos θ ≠ 0)
    (ht : t ∈ uIcc 0 (Real.cos θ)) :
    crofton_line_fiber (crofton_folded_curve '' Icc (0 : ℝ) 2) (crofton_normal θ) t =
      {EuclideanSpace.single 0 (t / Real.cos θ)} := by
  ext x
  constructor
  · rintro ⟨hx, hProj⟩
    rw [crofton_folded_curve_image] at hx
    obtain ⟨r, _, rfl⟩ := hx
    rw [crofton_folded_projection_axis, mul_comm] at hProj
    rw [mem_singleton_iff, (eq_div_iff hθ).mpr hProj]
  · rintro rfl
    refine ⟨?_, ?_⟩
    · rw [crofton_folded_curve_image]
      exact ⟨t / Real.cos θ, (crofton_folded_div_mem_unit_iff hθ).mpr ht, rfl⟩
    · rw [crofton_folded_projection_axis, mul_comm, div_mul_cancel₀ _ hθ]

private theorem crofton_folded_image_fiber_outside {θ t : ℝ}
    (ht : t ∉ uIcc 0 (Real.cos θ)) :
    crofton_line_fiber (crofton_folded_curve '' Icc (0 : ℝ) 2) (crofton_normal θ) t = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro x ⟨hx, hProj⟩
  apply ht
  rw [← crofton_folded_projected_image θ]
  exact ⟨x, hx, hProj⟩

/-- At a nondegenerate angle, each offset inside the actual closed projection interval contributes one image point.

Math Workspace anchor: h-2b1a209d372147ab
-/
theorem crofton_folded_image_count_nondegenerate {θ : ℝ} (hθ : Real.cos θ ≠ 0) (t : ℝ) :
    crofton_count (crofton_folded_curve '' Icc (0 : ℝ) 2) (crofton_normal θ) t =
      (uIcc 0 (Real.cos θ)).indicator (fun _ => 1) t := by
  by_cases ht : t ∈ uIcc 0 (Real.cos θ)
  · simp [crofton_count, crofton_folded_image_fiber_nondegenerate hθ ht, indicator_of_mem ht]
  · simp [crofton_count, crofton_folded_image_fiber_outside ht, indicator_of_notMem ht]

private theorem crofton_folded_parameter_fiber_div {θ t : ℝ} (hθ : Real.cos θ ≠ 0) :
    crofton_folded_parameter_fiber θ t =
      {s | s ∈ Icc (0 : ℝ) 2 ∧ crofton_folded_abscissa s = t / Real.cos θ} := by
  ext s
  simp only [crofton_folded_parameter_fiber, mem_setOf_eq, crofton_folded_curve, crofton_folded_projection_axis]
  rw [mul_comm (Real.cos θ), ← eq_div_iff hθ]

/-- At a nondegenerate angle, the parameter count is two throughout the projection interval except at the turn.

Math Workspace anchor: h-2b1a209d372147ab
-/
theorem crofton_folded_parameter_count_nondegenerate {θ : ℝ} (hθ : Real.cos θ ≠ 0) (t : ℝ) :
    crofton_folded_parameter_count θ t =
      (uIcc 0 (Real.cos θ)).indicator (fun p => if p = Real.cos θ then 1 else 2) t := by
  by_cases ht : t ∈ uIcc 0 (Real.cos θ)
  · rw [indicator_of_mem ht]
    have hr := (crofton_folded_div_mem_unit_iff hθ).mpr ht
    have hFib := (crofton_folded_parameter_fiber_div (t := t) hθ).trans
      (crofton_folded_abscissa_fiber hr)
    have hTurn : t / Real.cos θ = 1 ↔ t = Real.cos θ := by
      rw [div_eq_iff hθ, one_mul]
    by_cases h : t = Real.cos θ
    · have hSingleton : crofton_folded_parameter_fiber θ t = ({1} : Set ℝ) := by
        rw [hFib, hTurn.mpr h]
        norm_num
      rw [crofton_folded_parameter_count, hSingleton, if_pos h, encard_singleton, ENat.toENNReal_one]
    · have hDistinct : t / Real.cos θ ≠ 2 - t / Real.cos θ := fun he => h (hTurn.mp (by linarith))
      simp [crofton_folded_parameter_count, hFib, encard_pair hDistinct, h]
  · have hEmpty : crofton_folded_parameter_fiber θ t = ∅ := by
      rw [crofton_folded_parameter_fiber_div hθ]
      apply eq_empty_iff_forall_notMem.mpr
      rintro s ⟨hs, hAbs⟩
      exact ht ((crofton_folded_div_mem_unit_iff hθ).mp (hAbs ▸ crofton_folded_abscissa_in_unit_interval hs))
    simp [crofton_folded_parameter_count, hEmpty, indicator_of_notMem ht]

private theorem crofton_folded_projection_eq_zero {θ : ℝ} (hθ : Real.cos θ = 0)
    {x : Plane} (hx : x ∈ crofton_folded_curve '' Icc (0 : ℝ) 2) :
    crofton_projection (crofton_normal θ) x = 0 := by
  rw [crofton_folded_curve_image] at hx
  obtain ⟨r, _, rfl⟩ := hx
  simp [crofton_folded_projection_axis, hθ]

/-- The collapsed line at offset zero contains the entire segment and every parameter time. -/
theorem crofton_folded_degenerate_fibers {θ : ℝ} (hθ : Real.cos θ = 0) :
    crofton_line_fiber (crofton_folded_curve '' Icc (0 : ℝ) 2) (crofton_normal θ) 0 =
        crofton_folded_curve '' Icc (0 : ℝ) 2 ∧
      crofton_folded_parameter_fiber θ 0 = Icc (0 : ℝ) 2 := by
  constructor
  · ext x
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, crofton_folded_projection_eq_zero hθ hx⟩⟩
  · ext s
    simp [crofton_folded_parameter_fiber, crofton_folded_curve, crofton_folded_projection_axis, hθ]

/-- Both actual counts are infinite at the collapsed offset.

Math Workspace anchor: h-2b1a209d372147ab
-/
theorem crofton_folded_degenerate_counts_infinite {θ : ℝ} (hθ : Real.cos θ = 0) :
    crofton_count (crofton_folded_curve '' Icc (0 : ℝ) 2) (crofton_normal θ) 0 = ∞ ∧
      crofton_folded_parameter_count θ 0 = ∞ := by
  have hImage : (crofton_folded_curve '' Icc (0 : ℝ) 2).encard = ⊤ := by
    have hInj : Function.Injective (EuclideanSpace.single (0 : Fin 2) : ℝ → Plane) := by
      intro a b h
      simpa using congrArg (fun x : Plane => x 0) h
    rw [crofton_folded_curve_image, hInj.encard_image]
    exact encard_eq_top_iff.mpr (Icc_infinite (by norm_num : (0 : ℝ) < 1))
  have hParam : (Icc (0 : ℝ) 2).encard = ⊤ :=
    encard_eq_top_iff.mpr (Icc_infinite (by norm_num : (0 : ℝ) < 2))
  obtain ⟨hi, hp⟩ := crofton_folded_degenerate_fibers hθ
  simp [crofton_count, crofton_folded_parameter_count, hi, hp, hImage, hParam]

/-- Every nonzero offset at the collapsed direction has no geometric or parameter intersection. -/
theorem crofton_folded_degenerate_counts_offzero {θ t : ℝ} (hθ : Real.cos θ = 0) (ht : t ≠ 0) :
    crofton_count (crofton_folded_curve '' Icc (0 : ℝ) 2) (crofton_normal θ) t = 0 ∧
      crofton_folded_parameter_count θ t = 0 := by
  have hi : crofton_line_fiber (crofton_folded_curve '' Icc (0 : ℝ) 2) (crofton_normal θ) t = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ hx => ht (hx.2.symm.trans (crofton_folded_projection_eq_zero hθ hx.1))
  have hp : crofton_folded_parameter_fiber θ t = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro s ⟨_, hs⟩
    rw [crofton_folded_curve, crofton_folded_projection_axis, hθ, zero_mul] at hs
    exact ht hs.symm
  simp [crofton_count, crofton_folded_parameter_count, hi, hp]

/-- In the undirected angular range the only infinite parameter fiber is the actual horizontal line at zero offset.

Math Workspace anchor: h-2b1a209d372147ab
-/
theorem crofton_folded_parameter_count_infinite_iff {θ t : ℝ} (hθ : θ ∈ Ico 0 π) :
    crofton_folded_parameter_count θ t = ∞ ↔ θ = π / 2 ∧ t = 0 := by
  constructor
  · intro h
    by_cases hc : Real.cos θ = 0
    · have hMid : π / 2 ∈ Icc (0 : ℝ) π := ⟨by positivity, by linarith [Real.pi_pos]⟩
      have hAngle : θ = π / 2 :=
        Real.injOn_cos ⟨hθ.1, hθ.2.le⟩ hMid (hc.trans Real.cos_pi_div_two.symm)
      refine ⟨hAngle, ?_⟩
      by_contra ht
      rw [(crofton_folded_degenerate_counts_offzero hc ht).2] at h
      simp at h
    · rw [crofton_folded_parameter_count_nondegenerate hc] at h
      by_cases ht : t ∈ uIcc 0 (Real.cos θ)
      · rw [indicator_of_mem ht] at h
        split at h <;> simp at h
      · simp [indicator_of_notMem ht] at h
  · rintro ⟨rfl, rfl⟩
    exact (crofton_folded_degenerate_counts_infinite Real.cos_pi_div_two).2

private theorem crofton_folded_projection_interval_volume (c : ℝ) :
    (volume : Measure ℝ) (uIcc 0 c) = ENNReal.ofReal |c| := by
  rcases le_total 0 c with hc | hc
  · rw [uIcc_of_le hc, Real.volume_Icc, sub_zero, abs_of_nonneg hc]
  · rw [uIcc_of_ge hc, Real.volume_Icc, zero_sub, abs_of_nonpos hc]

/-- The offset integral of geometric intersections is the absolute horizontal projection length at every angle.

Math Workspace anchor: h-2b1a209d372147ab
-/
theorem crofton_folded_image_count_lintegral (θ : ℝ) :
    (∫⁻ t : ℝ, crofton_count (crofton_folded_curve '' Icc (0 : ℝ) 2) (crofton_normal θ) t ∂volume) =
      ENNReal.ofReal |Real.cos θ| := by
  by_cases hθ : Real.cos θ = 0
  · have hAe :
        (fun t : ℝ => crofton_count (crofton_folded_curve '' Icc (0 : ℝ) 2) (crofton_normal θ) t) =ᵐ[volume]
          fun _ => 0 := by
      filter_upwards [(volume : Measure ℝ).ae_ne (0 : ℝ)] with t ht
      exact (crofton_folded_degenerate_counts_offzero hθ ht).1
    simp [lintegral_congr_ae hAe, hθ]
  · simp_rw [crofton_folded_image_count_nondegenerate hθ]
    rw [lintegral_indicator_const measurableSet_uIcc, one_mul, crofton_folded_projection_interval_volume]

/-- Both traversals contribute with their true multiplicity, including the exceptional null offsets.

Math Workspace anchor: h-2b1a209d372147ab
-/
theorem crofton_folded_parameter_count_lintegral (θ : ℝ) :
    (∫⁻ t : ℝ, crofton_folded_parameter_count θ t ∂volume) =
      2 * ENNReal.ofReal |Real.cos θ| := by
  by_cases hθ : Real.cos θ = 0
  · have hAe : crofton_folded_parameter_count θ =ᵐ[volume] fun _ => 0 := by
      filter_upwards [(volume : Measure ℝ).ae_ne (0 : ℝ)] with t ht
      exact (crofton_folded_degenerate_counts_offzero hθ ht).2
    simp [lintegral_congr_ae hAe, hθ]
  · have hAe : crofton_folded_parameter_count θ =ᵐ[volume]
        (uIcc 0 (Real.cos θ)).indicator (fun _ => 2) := by
      filter_upwards [(volume : Measure ℝ).ae_ne (Real.cos θ)] with t ht
      rw [crofton_folded_parameter_count_nondegenerate hθ]
      by_cases h : t ∈ uIcc 0 (Real.cos θ) <;> simp [h, ht]
    rw [lintegral_congr_ae hAe, lintegral_indicator_const measurableSet_uIcc,
      crofton_folded_projection_interval_volume]

end MathLibrary.GeometricMeasureTheory
