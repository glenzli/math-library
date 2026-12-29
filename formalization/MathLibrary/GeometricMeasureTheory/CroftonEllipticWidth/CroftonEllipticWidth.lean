import MathLibrary.GeometricMeasureTheory.CroftonEllipticWidth.CroftonEllipticSupport
import MathLibrary.GeometricMeasureTheory.CroftonCauchyPerimeter.CroftonCauchyPerimeter
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

open Filter Function MeasureTheory Metric Set WithLp
open scoped ENNReal Interval NNReal Real Topology

namespace MathLibrary.GeometricMeasureTheory

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The scalar speed of the usual angular parametrization of the ellipse.

Math Workspace anchor: h-5839fdad465e4853
-/
noncomputable def crofton_elliptic_speed (a b s : ℝ) : ℝ :=
  Real.sqrt (a ^ 2 * Real.sin s ^ 2 + b ^ 2 * Real.cos s ^ 2)

theorem crofton_ellipse_param_speed (a b s : ℝ) :
    ‖deriv (crofton_ellipse_param a b) s‖ = crofton_elliptic_speed a b s := by
  rw [(crofton_ellipse_param_hasDerivAt a b s).deriv]
  let v : Plane := toLp 2 ![-(a * Real.sin s), b * Real.cos s]
  change ‖v‖ = crofton_elliptic_speed a b s
  have hv := EuclideanSpace.real_norm_sq_eq v
  rw [Fin.sum_univ_two] at hv
  change ‖v‖ ^ 2 = (-(a * Real.sin s)) ^ 2 + (b * Real.cos s) ^ 2 at hv
  rw [crofton_elliptic_speed, ← Real.sqrt_sq (norm_nonneg v), hv]
  congr 1
  ring

theorem crofton_elliptic_speed_continuous (a b : ℝ) : Continuous (crofton_elliptic_speed a b) := by
  unfold crofton_elliptic_speed
  fun_prop

theorem crofton_elliptic_projection_param (a b θ s : ℝ) :
    crofton_projection (crofton_normal θ) (crofton_ellipse_param a b s) =
      a * Real.cos θ * Real.cos s + b * Real.sin θ * Real.sin s := by
  rw [crofton_projection_coordinates, crofton_ellipse_param_coordinates,
    crofton_normal_zero_coordinate, crofton_normal_one_coordinate]
  change Real.cos θ * (a * Real.cos s) + Real.sin θ * (b * Real.sin s) = _
  ring

private theorem ellipse_fiber_count {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let γ : Icc (0 : ℝ) (2 * π) → Plane := fun t => crofton_ellipse_param a b t
    (fun y : Plane => (closedCurveFiber γ (Ico 0 (2 * π)) y).encard.toENNReal) =
      (frontier (crofton_elliptic_disk a b)).indicator 1 := by
  intro γ
  funext y
  by_cases hy : y ∈ frontier (crofton_elliptic_disk a b)
  · have hy' := hy
    rw [crofton_elliptic_frontier_parametrized ha hb] at hy'
    obtain ⟨t, ht, hValue⟩ := hy'
    let p : Icc (0 : ℝ) (2 * π) := ⟨t, Ico_subset_Icc_self ht⟩
    have hFiber : closedCurveFiber γ (Ico 0 (2 * π)) y = {p} := by
      ext s
      constructor
      · intro hs
        exact mem_singleton_iff.mpr (Subtype.ext
          (crofton_ellipse_param_injOn ha hb hs.1 ht (hs.2.trans hValue.symm)))
      · intro hs
        rw [mem_singleton_iff.mp hs]
        exact ⟨ht, hValue⟩
    simp [hFiber, hy]
  · have hFiber : closedCurveFiber γ (Ico 0 (2 * π)) y = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro t ht
      apply hy
      rw [crofton_elliptic_frontier_parametrized ha hb]
      exact ⟨t.val, ht.1, ht.2⟩
    simp [hFiber, hy]

private theorem ellipse_speed_agrees_ae (a b : ℝ) (hT : (0 : ℝ) ≤ 2 * π) :
    let γ : Icc (0 : ℝ) (2 * π) → Plane := fun t => crofton_ellipse_param a b t
    closedCurveSpeed hT γ =ᵐ[(volume : Measure ℝ).restrict (Ico 0 (2 * π))]
      crofton_elliptic_speed a b := by
  intro γ
  filter_upwards [ae_restrict_mem (measurableSet_Ico : MeasurableSet (Ico (0 : ℝ) (2 * π))),
    ae_restrict_of_ae ((volume : Measure ℝ).ae_ne (0 : ℝ))] with t ht h0
  have ht' : t ∈ Ioo (0 : ℝ) (2 * π) := ⟨lt_of_le_of_ne ht.1 (Ne.symm h0), ht.2⟩
  have hLocal : IccExtend hT γ =ᶠ[𝓝 t] crofton_ellipse_param a b := by
    filter_upwards [mem_of_superset (isOpen_Ioo.mem_nhds ht') Ioo_subset_Icc_self] with s hs
    exact IccExtend_of_mem hT γ hs
  rw [closedCurveSpeed_eq_norm_deriv_of_mem_Ioo hT γ ht', hLocal.deriv_eq, crofton_ellipse_param_speed]

/-- The true normalized Hausdorff perimeter equals the integral of the angular speed.

Math Workspace anchor: h-5839fdad465e4853
-/
theorem crofton_elliptic_perimeter_eq_speed_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (normalizedHausdorffMeasure 1 : Measure Plane) (frontier (crofton_elliptic_disk a b)) =
      ENNReal.ofReal (∫ s in (0 : ℝ)..2 * π, crofton_elliptic_speed a b s) := by
  have hT : (0 : ℝ) ≤ 2 * π := by positivity
  obtain ⟨K, hγ⟩ := crofton_ellipse_param_closed_lipschitz a b
  obtain ⟨_, hArea⟩ := lipschitz_curve_area_formula_Icc hT hγ measurableSet_Ico Ico_subset_Icc_self
  rw [ellipse_fiber_count ha hb, lintegral_indicator_one isClosed_frontier.measurableSet] at hArea
  have hInt : IntegrableOn (crofton_elliptic_speed a b) (Ico (0 : ℝ) (2 * π)) volume :=
    (crofton_elliptic_speed_continuous a b).continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self
  have hPos : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ico (0 : ℝ) (2 * π))] crofton_elliptic_speed a b :=
    Eventually.of_forall fun _ => Real.sqrt_nonneg _
  rw [normalizedHausdorffMeasure_one_eq_hausdorffMeasure, ← hArea,
    lintegral_congr_ae ((ellipse_speed_agrees_ae a b hT).mono fun _ h => congrArg ENNReal.ofReal h),
    ← ofReal_integral_eq_lintegral_ofReal hInt hPos, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hT]

theorem crofton_elliptic_amplitude_periodic (a b : ℝ) :
    Periodic (crofton_elliptic_amplitude a b) π := by
  intro θ
  unfold crofton_elliptic_amplitude
  rw [Real.cos_add_pi, Real.sin_add_pi, neg_sq, neg_sq]

theorem crofton_elliptic_speed_periodic (a b : ℝ) : Periodic (crofton_elliptic_speed a b) π := by
  intro s
  unfold crofton_elliptic_speed
  rw [Real.sin_add_pi, Real.cos_add_pi, neg_sq, neg_sq]

theorem crofton_elliptic_speed_eq_shift_amplitude (a b s : ℝ) :
    crofton_elliptic_speed a b s = crofton_elliptic_amplitude a b (s + π / 2) := by
  unfold crofton_elliptic_speed crofton_elliptic_amplitude
  rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, neg_sq]

/-- The half-turn width integral equals the full-turn integral of the actual speed.

Math Workspace anchor: h-5839fdad465e4853
-/
theorem crofton_elliptic_speed_integral_eq_width_integral (a b : ℝ) :
    (∫ s in (0 : ℝ)..2 * π, crofton_elliptic_speed a b s) =
      2 * ∫ θ in (0 : ℝ)..π, crofton_elliptic_amplitude a b θ := by
  have hHalf : (∫ s in (0 : ℝ)..π, crofton_elliptic_speed a b s) =
      ∫ θ in (0 : ℝ)..π, crofton_elliptic_amplitude a b θ := by
    simp_rw [crofton_elliptic_speed_eq_shift_amplitude]
    rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm π]
    simpa only [zero_add] using (crofton_elliptic_amplitude_periodic a b).intervalIntegral_add_eq (π / 2) 0
  have hTwoHalves := (crofton_elliptic_speed_periodic a b).intervalIntegral_add_eq_add 0 π
    (fun s t => (crofton_elliptic_speed_continuous a b).intervalIntegrable s t)
  rw [zero_add, hHalf, ← two_mul, ← two_mul] at hTwoHalves
  exact hTwoHalves

/-- The exact width integral for the actual normalized Hausdorff perimeter of the ellipse.

Math Workspace anchor: h-1fdb7599aab5112d
-/
theorem crofton_elliptic_perimeter_eq_width_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (normalizedHausdorffMeasure 1 : Measure Plane) (frontier (crofton_elliptic_disk a b)) =
      ENNReal.ofReal (2 * ∫ θ in (0 : ℝ)..π, crofton_elliptic_amplitude a b θ) := by
  rw [crofton_elliptic_perimeter_eq_speed_integral ha hb, crofton_elliptic_speed_integral_eq_width_integral]

/-- The support formula gives the width in the conventions of Cauchy's theorem.

Math Workspace anchor: h-1fdb7599aab5112d
-/
theorem crofton_elliptic_width {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (θ : ℝ) :
    crofton_width (crofton_elliptic_disk a b) θ = 2 * crofton_elliptic_amplitude a b θ :=
  crofton_elliptic_support_width ha hb θ

private theorem ellipse_frontier_rectifiable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    countablyEuclideanRectifiable 1 (frontier (crofton_elliptic_disk a b)) := by
  let P := euclideanLineCoordinate ⁻¹' Ico (0 : ℝ) (2 * π)
  let f := crofton_ellipse_param a b ∘ euclideanLineCoordinate
  obtain ⟨K, hLip⟩ := crofton_ellipse_param_closed_lipschitz a b
  have hP : MeasurableSet P := euclideanLineCoordinate.continuous.measurable measurableSet_Ico
  have hf : LipschitzOnWith K f P := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    simpa only [f, comp_apply, Subtype.dist_eq, euclideanLineCoordinate.isometry.dist_eq] using
      hLip.dist_le_mul ⟨euclideanLineCoordinate x, Ico_subset_Icc_self hx⟩
        ⟨euclideanLineCoordinate y, Ico_subset_Icc_self hy⟩
  have hImage : f '' P = frontier (crofton_elliptic_disk a b) := by
    rw [crofton_elliptic_frontier_parametrized ha hb]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨euclideanLineCoordinate x, hx, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨euclideanLineCoordinate.symm t, by simpa [P] using ht, by simp [f]⟩
  refine ⟨fun _ => P, fun _ => f, fun _ => K, fun _ => ⟨hP, hf⟩, ?_⟩
  have hCover : frontier (crofton_elliptic_disk a b) ⊆ ⋃ _ : ℕ, f '' P := by
    intro y hy
    exact mem_iUnion.mpr ⟨0, hImage.symm ▸ hy⟩
  rw [diff_eq_empty.mpr hCover, measure_empty]

/-- The actual ellipse satisfies Cauchy's hypotheses, giving the perimeter integral in real form.

Math Workspace anchor: h-5839fdad465e4853
-/
theorem crofton_elliptic_perimeter_from_cauchy {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (normalizedHausdorffMeasure 1 : Measure Plane).real (frontier (crofton_elliptic_disk a b)) =
      2 * ∫ θ in (0 : ℝ)..π, crofton_elliptic_amplitude a b θ := by
  have hFinite : (normalizedHausdorffMeasure 1 : Measure Plane)
      (frontier (crofton_elliptic_disk a b)) < ∞ := by
    rw [crofton_elliptic_perimeter_eq_speed_integral ha hb]
    exact ENNReal.ofReal_lt_top
  have hPerimeter := crofton_cauchy_perimeter (crofton_elliptic_disk_isCompact a b)
    (crofton_elliptic_disk_convex a b) (crofton_elliptic_disk_nonempty_interior ha hb)
    (ellipse_frontier_rectifiable ha hb) (fun _ _ => lt_of_le_of_lt (measure_mono inter_subset_left) hFinite)
  simpa only [crofton_elliptic_width ha hb, intervalIntegral.integral_const_mul] using hPerimeter

theorem crofton_elliptic_amplitude_circle {a : ℝ} (ha : 0 < a) (θ : ℝ) :
    crofton_elliptic_amplitude a a θ = a := by
  rw [crofton_elliptic_amplitude, ← mul_add, Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_sq ha.le]

theorem crofton_elliptic_disk_eq_round_disk {a : ℝ} (ha : 0 < a) :
    crofton_elliptic_disk a a = closedBall (0 : Plane) a := by
  rw [crofton_elliptic_disk_eq_quadratic ha ha]
  ext x
  have hx := EuclideanSpace.real_norm_sq_eq x
  rw [Fin.sum_univ_two] at hx
  change ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 at hx
  rw [mem_setOf_eq, mem_closedBall, dist_zero_right, div_pow, div_pow, ← add_div, ← hx,
    div_le_iff₀ (sq_pos_of_pos ha), one_mul, sq_le_sq₀ (norm_nonneg x) ha.le]

/-- Equal positive semiaxes give the circumference of the genuine round circle.

Math Workspace anchor: h-5839fdad465e4853
-/
theorem crofton_elliptic_perimeter_circle {a : ℝ} (ha : 0 < a) :
    (normalizedHausdorffMeasure 1 : Measure Plane) (frontier (crofton_elliptic_disk a a)) =
      ENNReal.ofReal (2 * π * a) := by
  rw [crofton_elliptic_perimeter_eq_width_integral ha ha]
  simp_rw [crofton_elliptic_amplitude_circle ha]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_assoc]

end MathLibrary.GeometricMeasureTheory
