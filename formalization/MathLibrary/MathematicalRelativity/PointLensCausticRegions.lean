import MathLibrary.MathematicalRelativity.PointLensCausticGeometry
import MathLibrary.MathematicalRelativity.PointLensShearRegularFibers
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.LocallyConstant.Basic

/-! The two source regions separated by the actual caustic. -/

open Filter Set Topology
open scoped Topology

namespace MathLibrary.MathematicalRelativity

private theorem plane_eta (x : ThinLensScreen) : pointLensPlane (x 0) (x 1) = x := by
  ext i
  fin_cases i <;> rfl

private theorem caustic_range_angle {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) :
    range (pointLensCausticPoint γ) = pointLensCausticSet γ := by
  rw [← (point_lens_caustic_simple_closed hγ hγ₁).2]
  ext y
  constructor
  · rintro ⟨φ, rfl⟩
    exact ⟨Circle.exp φ, point_lens_caustic_circle_exp hγ hγ₁ φ⟩
  · rintro ⟨z, rfl⟩
    refine ⟨Complex.arg (z : ℂ), ?_⟩
    rw [← point_lens_caustic_circle_exp hγ hγ₁, Circle.exp_arg]

private theorem caustic_angle_continuous {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) :
    Continuous (pointLensCausticPoint γ) := by
  have he : (pointLensCausticCircle γ ∘ Circle.exp) = pointLensCausticPoint γ :=
    funext (point_lens_caustic_circle_exp hγ hγ₁)
  rw [← he]
  exact (point_lens_caustic_circle_continuous hγ hγ₁).comp Circle.exp.continuous

private theorem caustic_flip_first {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) {y : ThinLensScreen}
    (hy : y ∈ pointLensCausticSet γ) : pointLensPlane (-y 0) (y 1) ∈ pointLensCausticSet γ := by
  rw [← caustic_range_angle hγ hγ₁] at hy ⊢
  obtain ⟨φ, rfl⟩ := hy
  exact ⟨Real.pi - φ, (point_lens_caustic_axis_reflections hγ hγ₁ φ).2⟩

private theorem caustic_flip_second {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) {y : ThinLensScreen}
    (hy : y ∈ pointLensCausticSet γ) : pointLensPlane (y 0) (-y 1) ∈ pointLensCausticSet γ := by
  rw [← caustic_range_angle hγ hγ₁] at hy ⊢
  obtain ⟨φ, rfl⟩ := hy
  exact ⟨-φ, (point_lens_caustic_axis_reflections hγ hγ₁ φ).1⟩

private theorem caustic_normal_sign_iff {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) (y : ThinLensScreen) :
    pointLensPlane (-|y 0|) |y 1| ∈ pointLensCausticSet γ ↔ y ∈ pointLensCausticSet γ := by
  have hFirst : pointLensPlane (-|y 0|) (y 1) ∈ pointLensCausticSet γ ↔ y ∈ pointLensCausticSet γ := by
    by_cases h : y 0 ≤ 0
    · rw [abs_of_nonpos h, neg_neg, plane_eta]
    · rw [abs_of_pos (lt_of_not_ge h)]
      refine ⟨fun hIn => ?_, caustic_flip_first hγ hγ₁⟩
      have hFlip := caustic_flip_first hγ hγ₁ hIn
      simpa only [(point_lens_plane_coordinates _ _).1, (point_lens_plane_coordinates _ _).2, neg_neg,
        plane_eta] using hFlip
  set y' := pointLensPlane (-|y 0|) (y 1)
  have hSecond : pointLensPlane (y' 0) |y' 1| ∈ pointLensCausticSet γ ↔ y' ∈ pointLensCausticSet γ := by
    by_cases h : 0 ≤ y' 1
    · rw [abs_of_nonneg h, plane_eta]
    · rw [abs_of_neg (lt_of_not_ge h)]
      refine ⟨fun hIn => ?_, caustic_flip_second hγ hγ₁⟩
      have hFlip := caustic_flip_second hγ hγ₁ hIn
      simpa only [(point_lens_plane_coordinates _ _).1, (point_lens_plane_coordinates _ _).2, neg_neg,
        plane_eta] using hFlip
  have hCoord : pointLensPlane (y' 0) |y' 1| = pointLensPlane (-|y 0|) |y 1| := rfl
  rw [hCoord] at hSecond
  exact hSecond.trans hFirst

private theorem caustic_axis_magnitudes {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) {y : ThinLensScreen}
    (hy : y ∈ pointLensCausticSet γ) :
    (y 0 = 0 → |y 1| = 2 * γ / Real.sqrt (1 - γ)) ∧
      (y 1 = 0 → |y 0| = 2 * γ / Real.sqrt (1 + γ)) := by
  rw [← caustic_range_angle hγ hγ₁] at hy
  obtain ⟨φ, rfl⟩ := hy
  let s := pointLensCriticalS γ φ
  have hs : 0 < s := (point_lens_critical_s_roots hγ hγ₁ φ).1
  have ha := sub_pos.mpr hγ₁
  have hb : 0 < 1 + γ := by positivity
  have hA := add_pos hs ha
  have hB := add_pos hs hb
  have hCoeff : 4 * γ * Real.sqrt s ≠ 0 := by positivity
  have hY₀ : pointLensCausticPoint γ φ 0 = -(4 * γ * Real.sqrt s * (Real.cos φ) ^ 3 / (s + (1 + γ))) := by
    rw [point_lens_caustic_coordinates hγ hγ₁ φ, (point_lens_plane_coordinates _ _).1]
  have hY₁ : pointLensCausticPoint γ φ 1 = 4 * γ * Real.sqrt s * (Real.sin φ) ^ 3 / (s + (1 - γ)) := by
    rw [point_lens_caustic_coordinates hγ hγ₁ φ, (point_lens_plane_coordinates _ _).2]
  obtain ⟨hRad₀, hRad₁⟩ := point_lens_caustic_radius_equations hγ hγ₁ φ
  constructor
  · intro h0
    have hCos : Real.cos φ = 0 := by
      by_contra h
      exact (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hCoeff (pow_ne_zero _ h)) hB.ne')) (hY₀.symm.trans h0)
    have hAxis : s = 1 - γ := by
      rw [hCos, zero_pow (by decide : 2 ≠ 0), mul_zero] at hRad₀
      exact sub_eq_zero.mp ((mul_eq_zero.mp hRad₀).resolve_right hB.ne')
    have hAbs : |Real.sin φ| = 1 := by
      apply (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
      rw [sq_abs, one_pow]
      simpa only [hCos, zero_pow (by decide : 2 ≠ 0), add_zero] using Real.sin_sq_add_cos_sq φ
    rw [hY₁, abs_div, abs_of_pos hA, abs_mul, abs_pow, hAbs, one_pow, mul_one,
      abs_of_nonneg (by positivity), hAxis]
    field_simp [(Real.sqrt_pos.mpr ha).ne', ha.ne']
    rw [Real.sq_sqrt ha.le]
    ring
  · intro h1
    have hSin : Real.sin φ = 0 := by
      by_contra h
      exact (div_ne_zero (mul_ne_zero hCoeff (pow_ne_zero _ h)) hA.ne') (hY₁.symm.trans h1)
    have hAxis : s = 1 + γ := by
      rw [hSin, zero_pow (by decide : 2 ≠ 0), mul_zero] at hRad₁
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hRad₁).resolve_right hA.ne')).symm
    have hAbs : |Real.cos φ| = 1 := by
      apply (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
      rw [sq_abs, one_pow]
      simpa only [hSin, zero_pow (by decide : 2 ≠ 0), zero_add] using Real.sin_sq_add_cos_sq φ
    rw [hY₀, abs_neg, abs_div, abs_of_pos hB, abs_mul, abs_pow, hAbs, one_pow, mul_one,
      abs_of_nonneg (by positivity), hAxis]
    field_simp [(Real.sqrt_pos.mpr hb).ne', hb.ne']
    rw [Real.sq_sqrt hb.le]
    ring

private theorem caustic_origin_not_mem {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) :
    (0 : ThinLensScreen) ∉ pointLensCausticSet γ := by
  intro hy
  have h := (caustic_axis_magnitudes hγ hγ₁ hy).1 rfl
  change |(0 : ℝ)| = 2 * γ / Real.sqrt (1 - γ) at h
  rw [abs_zero] at h
  exact (div_pos (by positivity) (Real.sqrt_pos.mpr (sub_pos.mpr hγ₁))).ne' h.symm

private theorem caustic_quadrant_angle {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) {y : ThinLensScreen}
    (hy : y ∈ pointLensCausticSet γ) (hy₀ : y 0 < 0) (hy₁ : 0 < y 1) :
    ∃ φ ∈ Ioo 0 (Real.pi / 2), pointLensCausticPoint γ φ = y := by
  rw [← caustic_range_angle hγ hγ₁] at hy
  obtain ⟨θ, rfl⟩ := hy
  let s := pointLensCriticalS γ θ
  have hs : 0 < s := (point_lens_critical_s_roots hγ hγ₁ θ).1
  have ha := sub_pos.mpr hγ₁
  have hb : 0 < 1 + γ := by positivity
  have hA := add_pos hs ha
  have hB := add_pos hs hb
  rw [point_lens_caustic_coordinates hγ hγ₁, (point_lens_plane_coordinates _ _).1] at hy₀
  rw [point_lens_caustic_coordinates hγ hγ₁, (point_lens_plane_coordinates _ _).2] at hy₁
  have hCube {x : ℝ} (hx : 0 < 4 * γ * Real.sqrt s * x ^ 3) : 0 < x := by
    by_contra! h
    have hCubeNonpos : x ^ 3 ≤ 0 := by nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) h]
    exact hx.not_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 4 * γ * Real.sqrt s) hCubeNonpos)
  have hC : 0 < Real.cos θ := hCube (by simpa only [zero_mul] using (lt_div_iff₀ hB).mp (neg_lt_zero.mp hy₀))
  have hS : 0 < Real.sin θ := hCube (by simpa only [zero_mul] using (lt_div_iff₀ hA).mp hy₁)
  have hCosLt : Real.cos θ < 1 := by
    by_contra! h
    have hEq := (Real.cos_le_one θ).antisymm h
    nlinarith only [hEq, Real.sin_sq_add_cos_sq θ, sq_pos_of_pos hS]
  let φ := Real.arccos (Real.cos θ)
  have hCos : Real.cos φ = Real.cos θ := Real.cos_arccos (Real.neg_one_le_cos θ) (Real.cos_le_one θ)
  have hSin : Real.sin φ = Real.sin θ := by
    rw [Real.sin_arccos, ← sq_eq_sq₀ (Real.sqrt_nonneg _) hS.le,
      Real.sq_sqrt (by nlinarith only [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.sin θ)])]
    linarith only [Real.sin_sq_add_cos_sq θ]
  have hEq : pointLensCriticalS γ φ = pointLensCriticalS γ θ := by
    simp only [pointLensCriticalS, two_mul, Real.cos_add, Real.sin_add, hCos, hSin]
  exact ⟨φ, ⟨Real.arccos_pos.mpr hCosLt, Real.arccos_lt_pi_div_two.mpr hC⟩, by
    rw [point_lens_caustic_coordinates hγ hγ₁ φ, point_lens_caustic_coordinates hγ hγ₁ θ, hEq, hCos, hSin]⟩

private theorem canonical_ray_exists {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) {e : ThinLensScreen}
    (he₀ : e 0 ≤ 0) (he₁ : 0 ≤ e 1) (he : e ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ r • e ∈ pointLensCausticSet γ := by
  obtain ⟨hH, hV⟩ := point_lens_caustic_quarter_endpoints hγ hγ₁
  have hn₀ : pointLensCausticPoint γ 0 ∈ pointLensCausticSet γ := (caustic_range_angle hγ hγ₁) ▸ ⟨0, rfl⟩
  have hn₁ : pointLensCausticPoint γ (Real.pi / 2) ∈ pointLensCausticSet γ := (caustic_range_angle hγ hγ₁) ▸ ⟨Real.pi / 2, rfl⟩
  have hH₀ : 0 < 2 * γ / Real.sqrt (1 + γ) := by positivity
  have hV₀ : 0 < 2 * γ / Real.sqrt (1 - γ) := div_pos (by positivity) (Real.sqrt_pos.mpr (sub_pos.mpr hγ₁))
  by_cases h0 : e 0 = 0
  · have h1 : e 1 ≠ 0 := by
      intro h
      exact he ((plane_eta e).symm.trans (by rw [h0, h]; exact (plane_eta 0)))
    let r := (2 * γ / Real.sqrt (1 - γ)) / e 1
    have hr : 0 < r := div_pos hV₀ (lt_of_le_of_ne he₁ (Ne.symm h1))
    refine ⟨r, hr, ?_⟩
    have hEq : r • e = pointLensPlane 0 (2 * γ / Real.sqrt (1 - γ)) := by
      ext i
      fin_cases i
      · change r * e 0 = 0; rw [h0, mul_zero]
      · change r * e 1 = _; exact div_mul_cancel₀ _ h1
    rwa [hEq, ← hV]
  · by_cases h1 : e 1 = 0
    · let r := -(2 * γ / Real.sqrt (1 + γ)) / e 0
      have hr : 0 < r := div_pos_of_neg_of_neg (neg_lt_zero.mpr hH₀) (lt_of_le_of_ne he₀ h0)
      refine ⟨r, hr, ?_⟩
      have hEq : r • e = pointLensPlane (-(2 * γ / Real.sqrt (1 + γ))) 0 := by
        ext i
        fin_cases i
        · change r * e 0 = _; exact div_mul_cancel₀ _ h0
        · change r * e 1 = 0; rw [h1, mul_zero]
      rwa [hEq, ← hH]
    · let f := fun φ => pointLensCausticPoint γ φ 0 * e 1 - pointLensCausticPoint γ φ 1 * e 0
      have hF₀ : Continuous fun φ => pointLensCausticPoint γ φ 0 :=
        (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : ThinLensScreen →L[ℝ] ℝ).continuous.comp (caustic_angle_continuous hγ hγ₁)
      have hF₁ : Continuous fun φ => pointLensCausticPoint γ φ 1 :=
        (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : ThinLensScreen →L[ℝ] ℝ).continuous.comp (caustic_angle_continuous hγ hγ₁)
      have hF : Continuous f := (hF₀.mul continuous_const).sub (hF₁.mul continuous_const)
      have hLeft : f 0 < 0 := by
        dsimp [f]
        rw [hH, (point_lens_plane_coordinates _ _).1, (point_lens_plane_coordinates _ _).2, zero_mul, sub_zero]
        exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hH₀) (lt_of_le_of_ne he₁ (Ne.symm h1))
      have hRight : 0 < f (Real.pi / 2) := by
        dsimp [f]
        rw [hV, (point_lens_plane_coordinates _ _).1, (point_lens_plane_coordinates _ _).2, zero_mul, zero_sub]
        exact neg_pos.mpr (mul_neg_of_pos_of_neg hV₀ (lt_of_le_of_ne he₀ h0))
      obtain ⟨φ, hφ, hfφ⟩ := intermediate_value_Icc (by positivity : 0 ≤ Real.pi / 2) hF.continuousOn ⟨hLeft.le, hRight.le⟩
      have hφ₀ : 0 < φ := lt_of_le_of_ne hφ.1 (by rintro rfl; exact hLeft.ne hfφ)
      have hφ₁ : φ < Real.pi / 2 := lt_of_le_of_ne hφ.2 (by rintro rfl; exact hRight.ne' hfφ)
      have hψ₀ : (φ + Real.pi / 2) / 2 ∈ Ioo 0 (Real.pi / 2) := ⟨by linarith, by linarith⟩
      have hy₁ := (point_lens_caustic_open_arc_monotone hγ hγ₁ ⟨hφ₀, hφ₁⟩ hψ₀ (by linarith)).2.1
      let r := pointLensCausticPoint γ φ 1 / e 1
      have hr : 0 < r := div_pos hy₁ (lt_of_le_of_ne he₁ (Ne.symm h1))
      refine ⟨r, hr, ?_⟩
      have hEq : r • e = pointLensCausticPoint γ φ := by
        ext i
        fin_cases i
        · change r * e 0 = pointLensCausticPoint γ φ 0
          dsimp [r]
          field_simp [h1]
          dsimp [f] at hfφ
          linarith only [hfφ]
        · change r * e 1 = pointLensCausticPoint γ φ 1
          exact div_mul_cancel₀ _ h1
      rw [hEq, ← caustic_range_angle hγ hγ₁]
      exact ⟨φ, rfl⟩

private theorem canonical_ray_unique {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) {e : ThinLensScreen}
    (he₀ : e 0 ≤ 0) (he₁ : 0 ≤ e 1) (he : e ≠ 0) {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (hrC : r • e ∈ pointLensCausticSet γ) (htC : t • e ∈ pointLensCausticSet γ) : r = t := by
  by_cases h0 : e 0 = 0
  · have h1 : e 1 ≠ 0 := fun hz => he ((plane_eta e).symm.trans (by rw [h0, hz]; exact plane_eta 0))
    have hA := (caustic_axis_magnitudes hγ hγ₁ hrC).1 (show r * e 0 = 0 by rw [h0, mul_zero])
    have hB := (caustic_axis_magnitudes hγ hγ₁ htC).1 (show t * e 0 = 0 by rw [h0, mul_zero])
    change |r * e 1| = _ at hA
    change |t * e 1| = _ at hB
    rw [abs_mul, abs_of_pos hr] at hA
    rw [abs_mul, abs_of_pos ht] at hB
    exact mul_right_cancel₀ (abs_ne_zero.mpr h1) (hA.trans hB.symm)
  · by_cases h1 : e 1 = 0
    · have hA := (caustic_axis_magnitudes hγ hγ₁ hrC).2 (show r * e 1 = 0 by rw [h1, mul_zero])
      have hB := (caustic_axis_magnitudes hγ hγ₁ htC).2 (show t * e 1 = 0 by rw [h1, mul_zero])
      change |r * e 0| = _ at hA
      change |t * e 0| = _ at hB
      rw [abs_mul, abs_of_pos hr] at hA
      rw [abs_mul, abs_of_pos ht] at hB
      exact mul_right_cancel₀ (abs_ne_zero.mpr h0) (hA.trans hB.symm)
    · have hNeg := lt_of_le_of_ne he₀ h0
      have hPos := lt_of_le_of_ne he₁ (Ne.symm h1)
      obtain ⟨φ, hφ, hEqφ⟩ := caustic_quadrant_angle hγ hγ₁ hrC
        (show r * e 0 < 0 from mul_neg_of_pos_of_neg hr hNeg)
        (show 0 < r * e 1 from mul_pos hr hPos)
      obtain ⟨ψ, hψ, hEqψ⟩ := caustic_quadrant_angle hγ hγ₁ htC
        (show t * e 0 < 0 from mul_neg_of_pos_of_neg ht hNeg)
        (show 0 < t * e 1 from mul_pos ht hPos)
      rcases lt_trichotomy φ ψ with hφψ | hEq | hψφ
      · obtain ⟨_, _, hAxis₀, hAxis₁⟩ := point_lens_caustic_open_arc_monotone hγ hγ₁ hφ hψ hφψ
        rw [hEqφ, hEqψ] at hAxis₀ hAxis₁
        change |t * e 0| < |r * e 0| at hAxis₀
        change |r * e 1| < |t * e 1| at hAxis₁
        rw [abs_mul, abs_mul, abs_of_pos hr, abs_of_pos ht, mul_lt_mul_iff_of_pos_right (abs_pos.mpr h0)] at hAxis₀
        rw [abs_mul, abs_mul, abs_of_pos hr, abs_of_pos ht, mul_lt_mul_iff_of_pos_right (abs_pos.mpr h1)] at hAxis₁
        exact (hAxis₀.asymm hAxis₁).elim
      · rw [hEq] at hEqφ
        have hh : r * e 0 = t * e 0 := congrArg (fun p : ThinLensScreen => p 0) (hEqφ.symm.trans hEqψ)
        exact mul_right_cancel₀ h0 hh
      · obtain ⟨_, _, hAxis₀, hAxis₁⟩ := point_lens_caustic_open_arc_monotone hγ hγ₁ hψ hφ hψφ
        rw [hEqφ, hEqψ] at hAxis₀ hAxis₁
        change |r * e 0| < |t * e 0| at hAxis₀
        change |t * e 1| < |r * e 1| at hAxis₁
        rw [abs_mul, abs_mul, abs_of_pos hr, abs_of_pos ht, mul_lt_mul_iff_of_pos_right (abs_pos.mpr h0)] at hAxis₀
        rw [abs_mul, abs_mul, abs_of_pos hr, abs_of_pos ht, mul_lt_mul_iff_of_pos_right (abs_pos.mpr h1)] at hAxis₁
        exact (hAxis₀.asymm hAxis₁).elim

private theorem normal_sign_scale (r : ℝ) (hr : 0 ≤ r) (e : ThinLensScreen) :
    r • pointLensPlane (-|e 0|) |e 1| = pointLensPlane (-|(r • e) 0|) |(r • e) 1| := by
  ext i
  fin_cases i
  · change r * -|e 0| = -|r * e 0|
    rw [abs_mul, abs_of_nonneg hr, mul_neg]
  · change r * |e 1| = |r * e 1|
    rw [abs_mul, abs_of_nonneg hr]

/-- Every nonzero source direction meets the actual caustic at exactly one positive multiplier.
Math Workspace anchor: h-55aed8a35be96845 -/
theorem point_lens_caustic_unique_ray {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) {e : ThinLensScreen}
    (he : e ≠ 0) : ∃! r : ℝ, 0 < r ∧ r • e ∈ pointLensCausticSet γ := by
  let e' := pointLensPlane (-|e 0|) |e 1|
  have he'₀ : e' 0 ≤ 0 := neg_nonpos.mpr (abs_nonneg _)
  have he'₁ : 0 ≤ e' 1 := abs_nonneg _
  have he' : e' ≠ 0 := by
    intro h
    have h0 : -|e 0| = 0 := congrArg (fun p : ThinLensScreen => p 0) h
    have h1 : |e 1| = 0 := congrArg (fun p : ThinLensScreen => p 1) h
    have hE₀ := abs_eq_zero.mp (neg_eq_zero.mp h0)
    have hE₁ := abs_eq_zero.mp h1
    exact he ((plane_eta e).symm.trans (by rw [hE₀, hE₁]; exact plane_eta 0))
  obtain ⟨r, hr, hIn⟩ := canonical_ray_exists hγ hγ₁ he'₀ he'₁ he'
  have hIff {t : ℝ} (ht : 0 < t) : t • e' ∈ pointLensCausticSet γ ↔ t • e ∈ pointLensCausticSet γ := by
    rw [show t • e' = _ from normal_sign_scale t ht.le e]
    exact caustic_normal_sign_iff hγ hγ₁ _
  exact ⟨r, ⟨hr, (hIff hr).mp hIn⟩, fun t ht =>
    canonical_ray_unique hγ hγ₁ he'₀ he'₁ he' ht.1 hr ((hIff ht.1).mpr ht.2) hIn⟩

/-- The bounded inner source region consists of scalings towards the origin from the caustic.
Math Workspace anchor: h-55aed8a35be96845 -/
noncomputable def pointLensCausticInside (γ : ℝ) : Set ThinLensScreen :=
  image2 (· • ·) (Ico (0 : ℝ) 1) (pointLensCausticSet γ)

/-- The outer source region consists of scalings beyond the caustic along each ray.
Math Workspace anchor: h-55aed8a35be96845 -/
noncomputable def pointLensCausticOutside (γ : ℝ) : Set ThinLensScreen :=
  image2 (· • ·) (Ioi (1 : ℝ)) (pointLensCausticSet γ)

private theorem caustic_compact {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) : IsCompact (pointLensCausticSet γ) := by
  rw [← (point_lens_caustic_simple_closed hγ hγ₁).2]
  exact isCompact_range (point_lens_caustic_circle_continuous hγ hγ₁)

private theorem caustic_nonempty {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) : (pointLensCausticSet γ).Nonempty := by
  rw [← caustic_range_angle hγ hγ₁]
  exact range_nonempty _

private theorem caustic_nonunit_scale {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) {b : ThinLensScreen}
    (hb : b ∈ pointLensCausticSet γ) {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≠ 1) : t • b ∉ pointLensCausticSet γ := by
  by_cases ht : t = 0
  · simpa only [ht, zero_smul] using caustic_origin_not_mem hγ hγ₁
  · have hb₀ : b ≠ 0 := by rintro rfl; exact caustic_origin_not_mem hγ hγ₁ hb
    obtain ⟨r, _, hUnique⟩ := point_lens_caustic_unique_ray hγ hγ₁ hb₀
    intro h
    exact h₁ ((hUnique t ⟨lt_of_le_of_ne h₀ (Ne.symm ht), h⟩).trans
      (hUnique 1 ⟨zero_lt_one, by rwa [one_smul]⟩).symm)

/-- The two regions are disjoint and exhaust all regular source positions.
Math Workspace anchor: h-55aed8a35be96845 -/
theorem point_lens_caustic_regions_partition {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) :
    pointLensCausticInside γ ∪ pointLensCausticOutside γ = (pointLensCausticSet γ)ᶜ ∧
      Disjoint (pointLensCausticInside γ) (pointLensCausticOutside γ) := by
  constructor
  · ext x
    constructor
    · rintro (⟨r, hr, b, hb, rfl⟩ | ⟨r, hr, b, hb, rfl⟩)
      · exact caustic_nonunit_scale hγ hγ₁ hb hr.1 hr.2.ne
      · exact caustic_nonunit_scale hγ hγ₁ hb (zero_le_one.trans hr.le) hr.ne'
    · intro hx
      by_cases hx0 : x = 0
      · subst x
        obtain ⟨b, hb⟩ := caustic_nonempty hγ hγ₁
        exact Or.inl ⟨0, ⟨le_rfl, zero_lt_one⟩, b, hb, zero_smul ℝ b⟩
      · obtain ⟨r, ⟨hr, hR⟩, _⟩ := point_lens_caustic_unique_ray hγ hγ₁ hx0
        have hEq : r⁻¹ • (r • x) = x := by rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
        have hr1 : r⁻¹ ≠ 1 := by
          intro h
          have he : r = 1 := by simpa only [inv_inv, inv_one] using congrArg Inv.inv h
          rw [he, one_smul] at hR
          exact hx hR
        rcases lt_or_gt_of_ne hr1 with h | h
        · exact Or.inl ⟨r⁻¹, ⟨inv_nonneg.mpr hr.le, h⟩, r • x, hR, hEq⟩
        · exact Or.inr ⟨r⁻¹, h, r • x, hR, hEq⟩
  · apply Set.disjoint_left.mpr
    intro x
    rintro ⟨r, hr, a, ha, haX⟩ ⟨t, ht, b, hb, hbX⟩
    have ht₀ : 0 < t := zero_lt_one.trans ht
    have hb₀ : b ≠ 0 := fun h => caustic_origin_not_mem hγ hγ₁ (h ▸ hb)
    have hx₀ : x ≠ 0 := hbX ▸ smul_ne_zero ht₀.ne' hb₀
    have hr₀ : 0 < r := lt_of_le_of_ne hr.1 (fun h => hx₀ (haX ▸ (h.symm ▸ zero_smul ℝ a)))
    have hRa : r⁻¹ • x ∈ pointLensCausticSet γ := by
      rw [← haX, smul_smul, inv_mul_cancel₀ hr₀.ne', one_smul]
      exact ha
    have hRb : t⁻¹ • x ∈ pointLensCausticSet γ := by
      rw [← hbX, smul_smul, inv_mul_cancel₀ ht₀.ne', one_smul]
      exact hb
    obtain ⟨a', _, hUnique⟩ := point_lens_caustic_unique_ray hγ hγ₁ hx₀
    have hInv := (hUnique r⁻¹ ⟨inv_pos.mpr hr₀, hRa⟩).trans (hUnique t⁻¹ ⟨inv_pos.mpr ht₀, hRb⟩).symm
    have he : r = t := by simpa only [inv_inv] using congrArg Inv.inv hInv
    exact (hr.2.trans ht).ne he

private theorem caustic_path_connected {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) :
    IsPathConnected (pointLensCausticSet γ) := by
  rw [← caustic_range_angle hγ hγ₁, ← image_univ]
  exact isPathConnected_univ.image (caustic_angle_continuous hγ hγ₁)

private theorem pathConnected_scalings {I : Set ℝ} {B : Set ThinLensScreen}
    (hI : IsPathConnected I) (hB : IsPathConnected B) : IsPathConnected (image2 (· • ·) I B) := by
  apply isPathConnected_iff.mpr
  obtain ⟨r, hr⟩ := hI.nonempty
  obtain ⟨b, hb⟩ := hB.nonempty
  refine ⟨⟨r • b, r, hr, b, hb, rfl⟩, ?_⟩
  intro x
  rintro ⟨s, hs, a, ha, rfl⟩
  intro y
  rintro ⟨t, ht, b, hb, rfl⟩
  have hSc := (hI.joinedIn s hs t ht).map (continuous_id.smul continuous_const : Continuous (fun u : ℝ => u • a))
  have hCa := (hB.joinedIn a ha b hb).map (continuous_const.smul continuous_id : Continuous (fun p : ThinLensScreen => t • p))
  exact (hSc.mono (by rintro _ ⟨u, hu, rfl⟩; exact ⟨u, hu, a, ha, rfl⟩)).trans
    (hCa.mono (by rintro _ ⟨p, hp, rfl⟩; exact ⟨t, ht, p, hp, rfl⟩))

/-- Both source regions are path-connected, through their radial scaling descriptions.
Math Workspace anchor: h-55aed8a35be96845 -/
theorem point_lens_caustic_regions_path_connected {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) :
    IsPathConnected (pointLensCausticInside γ) ∧ IsPathConnected (pointLensCausticOutside γ) :=
  ⟨pathConnected_scalings ((convex_Ico _ _).isPathConnected ⟨0, le_rfl, zero_lt_one⟩) (caustic_path_connected hγ hγ₁),
    pathConnected_scalings ((convex_Ioi _).isPathConnected ⟨2, by norm_num⟩) (caustic_path_connected hγ hγ₁)⟩

private theorem scale_inner_closed {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) :
    IsCompact (image2 (· • ·) (Icc (0 : ℝ) 1) (pointLensCausticSet γ)) := by
  have hEq : image2 (· • ·) (Icc (0 : ℝ) 1) (pointLensCausticSet γ) =
      (fun p : ℝ × ThinLensScreen => p.1 • p.2) '' (Icc 0 1 ×ˢ pointLensCausticSet γ) := by
    ext x
    constructor
    · rintro ⟨r, hr, b, hb, rfl⟩
      exact ⟨⟨r, b⟩, ⟨hr, hb⟩, rfl⟩
    · rintro ⟨⟨r, b⟩, ⟨hr, hb⟩, rfl⟩
      exact ⟨r, hr, b, hb, rfl⟩
  rw [hEq]
  exact (isCompact_Icc.prod (caustic_compact hγ hγ₁)).image (continuous_fst.smul continuous_snd)

private theorem scale_outer_closed {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) :
    IsClosed (image2 (· • ·) (Ici (1 : ℝ)) (pointLensCausticSet γ)) := by
  let B := pointLensCausticSet γ
  let P := ↥(Ici (1 : ℝ)) × ↥B
  let G := fun p : P => p.1.1 • p.2.1
  have hC : Continuous G := (continuous_subtype_val.comp continuous_fst).smul
    (continuous_subtype_val.comp continuous_snd)
  have hB := caustic_compact hγ hγ₁
  letI : CompactSpace ↥B := isCompact_iff_compactSpace.mp hB
  obtain ⟨a, ha, hMin⟩ := hB.exists_isMinOn (caustic_nonempty hγ hγ₁) continuous_norm.continuousOn
  let δ := ‖a‖
  have hδ : 0 < δ := norm_pos_iff.mpr (fun h => caustic_origin_not_mem hγ hγ₁ (h ▸ ha))
  have hProper : IsProperMap G := by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨hC, ?_⟩
    intro K hK
    obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
    let V : Set ↥(Ici (1 : ℝ)) := Subtype.val ⁻¹' Icc 1 (M / δ)
    have hV : IsCompact V := by
      apply IsEmbedding.subtypeVal.isCompact_iff.mpr
      have hEq : Subtype.val '' V = Icc 1 (M / δ) := by
        ext t
        constructor
        · rintro ⟨p, hp, rfl⟩
          exact hp
        · rintro ht
          exact ⟨⟨t, ht.1⟩, ht, rfl⟩
      rw [hEq]
      exact isCompact_Icc
    apply (hV.prod isCompact_univ).of_isClosed_subset (hK.isClosed.preimage hC)
    intro p hp
    have hp₀ : 0 ≤ p.1.1 := zero_le_one.trans p.1.2
    have hpN : ‖G p‖ = p.1.1 * ‖p.2.1‖ := by dsimp [G]; rw [norm_smul, Real.norm_of_nonneg hp₀]
    have hBound := (mul_le_mul_of_nonneg_left (hMin p.2.2) hp₀).trans (hpN ▸ hM (G p) hp)
    exact ⟨⟨p.1.2, (le_div_iff₀ hδ).mpr hBound⟩, mem_univ _⟩
  have hEq : G '' univ = image2 (· • ·) (Ici (1 : ℝ)) B := by
    ext x
    constructor
    · rintro ⟨p, _, rfl⟩
      exact ⟨p.1.1, p.1.2, p.2.1, p.2.2, rfl⟩
    · rintro ⟨t, ht, b, hb, h⟩
      exact ⟨⟨⟨t, ht⟩, ⟨b, hb⟩⟩, mem_univ _, h⟩
  rw [← hEq]
  exact hProper.isClosedMap _ isClosed_univ

/-- Both separated source regions are open. The radial scaling of the caustic with multipliers
`[0,1]` is compact, while scaling by `[1,∞)` is closed by properness of that scaling map.
Math Workspace anchor: h-55aed8a35be96845 -/
theorem point_lens_caustic_regions_open {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) :
    IsOpen (pointLensCausticInside γ) ∧ IsOpen (pointLensCausticOutside γ) := by
  have hC : image2 (· • ·) (Icc (0 : ℝ) 1) (pointLensCausticSet γ) =
      pointLensCausticInside γ ∪ pointLensCausticSet γ := by
    ext x
    constructor
    · rintro ⟨t, ht, b, hb, rfl⟩
      rcases ht.2.lt_or_eq with h | rfl
      · exact Or.inl ⟨t, ⟨ht.1, h⟩, b, hb, rfl⟩
      · exact Or.inr (by change (1 : ℝ) • b ∈ _; simpa only [one_smul] using hb)
    · rintro (⟨t, ht, b, hb, hEq⟩ | hB)
      · exact ⟨t, ⟨ht.1, ht.2.le⟩, b, hb, hEq⟩
      · exact ⟨1, ⟨zero_le_one, le_rfl⟩, x, hB, one_smul _ _⟩
  have hD : image2 (· • ·) (Ici (1 : ℝ)) (pointLensCausticSet γ) =
      pointLensCausticOutside γ ∪ pointLensCausticSet γ := by
    ext x
    constructor
    · rintro ⟨t, ht, b, hb, rfl⟩
      change (1 : ℝ) ≤ t at ht
      rcases ht.lt_or_eq with h | h
      · exact Or.inl ⟨t, h, b, hb, rfl⟩
      · exact Or.inr (by change t • b ∈ _; rwa [← h, one_smul])
    · rintro (⟨t, ht, b, hb, hEq⟩ | hB)
      · exact ⟨t, mem_Ici.mpr ht.le, b, hb, hEq⟩
      · exact ⟨1, mem_Ici.mpr le_rfl, x, hB, one_smul _ _⟩
  have hInClosed := (scale_inner_closed hγ hγ₁).isClosed
  have hOutClosed := scale_outer_closed hγ hγ₁
  rw [hC] at hInClosed
  rw [hD] at hOutClosed
  obtain ⟨hPart, hDis⟩ := point_lens_caustic_regions_partition hγ hγ₁
  have hI : pointLensCausticInside γ = (pointLensCausticOutside γ ∪ pointLensCausticSet γ)ᶜ := by
    ext x
    have h := Set.ext_iff.mp hPart x
    have hd (hi : x ∈ pointLensCausticInside γ) (ho : x ∈ pointLensCausticOutside γ) : False :=
      Set.disjoint_left.mp hDis hi ho
    change x ∈ pointLensCausticInside γ ∨ x ∈ pointLensCausticOutside γ ↔ x ∉ pointLensCausticSet γ at h
    change x ∈ pointLensCausticInside γ ↔ ¬ (x ∈ pointLensCausticOutside γ ∨ x ∈ pointLensCausticSet γ)
    tauto
  have hO : pointLensCausticOutside γ = (pointLensCausticInside γ ∪ pointLensCausticSet γ)ᶜ := by
    ext x
    have h := Set.ext_iff.mp hPart x
    have hd (hi : x ∈ pointLensCausticInside γ) (ho : x ∈ pointLensCausticOutside γ) : False :=
      Set.disjoint_left.mp hDis hi ho
    change x ∈ pointLensCausticInside γ ∨ x ∈ pointLensCausticOutside γ ↔ x ∉ pointLensCausticSet γ at h
    change x ∈ pointLensCausticOutside γ ↔ ¬ (x ∈ pointLensCausticInside γ ∨ x ∈ pointLensCausticSet γ)
    tauto
  exact ⟨hI.symm ▸ hOutClosed.isOpen_compl, hO.symm ▸ hInClosed.isOpen_compl⟩

/-- The two open components have the expected bounded inner and unbounded outer geometry.
Math Workspace anchor: h-55aed8a35be96845 -/
theorem point_lens_caustic_regions_bounded {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) :
    Bornology.IsBounded (pointLensCausticInside γ) ∧ ¬ Bornology.IsBounded (pointLensCausticOutside γ) := by
  constructor
  · apply (scale_inner_closed hγ hγ₁).isBounded.subset
    rintro _ ⟨t, ht, b, hb, rfl⟩
    exact ⟨t, ⟨ht.1, ht.2.le⟩, b, hb, rfl⟩
  · intro h
    obtain ⟨M, hM⟩ := h.exists_norm_le
    obtain ⟨b, hb⟩ := caustic_nonempty hγ hγ₁
    have hb₀ : b ≠ 0 := fun hz => caustic_origin_not_mem hγ hγ₁ (hz ▸ hb)
    have hbN : 0 < ‖b‖ := norm_pos_iff.mpr hb₀
    let r := max 2 ((M + 1) / ‖b‖)
    have hR : 1 < r := (by norm_num : (1 : ℝ) < 2).trans_le (le_max_left _ _)
    have hUpper := hM (r • b) ⟨r, hR, b, hb, rfl⟩
    rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans hR.le)] at hUpper
    have hLower := (div_le_iff₀ hbN).mp (le_max_right 2 ((M + 1) / ‖b‖))
    linarith only [hUpper, hLower]

/-- On any connected region away from the caustic, both counts computed from the true
regular image fibres are constant. In particular the theorem applies on each source region.
Math Workspace anchor: h-55aed8a35be96845 -/
theorem point_lens_shear_constant_counts_on {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1)
    {S : Set ThinLensScreen} (hS : IsPreconnected S) (hRegular : S ⊆ (pointLensCausticSet γ)ᶜ)
    {x y : ThinLensScreen} (hx : x ∈ S) (hy : y ∈ S) :
    Nat.card (PointLensShearFiber γ x) = Nat.card (PointLensShearFiber γ y) ∧
      Nat.card {p : PointLensShearFiber γ x // 0 < (pointLensShearJacobian γ p.1).det} =
        Nat.card {p : PointLensShearFiber γ y // 0 < (pointLensShearJacobian γ p.1).det} := by
  letI : PreconnectedSpace ↥S := isPreconnected_iff_preconnectedSpace.mp hS
  let count := fun z : ↥S => (Nat.card (PointLensShearFiber γ z.1),
    Nat.card {p : PointLensShearFiber γ z.1 // 0 < (pointLensShearJacobian γ p.1).det})
  have hLoc : IsLocallyConstant count := (IsLocallyConstant.iff_eventually_eq count).mpr fun z => by
    have h := point_lens_shear_regular_counts_locally hγ hγ₁ (hRegular z.2)
    have hz : ContinuousAt (Subtype.val : ↥S → ThinLensScreen) z := continuous_subtype_val.continuousAt
    exact (hz.tendsto.eventually h).mono fun _ hq => Prod.ext hq.1 hq.2
  exact Prod.ext_iff.mp (hLoc.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩)

end MathLibrary.MathematicalRelativity
