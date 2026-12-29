import MathLibrary.GeometricMeasureTheory.CroftonConcentricCircles.CroftonCircleRectifiability
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

namespace MathLibrary.GeometricMeasureTheory

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- For positive sides giving a fixed area, the rectangle coefficient exceeds
or equals the square coefficient, with equality exactly for a square.

Math Workspace anchor: h-0eea8b292c1204f9
-/
theorem fixed_area_rectangle_coefficient {a b A : ℝ} (ha : 0 < a) (hb : 0 < b) (hArea : a * b = A) :
    4 * Real.sqrt A ≤ 2 * (a + b) ∧ (2 * (a + b) = 4 * Real.sqrt A ↔ a = b) := by
  have hA : 0 < A := hArea ▸ mul_pos ha hb
  have hS : Real.sqrt A ≤ (a + b) / 2 := (Real.sqrt_le_left (by positivity)).mpr (by
    nlinarith only [sq_nonneg (a - b), hArea])
  refine ⟨by linarith, ?_⟩
  constructor
  · intro hEq
    have hHalf : (a + b) / 2 = Real.sqrt A := by linarith
    have hSq : ((a + b) / 2) ^ 2 = A := by rw [hHalf, Real.sq_sqrt hA.le]
    have hDiff : (a - b) ^ 2 = 0 := by nlinarith only [hSq, hArea]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hDiff)
  · rintro rfl
    rw [← hArea, Real.sqrt_mul_self ha.le]
    ring

/-- The lower bound is attained by the actual positive equal sides `√A`. -/
theorem rectangle_fixed_area_coefficient_isLeast {A : ℝ} (hA : 0 < A) :
    IsLeast {p : ℝ | ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a * b = A ∧ p = 2 * (a + b)} (4 * Real.sqrt A) := by
  refine ⟨⟨Real.sqrt A, Real.sqrt A, Real.sqrt_pos.mpr hA, Real.sqrt_pos.mpr hA, ?_, by ring⟩, ?_⟩
  · rw [← pow_two, Real.sq_sqrt hA.le]
  · rintro p ⟨a, b, ha, hb, hab, rfl⟩
    exact (fixed_area_rectangle_coefficient ha hb hab).1

noncomputable def equal_area_disk_radius (A : ℝ) : ℝ := Real.sqrt (A / Real.pi)

private theorem equal_area_disk_radius_pos {A : ℝ} (hA : 0 < A) : 0 < equal_area_disk_radius A :=
  Real.sqrt_pos.mpr (div_pos hA Real.pi_pos)

/-- The actual open Euclidean disk with the chosen radius has Lebesgue area `A`. -/
theorem equal_area_disk_volume (c : Plane) {A : ℝ} (hA : 0 < A) :
    volume (ball c (equal_area_disk_radius A)) = ENNReal.ofReal A := by
  have hr := equal_area_disk_radius_pos hA
  have hArea : (equal_area_disk_radius A) ^ 2 * Real.pi = A := by
    rw [equal_area_disk_radius, Real.sq_sqrt (div_nonneg hA.le Real.pi_pos.le), div_mul_cancel₀ _ Real.pi_ne_zero]
  rw [EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow hr.le,
    ← ENNReal.ofReal_mul (sq_nonneg _), hArea]

private theorem pi_mul_equal_area_disk_radius {A : ℝ} (hA : 0 < A) :
    Real.pi * equal_area_disk_radius A = Real.sqrt (Real.pi * A) := by
  have hr := equal_area_disk_radius_pos hA
  have hSq : (Real.pi * equal_area_disk_radius A) ^ 2 = Real.pi * A := by
    rw [mul_pow, equal_area_disk_radius, Real.sq_sqrt (div_nonneg hA.le Real.pi_pos.le)]
    field_simp
  rw [← hSq, Real.sqrt_sq_eq_abs, abs_of_nonneg (mul_nonneg Real.pi_pos.le hr.le)]

/-- The true normalized one-dimensional Hausdorff length of the equal-area disk
frontier is the circle perimeter `2√(πA)`. -/
theorem equal_area_disk_boundary_length (c : Plane) {A : ℝ} (hA : 0 < A) :
    (normalizedHausdorffMeasure 1 : Measure Plane).real (frontier (ball c (equal_area_disk_radius A))) =
      2 * Real.sqrt (Real.pi * A) := by
  have hr := equal_area_disk_radius_pos hA
  rw [measureReal_def, frontier_ball c hr.ne', crofton_single_circle_length c hr,
    ENNReal.toReal_ofReal (by positivity), mul_assoc, pi_mul_equal_area_disk_radius hA]

private theorem sqrt_pi_lt_two : Real.sqrt Real.pi < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by
  norm_num
  exact Real.pi_lt_four)

/-- The true disk perimeter is strictly less than the attained minimum among rectangles
of the same positive area.

Math Workspace anchor: h-f1b9c7c1f477c977
-/
theorem equal_area_disk_boundary_length_lt_square_coefficient (c : Plane) {A : ℝ} (hA : 0 < A) :
    (normalizedHausdorffMeasure 1 : Measure Plane).real (frontier (ball c (equal_area_disk_radius A))) <
      4 * Real.sqrt A := by
  have h := mul_lt_mul_of_pos_right sqrt_pi_lt_two (Real.sqrt_pos.2 hA)
  rw [equal_area_disk_boundary_length c hA, Real.sqrt_mul Real.pi_pos.le]
  linarith

theorem equal_area_disk_boundary_length_lt_rectangle_coefficient (c : Plane) {a b A : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hArea : a * b = A) :
    (normalizedHausdorffMeasure 1 : Measure Plane).real (frontier (ball c (equal_area_disk_radius A))) <
      2 * (a + b) :=
  (equal_area_disk_boundary_length_lt_square_coefficient c (hArea ▸ mul_pos ha hb)).trans_le
    (fixed_area_rectangle_coefficient ha hb hArea).1

/-- The exact ratio of the optimal rectangle coefficient to the equal-area disk perimeter. -/
theorem square_coefficient_div_equal_area_disk_boundary_length (c : Plane) {A : ℝ} (hA : 0 < A) :
    (4 * Real.sqrt A) /
        (normalizedHausdorffMeasure 1 : Measure Plane).real (frontier (ball c (equal_area_disk_radius A))) =
      2 / Real.sqrt Real.pi := by
  rw [equal_area_disk_boundary_length c hA, Real.sqrt_mul Real.pi_pos.le]
  field_simp [(Real.sqrt_pos.2 hA).ne', (Real.sqrt_pos.2 Real.pi_pos).ne']
  norm_num

theorem one_lt_square_coefficient_div_equal_area_disk_boundary_length (c : Plane) {A : ℝ} (hA : 0 < A) :
    1 < (4 * Real.sqrt A) /
      (normalizedHausdorffMeasure 1 : Measure Plane).real (frontier (ball c (equal_area_disk_radius A))) := by
  rw [square_coefficient_div_equal_area_disk_boundary_length c hA, lt_div_iff₀ (Real.sqrt_pos.2 Real.pi_pos), one_mul]
  exact sqrt_pi_lt_two

/-- A positive-radius area formula with the given quadratic polynomial has this
right-hand first-order coefficient. The volume at zero radius is irrelevant. -/
theorem rounded_rectangle_first_order_of_positive_area_formula {area : ℝ → ℝ} {a b : ℝ}
    (hFormula : ∀ ρ : ℝ, 0 < ρ → area ρ = a * b + 2 * (a + b) * ρ + Real.pi * ρ ^ 2) :
    Tendsto (fun ρ => (area ρ - a * b) / ρ) (𝓝[>] (0 : ℝ)) (𝓝 (2 * (a + b))) := by
  have hEq : (fun ρ => (area ρ - a * b) / ρ) =ᶠ[𝓝[>] (0 : ℝ)] (fun ρ => 2 * (a + b) + Real.pi * ρ) := by
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    have hp : 0 < ρ := hρ
    rw [hFormula ρ hp]
    field_simp [hp.ne']
    ring
  have hCont : Continuous (fun ρ : ℝ => 2 * (a + b) + Real.pi * ρ) := by fun_prop
  have hLim : Tendsto (fun ρ : ℝ => 2 * (a + b) + Real.pi * ρ) (𝓝[>] (0 : ℝ))
      (𝓝 (2 * (a + b) + Real.pi * 0)) := hCont.continuousAt.continuousWithinAt
  simpa only [mul_zero, add_zero] using hLim.congr' hEq.symm

end MathLibrary.GeometricMeasureTheory
