import Mathlib.Geometry.Euclidean.Volume.Measure

open MeasureTheory Set
open scoped ENNReal NNReal

namespace MathLibrary.GeometricMeasureTheory

noncomputable section

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The standard parabola in the Euclidean plane. -/
def parabola (t : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, t^2]

/-- The speed of the standard parabola. -/
def parabolaSpeed (t : ℝ) : ℝ := Real.sqrt (1 + 4 * t^2)

theorem continuous_parabola : Continuous parabola := by
  have h : Continuous (fun t : ℝ => ![t, t^2]) := continuous_pi fun i => by
    fin_cases i
    · exact continuous_id
    · exact continuous_id.pow 2
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp h

theorem parabola_injective : Function.Injective parabola := fun _ _ h =>
  congrArg (fun z : Plane => z 0) h

theorem parabolaSpeed_pos (t : ℝ) : 0 < parabolaSpeed t := by
  exact Real.sqrt_pos.2 (by positivity)

theorem parabolaSpeed_monotoneOn : MonotoneOn parabolaSpeed (Ici 0) := by
  intro x hx y _ hxy
  exact Real.sqrt_le_sqrt (by
    have h := pow_le_pow_left₀ (show 0 ≤ x from hx) hxy 2
    linarith only [h])

/-- The distance formula for the standard parabola uses the Euclidean norm.

Math Workspace anchor: h-32631a7bbb3306e5
-/
theorem dist_parabola (x y : ℝ) :
    dist (parabola x) (parabola y) = |x - y| * Real.sqrt (1 + (x + y)^2) := by
  rw [PiLp.dist_eq_of_L2, Fin.sum_univ_two]
  change Real.sqrt (dist x y ^ 2 + dist (x ^ 2) (y ^ 2) ^ 2) = _
  simp only [Real.dist_eq, sq_abs]
  rw [show x^2 - y^2 = (x-y) * (x+y) by ring, mul_pow]
  rw [show (x-y)^2 + (x-y)^2 * (x+y)^2 = (x-y)^2 * (1+(x+y)^2) by ring]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- The exact endpoint speeds control the map and its inverse on each subinterval.

Math Workspace anchor: h-32631a7bbb3306e5
-/
theorem parabola_local_distance_bounds {a b x y : ℝ} (ha : 0 ≤ a)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    parabolaSpeed a * dist x y ≤ dist (parabola x) (parabola y) ∧
    dist (parabola x) (parabola y) ≤ parabolaSpeed b * dist x y := by
  have hlo : 2*a ≤ x+y := by linarith only [hx.1, hy.1]
  have hhi : x+y ≤ 2*b := by linarith only [hx.2, hy.2]
  have hL : parabolaSpeed a ≤ Real.sqrt (1 + (x+y)^2) := by
    apply Real.sqrt_le_sqrt
    nlinarith only [pow_le_pow_left₀ (show 0 ≤ 2*a by positivity) hlo 2]
  have hR : Real.sqrt (1 + (x+y)^2) ≤ parabolaSpeed b := by
    apply Real.sqrt_le_sqrt
    nlinarith only [pow_le_pow_left₀ (show 0 ≤ x+y by linarith only [ha, hlo]) hhi 2]
  rw [dist_parabola, Real.dist_eq, mul_comm |x-y|]
  exact ⟨mul_le_mul_of_nonneg_right hL (abs_nonneg _), mul_le_mul_of_nonneg_right hR (abs_nonneg _)⟩

/-- The actual parabola is Lipschitz on each subinterval with its right endpoint speed.

Math Workspace anchor: h-32631a7bbb3306e5
-/
theorem parabola_lipschitzOnWith {a b : ℝ} (ha : 0 ≤ a) :
    LipschitzOnWith (parabolaSpeed b).toNNReal parabola (Icc a b) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [Real.coe_toNNReal _ (parabolaSpeed_pos _).le]
  exact (parabola_local_distance_bounds ha hx hy).2

/-- The horizontal projection is the inverse on the subarc, with reciprocal left endpoint speed.

Math Workspace anchor: h-32631a7bbb3306e5
-/
theorem parabola_inverse_lipschitzOnWith {a b : ℝ} (ha : 0 ≤ a) :
    LipschitzOnWith ((parabolaSpeed a)⁻¹).toNNReal
      (fun z : EuclideanSpace ℝ (Fin 2) => z 0) (parabola '' Icc a b) := by
  apply LipschitzOnWith.of_dist_le_mul
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  change dist x y ≤ (((parabolaSpeed a)⁻¹).toNNReal : ℝ) * dist (parabola x) (parabola y)
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr (parabolaSpeed_pos _).le), ← div_eq_inv_mul]
  apply (le_div_iff₀ (parabolaSpeed_pos _)).2
  simpa only [mul_comm] using (parabola_local_distance_bounds ha hx hy).1

/-- Unnormalized Hausdorff length of each subarc is bounded by the two endpoint
speeds times the length of its parameter interval.

Math Workspace anchor: h-32631a7bbb3306e5
-/
theorem hausdorffMeasure_parabola_subinterval_bounds {a b : ℝ} (ha : 0 ≤ a) :
    ENNReal.ofReal (parabolaSpeed a * (b-a)) ≤ μH[1] (parabola '' Icc a b) ∧
    μH[1] (parabola '' Icc a b) ≤ ENNReal.ofReal (parabolaSpeed b * (b-a)) := by
  have hF := parabola_lipschitzOnWith (b := b) ha
  let p : Plane → ℝ := fun z => z 0
  have hP : LipschitzOnWith ((parabolaSpeed a)⁻¹).toNNReal p (parabola '' Icc a b) :=
    parabola_inverse_lipschitzOnWith ha
  have hp_image : p '' (parabola '' Icc a b) = Icc a b := by
    rw [image_image]
    change id '' Icc a b = Icc a b
    rw [image_id]
  have hUpper := hF.hausdorffMeasure_image_le (d := 1) zero_le_one
  rw [ENNReal.rpow_one, hausdorffMeasure_real, Real.volume_Icc] at hUpper
  have hLower := hP.hausdorffMeasure_image_le (d := 1) zero_le_one
  rw [ENNReal.rpow_one, hp_image, hausdorffMeasure_real, Real.volume_Icc] at hLower
  change ENNReal.ofReal (b - a) ≤
    ENNReal.ofReal ((parabolaSpeed a)⁻¹) * μH[1] (parabola '' Icc a b) at hLower
  rw [ENNReal.ofReal_inv_of_pos (parabolaSpeed_pos _)] at hLower
  have h := mul_le_mul_right hLower (ENNReal.ofReal (parabolaSpeed a))
  rw [ENNReal.mul_inv_cancel_left (ENNReal.ofReal_ne_zero_iff.mpr (parabolaSpeed_pos _)) ENNReal.ofReal_ne_top] at h
  rw [ENNReal.ofReal_mul (parabolaSpeed_pos a).le, ENNReal.ofReal_mul (parabolaSpeed_pos b).le]
  exact ⟨h, hUpper⟩

end

end MathLibrary.GeometricMeasureTheory
