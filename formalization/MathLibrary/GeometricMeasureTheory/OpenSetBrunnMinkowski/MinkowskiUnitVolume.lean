import MathLibrary.GeometricMeasureTheory.OpenBallMinkowskiEquality.MinkowskiVolumeHomogeneity
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

namespace MathLibrary.GeometricMeasureTheory

open MeasureTheory Set
open scoped ENNReal Pointwise

local notation "𝔼[" d "]" => EuclideanSpace ℝ (Fin d)

/-- The actual inverse-dimension power recovers the volume when raised back
to the dimension. -/
theorem minkowski_volume_root_pow {d : ℕ} (hd : 0 < d) (A : Set 𝔼[d]) :
    minkowskiVolumeRoot A ^ d = (volume A).toReal := by
  unfold minkowskiVolumeRoot
  rw [← Real.rpow_mul_natCast ENNReal.toReal_nonneg,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr hd.ne'), Real.rpow_one]

/-- A nonempty bounded open set can genuinely be dilated to Lebesgue volume
one by the reciprocal of its volume root.

Math Workspace anchor: h-586324c83632d895
-/
theorem minkowski_open_set_unit_volume {d : ℕ} (hd : 0 < d) {A : Set 𝔼[d]} (hOpen : IsOpen A)
    (hBounded : Bornology.IsBounded A) (hNonempty : A.Nonempty) :
    let a := minkowskiVolumeRoot A
    let A₁ := a⁻¹ • A
    0 < a ∧ IsOpen A₁ ∧ Bornology.IsBounded A₁ ∧ A₁.Nonempty ∧ volume A₁ = 1 := by
  dsimp only
  let a := minkowskiVolumeRoot A
  have hPositive : 0 < (volume A).toReal := ENNReal.toReal_pos
    (hOpen.measure_pos volume hNonempty).ne' (hBounded.measure_lt_top (μ := volume)).ne
  have ha : 0 < a := Real.rpow_pos_of_pos hPositive _
  have hScale : 0 < a⁻¹ := inv_pos.mpr ha
  have hDilate : Bornology.IsBounded (a⁻¹ • A) := hBounded.smul₀ a⁻¹
  refine ⟨ha, hOpen.smul₀ hScale.ne', hDilate, hNonempty.smul_set, ?_⟩
  have hFinite : volume (a⁻¹ • A) < ∞ := hDilate.measure_lt_top
  apply (ENNReal.toReal_eq_toReal_iff' hFinite.ne ENNReal.one_ne_top).mp
  rw [minkowski_volume_toReal_smul hScale.le, inv_pow, minkowski_volume_root_pow hd,
    inv_mul_cancel₀ hPositive.ne', ENNReal.toReal_one]

/-- At the tailored weight, the weighted sum of the two normalized sets is
the exact common dilation of their unweighted Minkowski sum. -/
theorem minkowski_normalized_weighted_sum {d : ℕ} (A B : Set 𝔼[d]) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    let t := b / (a + b)
    t ∈ Ioo 0 1 ∧ (1 - t) • (a⁻¹ • A) + t • (b⁻¹ • B) = (a + b)⁻¹ • (A + B) := by
  dsimp only
  have hSum : 0 < a + b := add_pos ha hb
  refine ⟨⟨div_pos hb hSum, (div_lt_one hSum).2 (by linarith)⟩, ?_⟩
  have hFirst : (1 - b / (a + b)) * a⁻¹ = (a + b)⁻¹ := by
    field_simp [ha.ne', hSum.ne']
    ring
  have hSecond : (b / (a + b)) * b⁻¹ = (a + b)⁻¹ := by
    field_simp [hb.ne', hSum.ne']
  rw [smul_smul, smul_smul, hFirst, hSecond, smul_add]

/-- A lower bound of one for the true volume of the inverse dilate gives the
genuine volume-root lower bound at the original scale. -/
theorem minkowski_le_volume_root_of_dilated_volume {d : ℕ} (hd : 0 < d) {A : Set 𝔼[d]} {a : ℝ}
    (ha : 0 < a) (hVolume : 1 ≤ (volume (a⁻¹ • A)).toReal) : a ≤ minkowskiVolumeRoot A := by
  have hPower : 0 ≤ 1 / (d : ℝ) := by positivity
  have hScaled : 1 ≤ minkowskiVolumeRoot (a⁻¹ • A) := by
    simpa only [Real.one_rpow, minkowskiVolumeRoot] using
      Real.rpow_le_rpow zero_le_one hVolume hPower
  have hScale := minkowski_volume_root_homothety hd (0 : 𝔼[d]) (inv_pos.mpr ha) A
  rw [zero_vadd] at hScale
  rw [hScale] at hScaled
  calc
    a = a * 1 := (mul_one _).symm
    _ ≤ a * (a⁻¹ * minkowskiVolumeRoot A) := mul_le_mul_of_nonneg_left hScaled ha.le
    _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]

end MathLibrary.GeometricMeasureTheory
