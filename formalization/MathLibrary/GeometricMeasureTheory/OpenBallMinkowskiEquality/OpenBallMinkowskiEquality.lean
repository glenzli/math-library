import MathLibrary.GeometricMeasureTheory.OpenBallMinkowskiEquality.MinkowskiVolumeHomogeneity
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

namespace MathLibrary.GeometricMeasureTheory

open MeasureTheory Metric Set
open scoped ENNReal Pointwise

local notation "𝔼[" d "]" => EuclideanSpace ℝ (Fin d)

/-- The inverse-dimension power of the actual open ball volume is proportional
to its radius.

Math Workspace anchor: h-bda6c093e8cca0d5
-/
theorem centered_open_ball_volume_root {d : ℕ} (hd : 0 < d) {r : ℝ} (hr : 0 < r) :
    minkowskiVolumeRoot (ball (0 : 𝔼[d]) r) = r * minkowskiVolumeRoot (ball (0 : 𝔼[d]) 1) := by
  simpa only [zero_vadd, smul_unitBall hr.ne', Real.norm_of_nonneg hr.le] using
    minkowski_volume_root_homothety hd (0 : 𝔼[d]) hr (ball 0 1)

/-- The actual Minkowski sum of the two centered open balls and the exact
Brunn–Minkowski equality for their volumes.

Math Workspace anchor: h-bda6c093e8cca0d5
-/
theorem open_balls_brunn_minkowski_equality {d : ℕ} (hd : 0 < d) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    let A := ball (0 : 𝔼[d]) r
    let B := ball (0 : 𝔼[d]) s
    A + B = ball 0 (r + s) ∧ minkowskiVolumeRoot (A + B) = minkowskiVolumeRoot A + minkowskiVolumeRoot B := by
  dsimp only
  have hSum : ball (0 : 𝔼[d]) r + ball 0 s = ball 0 (r + s) := by
    simpa only [add_zero] using ball_add_ball hr hs (0 : 𝔼[d]) 0
  refine ⟨hSum, ?_⟩
  rw [hSum, centered_open_ball_volume_root hd (add_pos hr hs),
    centered_open_ball_volume_root hd hr, centered_open_ball_volume_root hd hs, add_mul]

private theorem centered_open_ball_volume_toReal {d : ℕ} {r : ℝ} (hr : 0 < r) :
    (volume (ball (0 : 𝔼[d]) r)).toReal = r ^ d * (volume (ball (0 : 𝔼[d]) 1)).toReal := by
  simpa only [smul_unitBall hr.ne', Real.norm_of_nonneg hr.le] using
    minkowski_volume_toReal_smul hr.le (ball (0 : 𝔼[d]) 1)

private theorem strict_two_radius_mean {r s t : ℝ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (ht₁ : t < 1) (hrs : r ≠ s) : r ^ (1 - t) * s ^ t < (1 - t) * r + t * s := by
  let w : Fin 2 → ℝ := ![1 - t, t]
  let z : Fin 2 → ℝ := ![r, s]
  have hw (i : Fin 2) (_ : i ∈ Finset.univ) : 0 < w i := by
    fin_cases i
    · exact sub_pos.mpr ht₁
    · exact ht
  have hw₁ : ∑ i ∈ Finset.univ, w i = 1 := by simp [Fin.sum_univ_two, w]
  have hz (i : Fin 2) (_ : i ∈ Finset.univ) : 0 ≤ z i := by
    fin_cases i
    · exact hr.le
    · exact hs.le
  have hStrict := (Real.geom_mean_lt_arith_mean_weighted_iff_of_pos Finset.univ w z hw hw₁ hz).mpr
    ⟨0, Finset.mem_univ _, 1, Finset.mem_univ _, hrs⟩
  simpa [Fin.prod_univ_two, Fin.sum_univ_two, w, z] using hStrict

/-- At every interior fixed weight, unequal positive radii give strictness
in the geometric volume lower bound, although the volume-root inequality
for these two balls is an equality.

Math Workspace anchor: h-bda6c093e8cca0d5
-/
theorem open_balls_geometric_volume_strict {d : ℕ} (hd : 0 < d) {r s t : ℝ} (hr : 0 < r) (hs : 0 < s)
    (ht : 0 < t) (ht₁ : t < 1) (hrs : r ≠ s) :
    let A := ball (0 : 𝔼[d]) r
    let B := ball (0 : 𝔼[d]) s
    (volume A) ^ (1 - t) * (volume B) ^ t < volume ((1 - t) • A + t • B) := by
  dsimp only
  have hWeight : 0 < 1 - t := sub_pos.mpr ht₁
  let radius := (1 - t) * r + t * s
  let unitVolume := (volume (ball (0 : 𝔼[d]) 1)).toReal
  have hRadius : 0 < radius := add_pos (mul_pos hWeight hr) (mul_pos ht hs)
  have hVolumePos : 0 < unitVolume := ENNReal.toReal_pos
    (measure_ball_pos volume (0 : 𝔼[d]) zero_lt_one).ne' measure_ball_lt_top.ne
  have hSum : (1 - t) • ball (0 : 𝔼[d]) r + t • ball 0 s = ball 0 radius := by
    rw [_root_.smul_ball hWeight.ne', _root_.smul_ball ht.ne', smul_zero, smul_zero,
      Real.norm_of_nonneg hWeight.le, Real.norm_of_nonneg ht.le,
      ball_add_ball (mul_pos hWeight hr) (mul_pos ht hs), add_zero]
  rw [hSum]
  have hProductFinite : (volume (ball (0 : 𝔼[d]) r)) ^ (1 - t) * (volume (ball (0 : 𝔼[d]) s)) ^ t < ∞ :=
    ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hWeight.le measure_ball_lt_top.ne)
      (ENNReal.rpow_lt_top_of_nonneg ht.le measure_ball_lt_top.ne)
  apply (ENNReal.toReal_lt_toReal hProductFinite.ne measure_ball_lt_top.ne).mp
  simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow]
  rw [centered_open_ball_volume_toReal hr, centered_open_ball_volume_toReal hs,
    centered_open_ball_volume_toReal hRadius]
  change (r ^ d * unitVolume) ^ (1 - t) * (s ^ d * unitVolume) ^ t < radius ^ d * unitVolume
  calc
    _ = (r ^ (1 - t)) ^ d * (s ^ t) ^ d * (unitVolume ^ (1 - t) * unitVolume ^ t) := by
      rw [Real.mul_rpow (pow_nonneg hr.le d) hVolumePos.le, Real.mul_rpow (pow_nonneg hs.le d) hVolumePos.le,
        ← Real.rpow_natCast_mul hr.le d, ← Real.rpow_natCast_mul hs.le d,
        mul_comm (d : ℝ) (1 - t), mul_comm (d : ℝ) t,
        Real.rpow_mul_natCast hr.le, Real.rpow_mul_natCast hs.le]
      ring
    _ = (r ^ (1 - t) * s ^ t) ^ d * unitVolume := by
      rw [mul_pow, ← Real.rpow_add hVolumePos, sub_add_cancel, Real.rpow_one]
    _ < radius ^ d * unitVolume := mul_lt_mul_of_pos_right
      (pow_lt_pow_left₀ (strict_two_radius_mean hr hs ht ht₁ hrs) (by positivity) hd.ne') hVolumePos

end MathLibrary.GeometricMeasureTheory
