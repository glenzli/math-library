import MathLibrary.GeometricMeasureTheory.RadialGraphVolume.RadialSphereArea
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Comparing the radial volume integral with the radial deviation

The volume integrand is comparable to the absolute radial deviation on
the fixed neighborhood of the unit radius. The constants depend only on
the ambient dimension.
-/

open MeasureTheory Metric Set

namespace MathLibrary.GeometricMeasureTheory

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)
local notation "𝕊[" m "]" => sphere (0 : 𝔼[m + 1]) 1

private theorem pow_sub_bounds_on_ordered_pair (d : ℕ) {a b x y : ℝ} (ha : 0 ≤ a)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
    (d : ℝ) * a ^ (d - 1) * (y - x) ≤ y ^ d - x ^ d ∧
      y ^ d - x ^ d ≤ (d : ℝ) * b ^ (d - 1) * (y - x) := by
  rcases eq_or_lt_of_le hxy with he | hlt
  · simp [he]
  obtain ⟨z, hz, hSlope⟩ :=
    exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ d) (fun t => (d : ℝ) * t ^ (d - 1)) hlt
      (continuous_id.pow d).continuousOn (fun t _ => hasDerivAt_pow d t)
  have hSlopeMul := (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hSlope
  have haz : a ≤ z := hx.1.trans hz.1.le
  have hzb : z ≤ b := hz.2.le.trans hy.2
  have haPow := pow_le_pow_left₀ ha haz (d - 1)
  have hbPow := pow_le_pow_left₀ (ha.trans haz) hzb (d - 1)
  rw [← hSlopeMul]
  exact ⟨
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left haPow (Nat.cast_nonneg d)) (sub_nonneg.mpr hxy),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbPow (Nat.cast_nonneg d)) (sub_nonneg.mpr hxy)⟩

/-- On the closed radius band around one, the power gap is bounded on both
sides by explicit multiples of the radial gap. -/
theorem abs_pow_sub_one_radial_bounds (d : ℕ) {r : ℝ}
    (hr : r ∈ Icc (1 / 2 : ℝ) (3 / 2)) :
    (d : ℝ) * (1 / 2) ^ (d - 1) * |r - 1| ≤ |r ^ d - 1| ∧
      |r ^ d - 1| ≤ (d : ℝ) * (3 / 2) ^ (d - 1) * |r - 1| := by
  have hOne : (1 : ℝ) ∈ Icc (1 / 2 : ℝ) (3 / 2) := by norm_num [mem_Icc]
  have hHalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  rcases le_total 1 r with h | h
  · have hPow : 1 ≤ r ^ d := by
      simpa only [one_pow] using pow_le_pow_left₀ zero_le_one h d
    rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (sub_nonneg.mpr hPow)]
    simpa only [one_pow] using pow_sub_bounds_on_ordered_pair d hHalf hOne hr h
  · have hPow : r ^ d ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ (hHalf.trans hr.1) h d
    rw [abs_sub_comm (r ^ d) 1, abs_sub_comm r 1,
      abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (sub_nonneg.mpr hPow)]
    simpa only [one_pow] using pow_sub_bounds_on_ordered_pair d hHalf hr hOne h

/-- Integrating the power-gap bounds against normalized spherical Hausdorff
area and dividing by the ambient dimension yields the two-sided comparison. -/
theorem radial_integral_volume_bounds {m : ℕ} {r : 𝕊[m] → ℝ}
    (hr : Continuous r) (hBand : ∀ θ, r θ ∈ Icc (1 / 2 : ℝ) (3 / 2)) :
    (1 / 2 : ℝ) ^ m * (∫ θ, |r θ - 1| ∂radialSphereArea m) ≤
        (∫ θ, |r θ ^ (m + 1) - 1| ∂radialSphereArea m) / ((m + 1 : ℕ) : ℝ) ∧
      (∫ θ, |r θ ^ (m + 1) - 1| ∂radialSphereArea m) / ((m + 1 : ℕ) : ℝ) ≤
        (3 / 2 : ℝ) ^ m * (∫ θ, |r θ - 1| ∂radialSphereArea m) := by
  let d : ℝ := ((m + 1 : ℕ) : ℝ)
  have hd : 0 < d := by dsimp [d]; positivity
  have hDeviation : Integrable (fun θ => |r θ - 1|) (radialSphereArea m) :=
    (hr.sub continuous_const).abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hGap : Integrable (fun θ => |r θ ^ (m + 1) - 1|) (radialSphereArea m) :=
    ((hr.pow _).sub continuous_const).abs.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hLow : (d * (1 / 2) ^ m) * (∫ θ, |r θ - 1| ∂radialSphereArea m) ≤
      ∫ θ, |r θ ^ (m + 1) - 1| ∂radialSphereArea m := by
    rw [← integral_const_mul]
    apply integral_mono (hDeviation.const_mul _) hGap
    intro θ
    simpa only [d, Nat.add_sub_cancel] using (abs_pow_sub_one_radial_bounds (m + 1) (hBand θ)).1
  have hUp : (∫ θ, |r θ ^ (m + 1) - 1| ∂radialSphereArea m) ≤
      (d * (3 / 2) ^ m) * (∫ θ, |r θ - 1| ∂radialSphereArea m) := by
    rw [← integral_const_mul]
    apply integral_mono hGap (hDeviation.const_mul _)
    intro θ
    simpa only [d, Nat.add_sub_cancel] using (abs_pow_sub_one_radial_bounds (m + 1) (hBand θ)).2
  refine ⟨(le_div_iff₀ hd).2 ?_, (div_le_iff₀ hd).2 ?_⟩
  · calc
      _ = (d * (1 / 2) ^ m) * (∫ θ, |r θ - 1| ∂radialSphereArea m) := by ac_rfl
      _ ≤ _ := hLow
  · calc
      _ ≤ (d * (3 / 2) ^ m) * (∫ θ, |r θ - 1| ∂radialSphereArea m) := hUp
      _ = _ := by ac_rfl

end MathLibrary.GeometricMeasureTheory
