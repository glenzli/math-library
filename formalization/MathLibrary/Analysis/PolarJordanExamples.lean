import MathLibrary.Analysis.PolarJordanSubstitution
import Mathlib.MeasureTheory.Integral.Average

/-!
# Radial moments on a sector and a disk

The Jordan integral on a sector uses the zero extension to a bounding
rectangle. The disk mean is the average under normalized planar area.
-/

open BoxIntegral MeasureTheory Set
open scoped Interval

namespace MathLibrary.Analysis

open Darboux (orientedIntegral orientedIntegral_eq_intervalIntegral_of_continuousOn)

private abbrev Plane := ℝ × ℝ

private theorem polar_squares (r θ : ℝ) : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
  calc
    _ = r ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]

private theorem iterated_radial_power (n : ℕ) (a b α β : ℝ) :
    orientedIntegral (fun _ => orientedIntegral (fun r => r ^ n) a b) α β =
      (β - α) * ((b ^ (n + 1) - a ^ (n + 1)) / ((n : ℝ) + 1)) := by
  have hpow : ContinuousOn (fun r : ℝ => r ^ n) (uIcc a b) := by fun_prop
  have hRadial : orientedIntegral (fun r => r ^ n) a b =
      (b ^ (n + 1) - a ^ (n + 1)) / ((n : ℝ) + 1) :=
    (orientedIntegral_eq_intervalIntegral_of_continuousOn hpow).trans (integral_pow n)
  rw [hRadial, orientedIntegral_eq_intervalIntegral_of_continuousOn continuousOn_const,
    intervalIntegral.integral_const, smul_eq_mul]

/-- The area and the integral of the squared distance on the annular
sector with radii 1 and 2 and angle π/3. -/
theorem annular_sector_area_and_squared_radius_integral
    (J : Box (Fin 2))
    (hJ : (Homeomorph.finTwoArrow (X := ℝ)) ⁻¹' polarSector 1 2 0 (Real.pi / 3) ⊆ J.Icc) :
    jordanAreaOnBox J (polarSector 1 2 0 (Real.pi / 3)) = Real.pi / 2 ∧
    jordanIntegralOnBox J (polarSector 1 2 0 (Real.pi / 3)) (fun p => p.1 ^ 2 + p.2 ^ 2) =
      5 * Real.pi / 4 := by
  have h₀ : (0 : ℝ) ≤ 1 := by norm_num
  have hr : (1 : ℝ) ≤ 2 := by norm_num
  have hθ : 0 ≤ Real.pi / 3 := by positivity
  have hw : Real.pi / 3 - 0 ≤ 2 * Real.pi := by linarith [Real.pi_pos]
  have hcont : ContinuousOn (fun p : Plane => p.1 ^ 2 + p.2 ^ 2)
      (polarSector 1 2 0 (Real.pi / 3)) := by fun_prop
  constructor
  · rw [(polar_sector_jordan_area h₀ hr hθ hw J hJ).1]
    ring
  · have hValue :
        jordanIntegralOnBox J (polarSector 1 2 0 (Real.pi / 3)) (fun p => p.1 ^ 2 + p.2 ^ 2) =
          orientedIntegral (fun θ => orientedIntegral
            (fun r => ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2) * r) 1 2) 0 (Real.pi / 3) :=
      (polar_sector_has_riemann_integral h₀ hr hθ hw J hJ hcont).integral_eq
    rw [hValue]
    simp_rw [polar_squares, ← pow_succ]
    rw [iterated_radial_power]
    ring

/-- The Euclidean disk in Cartesian product coordinates. -/
def planarDisk (R : ℝ) : Set (ℝ × ℝ) :=
  {p | Real.sqrt (p.1 ^ 2 + p.2 ^ 2) ≤ R}

private theorem complex_norm_cartesian (p : Plane) :
    ‖(⟨p.1, p.2⟩ : ℂ)‖ = Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := by
  simp only [Complex.norm_def, Complex.normSq_apply, pow_two]

/-- The closed parameter region of a full turn has exactly the closed
Euclidean disk as its image. -/
theorem polar_sector_full_turn_eq_planarDisk (R : ℝ) :
    polarSector 0 R 0 (2 * Real.pi) = planarDisk R := by
  ext p
  constructor
  · rintro ⟨⟨r, θ⟩, hp, rfl⟩
    change Real.sqrt ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2) ≤ R
    simpa only [polar_squares, Real.sqrt_sq hp.1.1] using hp.1.2
  · intro hp
    let z : ℂ := ⟨p.1, p.2⟩
    let θ := if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi
    have hr : ‖z‖ ∈ Icc 0 R := ⟨norm_nonneg _, by
      change ‖(⟨p.1, p.2⟩ : ℂ)‖ ≤ R
      rwa [complex_norm_cartesian p]⟩
    have hθ : θ ∈ Icc 0 (2 * Real.pi) := by
      change 0 ≤ θ ∧ θ ≤ 2 * Real.pi
      dsimp only [θ]
      split_ifs with h
      · exact ⟨h, by linarith [Complex.arg_le_pi z, Real.pi_pos]⟩
      · exact ⟨by linarith [Complex.neg_pi_lt_arg z, Real.pi_pos], by linarith⟩
    have hChart : (‖z‖ * Real.cos z.arg, ‖z‖ * Real.sin z.arg) = p :=
      Prod.ext (Complex.norm_mul_cos_arg z) (Complex.norm_mul_sin_arg z)
    refine ⟨(‖z‖, θ), ⟨hr, hθ⟩, ?_⟩
    change (‖z‖ * Real.cos θ, ‖z‖ * Real.sin θ) = p
    dsimp only [θ]
    split_ifs
    · exact hChart
    · simpa only [Real.cos_add_two_pi, Real.sin_add_two_pi] using hChart

/-- The radial moment of a disk and the mean distance for a point sampled
from normalized area on that disk. -/
theorem disk_radial_integral_and_area_average {R : ℝ} (hR : 0 < R)
    (J : Box (Fin 2)) (hJ : (Homeomorph.finTwoArrow (X := ℝ)) ⁻¹' planarDisk R ⊆ J.Icc) :
    let radius (p : ℝ × ℝ) := Real.sqrt (p.1 ^ 2 + p.2 ^ 2)
    jordanAreaOnBox J (planarDisk R) = Real.pi * R ^ 2 ∧
    jordanIntegralOnBox J (planarDisk R) radius = 2 * Real.pi * R ^ 3 / 3 ∧
    (⨍ p in planarDisk R, radius p) =
      jordanIntegralOnBox J (planarDisk R) radius / jordanAreaOnBox J (planarDisk R) ∧
    (⨍ p in planarDisk R, radius p) = 2 * R / 3 := by
  let radius (p : Plane) := Real.sqrt (p.1 ^ 2 + p.2 ^ 2)
  let D := polarSector 0 R 0 (2 * Real.pi)
  have hD : D = planarDisk R := polar_sector_full_turn_eq_planarDisk R
  have hJD : (Homeomorph.finTwoArrow (X := ℝ)) ⁻¹' D ⊆ J.Icc := hD ▸ hJ
  have hθ : 0 ≤ 2 * Real.pi := by positivity
  have hwidth : 2 * Real.pi - 0 ≤ 2 * Real.pi := by rw [sub_zero]
  have hcont : ContinuousOn radius D := by
    exact (Real.continuous_sqrt.comp (by fun_prop)).continuousOn
  have hArea : jordanAreaOnBox J D = Real.pi * R ^ 2 := by
    rw [(polar_sector_jordan_area le_rfl hR.le hθ hwidth J hJD).1]
    ring
  have hValue : jordanIntegralOnBox J D radius = 2 * Real.pi * R ^ 3 / 3 := by
    have hChange : jordanIntegralOnBox J D radius =
        orientedIntegral (fun θ => orientedIntegral
          (fun r => Real.sqrt ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2) * r) 0 R) 0
          (2 * Real.pi) :=
      (polar_sector_has_riemann_integral le_rfl hR.le hθ hwidth J hJD hcont).integral_eq
    have hAngle (θ : ℝ) :
        orientedIntegral (fun r => Real.sqrt ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2) * r) 0 R =
          orientedIntegral (fun r => r ^ 2) 0 R := by
      have hC₁ : ContinuousOn
          (fun r : ℝ => Real.sqrt ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2) * r) (uIcc 0 R) := by
        fun_prop
      have hC₂ : ContinuousOn (fun r : ℝ => r ^ 2) (uIcc 0 R) := by fun_prop
      rw [orientedIntegral_eq_intervalIntegral_of_continuousOn hC₁,
        orientedIntegral_eq_intervalIntegral_of_continuousOn hC₂]
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le hR.le] at hr
      rw [polar_squares, Real.sqrt_sq hr.1, pow_two]
    rw [hChange]
    simp_rw [hAngle]
    rw [iterated_radial_power]
    ring
  obtain ⟨hCompact, _, _, hFrontier⟩ := polar_sector_geometry le_rfl hR.le hθ
  have hAreaBridge : jordanAreaOnBox J D = volume.real D :=
    jordanAreaOnBox_eq_volume_of_compact_jordan J hCompact hFrontier hJD
  have hValueBridge : jordanIntegralOnBox J D radius = ∫ p in D, radius p :=
    jordanIntegralOnBox_eq_setIntegral J hCompact.isBounded hFrontier
      (hCompact.isClosed.closure_eq.symm ▸ hcont) (hCompact.isClosed.closure_eq.symm ▸ hJD)
  have hMean : (⨍ p in D, radius p) = jordanIntegralOnBox J D radius / jordanAreaOnBox J D := by
    rw [setAverage_eq, ← hAreaBridge, ← hValueBridge, smul_eq_mul, div_eq_mul_inv, mul_comm]
  have hMeanValue : (⨍ p in D, radius p) = 2 * R / 3 := by
    rw [hMean, hValue, hArea]
    field_simp [Real.pi_ne_zero, hR.ne']
  exact hD ▸ ⟨hArea, hValue, hMean, hMeanValue⟩

/-- Moving an annulus of positive radial width outward increases its
Jordan area. -/
theorem equal_radial_width_annulus_area_lt {a b w : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hw : 0 < w) (J : Box (Fin 2))
    (hJa : (Homeomorph.finTwoArrow (X := ℝ)) ⁻¹' polarSector a (a + w) 0 (2 * Real.pi) ⊆ J.Icc)
    (hJb : (Homeomorph.finTwoArrow (X := ℝ)) ⁻¹' polarSector b (b + w) 0 (2 * Real.pi) ⊆ J.Icc) :
    jordanAreaOnBox J (polarSector a (a + w) 0 (2 * Real.pi)) <
      jordanAreaOnBox J (polarSector b (b + w) 0 (2 * Real.pi)) := by
  have hθ : 0 ≤ 2 * Real.pi := by positivity
  have hwidth : 2 * Real.pi - 0 ≤ 2 * Real.pi := by rw [sub_zero]
  rw [(polar_sector_jordan_area ha (le_add_of_nonneg_right hw.le) hθ hwidth J hJa).1,
    (polar_sector_jordan_area (ha.trans hab.le) (le_add_of_nonneg_right hw.le) hθ hwidth J hJb).1]
  nlinarith only [mul_pos (mul_pos (sub_pos.mpr hab) hw) Real.pi_pos]

end MathLibrary.Analysis
