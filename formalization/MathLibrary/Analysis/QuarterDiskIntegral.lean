import MathLibrary.Analysis.PolarJordanSubstitution
import MathLibrary.Analysis.RectangularRiemannFubini

/-!
# The integral of xy on the first quadrant of the unit disk

Both evaluations use the same closed Jordan region. The Cartesian
evaluation keeps the entire vertical interval at each abscissa.
-/

open BoxIntegral MeasureTheory Set
open scoped Interval

namespace MathLibrary.Analysis

open Darboux (orientedIntegral orientedIntegral_eq_intervalIntegral_of_continuousOn)

private abbrev Plane := ℝ × ℝ

/-- The closed first quadrant of the Euclidean unit disk. -/
def quarterUnitDisk : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ 1}

/-- A Cartesian description of every closed vertical section. -/
theorem quarter_unit_disk_mem_iff_vertical (p : ℝ × ℝ) :
    p ∈ quarterUnitDisk ↔ p.1 ∈ Icc 0 1 ∧ p.2 ∈ Icc 0 (Real.sqrt (1 - p.1 ^ 2)) := by
  constructor
  · rintro ⟨hx, hy, hp⟩
    have hx₁ : p.1 ≤ 1 := (sq_le_sq₀ hx zero_le_one).mp (by nlinarith [sq_nonneg p.2])
    exact ⟨⟨hx, hx₁⟩, hy, Real.le_sqrt_of_sq_le (by linarith)⟩
  · rintro ⟨hx, hy⟩
    have hx₁ : 0 ≤ 1 - p.1 ^ 2 := by
      have h := (sq_le_sq₀ hx.1 zero_le_one).mpr hx.2
      linarith
    have hy₁ := (Real.le_sqrt hy.1 hx₁).mp hy.2
    exact ⟨hx.1, hy.1, by linarith⟩

/-- The closed first quadrant is exactly the polar quarter-turn sector. -/
theorem polar_quarter_turn_eq_quarter_unit_disk :
    polarSector 0 1 0 (Real.pi / 2) = quarterUnitDisk := by
  ext p
  constructor
  · rintro ⟨⟨r, θ⟩, hrθ, rfl⟩
    have hθ : θ ∈ Icc 0 (Real.pi / 2) := hrθ.2
    have hc : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have hs : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_mem_Icc ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩
    change 0 ≤ r * Real.cos θ ∧ 0 ≤ r * Real.sin θ ∧
      (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 ≤ 1
    refine ⟨mul_nonneg hrθ.1.1 hc, mul_nonneg hrθ.1.1 hs, ?_⟩
    calc
      _ = r ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      _ = r ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
      _ ≤ 1 := by
        have h := (sq_le_sq₀ hrθ.1.1 zero_le_one).mpr hrθ.1.2
        simpa only [one_pow] using h
  · rintro ⟨hx, hy, hp⟩
    let z : ℂ := ⟨p.1, p.2⟩
    have hRad : ‖z‖ ≤ 1 := by
      rw [Complex.norm_def, Real.sqrt_le_left zero_le_one]
      simpa only [z, Complex.normSq_apply, pow_two, one_mul] using hp
    have hθ : z.arg ∈ Icc 0 (Real.pi / 2) :=
      ⟨Complex.arg_nonneg_iff.mpr hy, Complex.arg_le_pi_div_two_iff.mpr (.inl hx)⟩
    refine ⟨(‖z‖, z.arg), ⟨⟨norm_nonneg _, hRad⟩, hθ⟩, ?_⟩
    change (‖z‖ * Real.cos z.arg, ‖z‖ * Real.sin z.arg) = p
    exact Prod.ext (Complex.norm_mul_cos_arg z) (Complex.norm_mul_sin_arg z)

private theorem quarter_unit_disk_compact_jordan :
    IsCompact quarterUnitDisk ∧ HasJordanZeroArea (frontier quarterUnitDisk) := by
  rw [← polar_quarter_turn_eq_quarter_unit_disk]
  obtain ⟨hK, _, _, hzero⟩ := polar_sector_geometry (r₀ := 0) (r₁ := 1) (θ₀ := 0)
    (θ₁ := Real.pi / 2) le_rfl zero_le_one (by positivity)
  exact ⟨hK, hzero⟩

private theorem darboux_mul_id (x b : ℝ) : orientedIntegral (fun y => x * y) 0 b = x * b ^ 2 / 2 := by
  have hc : ContinuousOn (fun y : ℝ => x * y) (uIcc 0 b) := by fun_prop
  rw [orientedIntegral_eq_intervalIntegral_of_continuousOn hc,
    intervalIntegral.integral_const_mul, integral_id]
  ring

/-- The exact inner Darboux integral, including the degenerate section at x = 1. -/
theorem quarter_unit_disk_vertical_slice_integral {x : ℝ} (hx : x ∈ Icc 0 1) :
    orientedIntegral (fun y => x * y) 0 (Real.sqrt (1 - x ^ 2)) = x * (1 - x ^ 2) / 2 := by
  have h : 0 ≤ 1 - x ^ 2 := by
    have hsq := (sq_le_sq₀ hx.1 zero_le_one).mpr hx.2
    linarith
  rw [darboux_mul_id, Real.sq_sqrt h]

private theorem quarter_unit_disk_vertical_continuous :
    ContinuousOn (fun x => orientedIntegral (fun y => x * y) 0 (Real.sqrt (1 - x ^ 2))) (uIcc 0 1) := by
  have hp : ContinuousOn (fun x : ℝ => x * (1 - x ^ 2) / 2) (uIcc 0 1) := by fun_prop
  refine hp.congr fun x hx => quarter_unit_disk_vertical_slice_integral ?_
  rwa [uIcc_of_le zero_le_one] at hx

private theorem quarter_unit_disk_cartesian_layers :
    (∫ p in quarterUnitDisk, p.1 * p.2) =
      orientedIntegral (fun x => orientedIntegral (fun y => x * y) 0 (Real.sqrt (1 - x ^ 2))) 0 1 := by
  let F (p : Plane) := p.1 * p.2
  let G := quarterUnitDisk.indicator F
  let H (x : ℝ) := orientedIntegral (fun y => x * y) 0 (Real.sqrt (1 - x ^ 2))
  have hMeas := quarter_unit_disk_compact_jordan.1.isClosed.measurableSet
  have hF : Continuous F := by fun_prop
  have hG : Integrable G (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hF.continuousOn.integrableOn_compact quarter_unit_disk_compact_jordan.1).integrable_indicator hMeas
  have hSlice (x : ℝ) :
      (∫ y, G (x, y)) = (Icc (0 : ℝ) 1).indicator H x := by
    by_cases hx : x ∈ Icc 0 1
    · have hSliceEq : (fun y => G (x, y)) =
          (Icc 0 (Real.sqrt (1 - x ^ 2))).indicator (fun y => x * y) := by
        funext y
        simp [G, F, Set.indicator, quarter_unit_disk_mem_iff_vertical, hx]
      have hC : ContinuousOn (fun y : ℝ => x * y) (uIcc 0 (Real.sqrt (1 - x ^ 2))) := by fun_prop
      rw [hSliceEq, integral_indicator measurableSet_Icc, indicator_of_mem hx]
      change (∫ y in Icc 0 (Real.sqrt (1 - x ^ 2)), x * y) = _
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (Real.sqrt_nonneg _)]
      exact (orientedIntegral_eq_intervalIntegral_of_continuousOn hC).symm
    · have hOut (y : ℝ) : G (x, y) = 0 :=
        indicator_of_notMem (fun h => hx ((quarter_unit_disk_mem_iff_vertical _).mp h).1) _
      simp only [hOut, integral_zero, indicator_of_notMem hx]
  calc
    (∫ p in quarterUnitDisk, F p) = ∫ p, G p ∂volume.prod volume := by
      rw [Measure.volume_eq_prod, integral_indicator hMeas]
    _ = ∫ x : ℝ, ∫ y : ℝ, G (x, y) := integral_prod G hG
    _ = ∫ x : ℝ, (Icc (0 : ℝ) 1).indicator H x :=
      integral_congr_ae (Filter.Eventually.of_forall hSlice)
    _ = orientedIntegral H 0 1 := by
      rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le zero_le_one,
        orientedIntegral_eq_intervalIntegral_of_continuousOn quarter_unit_disk_vertical_continuous]

private theorem quarter_unit_disk_vertical_value :
    orientedIntegral (fun x => orientedIntegral (fun y => x * y) 0 (Real.sqrt (1 - x ^ 2))) 0 1 =
      (1 : ℝ) / 8 := by
  rw [orientedIntegral_eq_intervalIntegral_of_continuousOn quarter_unit_disk_vertical_continuous]
  rw [intervalIntegral.integral_congr (g := fun x : ℝ => x * (1 - x ^ 2) / 2)
    (fun x hx => quarter_unit_disk_vertical_slice_integral (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hx))]
  have hPoly : (fun x : ℝ => x * (1 - x ^ 2) / 2) = fun x => (1 / 2) * (x - x ^ 3) := by
    funext x
    ring
  have hLinear : IntervalIntegrable (fun x : ℝ => x) volume 0 1 :=
    continuous_id.intervalIntegrable 0 1
  have hCube : IntervalIntegrable (fun x : ℝ => x ^ 3) volume 0 1 :=
    (continuous_id.pow 3).intervalIntegrable 0 1
  rw [hPoly, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hLinear hCube,
    integral_id, integral_pow]
  norm_num

/-- The Cartesian slices also agree with the closed rectangular Darboux
grid after rescaling the ordinate to a unit interval. -/
theorem quarter_unit_disk_vertical_eq_rectangular_darboux :
    orientedIntegral (fun x => orientedIntegral (fun y => x * y) 0 (Real.sqrt (1 - x ^ 2))) 0 1 =
      RectangularDarboux.lowerIntegral (fun p => p.1 * (1 - p.1 ^ 2) * p.2) 0 1 0 1 := by
  let W (p : Plane) := p.1 * (1 - p.1 ^ 2) * p.2
  have hW : ContinuousOn W (RectangularDarboux.rectangle 0 1 0 1) := by
    dsimp only [W]
    fun_prop
  have hGrid := RectangularDarboux.fubini_vertical
    (RectangularDarboux.integrableOn_of_continuousOn zero_le_one zero_le_one hW)
    (RectangularDarboux.verticalSlices_integrable_of_continuousOn zero_le_one hW)
  let H (x : ℝ) := Darboux.lowerIntegral (fun y => W (x, y)) 0 1
  have hH (x : ℝ) : H x = x * (1 - x ^ 2) / 2 := by
    change Darboux.lowerIntegral (fun y => x * (1 - x ^ 2) * y) 0 1 = _
    rw [← Darboux.orientedIntegral_of_le zero_le_one, darboux_mul_id, one_pow, mul_one]
  have hC : ContinuousOn H (uIcc 0 1) :=
    (by fun_prop : ContinuousOn (fun x : ℝ => x * (1 - x ^ 2) / 2) (uIcc 0 1)).congr
      (fun x _ => hH x)
  change _ = RectangularDarboux.lowerIntegral W 0 1 0 1
  rw [hGrid.2]
  change _ = Darboux.lowerIntegral H 0 1
  rw [← Darboux.orientedIntegral_of_le zero_le_one,
    orientedIntegral_eq_intervalIntegral_of_continuousOn hC,
    orientedIntegral_eq_intervalIntegral_of_continuousOn quarter_unit_disk_vertical_continuous]
  exact intervalIntegral.integral_congr fun x hx =>
    (quarter_unit_disk_vertical_slice_integral (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hx)).trans (hH x).symm

/-- Cartesian evaluation via the original variable upper limit. -/
theorem quarter_unit_disk_vertical_riemann_integral (J : Box (Fin 2))
    (hJ : (Homeomorph.finTwoArrow (X := ℝ)) ⁻¹' quarterUnitDisk ⊆ J.Icc) :
    let V := orientedIntegral (fun x => orientedIntegral (fun y => x * y) 0 (Real.sqrt (1 - x ^ 2))) 0 1
    jordanIntegralOnBox J quarterUnitDisk (fun p => p.1 * p.2) = V ∧ V = (1 : ℝ) / 8 := by
  obtain ⟨hK, hFrontier⟩ := quarter_unit_disk_compact_jordan
  have hC : ContinuousOn (fun p : Plane => p.1 * p.2) (closure quarterUnitDisk) := by fun_prop
  have hBridge := jordanIntegralOnBox_eq_setIntegral J hK.isBounded hFrontier hC
    (hK.isClosed.closure_eq.symm ▸ hJ)
  exact ⟨hBridge.trans quarter_unit_disk_cartesian_layers, quarter_unit_disk_vertical_value⟩

/-- The radial and angular factors in the polar Darboux evaluation. -/
theorem quarter_unit_disk_polar_factors :
    let P := orientedIntegral (fun θ =>
      orientedIntegral (fun r => r ^ 3 * Real.cos θ * Real.sin θ) 0 1) 0 (Real.pi / 2)
    let A := orientedIntegral (fun r => r ^ 3) 0 1
    let B := orientedIntegral (fun θ => Real.cos θ * Real.sin θ) 0 (Real.pi / 2)
    P = A * B ∧ A = (1 : ℝ) / 4 ∧ B = (1 : ℝ) / 2 := by
  have hR : ContinuousOn (fun r : ℝ => r ^ 3) (uIcc 0 1) := by fun_prop
  have hA : orientedIntegral (fun r => r ^ 3) 0 1 = (1 : ℝ) / 4 := by
    rw [orientedIntegral_eq_intervalIntegral_of_continuousOn hR, integral_pow]
    norm_num
  have hTr : ContinuousOn (fun θ => Real.cos θ * Real.sin θ) (uIcc 0 (Real.pi / 2)) := by fun_prop
  have hB : orientedIntegral (fun θ => Real.cos θ * Real.sin θ) 0 (Real.pi / 2) = (1 : ℝ) / 2 := by
    rw [orientedIntegral_eq_intervalIntegral_of_continuousOn hTr]
    simp_rw [mul_comm (Real.cos _), integral_sin_mul_cos₁, Real.sin_pi_div_two, Real.sin_zero]
    norm_num
  have hInner (θ : ℝ) :
      orientedIntegral (fun r => r ^ 3 * Real.cos θ * Real.sin θ) 0 1 =
        (1 / 4) * (Real.cos θ * Real.sin θ) := by
    have hC : ContinuousOn (fun r : ℝ => r ^ 3 * Real.cos θ * Real.sin θ) (uIcc 0 1) := by fun_prop
    have hRing : (fun r : ℝ => r ^ 3 * Real.cos θ * Real.sin θ) =
        fun r => (Real.cos θ * Real.sin θ) * r ^ 3 := by
      funext r
      ring
    rw [orientedIntegral_eq_intervalIntegral_of_continuousOn hC, hRing,
      intervalIntegral.integral_const_mul, ← orientedIntegral_eq_intervalIntegral_of_continuousOn hR,
      hA, mul_comm]
  refine ⟨?_, hA, hB⟩
  have hOuter : ContinuousOn (fun θ : ℝ => (1 / 4) * (Real.cos θ * Real.sin θ))
      (uIcc 0 (Real.pi / 2)) := by fun_prop
  simp_rw [hInner]
  rw [orientedIntegral_eq_intervalIntegral_of_continuousOn hOuter,
    intervalIntegral.integral_const_mul, ← orientedIntegral_eq_intervalIntegral_of_continuousOn hTr,
    hA]

/-- Polar evaluation of the same Jordan–Riemann integral, with the radial
and angular Darboux factors kept explicit. -/
theorem quarter_unit_disk_polar_riemann_integral (J : Box (Fin 2))
    (hJ : (Homeomorph.finTwoArrow (X := ℝ)) ⁻¹' quarterUnitDisk ⊆ J.Icc) :
    let P := orientedIntegral (fun θ =>
      orientedIntegral (fun r => r ^ 3 * Real.cos θ * Real.sin θ) 0 1) 0 (Real.pi / 2)
    jordanIntegralOnBox J quarterUnitDisk (fun p => p.1 * p.2) = P ∧ P = (1 : ℝ) / 8 := by
  rw [← polar_quarter_turn_eq_quarter_unit_disk] at hJ ⊢
  have hC : ContinuousOn (fun p : Plane => p.1 * p.2) (polarSector 0 1 0 (Real.pi / 2)) := by fun_prop
  have hθ : 0 ≤ Real.pi / 2 := by positivity
  have hWidth : Real.pi / 2 - 0 ≤ 2 * Real.pi := by linarith [Real.pi_pos]
  have hPolar :
      jordanIntegralOnBox J (polarSector 0 1 0 (Real.pi / 2)) (fun p => p.1 * p.2) =
        orientedIntegral (fun θ => orientedIntegral
          (fun r => ((r * Real.cos θ) * (r * Real.sin θ)) * r) 0 1) 0 (Real.pi / 2) :=
    (polar_sector_has_riemann_integral le_rfl zero_le_one hθ hWidth J hJ hC).integral_eq
  have hForm (θ : ℝ) : (fun r : ℝ => ((r * Real.cos θ) * (r * Real.sin θ)) * r) =
      fun r => r ^ 3 * Real.cos θ * Real.sin θ := by
    funext r
    ring
  obtain ⟨hFactors, hR, hT⟩ := quarter_unit_disk_polar_factors
  refine ⟨by simpa only [hForm] using hPolar, ?_⟩
  rw [hFactors, hR, hT]
  norm_num

end MathLibrary.Analysis
