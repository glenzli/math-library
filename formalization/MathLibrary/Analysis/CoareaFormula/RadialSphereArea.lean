import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Geometry.Euclidean.Volume.Measure

namespace MathLibrary.Analysis

open Filter InnerProductSpace MeasureTheory Metric Set intervalIntegral
open scoped ENNReal NNReal Pointwise

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

/-- The gradient norm of the radial height equals one away from the origin. -/
theorem norm_gradient_radial {n : ℕ} {x : 𝔼[n]} (hx : x ≠ 0) :
    ‖gradient (fun z : 𝔼[n] => ‖z‖) x‖ = 1 := by
  letI : Nontrivial 𝔼[n] := ⟨⟨x, 0, hx⟩⟩
  have hd : DifferentiableAt ℝ (fun z : 𝔼[n] => ‖z‖) x := differentiableAt_id.norm ℝ hx
  rw [gradient, LinearIsometryEquiv.norm_map]
  exact norm_fderiv_norm hd

/-- Euclidean homothety scales the normalized codimension-one Hausdorff measure
of the unit sphere to that of any positive-radius sphere. -/
theorem radial_sphere_measure_scale {d : ℕ} {r : ℝ} (hr : 0 < r) :
    μHE[d] (sphere (0 : 𝔼[d + 1]) r) =
      ENNReal.ofReal (r ^ d) * μHE[d] (sphere (0 : 𝔼[d + 1]) 1) := by
  have hImage : AffineMap.homothety (0 : 𝔼[d + 1]) r '' sphere (0 : 𝔼[d + 1]) 1 = sphere 0 r := by
    rw [AffineMap.coe_homothety]
    change (fun x : 𝔼[d + 1] => r • (x - 0) + 0) '' sphere 0 1 = sphere 0 r
    simp only [sub_zero, add_zero]
    change r • sphere (0 : 𝔼[d + 1]) 1 = sphere 0 r
    simpa only [smul_zero, Real.norm_eq_abs, abs_of_pos hr, mul_one] using
      smul_sphere' hr.ne' (0 : 𝔼[d + 1]) 1
  rw [← hImage, euclideanHausdorffMeasure_homothety_image d _ hr.ne']
  change (↑(‖r‖₊ ^ d) : ℝ≥0∞) * _ = _
  have hNorm : (↑‖r‖₊ : ℝ≥0∞) = ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm, Real.norm_eq_abs, abs_of_pos hr]
  rw [ENNReal.coe_pow, hNorm, ENNReal.ofReal_pow hr.le]

/-- The real volume of a ball is its unit-ball volume times the dimension power
of the radius. -/
theorem radial_ball_real_volume {d : ℕ} {r : ℝ} (hr : 0 < r) :
    (volume : Measure 𝔼[d + 1]).real (ball 0 r) =
      (volume : Measure 𝔼[d + 1]).real (ball 0 1) * r ^ (d + 1) := by
  have h := Measure.addHaar_ball_of_pos (volume : Measure 𝔼[d + 1]) (0 : 𝔼[d + 1]) hr
  rw [finrank_euclideanSpace_fin] at h
  simp only [measureReal_def, h, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _), mul_comm]

/-- Restricting radial coarea to a ball identifies its volume with the integral
of the genuine normalized surface measures over the positive radii. -/
theorem radial_ball_volume_eq_surface_lintegral_of_coarea {d : ℕ} {R : ℝ}
    (hCoarea : (∫⁻ x in ball (0 : 𝔼[d + 1]) R, ENNReal.ofReal ‖gradient (fun z => ‖z‖) x‖) =
      ∫⁻ t : ℝ, ∫⁻ _ in {x ∈ ball (0 : 𝔼[d + 1]) R | ‖x‖ = t}, (1 : ℝ≥0∞) ∂μHE[d]) :
    volume (ball (0 : 𝔼[d + 1]) R) = ∫⁻ t in Ioo (0 : ℝ) R, μHE[d] (sphere (0 : 𝔼[d + 1]) t) := by
  let B := ball (0 : 𝔼[d + 1]) R
  let S (t : ℝ) := {x ∈ B | ‖x‖ = t}
  have hAEspace : ∀ᵐ x ∂(volume : Measure 𝔼[d + 1]).restrict B, x ≠ 0 :=
    ae_mono Measure.restrict_le_self (measure_eq_zero_iff_ae_notMem.mp (measure_singleton 0))
  have hLeft : (∫⁻ x in B, ENNReal.ofReal ‖gradient (fun z => ‖z‖) x‖) = volume B := by
    calc
      _ = ∫⁻ _ in B, (1 : ℝ≥0∞) := by
        apply lintegral_congr_ae
        filter_upwards [hAEspace] with x hx
        rw [norm_gradient_radial hx, ENNReal.ofReal_one]
      _ = _ := by simp
  have hAEtime : ∀ᵐ t : ℝ ∂volume, t ≠ 0 :=
    measure_eq_zero_iff_ae_notMem.mp (measure_singleton 0)
  have hSlice : ∀ᵐ t : ℝ ∂volume,
      μHE[d] (S t) = (Ioo (0 : ℝ) R).indicator (fun r => μHE[d] (sphere (0 : 𝔼[d + 1]) r)) t := by
    filter_upwards [hAEtime] with t ht
    by_cases hT : t ∈ Ioo (0 : ℝ) R
    · have hEq : S t = sphere (0 : 𝔼[d + 1]) t := by
        ext x
        change (x ∈ B ∧ ‖x‖ = t) ↔ _
        rw [mem_sphere_zero_iff_norm]
        exact ⟨And.right, fun h => ⟨by simpa [B, mem_ball, dist_zero_right, h] using hT.2, h⟩⟩
      rw [hEq, indicator_of_mem hT]
    · have hEq : S t = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        have hx' : x ∈ B ∧ ‖x‖ = t := hx
        have hxPos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg _) (by rw [hx'.2]; exact ht.symm)
        have hxRad : ‖x‖ < R := by simpa only [B, mem_ball, dist_zero_right] using hx'.1
        exact hT ⟨hx'.2 ▸ hxPos, hx'.2 ▸ hxRad⟩
      rw [hEq, measure_empty, indicator_of_notMem hT]
  calc
    volume B = (∫⁻ x in B, ENNReal.ofReal ‖gradient (fun z => ‖z‖) x‖) := hLeft.symm
    _ = ∫⁻ t : ℝ, ∫⁻ _ in S t, (1 : ℝ≥0∞) ∂μHE[d] := hCoarea
    _ = ∫⁻ t : ℝ, μHE[d] (S t) := by simp
    _ = ∫⁻ t : ℝ, (Ioo (0 : ℝ) R).indicator (fun r => μHE[d] (sphere (0 : 𝔼[d + 1]) r)) t :=
      lintegral_congr_ae hSlice
    _ = _ := lintegral_indicator measurableSet_Ioo _

private theorem lintegral_unit_interval_nat_pow (d : ℕ) :
    (∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ d)) = (↑(d + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  have hInt : IntervalIntegrable (fun r : ℝ => r ^ d) volume 0 1 := intervalIntegrable_pow d
  have hNonneg : ∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioc 0 1), 0 ≤ r ^ d := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact pow_nonneg hr.1.le d
  rw [restrict_Ioo_eq_restrict_Ioc, ← ofReal_integral_eq_lintegral_ofReal hInt.1 hNonneg,
    ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
  simp only [one_pow, zero_pow (Nat.succ_ne_zero d), sub_zero, one_div]
  rw [ENNReal.ofReal_inv_of_pos (by positivity)]
  norm_cast

/-- The radial coarea integral for the unit ball determines the normalization
of the sphere area at every positive radius. -/
theorem radial_sphere_measure_of_unit_ball_coarea {d : ℕ}
    (hUnitCoarea : volume (ball (0 : 𝔼[d + 1]) 1) =
      ∫⁻ t in Ioo (0 : ℝ) 1, μHE[d] (sphere (0 : 𝔼[d + 1]) t))
    {r : ℝ} (hr : 0 < r) :
    μHE[d] (sphere (0 : 𝔼[d + 1]) r) =
      (↑(d + 1 : ℕ) : ℝ≥0∞) * volume (ball (0 : 𝔼[d + 1]) 1) * ENNReal.ofReal (r ^ d) := by
  let C := μHE[d] (sphere (0 : 𝔼[d + 1]) 1)
  have hMeas : Measurable (fun t : ℝ => ENNReal.ofReal (t ^ d)) :=
    ENNReal.continuous_ofReal.measurable.comp (continuous_id.pow d).measurable
  have hIntegral : (∫⁻ t in Ioo (0 : ℝ) 1, μHE[d] (sphere (0 : 𝔼[d + 1]) t)) =
      (↑(d + 1 : ℕ) : ℝ≥0∞)⁻¹ * C := by
    calc
      _ = ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ d) * C := by
        apply setLIntegral_congr_fun measurableSet_Ioo
        intro t ht
        exact radial_sphere_measure_scale ht.1
      _ = _ := by rw [lintegral_mul_const C hMeas, lintegral_unit_interval_nat_pow]
  have hUnit : C = (↑(d + 1 : ℕ) : ℝ≥0∞) * volume (ball (0 : 𝔼[d + 1]) 1) := by
    rw [hUnitCoarea, hIntegral, ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (ENNReal.natCast_ne_top _),
      one_mul]
  calc
    μHE[d] (sphere (0 : 𝔼[d + 1]) r) = ENNReal.ofReal (r ^ d) * C := radial_sphere_measure_scale hr
    _ = _ := by rw [hUnit, mul_comm]

/-- Homogeneity upgrades a surface-area factor known at almost every positive
radius to the same factor at every positive radius. -/
theorem radial_sphere_measure_of_ae_scale {d : ℕ} {C : ℝ≥0∞}
    (hAE : ∀ᵐ t : ℝ ∂volume.restrict (Ioi (0 : ℝ)),
      μHE[d] (sphere (0 : 𝔼[d + 1]) t) = ENNReal.ofReal (t ^ d) * C)
    {r : ℝ} (hr : 0 < r) : μHE[d] (sphere (0 : 𝔼[d + 1]) r) = ENNReal.ofReal (r ^ d) * C := by
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hμ : μ univ = 1 := by
    rw [show μ = volume.restrict (Ioo (0 : ℝ) 1) from rfl,
      Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo]
    norm_num
  have hNe : μ ≠ 0 := by
    intro h
    simp [h] at hμ
  letI : (ae μ).NeBot := ae_neBot.mpr hNe
  have hMem : ∀ᵐ t : ℝ ∂μ, t ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have hTransfer : μ ≤ volume.restrict (Ioi (0 : ℝ)) := Measure.restrict_mono_set volume Ioo_subset_Ioi_self
  obtain ⟨t, ht, htEq⟩ := (hMem.and (ae_mono hTransfer hAE)).exists
  have hEq := (radial_sphere_measure_scale ht.1).symm.trans htEq
  have hFactor : ENNReal.ofReal (t ^ d) ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos ht.1 d)).ne'
  have hUnit := (ENNReal.mul_right_inj hFactor ENNReal.ofReal_ne_top).mp hEq
  rw [radial_sphere_measure_scale hr, hUnit]

end MathLibrary.Analysis
