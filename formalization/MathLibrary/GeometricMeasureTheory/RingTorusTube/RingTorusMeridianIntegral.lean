import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real

/-! # Planar area and first moment of the ring-torus meridian annulus -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

local notation "A[" R "," r "," ε "]" =>
  (ball ((R : ℝ) : ℂ) (r + ε) \ closedBall ((R : ℝ) : ℂ) (r - ε))

private theorem meridian_annulus_measurable (R r ε : ℝ) : MeasurableSet A[R,r,ε] :=
  measurableSet_ball.diff measurableSet_closedBall

private theorem meridian_annulus_finite (R r ε : ℝ) :
    (volume : Measure ℂ) A[R,r,ε] ≠ ⊤ :=
  measure_ne_top_of_subset diff_subset measure_ball_ne_top

private theorem meridian_annulus_re_integrable (R r ε : ℝ) :
    IntegrableOn Complex.re A[R,r,ε] volume := by
  have hCompact : IntegrableOn Complex.re (closedBall (R : ℂ) (r + ε)) volume :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) Complex.continuous_re.continuousOn
  exact hCompact.mono_set (diff_subset.trans ball_subset_closedBall)

/-- The actual planar Lebesgue area of the meridian annulus. -/
theorem ring_torus_meridian_shell_area {R r ε : ℝ} (hε : 0 < ε) (hεr : ε < r) :
    (volume : Measure ℂ).real A[R,r,ε] = 4 * Real.pi * r * ε := by
  have hOuter : 0 ≤ r + ε := by linarith
  have hInner : 0 ≤ r - ε := by linarith
  rw [measureReal_diff (closedBall_subset_ball (by linarith : r - ε < r + ε))
    measurableSet_closedBall measure_ball_ne_top]
  simp only [measureReal_def, Complex.volume_ball, Complex.volume_closedBall, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hOuter, ENNReal.toReal_ofReal hInner,
    ENNReal.coe_toReal, NNReal.coe_real_pi]
  ring

/-- Central reflection leaves the actual restricted planar measure invariant,
so the horizontal first moment is the center times the area. -/
theorem ring_torus_meridian_shell_first_moment (R r ε : ℝ) :
    (∫ z in A[R,r,ε], z.re) = R * (volume : Measure ℂ).real A[R,r,ε] := by
  let B := A[R,r,ε]
  let e : ℂ ≃ₜ ℂ := Homeomorph.subLeft ((2 * R : ℝ) : ℂ)
  have hDist (z : ℂ) : dist (e z) (R : ℂ) = dist z (R : ℂ) := by
    change dist (((2 * R : ℝ) : ℂ) - z) (R : ℂ) = dist z (R : ℂ)
    rw [dist_eq_norm, dist_eq_norm]
    have h : (((2 * R : ℝ) : ℂ) - z) - (R : ℂ) = -(z - (R : ℂ)) := by
      push_cast
      ring
    rw [h, norm_neg]
  have hPreimage : e ⁻¹' B = B := by
    ext z
    simp only [B, mem_preimage, mem_diff, mem_ball, mem_closedBall, hDist]
  have hMP : MeasurePreserving e (volume : Measure ℂ) (volume : Measure ℂ) :=
    (volume : Measure ℂ).measurePreserving_sub_left ((2 * R : ℝ) : ℂ)
  have hMPB : MeasurePreserving e ((volume : Measure ℂ).restrict B)
      ((volume : Measure ℂ).restrict B) := by
    have hPres := hMP.restrict_preimage (s := B) (meridian_annulus_measurable R r ε)
    rw [hPreimage] at hPres
    exact hPres
  have hReal (z : ℂ) : (e z).re = 2 * R - z.re := by
    change ((((2 * R : ℝ) : ℂ) - z).re) = 2 * R - z.re
    rw [Complex.sub_re, Complex.ofReal_re]
  have hReflection : (∫ z in B, 2 * R - z.re) = ∫ z in B, z.re := by
    simpa only [hReal] using hMPB.integral_comp e.measurableEmbedding Complex.re
  have hConst : IntegrableOn (fun _ : ℂ => 2 * R) B volume :=
    integrableOn_const (meridian_annulus_finite R r ε)
  have hInt : IntegrableOn Complex.re B volume := meridian_annulus_re_integrable R r ε
  rw [integral_sub hConst hInt, setIntegral_const, smul_eq_mul] at hReflection
  change (∫ z in B, z.re) = R * (volume : Measure ℂ).real B
  linarith only [hReflection]

/-- Every point of the annulus has positive horizontal coordinate when the
outer radius is smaller than the distance from the center to the axis. -/
theorem ring_torus_meridian_shell_re_pos {R r ε : ℝ} (hεR : ε < R - r) {z : ℂ}
    (hz : z ∈ A[R,r,ε]) : 0 < z.re := by
  have hDist : ‖z - (R : ℂ)‖ < r + ε := by
    simpa only [mem_ball, dist_eq_norm] using hz.1
  have hAbs : |z.re - R| ≤ ‖z - (R : ℂ)‖ := by
    simpa only [Complex.sub_re, Complex.ofReal_re] using Complex.abs_re_le_norm (z - (R : ℂ))
  have hLeft := (abs_lt.mp (hAbs.trans_lt hDist)).1
  linarith only [hLeft, hεR]

/-- The actual nonnegative horizontal moment used in the volume integral. -/
theorem ring_torus_meridian_shell_re_lintegral {R r ε : ℝ}
    (hε : 0 < ε) (hεr : ε < r) (hεR : ε < R - r) :
    (∫⁻ z in A[R,r,ε], ENNReal.ofReal z.re) = ENNReal.ofReal (4 * Real.pi * R * r * ε) := by
  have hNonneg : 0 ≤ᵐ[(volume : Measure ℂ).restrict A[R,r,ε]] Complex.re := by
    filter_upwards [ae_restrict_mem (meridian_annulus_measurable R r ε)] with z hz
    exact (ring_torus_meridian_shell_re_pos hεR hz).le
  rw [← ofReal_integral_eq_lintegral_ofReal (meridian_annulus_re_integrable R r ε) hNonneg,
    ring_torus_meridian_shell_first_moment, ring_torus_meridian_shell_area hε hεr]
  congr 1
  ring

end MathLibrary.GeometricMeasureTheory
