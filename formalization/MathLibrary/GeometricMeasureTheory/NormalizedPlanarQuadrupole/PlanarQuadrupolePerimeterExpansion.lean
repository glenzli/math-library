import MathLibrary.GeometricMeasureTheory.NormalizedPlanarQuadrupole.PlanarQuadrupoleMoments
import Mathlib.Analysis.Asymptotics.Defs

/-! # Uniform cubic remainder for the planar quadrupole's angular speed -/

open Asymptotics Filter MeasureTheory Metric
open scoped Interval Topology

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

/-- The angular speed expression for the normalized planar quadrupole. -/
def planarQuadrupoleAngularSpeed (t θ : ℝ) : ℝ :=
  planarQuadrupoleNormalization t *
    Real.sqrt ((1 + t * Real.cos (2 * θ)) ^ 2 + 4 * t ^ 2 * (Real.sin (2 * θ)) ^ 2)

private theorem planar_normalization_quadratic_bounds (t : ℝ) :
    0 ≤ planarQuadrupoleNormalization t ∧ planarQuadrupoleNormalization t ≤ 1 ∧
      |planarQuadrupoleNormalization t - 1| ≤ t ^ 2 / 4 ∧
      |planarQuadrupoleNormalization t - 1 + t ^ 2 / 4| ≤ t ^ 4 := by
  let A := planarQuadrupoleNormalization t
  let B := Real.sqrt (1 + t ^ 2 / 2)
  let e := B - 1
  have hB : 1 ≤ B := Real.one_le_sqrt.mpr (by nlinarith only [sq_nonneg t])
  have hBsq : B ^ 2 = 1 + t ^ 2 / 2 := Real.sq_sqrt (by positivity)
  have hAB : A * B = 1 := inv_mul_cancel₀ (by linarith only [hB])
  have he : 0 ≤ e := sub_nonneg.mpr hB
  have heSq : 2 * e + e ^ 2 = t ^ 2 / 2 := by
    dsimp only [e]
    nlinarith only [hBsq]
  have heBound : e ≤ t ^ 2 / 4 := by nlinarith only [heSq, sq_nonneg e]
  have hA0 : 0 ≤ A := (planar_quadrupole_normalization_pos t).le
  have hDiff : A * e = 1 - A := by
    dsimp only [e]
    nlinarith only [hAB]
  have hA1 : A ≤ 1 := by linarith only [hDiff, mul_nonneg hA0 he]
  have hDiffBound : 1 - A ≤ e := by
    rw [← hDiff]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hA1 he
  have hProduct : (1 - A) * e ≤ e ^ 2 := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right hDiffBound he
  have hSqBound : e ^ 2 ≤ t ^ 4 / 16 := by
    have h := (sq_le_sq₀ he (by positivity : 0 ≤ t ^ 2 / 4)).2 heBound
    convert h using 1
    ring
  have hEq : A - 1 + t ^ 2 / 4 = e ^ 2 / 2 + (1 - A) * e := by
    nlinarith only [heSq, hDiff]
  refine ⟨hA0, hA1, ?_, ?_⟩
  · change |A - 1| ≤ t ^ 2 / 4
    rw [abs_of_nonpos (sub_nonpos.mpr hA1), neg_sub]
    exact hDiffBound.trans heBound
  · change |A - 1 + t ^ 2 / 4| ≤ t ^ 4
    rw [hEq, abs_of_nonneg (add_nonneg (by positivity)
      (mul_nonneg (sub_nonneg.mpr hA1) he))]
    nlinarith only [hProduct, hSqBound, show 0 ≤ t ^ 4 by positivity]

private theorem sqrt_radial_speed_remainder {u w d : ℝ} (hd : 0 ≤ d) (hdHalf : d ≤ 1 / 2)
    (hu : |u - 1| ≤ d) (hw : 0 ≤ w) (hwBound : w ≤ 4 * d ^ 2) :
    |Real.sqrt (u ^ 2 + w) - (u + w / 2)| ≤ 8 * d ^ 3 := by
  let R := Real.sqrt (u ^ 2 + w)
  let e := R - u
  have huHalf : 1 / 2 ≤ u := by linarith only [(abs_le.mp hu).1, hdHalf]
  have hR : u ≤ R := Real.le_sqrt_of_sq_le (by linarith only [hw])
  have hR2 : R ^ 2 = u ^ 2 + w := Real.sq_sqrt (by positivity)
  have he : 0 ≤ e := sub_nonneg.mpr hR
  have hDen : 1 ≤ R + u := by linarith only [hR, huHalf]
  have hRat : e * (R + u) = w := by
    dsimp only [e]
    nlinarith only [hR2]
  have heBound : e ≤ w := by
    simpa only [mul_one, hRat] using mul_le_mul_of_nonneg_left hDen he
  have hdSq : d ^ 2 ≤ d / 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hdHalf hd]
  have hDenDiff : |2 - (R + u)| ≤ 4 * d := calc
    _ = |-e + (-2 : ℝ) * (u - 1)| := by dsimp only [e]; congr 1; ring
    _ ≤ |-e| + |(-2 : ℝ) * (u - 1)| := abs_add_le _ _
    _ = e + 2 * |u - 1| := by rw [abs_neg, abs_of_nonneg he, abs_mul]; norm_num
    _ ≤ 4 * d := by linarith only [heBound, hwBound, hdSq, hu]
  have hError : R - (u + w / 2) = (e / 2) * (2 - (R + u)) := by
    dsimp only [e] at hRat ⊢
    nlinarith only [hRat]
  change |R - (u + w / 2)| ≤ _
  rw [hError, abs_mul, abs_of_nonneg (div_nonneg he (by norm_num))]
  calc
    _ ≤ (4 * d ^ 2 / 2) * (4 * d) := mul_le_mul
      (by linarith only [heBound, hwBound]) hDenDiff (abs_nonneg _) (by positivity)
    _ = 8 * d ^ 3 := by ring

/-- The speed error is uniformly cubic for all cosine and sine values in the unit interval. -/
theorem planar_quadrupole_speed_pointwise_expansion {t c s : ℝ} (ht : |t| < 1 / 2)
    (hc : |c| ≤ 1) (hs : |s| ≤ 1) :
    |planarQuadrupoleNormalization t * Real.sqrt ((1 + t * c) ^ 2 + 4 * t ^ 2 * s ^ 2) -
        (1 + t * c + t ^ 2 * (2 * s ^ 2 - 1 / 4))| ≤ 10 * |t| ^ 3 := by
  let d := |t|
  let u := 1 + t * c
  let w := 4 * t ^ 2 * s ^ 2
  let A := planarQuadrupoleNormalization t
  let R := Real.sqrt (u ^ 2 + w)
  have hd : 0 ≤ d := abs_nonneg _
  have hT2 : t ^ 2 = d ^ 2 := (sq_abs _).symm
  have hu : |u - 1| ≤ d := by
    dsimp only [u]
    rw [add_sub_cancel_left, abs_mul]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hc hd
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hsSq : s ^ 2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using (sq_le_sq₀ (abs_nonneg s) zero_le_one).2 hs
  have hwBound : w ≤ 4 * d ^ 2 := by
    rw [← hT2]
    simpa only [w, mul_one] using mul_le_mul_of_nonneg_left hsSq (by positivity : 0 ≤ 4 * t ^ 2)
  have hRaw := sqrt_radial_speed_remainder hd ht.le hu hw hwBound
  obtain ⟨hA0, hA1, hNormLin, hNormQuad⟩ := planar_normalization_quadratic_bounds t
  have hdSq : d ^ 2 ≤ d / 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right ht.le hd]
  have hNear : |u + w / 2 - 1| ≤ 2 * d := calc
    _ = |(u - 1) + w / 2| := by congr 1; ring
    _ ≤ |u - 1| + |w / 2| := abs_add_le _ _
    _ ≤ 2 * d := by
      rw [abs_of_nonneg (div_nonneg hw (by norm_num))]
      linarith only [hu, hwBound, hdSq]
  have hPow4 : t ^ 4 ≤ d ^ 3 := calc
    _ = d ^ 3 * d := by rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, hT2]; ring
    _ ≤ d ^ 3 * 1 := mul_le_mul_of_nonneg_left (by linarith only [ht]) (pow_nonneg hd _)
    _ = _ := mul_one _
  have hRewrite : A * R - (1 + t * c + t ^ 2 * (2 * s ^ 2 - 1 / 4)) =
      (A * (R - (u + w / 2)) + (A - 1) * (u + w / 2 - 1)) + (A - 1 + t ^ 2 / 4) := by
    dsimp only [u, w]
    ring
  have hFirst : |A * (R - (u + w / 2))| ≤ 8 * d ^ 3 := by
    rw [abs_mul, abs_of_nonneg hA0]
    simpa only [one_mul] using mul_le_mul hA1 hRaw (abs_nonneg _) zero_le_one
  have hSecond : |(A - 1) * (u + w / 2 - 1)| ≤ (d ^ 2 / 4) * (2 * d) := by
    rw [abs_mul, ← hT2]
    exact mul_le_mul hNormLin hNear (abs_nonneg _) (by positivity)
  change |A * R - _| ≤ 10 * d ^ 3
  rw [hRewrite]
  calc
    _ ≤ |A * (R - (u + w / 2)) + (A - 1) * (u + w / 2 - 1)| + |A - 1 + t ^ 2 / 4| :=
      abs_add_le _ _
    _ ≤ (|A * (R - (u + w / 2))| + |(A - 1) * (u + w / 2 - 1)|) + |A - 1 + t ^ 2 / 4| :=
      add_le_add (abs_add_le _ _) le_rfl
    _ ≤ (8 * d ^ 3 + (d ^ 2 / 4) * (2 * d)) + d ^ 3 :=
      add_le_add (add_le_add hFirst hSecond) (hNormQuad.trans hPow4)
    _ ≤ _ := by nlinarith only [pow_nonneg hd 3]

private def planarQuadrupoleAngularQuadratic (t θ : ℝ) : ℝ :=
  (1 - t ^ 2 / 4) + t * Real.cos (2 * θ) + 2 * t ^ 2 * (Real.sin (2 * θ)) ^ 2

private theorem integral_cos_double_angle_full_turn :
    (∫ θ in (0 : ℝ)..2 * Real.pi, Real.cos (2 * θ)) = 0 := by
  have hSin : Real.sin (4 * Real.pi) = 0 := by simpa using Real.sin_nat_mul_pi 4
  rw [intervalIntegral.integral_comp_mul_left (f := Real.cos) (by norm_num : (2 : ℝ) ≠ 0),
    mul_zero, show (2 : ℝ) * (2 * Real.pi) = 4 * Real.pi by ring, integral_cos, hSin, Real.sin_zero,
    sub_zero, smul_zero]

private theorem continuous_cos_double_angle : Continuous (fun θ : ℝ => Real.cos (2 * θ)) := by
  fun_prop

private theorem continuous_sin_double_angle_sq : Continuous (fun θ : ℝ => (Real.sin (2 * θ)) ^ 2) := by
  fun_prop

private theorem integral_sin_double_angle_sq_full_turn :
    (∫ θ in (0 : ℝ)..2 * Real.pi, (Real.sin (2 * θ)) ^ 2) = Real.pi := by
  calc
    _ = ∫ θ in (0 : ℝ)..2 * Real.pi, 1 - (Real.cos (2 * θ)) ^ 2 := by
      apply intervalIntegral.integral_congr
      intro θ _
      linarith only [Real.sin_sq_add_cos_sq (2 * θ)]
    _ = _ := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const
        ((continuous_cos_double_angle.pow 2).intervalIntegrable _ _),
        integral_cos_double_angle_sq_full_turn]
      simp [intervalIntegral.integral_const, smul_eq_mul]
      ring

private theorem integral_planar_quadrupole_angular_quadratic (t : ℝ) :
    (∫ θ in (0 : ℝ)..2 * Real.pi, planarQuadrupoleAngularQuadratic t θ) =
      2 * Real.pi + (3 * Real.pi / 2) * t ^ 2 := by
  have hK : IntervalIntegrable (fun _ : ℝ => 1 - t ^ 2 / 4) volume 0 (2 * Real.pi) :=
    intervalIntegrable_const
  have hCos : IntervalIntegrable (fun θ : ℝ => t * Real.cos (2 * θ)) volume 0 (2 * Real.pi) :=
    (continuous_cos_double_angle.const_mul t).intervalIntegrable _ _
  have hSin : IntervalIntegrable (fun θ : ℝ => (2 * t ^ 2) * (Real.sin (2 * θ)) ^ 2)
      volume 0 (2 * Real.pi) :=
    (continuous_sin_double_angle_sq.const_mul (2 * t ^ 2)).intervalIntegrable _ _
  have hSplit := intervalIntegral.integral_add (hK.add hCos) hSin
  unfold planarQuadrupoleAngularQuadratic
  rw [hSplit,
    intervalIntegral.integral_add hK hCos, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos_double_angle_full_turn,
    integral_sin_double_angle_sq_full_turn]
  simp [intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- A uniform pointwise error gives an explicit cubic error for the genuine angle integral. -/
theorem abs_planar_quadrupole_angular_speed_integral_sub_quadratic_le {t : ℝ}
    (ht : |t| < 1 / 2) :
    |(∫ θ in (0 : ℝ)..2 * Real.pi, planarQuadrupoleAngularSpeed t θ) -
        (2 * Real.pi + (3 * Real.pi / 2) * t ^ 2)| ≤ 20 * Real.pi * |t| ^ 3 := by
  have hLe : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hSpeed : Continuous (planarQuadrupoleAngularSpeed t) := by
    unfold planarQuadrupoleAngularSpeed
    fun_prop
  have hQuad : Continuous (planarQuadrupoleAngularQuadratic t) := by
    unfold planarQuadrupoleAngularQuadratic
    fun_prop
  let f := fun θ => planarQuadrupoleAngularSpeed t θ - planarQuadrupoleAngularQuadratic t θ
  have hError : ∀ θ, |f θ| ≤ 10 * |t| ^ 3 := by
    intro θ
    have h := planar_quadrupole_speed_pointwise_expansion ht
      (Real.abs_cos_le_one (2 * θ)) (Real.abs_sin_le_one (2 * θ))
    change |planarQuadrupoleAngularSpeed t θ -
      (1 + t * Real.cos (2 * θ) + t ^ 2 * (2 * (Real.sin (2 * θ)) ^ 2 - 1 / 4))| ≤ _ at h
    have hIdentity : planarQuadrupoleAngularQuadratic t θ =
        1 + t * Real.cos (2 * θ) + t ^ 2 * (2 * (Real.sin (2 * θ)) ^ 2 - 1 / 4) := by
      unfold planarQuadrupoleAngularQuadratic
      ring
    simpa only [f, hIdentity] using h
  have hInt : IntervalIntegrable (fun θ => |f θ|) volume 0 (2 * Real.pi) :=
    (hSpeed.sub hQuad).abs.intervalIntegrable _ _
  have hIntK : IntervalIntegrable (fun _ : ℝ => 10 * |t| ^ 3) volume 0 (2 * Real.pi) :=
    intervalIntegrable_const
  rw [← integral_planar_quadrupole_angular_quadratic t, ← intervalIntegral.integral_sub
    (hSpeed.intervalIntegrable _ _) (hQuad.intervalIntegrable _ _)]
  change |∫ θ in (0 : ℝ)..2 * Real.pi, f θ| ≤ _
  calc
    _ ≤ ∫ θ in (0 : ℝ)..2 * Real.pi, |f θ| := by
      simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm (f := f) hLe
    _ ≤ ∫ _ in (0 : ℝ)..2 * Real.pi, 10 * |t| ^ 3 :=
      intervalIntegral.integral_mono_on hLe hInt hIntK (fun θ _ => hError θ)
    _ = _ := by simp [intervalIntegral.integral_const, smul_eq_mul]; ring

/-- The cubic error as a genuine big-O statement at the two-sided zero neighborhood. -/
theorem planar_quadrupole_angular_speed_integral_sub_quadratic_isBigO :
    (fun t : ℝ => (∫ θ in (0 : ℝ)..2 * Real.pi, planarQuadrupoleAngularSpeed t θ) -
      (2 * Real.pi + (3 * Real.pi / 2) * t ^ 2)) =O[𝓝 0] (fun t : ℝ => |t| ^ 3) := by
  apply IsBigO.of_bound (20 * Real.pi)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : 0 < (1 / 2 : ℝ))] with t ht
  have hSmall : |t| < 1 / 2 := by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ht
  simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg t) _)] using
    abs_planar_quadrupole_angular_speed_integral_sub_quadratic_le hSmall

end MathLibrary.GeometricMeasureTheory
