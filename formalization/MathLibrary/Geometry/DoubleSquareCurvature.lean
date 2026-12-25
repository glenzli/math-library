import MathLibrary.Geometry.WallSpectrum
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic

namespace MathLibrary.Geometry

open Filter Set
open scoped Topology Matrix

noncomputable section

private def leftCurvature (s : ℝ) : ℝ := 2 * Real.arccos (1 - Real.exp (2 * s))

private def leftSpeed (s : ℝ) : ℝ := 4 * Real.exp s / Real.sqrt (2 - Real.exp (2 * s))

private def leftAcceleration (s : ℝ) : ℝ :=
  8 * Real.exp s / (Real.sqrt (2 - Real.exp (2 * s))) ^ 3

/-- The explicit angle-defect formula at `A` from the doubled-square example. -/
def doubleSquareCurvatureA (s : ℝ) : ℝ :=
  if s ≤ 0 then leftCurvature s else 2 * Real.pi - leftCurvature (-s)

private theorem exp_two_mul (s : ℝ) : Real.exp (2 * s) = Real.exp s ^ 2 := by
  simpa using Real.exp_nat_mul s 2

private theorem positive_radicand {s : ℝ} (hs : s ≤ 0) : 0 < 2 - Real.exp (2 * s) := by
  have h : Real.exp (2 * s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  linarith

private theorem exp_two_hasDerivAt (s : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (2 * x)) (2 * Real.exp (2 * s)) s := by
  simpa [Function.comp_def, mul_comm] using
    (Real.hasDerivAt_exp (2 * s)).comp s ((hasDerivAt_id s).const_mul 2)

private theorem left_curvature_hasDerivAt {s : ℝ} (hs : s ≤ 0) :
    HasDerivAt leftCurvature (leftSpeed s) s := by
  have he := Real.exp_pos (2 * s)
  have hd := positive_radicand hs
  have harccos := Real.hasDerivAt_arccos (x := 1 - Real.exp (2 * s)) (by linarith) (by linarith)
  have hc := (harccos.comp s ((exp_two_hasDerivAt s).const_sub 1)).const_mul 2
  apply (show HasDerivAt leftCurvature _ s from hc).congr_deriv
  have hroot : Real.sqrt (1 - (1 - Real.exp (2 * s)) ^ 2) =
      Real.exp s * Real.sqrt (2 - Real.exp (2 * s)) := by
    rw [show 1 - (1 - Real.exp (2 * s)) ^ 2 =
      Real.exp s ^ 2 * (2 - Real.exp (2 * s)) by rw [exp_two_mul]; ring]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_nonneg _)]
  rw [hroot]
  unfold leftSpeed
  rw [exp_two_mul]
  field_simp [Real.exp_ne_zero, (Real.sqrt_pos.2 hd).ne']
  ring

private theorem left_speed_hasDerivAt {s : ℝ} (hs : s ≤ 0) :
    HasDerivAt leftSpeed (leftAcceleration s) s := by
  have hd := positive_radicand hs
  have hq := Real.hasDerivAt_sqrt hd.ne'
  have hsqrt := hq.comp s ((exp_two_hasDerivAt s).const_sub 2)
  have hne := (Real.sqrt_pos.2 hd).ne'
  have hspeed := ((Real.hasDerivAt_exp s).const_mul 4).div hsqrt hne
  apply (show HasDerivAt leftSpeed _ s from hspeed).congr_deriv
  simp only [Function.comp_apply]
  unfold leftAcceleration
  let r := Real.sqrt (2 - Real.exp (2 * s))
  change (4 * Real.exp s * r - 4 * Real.exp s * (1 / (2 * r) * -(2 * Real.exp (2 * s)))) /
    r ^ 2 = 8 * Real.exp s / r ^ 3
  have hr : r ≠ 0 := hne
  calc
    _ = 4 * Real.exp s * (r ^ 2 + Real.exp (2 * s)) / r ^ 3 := by
      field_simp [hr]
      ring
    _ = _ := by
      rw [show r ^ 2 = 2 - Real.exp (2 * s) from Real.sq_sqrt hd.le]
      ring

private theorem left_curvature_zero : leftCurvature 0 = Real.pi := by
  simp [leftCurvature, Real.arccos_zero]
  ring

private theorem left_speed_zero : leftSpeed 0 = 4 := by norm_num [leftSpeed]

private theorem left_acceleration_zero : leftAcceleration 0 = 8 := by norm_num [leftAcceleration]

private theorem right_curvature_hasDerivAt {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (fun x => 2 * Real.pi - leftCurvature (-x)) (leftSpeed (-s)) s := by
  simpa using (((left_curvature_hasDerivAt (neg_nonpos.mpr hs)).comp s
    (hasDerivAt_id s).neg).const_sub (2 * Real.pi))

private theorem right_speed_hasDerivAt {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (fun x => leftSpeed (-x)) (-leftAcceleration (-s)) s := by
  simpa using ((left_speed_hasDerivAt (neg_nonpos.mpr hs)).comp s (hasDerivAt_id s).neg)

/-- The derivative at the wall is four on the glued curvature profile. -/
theorem double_square_curvature_derivative_at_wall : HasDerivAt doubleSquareCurvatureA 4 0 := by
  have hm : HasDerivAt leftCurvature 4 (0 : ℝ) := by
    simpa only [left_speed_zero] using left_curvature_hasDerivAt (le_refl (0 : ℝ))
  have hp : HasDerivAt (fun x => 2 * Real.pi - leftCurvature (-x)) 4 (0 : ℝ) := by
    simpa only [neg_zero, left_speed_zero] using right_curvature_hasDerivAt (le_refl (0 : ℝ))
  have hL : HasDerivWithinAt doubleSquareCurvatureA 4 (Iic 0) 0 :=
    hm.hasDerivWithinAt.congr_of_mem (fun s hs => if_pos hs) self_mem_Iic
  have hR : HasDerivWithinAt doubleSquareCurvatureA 4 (Ici 0) 0 := by
    apply hp.hasDerivWithinAt.congr_of_mem ?_ self_mem_Ici
    intro x hx
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ x from hx) with rfl | hpos
    · simp [doubleSquareCurvatureA, left_curvature_zero]; ring
    · exact if_neg hpos.not_ge
  have hu : Iic (0 : ℝ) ∪ Ici 0 = univ := Set.Iic_union_Ici
  have h := hL.union hR
  rwa [hu, hasDerivWithinAt_univ] at h

theorem double_square_curvature_value_at_wall : doubleSquareCurvatureA 0 = Real.pi := by
  simp [doubleSquareCurvatureA, left_curvature_zero]

/-- The printed first derivative formula on both half-lines, including their common endpoint. -/
theorem double_square_curvature_derivative (s : ℝ) :
    HasDerivAt doubleSquareCurvatureA (leftSpeed (-|s|)) s := by
  rcases lt_trichotomy s 0 with hneg | rfl | hpos
  · rw [abs_of_neg hneg, neg_neg]
    apply (left_curvature_hasDerivAt hneg.le).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hneg] with x hx
    exact if_pos hx.le
  · simpa only [abs_zero, neg_zero, left_speed_zero] using double_square_curvature_derivative_at_wall
  · rw [abs_of_pos hpos]
    apply (right_curvature_hasDerivAt hpos.le).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hpos] with x hx
    exact if_neg hx.not_ge

/-- The first derivative stays continuous across the change of diagonal. -/
theorem double_square_curvature_derivative_continuous : Continuous (deriv doubleSquareCurvatureA) := by
  have hf : deriv doubleSquareCurvatureA = fun s => leftSpeed (-|s|) :=
    funext fun s => (double_square_curvature_derivative s).deriv
  rw [hf]
  unfold leftSpeed
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro s
  exact (Real.sqrt_pos.2 (positive_radicand (neg_nonpos.mpr (abs_nonneg s)))).ne'

private theorem square_curvature_deriv_left {s : ℝ} (hs : s ≤ 0) :
    deriv doubleSquareCurvatureA s = leftSpeed s := by
  simpa only [abs_of_nonpos hs, neg_neg] using (double_square_curvature_derivative s).deriv

private theorem square_curvature_deriv_right {s : ℝ} (hs : 0 ≤ s) :
    deriv doubleSquareCurvatureA s = leftSpeed (-s) := by
  simpa only [abs_of_nonneg hs] using (double_square_curvature_derivative s).deriv

theorem double_square_second_derivative_left {s : ℝ} (hs : s < 0) :
    HasDerivAt (deriv doubleSquareCurvatureA) (leftAcceleration s) s := by
  apply (left_speed_hasDerivAt hs.le).congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds hs] with x hx
  exact square_curvature_deriv_left hx.le

theorem double_square_second_derivative_right {s : ℝ} (hs : 0 < s) :
    HasDerivAt (deriv doubleSquareCurvatureA) (-leftAcceleration (-s)) s := by
  apply (right_speed_hasDerivAt hs.le).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hs] with x hx
  exact square_curvature_deriv_right hx.le

private theorem left_acceleration_continuous_at_zero : ContinuousAt leftAcceleration 0 := by
  unfold leftAcceleration
  apply ContinuousAt.div (by fun_prop) (by fun_prop)
  norm_num

/-- The two one-sided limits of the second derivative are eight and minus eight. -/
theorem double_square_second_derivative_limits :
    Tendsto (deriv (deriv doubleSquareCurvatureA)) (𝓝[<] (0 : ℝ)) (𝓝 8) ∧
      Tendsto (deriv (deriv doubleSquareCurvatureA)) (𝓝[>] (0 : ℝ)) (𝓝 (-8)) := by
  have hl : Tendsto leftAcceleration (𝓝[<] (0 : ℝ)) (𝓝 (leftAcceleration 0)) :=
    left_acceleration_continuous_at_zero.tendsto.mono_left nhdsWithin_le_nhds
  rw [left_acceleration_zero] at hl
  have hr' : ContinuousAt leftAcceleration (-(0 : ℝ)) := by
    simpa only [neg_zero] using left_acceleration_continuous_at_zero
  have hr : ContinuousAt (fun x => -leftAcceleration (-x)) 0 :=
    hr'.neg.comp (continuous_neg.continuousAt : ContinuousAt (fun x : ℝ => -x) 0)
  constructor
  · apply hl.congr'
    filter_upwards [(self_mem_nhdsWithin : Iio (0 : ℝ) ∈ 𝓝[<] (0 : ℝ))] with s hs
    exact (double_square_second_derivative_left hs).deriv.symm
  · have ht : Tendsto (fun x => -leftAcceleration (-x)) (𝓝[>] (0 : ℝ))
        (𝓝 (-leftAcceleration (-(0 : ℝ)))) := hr.tendsto.mono_left nhdsWithin_le_nhds
    simp only [neg_zero, left_acceleration_zero] at ht
    apply ht.congr'
    filter_upwards [(self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))] with s hs
    exact (double_square_second_derivative_right hs).deriv.symm

/-- The derivative itself has different left and right slopes at the wall. -/
theorem double_square_no_second_derivative : ¬DifferentiableAt ℝ (deriv doubleSquareCurvatureA) 0 := by
  intro hd
  have hl : HasDerivWithinAt (deriv doubleSquareCurvatureA) 8 (Iic 0) 0 := by
    have h : HasDerivAt leftSpeed 8 (0 : ℝ) := by
      simpa only [left_acceleration_zero] using left_speed_hasDerivAt (le_refl (0 : ℝ))
    exact h.hasDerivWithinAt.congr_of_mem (fun _ hs => square_curvature_deriv_left hs) self_mem_Iic
  have hr : HasDerivWithinAt (deriv doubleSquareCurvatureA) (-8) (Ici 0) 0 := by
    have h : HasDerivAt (fun x => leftSpeed (-x)) (-8) (0 : ℝ) := by
      simpa only [neg_zero, left_acceleration_zero] using right_speed_hasDerivAt (le_refl (0 : ℝ))
    exact h.hasDerivWithinAt.congr_of_mem (fun _ hs => square_curvature_deriv_right hs) self_mem_Ici
  have hEqL := hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic (0 : ℝ))
  have hEqR := hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ))
  rw [hl.derivWithin (uniqueDiffWithinAt_Iic _)] at hEqL
  rw [hr.derivWithin (uniqueDiffWithinAt_Ici _)] at hEqR
  linarith

/-- The four explicit angle defects along the alternating scaling path. -/
def doubleSquareCurvatureProfile (s : ℝ) : Fin 4 → ℝ :=
  ![doubleSquareCurvatureA s, 2 * Real.pi - doubleSquareCurvatureA s,
    doubleSquareCurvatureA s, 2 * Real.pi - doubleSquareCurvatureA s]

/-- The derivative computed directly from the glued formulas agrees with the
cotangent matrix applied to the alternating scaling vector. -/
theorem double_square_wall_derivative_matches_matrix :
    HasDerivAt doubleSquareCurvatureProfile
      (squareWallLaplacian *ᵥ ![(1 : ℝ), -1, 1, -1]) 0 := by
  rw [square_wall_alternating_response]
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [doubleSquareCurvatureProfile] using double_square_curvature_derivative_at_wall
  · simpa [doubleSquareCurvatureProfile] using
      double_square_curvature_derivative_at_wall.const_sub (2 * Real.pi)
  · simpa [doubleSquareCurvatureProfile] using double_square_curvature_derivative_at_wall
  · simpa [doubleSquareCurvatureProfile] using
      double_square_curvature_derivative_at_wall.const_sub (2 * Real.pi)

end
end MathLibrary.Geometry
