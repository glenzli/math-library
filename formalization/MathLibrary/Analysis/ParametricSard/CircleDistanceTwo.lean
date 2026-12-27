import MathLibrary.Analysis.SmoothSard.SardSquareFold
import MathLibrary.Analysis.Banach.Examples.TwiceAroundCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace MathLibrary.Analysis

open Set

/-- Half the squared Euclidean distance from the unit circle to `(2,0)`. -/
noncomputable def circleHalfSquaredDistanceToTwo (t : ℝ) : ℝ :=
  dist (unit_circle_parametrization t) (sardPlaneCoordinates.symm (2, 0)) ^ 2 / 2

theorem circleHalfSquaredDistanceToTwo_formula (t : ℝ) :
    circleHalfSquaredDistanceToTwo t = 5 / 2 - 2 * Real.cos t := by
  rw [circleHalfSquaredDistanceToTwo, dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  change ((Real.cos t - 2) ^ 2 + (Real.sin t - 0) ^ 2) / 2 = _
  rw [sub_zero]
  nlinarith [Real.sin_sq_add_cos_sq t]

theorem deriv_circleHalfSquaredDistanceToTwo (t : ℝ) :
    deriv circleHalfSquaredDistanceToTwo t = 2 * Real.sin t := by
  rw [funext circleHalfSquaredDistanceToTwo_formula]
  have h : HasDerivAt (fun x : ℝ => 5 / 2 - 2 * Real.cos x) (0 - 2 * -Real.sin t) t :=
    (hasDerivAt_const t (5 / 2 : ℝ)).sub ((Real.hasDerivAt_cos t).const_mul 2)
  rw [h.deriv]
  ring

theorem secondDeriv_circleHalfSquaredDistanceToTwo (t : ℝ) :
    deriv (deriv circleHalfSquaredDistanceToTwo) t = 2 * Real.cos t := by
  rw [funext deriv_circleHalfSquaredDistanceToTwo]
  exact ((Real.hasDerivAt_sin t).const_mul 2).deriv

/-- The two critical angles are `0` and `π` modulo `2π`. -/
theorem circleHalfSquaredDistanceToTwo_critical_angles (t : ℝ) :
    deriv circleHalfSquaredDistanceToTwo t = 0 ↔
      (t : Real.Angle) = 0 ∨ (t : Real.Angle) = (Real.pi : Real.Angle) := by
  rw [deriv_circleHalfSquaredDistanceToTwo, mul_eq_zero, or_iff_right two_ne_zero]
  simpa only [Real.Angle.sin_coe] using (Real.Angle.sin_eq_zero_iff (θ := (t : Real.Angle)))

/-- Math Workspace anchor: h-9025ef36a2bab54a
-/
theorem circleHalfSquaredDistanceToTwo_critical_secondDeriv {t : ℝ}
    (ht : deriv circleHalfSquaredDistanceToTwo t = 0) :
    (sardPlaneCoordinates (unit_circle_parametrization t) = (1, 0) ∧
      deriv (deriv circleHalfSquaredDistanceToTwo) t = 2) ∨
    (sardPlaneCoordinates (unit_circle_parametrization t) = (-1, 0) ∧
      deriv (deriv circleHalfSquaredDistanceToTwo) t = -2) := by
  rw [deriv_circleHalfSquaredDistanceToTwo, mul_eq_zero, or_iff_right two_ne_zero] at ht
  rw [secondDeriv_circleHalfSquaredDistanceToTwo]
  change ((Real.cos t, Real.sin t) = (1, 0) ∧ 2 * Real.cos t = 2) ∨
    ((Real.cos t, Real.sin t) = (-1, 0) ∧ 2 * Real.cos t = -2)
  rcases Real.sin_eq_zero_iff_cos_eq.mp ht with hc | hc
  · left
    simp [hc, ht]
  · right
    simp [hc, ht]

/-- Math Workspace anchor: h-9025ef36a2bab54a
-/
theorem circleHalfSquaredDistanceToTwo_critical_points :
    unit_circle_parametrization '' {t | deriv circleHalfSquaredDistanceToTwo t = 0} =
      {sardPlaneCoordinates.symm (1, 0), sardPlaneCoordinates.symm (-1, 0)} := by
  ext v
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hSign := circleHalfSquaredDistanceToTwo_critical_secondDeriv ht
    rw [mem_insert_iff, mem_singleton_iff]
    rcases hSign with hNear | hFar
    · exact Or.inl (sardPlaneCoordinates.injective (hNear.1.trans (sardPlaneCoordinates.apply_symm_apply _).symm))
    · exact Or.inr (sardPlaneCoordinates.injective (hFar.1.trans (sardPlaneCoordinates.apply_symm_apply _).symm))
  · rw [mem_insert_iff, mem_singleton_iff]
    rintro (rfl | rfl)
    · refine ⟨0, by simp [deriv_circleHalfSquaredDistanceToTwo], sardPlaneCoordinates.injective ?_⟩
      rw [sardPlaneCoordinates.apply_symm_apply]
      change (Real.cos 0, Real.sin 0) = _
      simp
    · refine ⟨Real.pi, by simp [deriv_circleHalfSquaredDistanceToTwo], sardPlaneCoordinates.injective ?_⟩
      rw [sardPlaneCoordinates.apply_symm_apply]
      change (Real.cos Real.pi, Real.sin Real.pi) = _
      simp

/-- Math Workspace anchor: h-9025ef36a2bab54a
-/
theorem circleHalfSquaredDistanceToTwo_extrema :
    circleHalfSquaredDistanceToTwo 0 = 1 / 2 ∧ circleHalfSquaredDistanceToTwo Real.pi = 9 / 2 ∧
      IsLeast (range circleHalfSquaredDistanceToTwo) (1 / 2) ∧
      IsGreatest (range circleHalfSquaredDistanceToTwo) (9 / 2) := by
  have hNear : circleHalfSquaredDistanceToTwo 0 = 1 / 2 := by
    norm_num [circleHalfSquaredDistanceToTwo_formula]
  have hFar : circleHalfSquaredDistanceToTwo Real.pi = 9 / 2 := by
    norm_num [circleHalfSquaredDistanceToTwo_formula]
  refine ⟨hNear, hFar, ⟨⟨0, hNear⟩, ?_⟩, ⟨⟨Real.pi, hFar⟩, ?_⟩⟩
  · rintro _ ⟨t, rfl⟩
    rw [circleHalfSquaredDistanceToTwo_formula]
    linarith [Real.cos_le_one t]
  · rintro _ ⟨t, rfl⟩
    rw [circleHalfSquaredDistanceToTwo_formula]
    linarith [Real.neg_one_le_cos t]

end MathLibrary.Analysis
