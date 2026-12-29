import MathLibrary.MathematicalRelativity.RotatingClockArrivals
import Mathlib.Analysis.Calculus.MeanValue

/-! # Local simultaneity lifted around a rotating circle -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

open Set

private abbrev axis (i : Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ i

private def circleUnitTangent (φ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (-Real.sin φ) • axis 0 + Real.cos φ • axis 1

private theorem circleUnitTangent_norm_sq (φ : ℝ) : ‖circleUnitTangent φ‖ ^ 2 = 1 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [circleUnitTangent, EuclideanSpace.basisFun_apply, Real.sin_sq_add_cos_sq]

/-- The Minkowski embedding with rotating angle label `θ`.
Math Workspace anchor: h-25f6987cca8a560e -/
def rotatingCylinderChart (c R Ω t θ : ℝ) : ℝ × EuclideanSpace ℝ (Fin 2) :=
  (c * t, (R * Real.cos (θ + Ω * t)) • axis 0 + (R * Real.sin (θ + Ω * t)) • axis 1)

/-- The ambient tangent of increments `dt` and `dθ` at the given point.
Math Workspace anchor: h-25f6987cca8a560e -/
def rotatingCylinderTangent (c R Ω t θ dt dθ : ℝ) : ℝ × EuclideanSpace ℝ (Fin 2) :=
  (c * dt, (R * (Ω * dt + dθ)) • circleUnitTangent (θ + Ω * t))

/-- The tangent formula is the actual directional derivative of the rotating chart.
Math Workspace anchor: h-25f6987cca8a560e -/
theorem rotatingCylinderChart_hasDirectionalDeriv (c R Ω t θ dt dθ : ℝ) :
    HasDerivAt (fun s : ℝ => rotatingCylinderChart c R Ω (t + dt * s) (θ + dθ * s))
      (rotatingCylinderTangent c R Ω t θ dt dθ) 0 := by
  have ht : HasDerivAt (fun s : ℝ => t + dt * s) dt 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul dt).const_add t
  have hθ : HasDerivAt (fun s : ℝ => θ + dθ * s) dθ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul dθ).const_add θ
  let φ := fun s : ℝ => θ + dθ * s + Ω * (t + dt * s)
  have hφ : HasDerivAt φ (dθ + Ω * dt) 0 := hθ.add (ht.const_mul Ω)
  have hcos := (((Real.hasDerivAt_cos (φ 0)).comp 0 hφ).const_mul R).smul (hasDerivAt_const (0 : ℝ) (axis 0))
  have hsin := (((Real.hasDerivAt_sin (φ 0)).comp 0 hφ).const_mul R).smul (hasDerivAt_const (0 : ℝ) (axis 1))
  have h := HasDerivAt.prodMk (ht.const_mul c) (hcos.add hsin)
  change HasDerivAt (fun s : ℝ =>
    (c * (t + dt * s), (R * Real.cos (φ s)) • axis 0 + (R * Real.sin (φ s)) • axis 1)) _ 0
  convert h using 1
  ext i
  · rfl
  · fin_cases i <;>
      simp [rotatingCylinderTangent, circleUnitTangent, φ, EuclideanSpace.basisFun_apply] <;> ring

/-- The local observer's actual tangent pairs with the increment according to (11.2).
Math Workspace anchor: h-25f6987cca8a560e -/
theorem rotatingCylinder_observer_pairing (c R Ω t θ dt dθ : ℝ) :
    spacetimePairing (rotatingCylinderTangent c R Ω t θ 1 0)
      (rotatingCylinderTangent c R Ω t θ dt dθ) =
      (c ^ 2 - (R * Ω) ^ 2) * dt - R ^ 2 * Ω * dθ := by
  simp only [spacetimePairing, rotatingCylinderTangent, mul_one, add_zero,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    circleUnitTangent_norm_sq]
  ring

/-- A continuous lifted path follows local Minkowski simultaneity from angle zero to
one positive turn. The right derivative is with respect to the lifted angle.
Math Workspace anchor: h-25f6987cca8a560e -/
def IsRotatingSynchronizationLift (c R Ω : ℝ) (lab : ℝ → ℝ) : Prop :=
  ContinuousOn lab (Icc 0 (2 * Real.pi)) ∧
    ∀ θ ∈ Ico 0 (2 * Real.pi), ∃ a, HasDerivWithinAt lab a (Ici θ) θ ∧
      spacetimePairing (rotatingCylinderTangent c R Ω (lab θ) θ 1 0)
        (rotatingCylinderTangent c R Ω (lab θ) θ a 1) = 0

private theorem rotating_coefficient_pos {c R Ω : ℝ} (hc : 0 < c) (hβ : |R * Ω / c| < 1) :
    0 < c ^ 2 - (R * Ω) ^ 2 := by
  have hSq : (R * Ω / c) ^ 2 < (1 : ℝ) ^ 2 := by rwa [sq_lt_sq, abs_one]
  have hFactored : c ^ 2 - (R * Ω) ^ 2 = c ^ 2 * (1 - (R * Ω / c) ^ 2) := by field_simp
  rw [hFactored]
  exact mul_pos (pow_pos hc _) (by linarith)

/-- Starting at any laboratory time, the affine lift obeys the actual local
orthogonality condition at every point of the turn.
Math Workspace anchor: h-25f6987cca8a560e -/
theorem rotating_affine_synchronization_lift {c R Ω : ℝ} (hc : 0 < c)
    (hβ : |R * Ω / c| < 1) (t₀ : ℝ) :
    IsRotatingSynchronizationLift c R Ω (fun θ => t₀ + (R ^ 2 * Ω / (c ^ 2 - (R * Ω) ^ 2)) * θ) := by
  let k := R ^ 2 * Ω / (c ^ 2 - (R * Ω) ^ 2)
  have hA := rotating_coefficient_pos hc hβ
  refine ⟨(continuous_const.add (continuous_const.mul continuous_id)).continuousOn, ?_⟩
  intro θ _
  refine ⟨k, ?_, ?_⟩
  · have h : HasDerivAt (fun s => t₀ + k * s) k θ := by
      simpa using ((hasDerivAt_id θ).const_mul k).const_add t₀
    exact h.hasDerivWithinAt
  · rw [rotatingCylinder_observer_pairing, mul_one]
    dsimp only [k]
    rw [mul_div_cancel₀ _ hA.ne', sub_self]

/-- Any lifted local synchronization path returns to the same circular observer
after one turn with the stated laboratory and proper-time gaps.
Math Workspace anchor: h-25f6987cca8a560e -/
theorem rotating_synchronization_holonomy {c R Ω : ℝ} (hc : 0 < c) (hR : 0 < R)
    (hβ : |R * Ω / c| < 1) {lab : ℝ → ℝ} (hLift : IsRotatingSynchronizationLift c R Ω lab) :
    let tPlus := 2 * Real.pi / (c / R - Ω)
    let tMinus := 2 * Real.pi / (c / R + Ω)
    ((2 * Real.pi : ℝ) : AddCircle (2 * Real.pi)) = 0 ∧
      rotatingCylinderChart c R Ω (lab 0) 0 = rotatingClockWorldline c R Ω (lab 0) ∧
      rotatingCylinderChart c R Ω (lab (2 * Real.pi)) (2 * Real.pi) =
        rotatingClockWorldline c R Ω (lab (2 * Real.pi)) ∧
      lab (2 * Real.pi) - lab 0 = 2 * Real.pi * R ^ 2 * Ω / (c ^ 2 - (R * Ω) ^ 2) ∧
      rotatingClockProperTime c R Ω (lab (2 * Real.pi)) - rotatingClockProperTime c R Ω (lab 0) =
        (rotatingClockProperTime c R Ω tPlus - rotatingClockProperTime c R Ω tMinus) / 2 := by
  intro tPlus tMinus
  let k := R ^ 2 * Ω / (c ^ 2 - (R * Ω) ^ 2)
  have hA := rotating_coefficient_pos hc hβ
  have hDeriv (θ : ℝ) (hθ : θ ∈ Ico 0 (2 * Real.pi)) : HasDerivWithinAt lab k (Ici θ) θ := by
    obtain ⟨a, hD, hOrth⟩ := hLift.2 θ hθ
    rw [rotatingCylinder_observer_pairing, mul_one] at hOrth
    have hK : a = k := (eq_div_iff hA.ne').2 (by linarith only [hOrth])
    simpa only [hK] using hD
  have hAffine (θ : ℝ) : HasDerivAt (fun s => lab 0 + k * s) k θ := by
    simpa using ((hasDerivAt_id θ).const_mul k).const_add (lab 0)
  have hEnd := eq_of_has_deriv_right_eq (g := fun s => lab 0 + k * s) hDeriv
    (fun θ _ => (hAffine θ).hasDerivWithinAt) hLift.1
    (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
    (by simp) (2 * Real.pi) ⟨by positivity, le_rfl⟩
  have hLab : lab (2 * Real.pi) - lab 0 = 2 * Real.pi * R ^ 2 * Ω / (c ^ 2 - (R * Ω) ^ 2) := by
    rw [hEnd]
    dsimp [k]
    ring
  have hStart : rotatingCylinderChart c R Ω (lab 0) 0 =
      rotatingClockWorldline c R Ω (lab 0) := by simp [rotatingCylinderChart, rotatingClockWorldline]
  have hReturn : rotatingCylinderChart c R Ω (lab (2 * Real.pi)) (2 * Real.pi) =
      rotatingClockWorldline c R Ω (lab (2 * Real.pi)) := by
    simp only [rotatingCylinderChart, rotatingClockWorldline]
    rw [add_comm (2 * Real.pi) (Ω * lab (2 * Real.pi)), Real.cos_add_two_pi, Real.sin_add_two_pi]
  refine ⟨(AddCircle.coe_eq_zero_iff _).2 ⟨1, one_zsmul _⟩, hStart, hReturn, hLab, ?_⟩
  have hArrival : tPlus - tMinus = 4 * Real.pi * R ^ 2 * Ω / (c ^ 2 - (R * Ω) ^ 2) :=
    (rotating_clock_first_arrivals hc hR hβ).2.2.1
  simp only [rotatingClockProperTime_eq hc, ← mul_sub, hLab, hArrival]
  ring

end

end MathLibrary.MathematicalRelativity
