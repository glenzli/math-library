import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

namespace MathLibrary.GeometricMeasureTheory.SteinerObtuseThree

open WithLp
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

noncomputable def p₁ : Plane := 0
noncomputable def p₂ : Plane := toLp 2 ![1, 0]
noncomputable def p₃ : Plane := toLp 2 ![-1 / 2, Real.sqrt 3 / 2]

/-- The three prescribed Euclidean terminals in the textbook order. -/
noncomputable def points : Fin 3 → Plane := ![p₁, p₂, p₃]

@[simp] theorem points_zero : points 0 = p₁ := rfl
@[simp] theorem points_one : points 1 = p₂ := rfl
@[simp] theorem points_two : points 2 = p₃ := rfl

/-- The exact balanced calibration attached to those three terminals. -/
noncomputable def forces : Fin 3 → Plane := ![-(p₂ + p₃), p₂, p₃]

@[simp] theorem forces_zero : forces 0 = -(p₂ + p₃) := rfl
@[simp] theorem forces_one : forces 1 = p₂ := rfl
@[simp] theorem forces_two : forces 2 = p₃ := rfl

private theorem sqrt_three_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private theorem inner_coordinates (x y : Plane) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  change y 0 * x 0 + y 1 * x 1 = _
  ring

theorem norm_p₂ : ‖p₂‖ = 1 := by
  have h : ‖p₂‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change (1 : ℝ) ^ 2 + 0 ^ 2 = 1
    norm_num
  rw [← Real.sqrt_sq (norm_nonneg p₂), h, Real.sqrt_one]

theorem norm_p₃ : ‖p₃‖ = 1 := by
  have h : ‖p₃‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change (-1 / 2 : ℝ) ^ 2 + (Real.sqrt 3 / 2) ^ 2 = 1
    nlinarith only [sqrt_three_sq]
  rw [← Real.sqrt_sq (norm_nonneg p₃), h, Real.sqrt_one]

theorem inner_p₂_p₃ : ⟪p₂, p₃⟫ = -1 / 2 := by
  rw [inner_coordinates]
  change (1 : ℝ) * (-1 / 2) + 0 * (Real.sqrt 3 / 2) = -1 / 2
  norm_num

/-- The two outgoing edges at the first terminal make the exact angle of 120 degrees. -/
theorem terminal_angle : InnerProductGeometry.angle (p₂ - p₁) (p₃ - p₁) = 2 * Real.pi / 3 := by
  simp only [p₁, sub_zero]
  rw [InnerProductGeometry.angle, norm_p₂, norm_p₃, mul_one, div_one, inner_p₂_p₃,
    show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.arccos_neg, ← Real.cos_pi_div_three,
    Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  ring

theorem norm_p₂_add_p₃ : ‖p₂ + p₃‖ = 1 := by
  have h : ‖p₂ + p₃‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change ((1 : ℝ) + (-1 / 2)) ^ 2 + (0 + Real.sqrt 3 / 2) ^ 2 = 1
    nlinarith only [sqrt_three_sq]
  rw [← Real.sqrt_sq (norm_nonneg (p₂ + p₃)), h, Real.sqrt_one]

theorem forces_unit (i : Fin 3) : ‖forces i‖ = 1 := by
  fin_cases i
  · change ‖-(p₂ + p₃)‖ = 1
    rw [norm_neg, norm_p₂_add_p₃]
  · exact norm_p₂
  · exact norm_p₃

theorem forces_balance : ∑ i, forces i = 0 := by
  rw [Fin.sum_univ_three, forces_zero, forces_one, forces_two]
  abel

/-- Among a finite set of three indices and its complement, one has at most one
index. Thus balanced vectors of norm at most one satisfy every cut constraint. -/
theorem three_balanced_cut_bound {E : Type*} [NormedAddCommGroup E] (f : Fin 3 → E)
    (hNorm : ∀ i, ‖f i‖ ≤ 1) (hSum : ∑ i, f i = 0) (I : Finset (Fin 3)) :
    ‖∑ i ∈ I, f i‖ ≤ 1 := by
  have hBound (S : Finset (Fin 3)) : ‖∑ i ∈ S, f i‖ ≤ (S.card : ℝ) := calc
    _ ≤ ∑ i ∈ S, ‖f i‖ := norm_sum_le S f
    _ ≤ ∑ _ ∈ S, (1 : ℝ) := Finset.sum_le_sum fun i _ => hNorm i
    _ = _ := by simp
  by_cases hI : I.card ≤ 1
  · exact (hBound I).trans (by exact_mod_cast hI)
  · have hC : Iᶜ.card ≤ 1 := by
      rw [Finset.card_compl, Fintype.card_fin]
      omega
    have hNeg : ∑ i ∈ I, f i = -(∑ i ∈ Iᶜ, f i) := by
      rw [eq_neg_iff_add_eq_zero, add_comm, Finset.sum_compl_add_sum]
      exact hSum
    rw [hNeg, norm_neg]
    exact (hBound Iᶜ).trans (by exact_mod_cast hC)

theorem forces_cut_bound (I : Finset (Fin 3)) : ‖∑ i ∈ I, forces i‖ ≤ 1 :=
  three_balanced_cut_bound forces (fun i => (forces_unit i).le) forces_balance I

/-- The exact balanced calibration gives endpoint payoff two.

Math Workspace anchor: h-0f62adee7a419e28
-/
theorem calibration_value : ∑ i : Fin 3, ⟪forces i, points i⟫ = 2 := by
  rw [Fin.sum_univ_three, forces_zero, forces_one, forces_two, points_zero, points_one, points_two,
    p₁, inner_zero_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_p₂, norm_p₃]
  norm_num

end MathLibrary.GeometricMeasureTheory.SteinerObtuseThree
