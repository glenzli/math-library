import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The real Minkowski plane with signature `(+,-)` -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

/-- The real coordinate plane with the time coordinate first.
Math Workspace anchor: h-b56c8272bc809b26 -/
abbrev MinkowskiPlane := ℝ × ℝ

/-- The Minkowski bilinear form, with positive time and negative space.
Math Workspace anchor: h-b56c8272bc809b26 -/
def pairing : LinearMap.BilinForm ℝ MinkowskiPlane :=
  LinearMap.mk₂ ℝ (fun u v => u.1 * v.1 - u.2 * v.2)
    (by intros; simp only [Prod.fst_add, Prod.snd_add]; ring)
    (by intros; simp [Prod.smul_def, smul_eq_mul]; ring)
    (by intros; simp only [Prod.fst_add, Prod.snd_add]; ring)
    (by intros; simp [Prod.smul_def, smul_eq_mul]; ring)

/-- Coordinate formula for the Minkowski pairing.
Math Workspace anchor: h-b56c8272bc809b26 -/
theorem pairing_apply (u v : MinkowskiPlane) :
    pairing u v = u.1 * v.1 - u.2 * v.2 := rfl

/-- The quadratic form obtained by evaluating the pairing on the diagonal.
Math Workspace anchor: h-b56c8272bc809b26 -/
def quadraticForm : QuadraticForm ℝ MinkowskiPlane :=
  pairing.toQuadraticMap

/-- The signed difference of the two squared coordinates.
Math Workspace anchor: h-b56c8272bc809b26 -/
theorem quadraticForm_apply (v : MinkowskiPlane) :
    quadraticForm v = v.1 ^ 2 - v.2 ^ 2 := by
  change v.1 * v.1 - v.2 * v.2 = _
  simp only [pow_two]

/-- The signed squared interval between two events.
Math Workspace anchor: h-b56c8272bc809b26 -/
def interval (P Q : MinkowskiPlane) : ℝ :=
  quadraticForm (Q - P)

/-- The coordinate pairing is symmetric as a real bilinear form.
Math Workspace anchor: h-a21739e80a4e15a8 -/
theorem pairing_isSymm : pairing.IsSymm := by
  refine ⟨fun u v => ?_⟩
  simp only [pairing_apply]
  ring

/-- The time axis gives a positive value, and the space axis a negative value.
Math Workspace anchor: h-a21739e80a4e15a8 -/
theorem quadraticForm_on_axes :
    quadraticForm (1, 0) = 1 ∧ quadraticForm (0, 1) = -1 := by
  norm_num [quadraticForm_apply]

/-- Positive squared interval with the zero vector excluded.
Math Workspace anchor: h-17fd0bb367bce92e -/
def IsTimelike (v : MinkowskiPlane) : Prop :=
  v ≠ 0 ∧ 0 < quadraticForm v

/-- Negative squared interval with the zero vector excluded.
Math Workspace anchor: h-17fd0bb367bce92e -/
def IsSpacelike (v : MinkowskiPlane) : Prop :=
  v ≠ 0 ∧ quadraticForm v < 0

/-- Zero squared interval with the zero vector excluded.
Math Workspace anchor: h-17fd0bb367bce92e -/
def IsLightlike (v : MinkowskiPlane) : Prop :=
  v ≠ 0 ∧ quadraticForm v = 0

/-- The invertible coordinate change `(t,x) ↦ (t+x,t-x)`.
Math Workspace anchor: h-17fd0bb367bce92e -/
def nullCoordinates : MinkowskiPlane ≃ₗ[ℝ] ℝ × ℝ where
  toFun v := (v.1 + v.2, v.1 - v.2)
  invFun w := ((w.1 + w.2) / 2, (w.1 - w.2) / 2)
  left_inv v := by
    ext <;> dsimp <;> ring
  right_inv w := by
    ext <;> dsimp <;> ring
  map_add' u v := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' a v := by
    ext <;> simp [Prod.smul_def, smul_eq_mul] <;> ring

/-- The three causal types can be read from the absolute values of the coordinates.
Math Workspace anchor: h-bc65d158f4f25e4d -/
theorem causal_types_iff (v : MinkowskiPlane) (hv : v ≠ 0) :
    (IsTimelike v ↔ |v.2| < |v.1|) ∧
    (IsSpacelike v ↔ |v.1| < |v.2|) ∧
    (IsLightlike v ↔ |v.1| = |v.2|) := by
  simp [IsTimelike, IsSpacelike, IsLightlike, hv, quadraticForm_apply,
    sub_eq_zero, sq_lt_sq, sq_eq_sq_iff_abs_eq_abs]

/-- The product of the two null coordinates is the squared interval from the origin.
Math Workspace anchor: h-bc65d158f4f25e4d -/
theorem quadraticForm_eq_null_product (v : MinkowskiPlane) :
    quadraticForm v = (nullCoordinates v).1 * (nullCoordinates v).2 := by
  rw [quadraticForm_apply]
  change v.1 ^ 2 - v.2 ^ 2 = (v.1 + v.2) * (v.1 - v.2)
  ring

/-- The quadratic form vanishes on exactly the two null lines, including their intersection.
Math Workspace anchor: h-bc65d158f4f25e4d -/
theorem quadraticForm_eq_zero_iff (v : MinkowskiPlane) :
    quadraticForm v = 0 ↔ v.2 = v.1 ∨ v.2 = -v.1 := by
  rw [quadraticForm_eq_null_product]
  change (v.1 + v.2) * (v.1 - v.2) = 0 ↔ _
  rw [mul_eq_zero]
  constructor
  · rintro (h | h)
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  · rintro (h | h)
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)

/-- The three signed intervals and the causal types of their difference vectors.
Math Workspace anchor: h-08bb0d744098b6fb -/
theorem three_intervals_from_one_event :
    let P : MinkowskiPlane := (1, -1)
    let Q : MinkowskiPlane := (4, 0)
    let R : MinkowskiPlane := (2, 2)
    let S : MinkowskiPlane := (2, 0)
    (Q - P = (3, 1) ∧ interval P Q = 8 ∧ IsTimelike (Q - P)) ∧
    (R - P = (1, 3) ∧ interval P R = -8 ∧ IsSpacelike (R - P)) ∧
    (S - P = (1, 1) ∧ interval P S = 0 ∧ IsLightlike (S - P)) := by
  norm_num [interval, IsTimelike, IsSpacelike, IsLightlike, quadraticForm_apply,
    Prod.mk_sub_mk, Prod.mk_eq_zero]

/-- The interval to the given parameterized point and the four exact parameter cases.
Math Workspace anchor: h-306f5b505fd02109 -/
theorem shifted_point_classification (a : ℝ) :
    let P : MinkowskiPlane := (1, 2)
    let Q : MinkowskiPlane := (1 + a, 2 + a * (a - 2))
    Q - P = (a, a * (a - 2)) ∧
    interval P Q = a ^ 2 * ((a - 1) * (3 - a)) ∧
    (IsTimelike (Q - P) ↔ 1 < a ∧ a < 3) ∧
    (IsSpacelike (Q - P) ↔ (a < 1 ∧ a ≠ 0) ∨ 3 < a) ∧
    (IsLightlike (Q - P) ↔ a = 1 ∨ a = 3) ∧
    (Q - P = 0 ↔ a = 0) := by
  dsimp only
  have hd : ((1 + a, 2 + a * (a - 2)) : MinkowskiPlane) - (1, 2) = (a, a * (a - 2)) := by
    ext <;> dsimp <;> ring
  have hz : ((a, a * (a - 2)) : MinkowskiPlane) = 0 ↔ a = 0 := by
    constructor
    · exact congrArg Prod.fst
    · rintro rfl
      simp
  have hq : quadraticForm (a, a * (a - 2)) = a ^ 2 * ((a - 1) * (3 - a)) := by
    rw [quadraticForm_apply]
    dsimp
    ring
  have hpositive : 0 < (a - 1) * (3 - a) ↔ 1 < a ∧ a < 3 := by
    simp only [mul_pos_iff, sub_pos, sub_neg]
    constructor
    · rintro (h | ⟨h, k⟩)
      · exact h
      · exfalso
        linarith
    · exact Or.inl
  have hnegative : (a - 1) * (3 - a) < 0 ↔ a < 1 ∨ 3 < a := by
    simp only [mul_neg_iff, sub_pos, sub_neg]
    constructor
    · rintro (⟨_, h⟩ | ⟨h, _⟩)
      · exact Or.inr h
      · exact Or.inl h
    · rintro (h | h)
      · exact Or.inr ⟨h, by linarith⟩
      · exact Or.inl ⟨by linarith, h⟩
  have hlight : (a - 1) * (3 - a) = 0 ↔ a = 1 ∨ a = 3 := by
    rw [mul_eq_zero, sub_eq_zero, sub_eq_zero, eq_comm (a := (3 : ℝ)) (b := a)]
  simp only [interval, hd, hq, hz, true_and, and_true, IsTimelike, IsSpacelike, IsLightlike,
    ne_eq]
  by_cases ha : a = 0
  · subst a
    norm_num
  · have hsquare : 0 < a ^ 2 := sq_pos_of_ne_zero ha
    have hnonzero : a ^ 2 ≠ 0 := hsquare.ne'
    have hsign : a ^ 2 * ((a - 1) * (3 - a)) < 0 ↔ (a - 1) * (3 - a) < 0 := by
      simpa only [mul_zero] using mul_lt_mul_iff_right₀ (c := 0) hsquare
    simp only [ha, not_false_eq_true, true_and, mul_pos_iff_of_pos_left hsquare,
      hsign, hpositive, hnegative, mul_eq_zero, hnonzero,
      false_or, hlight, and_true, iff_self]

end

end MathLibrary.MathematicalRelativity
