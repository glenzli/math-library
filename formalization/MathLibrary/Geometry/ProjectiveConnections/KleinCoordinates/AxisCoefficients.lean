import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Metric and Christoffel coefficients along the Klein coordinate axis

The Klein formulas for the metric and the connection are the coordinate data
for this calculation. The two coordinate directions of the textbook are
represented by zero and one in the type of two indices.
-/

namespace MathLibrary.Geometry.ProjectiveConnections.KleinCoordinates.AxisCoefficients

noncomputable section

abbrev Index := Fin 2
abbrev Vector := Index → ℝ

def coordinate_dot (x y : Vector) : ℝ := x 0 * y 0 + x 1 * y 1

def klein_rho (x : Vector) : ℝ := 1 - coordinate_dot x x

abbrev DiskPoint := {x : Vector // 0 < klein_rho x}

def kronecker (k i : Index) : ℝ := if k = i then 1 else 0

def coordinate_basis (i : Index) : Vector := fun k => kronecker k i

theorem coordinate_dot_basis (x : Vector) (i : Index) :
    coordinate_dot x (coordinate_basis i) = x i := by
  fin_cases i <;> norm_num [coordinate_dot, coordinate_basis, kronecker]

def klein_metric (x : DiskPoint) (u v : Vector) : ℝ :=
  coordinate_dot u v / klein_rho x.val +
    (coordinate_dot x.val u * coordinate_dot x.val v) / klein_rho x.val ^ 2

def klein_metric_entries (x : DiskPoint) : Matrix Index Index ℝ :=
  fun i j => klein_metric x (coordinate_basis i) (coordinate_basis j)

def klein_beta (x : DiskPoint) (u : Vector) : ℝ :=
  coordinate_dot x.val u / klein_rho x.val

def klein_christoffel (x : DiskPoint) (k i j : Index) : ℝ :=
  klein_beta x (coordinate_basis i) * kronecker k j +
    klein_beta x (coordinate_basis j) * kronecker k i

def axis_vector (b : ℝ) : Vector := fun i => if i = 0 then b else 0

theorem klein_rho_axis_vector (b : ℝ) : klein_rho (axis_vector b) = 1 - b ^ 2 := by
  norm_num [klein_rho, coordinate_dot, axis_vector, pow_two]

theorem axis_denominator_pos {b : ℝ} (hb : |b| < 1) : 0 < 1 - b ^ 2 :=
  sub_pos.mpr ((sq_lt_one_iff_abs_lt_one b).mpr hb)

def axis_point (b : ℝ) (hb : |b| < 1) : DiskPoint :=
  ⟨axis_vector b, by rw [klein_rho_axis_vector]; exact axis_denominator_pos hb⟩

theorem klein_rho_axis_point (b : ℝ) (hb : |b| < 1) :
    klein_rho (axis_point b hb).val = 1 - b ^ 2 :=
  klein_rho_axis_vector b

/--
Math Workspace anchor: #h-cd7ce40f85c977a8

At the axis point, the metric matrix is diagonal, with the inverse square of
rho in the first direction and its inverse in the second direction.
-/
theorem klein_metric_entries_on_axis (b : ℝ) (hb : |b| < 1) :
    klein_metric_entries (axis_point b hb) =
      Matrix.diagonal (fun i => if i = 0 then ((1 - b ^ 2) ^ 2)⁻¹ else (1 - b ^ 2)⁻¹) := by
  apply Matrix.ext
  intro i j
  simp only [klein_metric_entries, klein_metric, coordinate_dot_basis, klein_rho_axis_point,
    Matrix.diagonal_apply]
  fin_cases i <;> fin_cases j <;> norm_num [coordinate_basis, kronecker, axis_point, axis_vector, one_div]
  field_simp [(axis_denominator_pos hb).ne']
  ring

theorem klein_beta_on_axis (b : ℝ) (hb : |b| < 1) (i : Index) :
    klein_beta (axis_point b hb) (coordinate_basis i) =
      if i = 0 then b / (1 - b ^ 2) else 0 := by
  simp only [klein_beta, coordinate_dot_basis, klein_rho_axis_point]
  by_cases h : i = 0 <;> simp [axis_point, axis_vector, h]

/--
Math Workspace anchor: #h-cd7ce40f85c977a8

The full table of the eight Christoffel coefficients at the axis point.
The arguments are the output index, followed by the two input indices.
-/
theorem klein_christoffel_on_axis (b : ℝ) (hb : |b| < 1) (k i j : Index) :
    klein_christoffel (axis_point b hb) k i j =
      if k = 0 ∧ i = 0 ∧ j = 0 then 2 * b / (1 - b ^ 2)
      else if k = 1 ∧ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) then b / (1 - b ^ 2)
      else 0 := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    norm_num [klein_christoffel, klein_beta_on_axis, kronecker, two_mul, ← add_div]

/--
Math Workspace anchor: #h-cd7ce40f85c977a8

A coefficient is nonzero exactly for the three listed index triples and a
nonzero axial coordinate.
-/
theorem klein_christoffel_on_axis_ne_zero_iff (b : ℝ) (hb : |b| < 1) (k i j : Index) :
    klein_christoffel (axis_point b hb) k i j ≠ 0 ↔
      b ≠ 0 ∧ ((k = 0 ∧ i = 0 ∧ j = 0) ∨
        (k = 1 ∧ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)))) := by
  have denominator_ne_zero := (axis_denominator_pos hb).ne'
  rw [klein_christoffel_on_axis]
  by_cases hFirst : k = 0 ∧ i = 0 ∧ j = 0
  · simp [hFirst, denominator_ne_zero]
  · by_cases hMixed : k = 1 ∧ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) <;>
      simp [hFirst, hMixed, denominator_ne_zero]

/--
Math Workspace anchor: #h-cd7ce40f85c977a8

The three candidate values also vanish when the axial coordinate is zero.
-/
theorem klein_christoffel_at_origin (hb : |(0 : ℝ)| < 1) (k i j : Index) :
    klein_christoffel (axis_point 0 hb) k i j = 0 := by
  simp [klein_christoffel_on_axis]

end

end MathLibrary.Geometry.ProjectiveConnections.KleinCoordinates.AxisCoefficients
