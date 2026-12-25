import Mathlib.Data.Matrix.Reflection
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Determinants, signed area, and signed volume

The Euclidean geometry uses projections and volume measure. The concrete
determinant computations retain the specified row operations.
-/

set_option autoImplicit false

namespace MathLibrary.LinearAlgebra.DeterminantExamples

open Matrix MeasureTheory WithLp
open scoped RealInnerProductSpace

local notation "Euc" n => EuclideanSpace ℝ (Fin n)

/-- Lebesgue volume of the parallelepiped spanned by the columns of a real matrix,
using the Euclidean orthonormal coordinate basis. -/
theorem volume_column_parallelepiped {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    volume (parallelepiped (fun j => toLp 2 (Aᵀ j) : Fin n → Euc n)) =
      ENNReal.ofReal |A.det| := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let cols : Fin n → Euc n := fun j => toLp 2 (Aᵀ j)
  have hcols : b.toBasis.toMatrix cols = A := by
    ext i j
    rfl
  have hμ := MeasureTheory.Measure.addHaar_parallelepiped b.toBasis cols
  rw [b.addHaar_eq_volume, Module.Basis.det_apply, hcols] at hμ
  exact hμ

private theorem real_inner_coords {n : ℕ} (u v : Euc n) :
    ⟪u, v⟫ = ofLp u ⬝ᵥ ofLp v := by
  change ofLp v ⬝ᵥ star (ofLp u) = ofLp u ⬝ᵥ ofLp v
  rw [star_trivial, dotProduct_comm]

/-- Counterclockwise quarter-turn of a vector in the standard coordinate plane. -/
private noncomputable def left_normal (u : Euc 2) : Euc 2 :=
  toLp 2 ![-u 1, u 0]

private theorem left_normal_perpendicular (u : Euc 2) : ⟪u, left_normal u⟫ = 0 := by
  rw [real_inner_coords, vec2_dotProduct]
  change u 0 * (-u 1) + u 1 * u 0 = 0
  ring

private theorem left_normal_norm (u : Euc 2) : ‖left_normal u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq (left_normal u), ← real_inner_self_eq_norm_sq u]
  rw [real_inner_coords, real_inner_coords, vec2_dotProduct, vec2_dotProduct]
  change (-u 1) * (-u 1) + u 0 * u 0 = u 0 * u 0 + u 1 * u 1
  ring

/-- 「二维有向面积」. Base length times signed height in the left-normal direction.
If the base vanishes, the resulting area is zero. -/
noncomputable def signed_area (u v : Euc 2) : ℝ :=
  ‖u‖ * (⟪v, left_normal u⟫ / ‖u‖)

theorem signed_area_coords (u v : Euc 2) :
    signed_area u v = u 0 * v 1 - u 1 * v 0 := by
  by_cases hu : u = 0
  · subst u
    simp [signed_area]
  · rw [signed_area, mul_comm, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hu)]
    rw [real_inner_coords, vec2_dotProduct]
    change v 0 * (-u 1) + v 1 * u 0 = u 0 * v 1 - u 1 * v 0
    ring

theorem signed_area_det (A : Matrix (Fin 2) (Fin 2) ℝ) :
    signed_area (toLp 2 (Aᵀ 0)) (toLp 2 (Aᵀ 1)) = A.det := by
  simp [signed_area_coords, Matrix.det_fin_two, mul_comm]

/-- The absolute signed area is the actual planar Lebesgue measure. -/
theorem volume_parallelogram (u v : Euc 2) :
    (volume (parallelepiped ![u, v])).toReal = |signed_area u v| := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := (Matrix.of ![ofLp u, ofLp v])ᵀ
  have hcols : (fun j => toLp 2 (Aᵀ j) : Fin 2 → Euc 2) = ![u, v] := by
    funext j
    fin_cases j <;> rfl
  have hd := signed_area_det A
  have ha := volume_column_parallelepiped A
  rw [hcols] at ha
  have hu := congrFun hcols (0 : Fin 2)
  have hv := congrFun hcols (1 : Fin 2)
  change toLp 2 (Aᵀ 0) = u at hu
  change toLp 2 (Aᵀ 1) = v at hv
  rw [hu, hv] at hd
  rw [ha, ENNReal.toReal_ofReal (abs_nonneg _), hd]

/-- The area magnitude uses the Lebesgue area, and the sign is the side of the
directed base as measured by the perpendicular left normal. -/
theorem signed_area_geometry (u v : Euc 2) :
    |signed_area u v| = (volume (parallelepiped ![u, v])).toReal ∧
      ⟪u, left_normal u⟫ = 0 ∧ ‖left_normal u‖ = ‖u‖ ∧
      (0 < signed_area u v ↔ 0 < ⟪v, left_normal u⟫) ∧
      (signed_area u v < 0 ↔ ⟪v, left_normal u⟫ < 0) := by
  refine ⟨(volume_parallelogram u v).symm, left_normal_perpendicular u, left_normal_norm u,
    ?_, ?_⟩
  all_goals
    by_cases hu : u = 0
    · subst u
      simp [signed_area, left_normal, real_inner_coords]
    · rw [signed_area, mul_comm, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hu)]

/-- The ordinary area of the base is the base length times the norm of the
perpendicular component of the other base edge. -/
noncomputable def base_area (u v : Euc 3) : ℝ :=
  ‖u‖ * ‖v - (⟪u, v⟫ / ‖u‖ ^ 2) • u‖

private noncomputable def base_normal (u v : Euc 3) : Euc 3 :=
  toLp 2 (ofLp u ⨯₃ ofLp v)

theorem base_normal_geometry (u v : Euc 3) :
    ⟪u, base_normal u v⟫ = 0 ∧ ⟪v, base_normal u v⟫ = 0 ∧
      ‖base_normal u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [base_normal, real_inner_coords]
  · simp [base_normal, real_inner_coords]
  · rw [← real_inner_self_eq_norm_sq (base_normal u v), ← real_inner_self_eq_norm_sq u,
      ← real_inner_self_eq_norm_sq v, real_inner_coords, real_inner_coords, real_inner_coords,
      real_inner_coords]
    change (ofLp u ⨯₃ ofLp v) ⬝ᵥ (ofLp u ⨯₃ ofLp v) =
      (ofLp u ⬝ᵥ ofLp u) * (ofLp v ⬝ᵥ ofLp v) - (ofLp u ⬝ᵥ ofLp v) ^ 2
    rw [cross_dot_cross, dotProduct_comm (ofLp v) (ofLp u), sq]

theorem base_normal_norm (u v : Euc 3) : ‖base_normal u v‖ = base_area u v := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by unfold base_area; positivity)).mp
  rw [(base_normal_geometry u v).2.2, base_area, mul_pow]
  by_cases hu : u = 0
  · subst u
    simp
  · rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm v u, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp [norm_ne_zero_iff.mpr hu]
    ring

/-- 「三维有向体积」. Multiply the base area by the signed height along the
cross product. A zero cross product gives zero volume. -/
noncomputable def signed_volume (u v w : Euc 3) : ℝ :=
  base_area u v * (⟪w, base_normal u v⟫ / ‖base_normal u v‖)

theorem signed_volume_dot_normal (u v w : Euc 3) :
    signed_volume u v w = ⟪w, base_normal u v⟫ := by
  rw [signed_volume, ← base_normal_norm]
  by_cases h : base_normal u v = 0
  · simp [h]
  · rw [mul_comm, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h)]

/-- First equality of 「行列式与三维体积」 in standard Euclidean coordinates. -/
theorem signed_volume_det (A : Matrix (Fin 3) (Fin 3) ℝ) :
    signed_volume (toLp 2 (Aᵀ 0)) (toLp 2 (Aᵀ 1)) (toLp 2 (Aᵀ 2)) = A.det := by
  rw [signed_volume_dot_normal]
  change ⟪(toLp 2 (Aᵀ 2) : Euc 3), base_normal (toLp 2 (Aᵀ 0)) (toLp 2 (Aᵀ 1))⟫ = _
  have hrow : (![Aᵀ 0, Aᵀ 1, Aᵀ 2] : Matrix (Fin 3) (Fin 3) ℝ) = Aᵀ := by
    ext i j
    fin_cases i <;> rfl
  simp only [base_normal, real_inner_coords]
  rw [triple_product_permutation, triple_product_eq_det, hrow, Matrix.det_transpose]

/-- The ordinary Euclidean volumes from 「行列式与三维体积」, including the singular case. -/
theorem volume_columns_three (A : Matrix (Fin 3) (Fin 3) ℝ) :
    let body := parallelepiped (fun j => toLp 2 (Aᵀ j) : Fin 3 → Euc 3)
    (volume body).toReal =
        |signed_volume (toLp 2 (Aᵀ 0)) (toLp 2 (Aᵀ 1)) (toLp 2 (Aᵀ 2))| ∧
      ((volume body).toReal = 0 ↔ ¬ IsUnit A) := by
  intro body
  have hμ := volume_column_parallelepiped A
  change volume body = _ at hμ
  rw [hμ, ENNReal.toReal_ofReal (abs_nonneg _), signed_volume_det]
  simp [Matrix.isUnit_iff_isUnit_det]

section Examples

/-- 「对换与压扁」. The signed areas are 3, −3, and 0. The corresponding
ordinary areas are 3, 3, and 0. -/
theorem swap_and_collapse_areas :
    let u : Euc 2 := toLp 2 ![2, 1]
    let v : Euc 2 := toLp 2 ![1, 2]
    signed_area u v = 3 ∧ signed_area v u = -3 ∧ signed_area u ((2 : ℝ) • u) = 0 ∧
      (volume (parallelepiped ![u, v])).toReal = 3 ∧
      (volume (parallelepiped ![v, u])).toReal = 3 ∧
      (volume (parallelepiped ![u, (2 : ℝ) • u])).toReal = 0 := by
  intro u v
  simp only [volume_parallelogram, signed_area_coords]
  norm_num [u, v, smul_eq_mul]

private def area_parameter_matrix (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, t; 2, 3]

/-- The signed and ordinary areas of the specified parameter family (ch04-ex01). -/
theorem area_parameter_formula (t : ℝ) :
    let u : Euc 2 := toLp 2 ![1, 2]
    let v : Euc 2 := toLp 2 ![t, 3]
    signed_area u v = 3 - 2 * t ∧ (volume (parallelepiped ![u, v])).toReal = |3 - 2 * t| := by
  intro u v
  rw [volume_parallelogram, signed_area_coords]
  norm_num [u, v, mul_comm]

/-- Ordinary area 5 occurs exactly at −1 and 4, with the indicated signs
(ch04-ex01, ch04-ex01-answer). -/
theorem area_parameter_five (t : ℝ) :
    let u : Euc 2 := toLp 2 ![1, 2]
    let v : Euc 2 := toLp 2 ![t, 3]
    ((volume (parallelepiped ![u, v])).toReal = 5 ↔ t = -1 ∨ t = 4) ∧
      (t = -1 → signed_area u v = 5) ∧ (t = 4 → signed_area u v = -5) := by
  intro u v
  obtain ⟨h, ha⟩ := area_parameter_formula t
  change signed_area u v = _ at h
  change (volume (parallelepiped ![u, v])).toReal = _ at ha
  rw [ha, h]
  refine ⟨?_, fun ht => by rw [ht]; norm_num, fun ht => by rw [ht]; norm_num⟩
  rw [abs_eq (by norm_num : (0 : ℝ) ≤ 5)]
  constructor
  · rintro (hn | hp)
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (hn | hp)
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)

/-- Singularity occurs exactly at 3/2, with the stated nonzero kernel vector
(ch04-ex01, ch04-ex01-answer). -/
theorem area_parameter_singular (t : ℝ) :
    (¬ IsUnit (area_parameter_matrix t) ↔ t = 3 / 2) ∧
      (( ![-3, 2] : Fin 2 → ℝ) ≠ 0 ∧ area_parameter_matrix (3 / 2) *ᵥ ![-3, 2] = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_ne_iff]
    simp only [area_parameter_matrix, Matrix.det_fin_two_of]
    constructor <;> intro h <;> linarith
  · intro h
    have h₀ := congrFun h (0 : Fin 2)
    norm_num at h₀
  · funext i
    fin_cases i <;>
      norm_num [area_parameter_matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

private def parameter_matrix (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1, 2; 1, 1, 0; 2, 3, t]

private def parameter_swapped (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 1, 0; 0, 1, 2; 2, 3, t]

private def parameter_first_addition (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 1, 0; 0, 1, 2; 0, 1, t]

private def parameter_upper_triangle (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 1, 0; 0, 1, 2; 0, 0, t - 2]

/-- The prescribed swap and the two additions in the parameter exercise
(ch04-ex02, ch04-ex02-answer). -/
theorem parameter_row_trace (t : ℝ) :
    (parameter_matrix t).submatrix (Equiv.swap 0 1) id = parameter_swapped t ∧
      (parameter_swapped t).updateRow 2
          (parameter_swapped t 2 + (-2 : ℝ) • parameter_swapped t 0) =
        parameter_first_addition t ∧
      (parameter_first_addition t).updateRow 2
          (parameter_first_addition t 2 + (-1 : ℝ) • parameter_first_addition t 1) =
        parameter_upper_triangle t := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [parameter_matrix, parameter_swapped, parameter_first_addition,
      parameter_upper_triangle, Matrix.submatrix_apply, Matrix.updateRow_apply,
      Equiv.swap_apply_def, Fin.ext_iff, smul_eq_mul, Matrix.cons_val_two]
  all_goals ring

theorem parameter_determinant (t : ℝ) : (parameter_matrix t).det = 2 - t := by
  obtain ⟨hs, h₁, h₂⟩ := parameter_row_trace t
  have ds := Matrix.det_permute (Equiv.swap 0 1) (parameter_matrix t)
  rw [hs, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)] at ds
  have d₁ := Matrix.det_updateRow_add_smul_self (parameter_swapped t)
    (by decide : (2 : Fin 3) ≠ 0) (-2)
  have d₂ := Matrix.det_updateRow_add_smul_self (parameter_first_addition t)
    (by decide : (2 : Fin 3) ≠ 1) (-1)
  rw [h₁] at d₁
  rw [h₂] at d₂
  have ht : (parameter_upper_triangle t).BlockTriangular id := by
    intro i j h
    change j.val < i.val at h
    fin_cases i <;> fin_cases j <;> norm_num at h
    all_goals norm_num [parameter_upper_triangle, Matrix.cons_val_two]
  rw [← d₁, ← d₂, Matrix.det_of_upperTriangular ht] at ds
  norm_num [parameter_upper_triangle, Fin.prod_univ_succ] at ds
  linarith

/-- Invertibility covers the full parameter range, including the singular value 2
(ch04-ex02-answer). -/
theorem parameter_matrix_invertible (t : ℝ) : IsUnit (parameter_matrix t) ↔ t ≠ 2 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, parameter_determinant]
  exact not_congr (sub_eq_zero.trans eq_comm)

/-- At t = 5 the signed volume is −3 and the measured ordinary volume is 3
(ch04-ex02, ch04-ex02-answer). -/
theorem parameter_volumes_at_five :
    let A := parameter_matrix 5
    signed_volume (toLp 2 (Aᵀ 0)) (toLp 2 (Aᵀ 1)) (toLp 2 (Aᵀ 2)) = -3 ∧
      (volume (parallelepiped (fun j => toLp 2 (Aᵀ j) : Fin 3 → Euc 3))).toReal = 3 := by
  intro A
  rw [signed_volume_det, volume_column_parallelepiped, ENNReal.toReal_ofReal (abs_nonneg _)]
  norm_num [A, parameter_determinant]

private def volume_example : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 2, 1; 1, 3, 0; 0, 1, -3]

private def volume_example_first : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 2, 1; 0, 1, -1; 0, 1, -3]

private def volume_example_upper_triangle : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 2, 1; 0, 1, -1; 0, 0, -2]

/-- The two row additions in 「负体积与零体积」. The second uses the updated row. -/
theorem volume_example_row_trace :
    volume_example.updateRow 1 (volume_example 1 + (-1 : ℝ) • volume_example 0) =
        volume_example_first ∧
      volume_example_first.updateRow 2
          (volume_example_first 2 + (-1 : ℝ) • volume_example_first 1) =
        volume_example_upper_triangle := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [volume_example, volume_example_first, volume_example_upper_triangle,
      Matrix.updateRow_apply, Fin.ext_iff, smul_eq_mul, Matrix.cons_val_two]

theorem volume_example_determinant : volume_example.det = -2 := by
  have d₁ := Matrix.det_updateRow_add_smul_self volume_example
    (by decide : (1 : Fin 3) ≠ 0) (-1)
  have d₂ := Matrix.det_updateRow_add_smul_self volume_example_first
    (by decide : (2 : Fin 3) ≠ 1) (-1)
  rw [volume_example_row_trace.1] at d₁
  rw [volume_example_row_trace.2] at d₂
  rw [← d₁, ← d₂]
  have ht : volume_example_upper_triangle.BlockTriangular id := by
    intro i j h
    change j.val < i.val at h
    fin_cases i <;> fin_cases j <;> norm_num at h
    all_goals norm_num [volume_example_upper_triangle, Matrix.cons_val_two]
  rw [Matrix.det_of_upperTriangular ht]
  norm_num [volume_example_upper_triangle, Fin.prod_univ_succ]

/-- 「负体积与零体积」 with the given third column. -/
theorem volume_example_original :
    signed_volume (toLp 2 (volume_exampleᵀ 0)) (toLp 2 (volume_exampleᵀ 1))
        (toLp 2 (volume_exampleᵀ 2)) = -2 ∧
      (volume (parallelepiped (fun j => toLp 2 (volume_exampleᵀ j) : Fin 3 → Euc 3))).toReal = 2 ∧
      IsUnit volume_example := by
  rw [signed_volume_det, volume_column_parallelepiped, ENNReal.toReal_ofReal (abs_nonneg _),
    Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, volume_example_determinant]
  norm_num

/-- 「负体积与零体积」 after replacing the third column by the sum of the first two. -/
theorem volume_example_replaced_column :
    let A := volume_example.updateCol 2 (volume_exampleᵀ 0 + volume_exampleᵀ 1)
    signed_volume (toLp 2 (Aᵀ 0)) (toLp 2 (Aᵀ 1)) (toLp 2 (Aᵀ 2)) = 0 ∧
      (volume (parallelepiped (fun j => toLp 2 (Aᵀ j) : Fin 3 → Euc 3))).toReal = 0 ∧
      ¬ IsUnit A := by
  intro A
  have hA : A = !![1, 2, 3; 1, 3, 4; 0, 1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, volume_example, Matrix.updateCol_apply, Fin.ext_iff, Matrix.cons_val_two]
  rw [signed_volume_det, volume_column_parallelepiped, ENNReal.toReal_ofReal (abs_nonneg _),
    Matrix.isUnit_iff_isUnit_det, hA]
  norm_num [Matrix.det_fin_three, Matrix.cons_val_two]

private theorem update_first_row (a b c : Fin 2 → ℝ) :
    (Matrix.of ![a, b]).updateRow 0 c = Matrix.of ![c, b] := by
  ext i j
  fin_cases i <;> simp [Matrix.updateRow_apply]

private theorem update_second_row (a b c : Fin 2 → ℝ) :
    (Matrix.of ![a, b]).updateRow 1 c = Matrix.of ![a, c] := by
  ext i j
  fin_cases i <;> simp [Matrix.updateRow_apply]

/-- Expanding first in row one and then in row two gives the four prescribed terms
(ch04-ex03, ch04-ex03-answer). -/
theorem determinant_two_row_sum (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    (A + B).det = A.det + (Matrix.of ![A 0, B 1]).det +
      (Matrix.of ![B 0, A 1]).det + B.det := by
  have hrows (a : Fin 2 → ℝ) :
      (Matrix.of ![a, A 1 + B 1]).det =
        (Matrix.of ![a, A 1]).det + (Matrix.of ![a, B 1]).det := by
    simpa only [update_second_row] using
      Matrix.det_updateRow_add (Matrix.of ![a, A 1]) 1 (A 1) (B 1)
  have hfirst :
      (Matrix.of ![A 0 + B 0, A 1 + B 1]).det =
        (Matrix.of ![A 0, A 1 + B 1]).det + (Matrix.of ![B 0, A 1 + B 1]).det := by
    simpa only [update_first_row] using
      Matrix.det_updateRow_add (Matrix.of ![A 0, A 1 + B 1]) 0 (A 0) (B 0)
  have hA : Matrix.of ![A 0, A 1] = A := by
    ext i j
    fin_cases i <;> rfl
  have hB : Matrix.of ![B 0, B 1] = B := by
    ext i j
    fin_cases i <;> rfl
  have hAB : Matrix.of ![A 0 + B 0, A 1 + B 1] = A + B := by
    ext i j
    fin_cases i <;> rfl
  rw [← hAB, hfirst, hrows, hrows, hA, hB]
  ring

/-- The two nonzero singular matrices from ch04-ex03-answer, whose sum is the identity.
The two mixed determinants are 1 and 0. -/
theorem determinant_is_not_additive_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, 1]
    A ≠ 0 ∧ B ≠ 0 ∧ ¬ IsUnit A ∧ ¬ IsUnit B ∧ A + B = 1 ∧
      (A + B).det ≠ A.det + B.det ∧
      (Matrix.of ![A 0, B 1]).det = 1 ∧ (Matrix.of ![B 0, A 1]).det = 0 := by
  intro A B
  have hsum : A + B = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, B, Matrix.one_apply, Fin.ext_iff]
  have ha : A ≠ 0 := by
    intro h
    have hh := congrFun (congrFun h (0 : Fin 2)) (0 : Fin 2)
    norm_num [A] at hh
  have hb : B ≠ 0 := by
    intro h
    have hh := congrFun (congrFun h (1 : Fin 2)) (1 : Fin 2)
    norm_num [B] at hh
  simp [ha, hb, hsum, Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two, A, B]

end Examples

section Inversions

/-- An inversion consists of positions i < j for which σ j < σ i. -/
abbrev InversionPair {n : ℕ} (σ : Equiv.Perm (Fin n)) :=
  {p : Σ _ : Fin n, Fin n // p.1 < p.2 ∧ σ p.2 < σ p.1}

/-- The inversion count in the chapter's Leibniz formula. -/
def inversion_count {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  Fintype.card (InversionPair σ)

/-- The answer's inversion-pair bijection (i,j) ↦ (σ j, σ i) (ch04-ex05-answer). -/
def inversion_pair_inverse {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    InversionPair σ ≃ InversionPair σ.symm where
  toFun p := ⟨⟨σ p.val.2, σ p.val.1⟩, p.property.2, by simpa using p.property.1⟩
  invFun p := ⟨⟨σ.symm p.val.2, σ.symm p.val.1⟩, p.property.2, by simpa using p.property.1⟩
  left_inv p := by
    apply Subtype.ext
    simp
  right_inv p := by
    apply Subtype.ext
    simp

theorem inversion_count_inverse {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    inversion_count σ = inversion_count σ.symm :=
  Fintype.card_congr (inversion_pair_inverse σ)

private def increasing_pairs (n : ℕ) : Finset (Σ _ : Fin n, Fin n) :=
  Finset.univ.sigma Finset.Ioi

theorem sign_eq_inversion_count {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.sign = (-1 : ℤˣ) ^ inversion_count σ := by
  let s := increasing_pairs n
  let invTest (p : Σ _ : Fin n, Fin n) := σ p.2 < σ p.1
  have hmem (p : Σ _ : Fin n, Fin n) : p ∈ s.filter invTest ↔ p.1 < p.2 ∧ invTest p := by
    simp [s, increasing_pairs]
  let e : ↑(s.filter invTest) ≃ InversionPair σ :=
    { toFun := fun p => ⟨p.val, (hmem p.val).mp p.property⟩
      invFun := fun p => ⟨p.val, (hmem p.val).mpr p.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcard : (s.filter invTest).card = inversion_count σ :=
    (Fintype.card_coe _).symm.trans (Fintype.card_congr e)
  calc
    σ.sign = ∏ p ∈ s, (if σ p.1 < σ p.2 then 1 else -1) :=
      σ.sign_eq_prod_prod_Ioi.trans
        (Finset.prod_sigma' Finset.univ Finset.Ioi (fun i j => if σ i < σ j then 1 else -1))
    _ = ∏ p ∈ s.filter invTest, (-1 : ℤˣ) := by
      rw [Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro p hp
      have hp' : p.1 < p.2 := by simpa [s, increasing_pairs] using hp
      by_cases h : invTest p
      · exact (if_neg (not_lt_of_gt h)).trans (if_pos h).symm
      · have hlt : σ p.1 < σ p.2 :=
          lt_of_le_of_ne (le_of_not_gt h) (σ.injective.ne hp'.ne)
        exact (if_pos hlt).trans (if_neg h).symm
    _ = (-1 : ℤˣ) ^ inversion_count σ :=
      (Finset.prod_const (-1 : ℤˣ)).trans (congrArg (fun k : ℕ => (-1 : ℤˣ) ^ k) hcard)

private theorem real_sign_eq_inversion_count {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ((σ.sign : ℤ) : ℝ) = (-1 : ℝ) ^ inversion_count σ := by
  let cast : ℤˣ →* ℝ := (Int.castRingHom ℝ).toMonoidHom.comp (Units.coeHom ℤ)
  change cast σ.sign = _
  rw [sign_eq_inversion_count]
  have hcast : cast (-1) = -1 := by
    change ((-1 : ℤ) : ℝ) = -1
    norm_num
  exact (map_pow cast (-1 : ℤˣ) (inversion_count σ)).trans
    (congrArg (fun r : ℝ => r ^ inversion_count σ) hcast)

/-- The row-indexed Leibniz formula with coefficient (−1) to the actual inversion count. -/
theorem det_leibniz_inversions {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    A.det = ∑ σ : Equiv.Perm (Fin n), (-1 : ℝ) ^ inversion_count σ * (∏ i, A i (σ i)) := by
  rw [Matrix.det_apply']
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ fun σ => ?_
  change ((σ.sign : ℤ) : ℝ) * (∏ i, A (σ i) i) =
    (-1 : ℝ) ^ inversion_count σ.symm * (∏ i, A i (σ.symm i))
  rw [real_sign_eq_inversion_count, inversion_count_inverse]
  congr 1
  exact Fintype.prod_equiv σ _ _ (by simp)

/-- The transposed Leibniz term becomes the original term for the inverse
permutation (ch04-ex05, ch04-ex05-answer). -/
theorem transpose_leibniz_term {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) :
    (-1 : ℝ) ^ inversion_count σ * (∏ i, Aᵀ i (σ i)) =
      (-1 : ℝ) ^ inversion_count σ.symm * (∏ i, A i (σ.symm i)) := by
  rw [inversion_count_inverse]
  congr 1
  exact Fintype.prod_equiv σ _ _ (by simp)

end Inversions

end MathLibrary.LinearAlgebra.DeterminantExamples
