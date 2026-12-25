import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.Group.Conj
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MathLibrary.LinearAlgebra

open Module Matrix

section MatrixRepresentations

variable {K V W ι κ : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- 单位与可逆. With independently indexed bases, a candidate reverse matrix is a
  two-sided inverse precisely when it represents the inverse linear equivalence. -/
theorem matrix_inverse_iff_linear_equiv
    (b : Basis ι K V) (c : Basis κ K W) (f : V →ₗ[K] W) (D : Matrix ι κ K) :
    (D * LinearMap.toMatrix b c f = 1 ∧ LinearMap.toMatrix b c f * D = 1) ↔
      ∃ e : V ≃ₗ[K] W, e.toLinearMap = f ∧ LinearMap.toMatrix c b e.symm.toLinearMap = D := by
  constructor
  · rintro ⟨h_left, h_right⟩
    let g := Matrix.toLin c b D
    have h_comp_left : g.comp f = LinearMap.id := by
      apply (LinearMap.toMatrix b b).injective
      simpa only [g, LinearMap.toMatrix_comp b c b, LinearMap.toMatrix_toLin,
        LinearMap.toMatrix_id] using h_left
    have h_comp_right : f.comp g = LinearMap.id := by
      apply (LinearMap.toMatrix c c).injective
      simpa only [g, LinearMap.toMatrix_comp c b c, LinearMap.toMatrix_toLin,
        LinearMap.toMatrix_id] using h_right
    refine ⟨LinearEquiv.ofLinear f g h_comp_right h_comp_left, rfl, ?_⟩
    exact LinearMap.toMatrix_toLin c b D
  · rintro ⟨e, rfl, rfl⟩
    constructor
    · rw [← LinearMap.toMatrix_comp b c b, e.symm_comp, LinearMap.toMatrix_id]
    · rw [← LinearMap.toMatrix_comp c b c, e.comp_symm, LinearMap.toMatrix_id]

/-- 相似与端同态换基. Each matrix similar to the representation of `f` in `b`
  is realized using a single basis on both sides. -/
theorem exists_basis_of_similar_matrix (b : Basis ι K V) (f : V →ₗ[K] V) (A : Matrix ι ι K)
    (h : IsConj (LinearMap.toMatrix b b f) A) :
    ∃ b' : Basis ι K V, LinearMap.toMatrix b' b' f = A := by
  obtain ⟨Q, hQ⟩ := h
  let P : Matrix ι ι K := ↑Q⁻¹
  let e := Matrix.toLinearEquiv b P ((Matrix.isUnit_iff_isUnit_det P).mp (Q⁻¹).isUnit)
  let b' := b.map e
  have h_input : b.toMatrix b' = P := by
    rw [← LinearMap.toMatrix_toLin b b P]
    ext i j
    simp only [b', Basis.toMatrix_apply, Basis.map_apply, LinearMap.toMatrix_apply]
    rfl
  have h_output : b'.toMatrix b = (Q : Matrix ι ι K) := calc
    b'.toMatrix b = b'.toMatrix b * (P * (Q : Matrix ι ι K)) := by
      rw [show P * (Q : Matrix ι ι K) = 1 from Q.inv_mul, mul_one]
    _ = (b'.toMatrix b * P) * (Q : Matrix ι ι K) := by rw [mul_assoc]
    _ = Q := by rw [← h_input, Basis.toMatrix_mul_toMatrix_flip, one_mul]
  refine ⟨b', ?_⟩
  rw [← basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix b' b b' b f, h_input, h_output]
  rw [hQ.eq, mul_assoc, show (Q : Matrix ι ι K) * P = 1 from Q.mul_inv, mul_one]

end MatrixRepresentations

section CoordinateExercises

local notation "R2" => Fin 2 → ℝ

/-- `ch03-ex01` (指定非标准基向量的像). The two prescribed images uniquely determine
  the coordinate rule and standard matrix, forcing a different image for the third vector. -/
theorem oblique_basis_prescribed_images :
    (∃! f : R2 →ₗ[ℝ] R2, f ![1, 1] = ![2, 0] ∧ f ![1, 2] = ![1, 1]) ∧
    ∀ f : R2 →ₗ[ℝ] R2, f ![1, 1] = ![2, 0] → f ![1, 2] = ![1, 1] →
      (∀ x : R2, f x = ![3 * x 0 - x 1, x 1 - x 0]) ∧
        LinearMap.toMatrix' f = !![3, -1; -1, 1] ∧ f ![2, 3] ≠ ![3, 0] := by
  have h_formula (g : R2 →ₗ[ℝ] R2) (h₁ : g ![1, 1] = ![2, 0]) (h₂ : g ![1, 2] = ![1, 1])
      (x : R2) : g x = ![3 * x 0 - x 1, x 1 - x 0] := by
    have h_decomposition : x = (2 * x 0 - x 1) • ![1, 1] + (x 1 - x 0) • ![1, 2] := by
      ext i
      fin_cases i <;> simp [Pi.add_apply] <;> ring
    conv_lhs => rw [h_decomposition]
    rw [map_add, map_smul, map_smul, h₁, h₂]
    ext i
    fin_cases i <;> simp [Pi.add_apply]
    ring
  constructor
  · let A : Matrix (Fin 2) (Fin 2) ℝ := !![3, -1; -1, 1]
    let f := Matrix.toLin' A
    have h_images : f ![1, 1] = ![2, 0] ∧ f ![1, 2] = ![1, 1] := by
      constructor <;> ext i <;> fin_cases i <;>
        norm_num [f, A, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    refine ⟨f, h_images, fun g hg => LinearMap.ext fun x => ?_⟩
    rw [h_formula g hg.1 hg.2, h_formula f h_images.1 h_images.2]
  · intro g h₁ h₂
    refine ⟨h_formula g h₁ h₂, ?_, ?_⟩
    · ext i j
      rw [LinearMap.toMatrix'_apply, h_formula g h₁ h₂]
      fin_cases i <;> fin_cases j <;> norm_num [Pi.single_apply]
    · rw [h_formula g h₁ h₂]
      intro heq
      have h_last := congrFun heq (1 : Fin 2)
      norm_num at h_last

private noncomputable def basis_from_columns {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (h : IsUnit P.det) : Basis (Fin n) ℝ (Fin n → ℝ) :=
  (Pi.basisFun ℝ (Fin n)).map (P.toLinearEquiv (Pi.basisFun ℝ (Fin n)) h)

private theorem basis_from_columns_apply {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (h : IsUnit P.det) (j : Fin n) : basis_from_columns P h j = P.col j := by
  rw [basis_from_columns, Basis.map_apply, Matrix.toLinearEquiv_apply, Matrix.toLin_eq_toLin',
    Pi.basisFun_apply, Matrix.toLin'_apply, Matrix.mulVec_single_one]

private theorem basis_from_columns_to_standard {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (h : IsUnit P.det) : (Pi.basisFun ℝ (Fin n)).toMatrix (basis_from_columns P h) = P := by
  ext i j
  simp [Basis.toMatrix_apply, basis_from_columns_apply, Pi.basisFun_repr, Matrix.col_apply]

/-- `ch03-ex02` (中间坐标换基后的合成). The intermediate oblique coordinates must
  be converted to standard ones. The theorem gives the resulting matrix and its inverse. -/
theorem composition_with_oblique_coordinates :
    let E := Pi.basisFun ℝ (Fin 2)
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 1]
    ∃ F : Basis (Fin 2) ℝ R2, F 0 = ![1, 1] ∧ F 1 = ![0, 1] ∧
      E.toMatrix F = !![1, 0; 1, 1] ∧
      ∀ T S : R2 →ₗ[ℝ] R2, LinearMap.toMatrix E F T = A → LinearMap.toMatrix E E S = B →
        LinearMap.toMatrix E E (S.comp T) = !![2, 2; 1, 2] ∧
          (∃ e : R2 ≃ₗ[ℝ] R2, e.toLinearMap = S.comp T ∧
            LinearMap.toMatrix E E e.symm.toLinearMap = !![1, -1; -(1 / 2), 1]) ∧
          B * A ≠ LinearMap.toMatrix E E (S.comp T) := by
  intro E A B
  let P : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 1, 1]
  have hP : IsUnit P.det := by
    convert (isUnit_one : IsUnit (1 : ℝ)) using 1
    norm_num [P, Matrix.det_fin_two_of]
  let F := basis_from_columns P hP
  have h_change : E.toMatrix F = P := basis_from_columns_to_standard P hP
  refine ⟨F, ?_, ?_, h_change, ?_⟩
  · rw [basis_from_columns_apply]
    ext i
    fin_cases i <;> rfl
  · rw [basis_from_columns_apply]
    ext i
    fin_cases i <;> rfl
  · intro T S hT hS
    let C : Matrix (Fin 2) (Fin 2) ℝ := !![2, 2; 1, 2]
    let D : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; -(1 / 2), 1]
    have h_standard : LinearMap.toMatrix E E T = P * A := by
      rw [← basis_toMatrix_mul_linearMap_toMatrix E E F T, h_change, hT]
    have h_comp : LinearMap.toMatrix E E (S.comp T) = C := by
      rw [LinearMap.toMatrix_comp E E E, h_standard, hS]
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply, Fin.sum_univ_two, A, B, P, C]
    have h_inverses : D * C = 1 ∧ C * D = 1 := by
      constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two, C, D]
    refine ⟨h_comp, (matrix_inverse_iff_linear_equiv E E (S.comp T) D).mp ?_, ?_⟩
    · rw [h_comp]
      exact h_inverses
    · rw [h_comp]
      intro h_bad
      have h_entry := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 0) h_bad
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, A, B, C] at h_entry

private theorem standard_to_basis_from_columns {n : ℕ} (P Q : Matrix (Fin n) (Fin n) ℝ)
    (h : IsUnit P.det) (h_inverse : P * Q = 1) :
    (basis_from_columns P h).toMatrix (Pi.basisFun ℝ (Fin n)) = Q := by
  let b := basis_from_columns P h
  let E := Pi.basisFun ℝ (Fin n)
  calc
    b.toMatrix E = b.toMatrix E * (P * Q) := by rw [h_inverse, mul_one]
    _ = (b.toMatrix E * P) * Q := by rw [mul_assoc]
    _ = Q := by
      rw [← basis_from_columns_to_standard P h, Basis.toMatrix_mul_toMatrix_flip, one_mul]

/-- `ch03-ex03` (矩形矩阵的两端换基). The specified bases give both conversion
  matrices, the rectangular representation, and the stated input and output coordinates. -/
theorem rectangular_representation_in_oblique_bases :
    let E2 := Pi.basisFun ℝ (Fin 2)
    let E3 := Pi.basisFun ℝ (Fin 3)
    let A : Matrix (Fin 3) (Fin 2) ℝ := !![1, 1; 1, -1; 0, 1]
    let f := Matrix.toLin' A
    (∀ x : R2, f x = ![x 0 + x 1, x 0 - x 1, x 1]) ∧
      ∃ (b : Basis (Fin 2) ℝ R2) (c : Basis (Fin 3) ℝ (Fin 3 → ℝ)),
        b 0 = ![1, 1] ∧ b 1 = ![1, 0] ∧ c 0 = ![1, 0, 0] ∧ c 1 = ![1, 1, 0] ∧
        c 2 = ![0, 1, 1] ∧ E2.toMatrix b = !![1, 1; 1, 0] ∧
        c.toMatrix E3 = !![1, -1, 1; 0, 1, -1; 0, 0, 1] ∧
        LinearMap.toMatrix b c f = !![3, 0; -1, 1; 1, 0] ∧
        b.equivFun ![2, 1] = ![1, 1] ∧ c.equivFun (f ![2, 1]) = ![3, 0, 1] ∧
        f ![2, 1] = ![3, 1, 1] := by
  intro E2 E3 A f
  have h_formula (x : R2) : f x = ![x 0 + x 1, x 0 - x 1, x 1] := by
    ext i
    fin_cases i <;>
      simp [f, A, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]
  let P : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 0]
  let U : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 0; 0, 1, 1; 0, 0, 1]
  let Q : Matrix (Fin 3) (Fin 3) ℝ := !![1, -1, 1; 0, 1, -1; 0, 0, 1]
  have hP : IsUnit P.det := by
    norm_num [P, Matrix.det_fin_two_of, isUnit_iff_ne_zero]
  have hU : IsUnit U.det := by
    norm_num [U, Matrix.det_fin_three, Matrix.cons_val_two, isUnit_iff_ne_zero]
  have hUQ : U * Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [U, Q, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three, Matrix.cons_val_two]
  let b := basis_from_columns P hP
  let c := basis_from_columns U hU
  have h_input : E2.toMatrix b = P := basis_from_columns_to_standard P hP
  have h_output : c.toMatrix E3 = Q := standard_to_basis_from_columns U Q hU hUQ
  have h_matrix : LinearMap.toMatrix b c f = !![3, 0; -1, 1; 1, 0] := by
    have h_standard : LinearMap.toMatrix E2 E3 f = A := by
      change LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 3)) (Matrix.toLin' A) = A
      rw [← Matrix.toLin_eq_toLin', LinearMap.toMatrix_toLin]
    rw [← basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix b E2 c E3 f, h_input, h_output,
      h_standard]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [P, Q, A, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]
  have h_input_example : b.equivFun ![2, 1] = ![1, 1] := by
    apply b.equivFun.symm.injective
    rw [LinearEquiv.symm_apply_apply, Basis.equivFun_symm_apply]
    ext i
    fin_cases i <;>
      norm_num [b, basis_from_columns_apply, P, Matrix.col_apply, Fin.sum_univ_two, Pi.add_apply]
  have h_output_example : c.equivFun (f ![2, 1]) = ![3, 0, 1] := by
    rw [Basis.equivFun_apply]
    have h_product := (LinearMap.toMatrix_mulVec_repr b c f ![2, 1]).symm
    rw [h_matrix, ← Basis.equivFun_apply b, h_input_example] at h_product
    refine h_product.trans ?_
    ext i
    fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨h_formula, b, c, ?_, ?_, ?_, ?_, ?_, h_input, h_output, h_matrix, h_input_example,
    h_output_example, ?_⟩
  · rw [basis_from_columns_apply]
    ext i
    fin_cases i <;> rfl
  · rw [basis_from_columns_apply]
    ext i
    fin_cases i <;> rfl
  · rw [basis_from_columns_apply]
    ext i
    fin_cases i <;> rfl
  · rw [basis_from_columns_apply]
    ext i
    fin_cases i <;> rfl
  · rw [basis_from_columns_apply]
    ext i
    fin_cases i <;> rfl
  · rw [h_formula]
    ext i
    fin_cases i <;> norm_num

/-- `ch03-ex05` (同端换基与两端分别换基). The concrete idempotent has a diagonal
  matrix in one basis and the displayed nilpotent matrix only with independently chosen bases. -/
theorem idempotent_mixed_bases_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 0]
    let f := Matrix.toLin' A
    let N : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    (∀ x : R2, f x = ![x 0 + x 1, 0]) ∧
      (∃ b : Basis (Fin 2) ℝ R2, b 0 = ![1, 0] ∧ b 1 = ![-1, 1] ∧
        LinearMap.toMatrix b b f = !![1, 0; 0, 0] ∧
        LinearMap.toMatrix (b.reindex (Equiv.swap 0 1)) b f = N) ∧
      ∀ b : Basis (Fin 2) ℝ R2, LinearMap.toMatrix b b f ≠ N := by
  intro A f N
  have h_formula (x : R2) : f x = ![x 0 + x 1, 0] := by
    ext i
    fin_cases i <;>
      simp [f, A, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨h_formula, ?_, ?_⟩
  · let P : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; 0, 1]
    have hP : IsUnit P.det := by
      convert (isUnit_one : IsUnit (1 : ℝ)) using 1
      norm_num [P, Matrix.det_fin_two_of]
    let b := basis_from_columns P hP
    have hb₀ : b 0 = ![1, 0] := by
      rw [basis_from_columns_apply]
      ext i
      fin_cases i <;> rfl
    have hb₁ : b 1 = ![-1, 1] := by
      rw [basis_from_columns_apply]
      ext i
      fin_cases i <;> rfl
    have h_fixed : f (b 0) = b 0 := by
      rw [hb₀, h_formula]
      ext i
      fin_cases i <;> norm_num
    have h_zero : f (b 1) = 0 := by
      rw [hb₁, h_formula]
      ext i
      fin_cases i <;> norm_num
    refine ⟨b, hb₀, hb₁, ?_, ?_⟩
    · ext i j
      rw [LinearMap.toMatrix_apply]
      fin_cases j
      · change b.repr (f (b 0)) i = _
        rw [h_fixed, Basis.repr_self]
        fin_cases i <;> norm_num [Finsupp.single_apply]
      · change b.repr (f (b 1)) i = _
        rw [h_zero, map_zero]
        fin_cases i <;> norm_num
    · ext i j
      rw [LinearMap.toMatrix_apply, Basis.reindex_apply]
      fin_cases j
      · change b.repr (f (b 1)) i = _
        rw [h_zero, map_zero]
        fin_cases i <;> norm_num [N]
      · change b.repr (f (b 0)) i = _
        rw [h_fixed, Basis.repr_self]
        fin_cases i <;> norm_num [N, Finsupp.single_apply]
  · intro b h
    have h_idempotent : f.comp f = f := LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, h_formula (f x), h_formula x]
      ext i
      fin_cases i <;> simp
    have h_square_ne : N * N ≠ N := by
      intro h_square
      have h_entry := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h_square
      norm_num [N, Matrix.mul_apply, Fin.sum_univ_two] at h_entry
    apply h_square_ne
    rw [← h, ← LinearMap.toMatrix_comp b b b, h_idempotent]

section PolynomialExamples

open Polynomial

private noncomputable abbrev QuadraticPolynomials := Polynomial.degreeLT ℝ 3

private noncomputable def quadratic_evaluation : QuadraticPolynomials →ₗ[ℝ] R2 :=
  LinearMap.pi fun i =>
    (Polynomial.leval (if i = 0 then 0 else 1)).comp (Polynomial.degreeLT ℝ 3).subtype

private theorem quadratic_evaluation_apply (p : QuadraticPolynomials) :
    quadratic_evaluation p = ![p.val.eval 0, p.val.eval 1] := by
  ext i
  fin_cases i <;> rfl

private noncomputable def quadratic_sample : QuadraticPolynomials :=
  (Polynomial.degreeLT.basis ℝ 3).equivFun.symm ![2, -1, 3]

private theorem quadratic_sample_value :
    quadratic_sample.val = 2 - Polynomial.X + 3 * Polynomial.X ^ 2 := by
  rw [quadratic_sample, Basis.equivFun_symm_apply]
  change (Polynomial.degreeLT ℝ 3).subtype (∑ i : Fin 3, ![2, -1, 3] i •
    Polynomial.degreeLT.basis ℝ 3 i) = _
  simp only [map_sum, map_smul, Submodule.subtype_apply, Polynomial.degreeLT.basis_val]
  simp [Fin.sum_univ_three, Matrix.cons_val_two, Algebra.smul_def, Polynomial.C_ofNat]
  ring

private theorem quadratic_evaluation_sample :
    quadratic_evaluation quadratic_sample = ![2, 4] := by
  rw [quadratic_evaluation_apply, quadratic_sample_value]
  ext i
  fin_cases i <;> norm_num

private noncomputable def evaluation_target_basis : Basis (Fin 2) ℝ R2 :=
  basis_from_columns !![1, 0; 1, 1] (by norm_num [Matrix.det_fin_two_of])

private theorem evaluation_target_basis_to_standard :
    (Pi.basisFun ℝ (Fin 2)).toMatrix evaluation_target_basis = !![1, 0; 1, 1] :=
  basis_from_columns_to_standard _ _

private theorem standard_to_evaluation_target_basis :
    evaluation_target_basis.toMatrix (Pi.basisFun ℝ (Fin 2)) = !![1, 0; -1, 1] := by
  apply standard_to_basis_from_columns
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]

private theorem quadratic_evaluation_standard_matrix :
    LinearMap.toMatrix (Polynomial.degreeLT.basis ℝ 3) (Pi.basisFun ℝ (Fin 2))
      quadratic_evaluation = !![1, 0, 0; 1, 1, 1] := by
  ext i j
  rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, quadratic_evaluation_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [Polynomial.degreeLT.basis_val, Matrix.cons_val_two]

private theorem quadratic_evaluation_target_matrix :
    LinearMap.toMatrix (Polynomial.degreeLT.basis ℝ 3) evaluation_target_basis
      quadratic_evaluation = !![1, 0, 0; 0, 1, 1] := by
  rw [← basis_toMatrix_mul_linearMap_toMatrix (Polynomial.degreeLT.basis ℝ 3) evaluation_target_basis
    (Pi.basisFun ℝ (Fin 2)) quadratic_evaluation, standard_to_evaluation_target_basis,
    quadratic_evaluation_standard_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.cons_val_two]

/-- 记录多项式在两点的取值. The two-point evaluation of real quadratics in the
power basis and the specified output basis, including the evaluated sample. -/
theorem quadratic_evaluation_in_oblique_basis :
    ∃ (b : Basis (Fin 3) ℝ QuadraticPolynomials) (c : Basis (Fin 2) ℝ R2)
      (T : QuadraticPolynomials →ₗ[ℝ] R2) (p : QuadraticPolynomials),
      (∀ j : Fin 3, (b j).val = Polynomial.X ^ (j : ℕ)) ∧
      c 0 = ![1, 1] ∧ c 1 = ![0, 1] ∧
      (∀ q : QuadraticPolynomials, T q = ![q.val.eval 0, q.val.eval 1]) ∧
      p.val = 2 - Polynomial.X + 3 * Polynomial.X ^ 2 ∧
      b.equivFun p = ![2, -1, 3] ∧
      LinearMap.toMatrix b c T = !![1, 0, 0; 0, 1, 1] ∧
      c.equivFun (T p) = ![2, 2] ∧ T p = ![2, 4] := by
  let b := Polynomial.degreeLT.basis ℝ 3
  let c := evaluation_target_basis
  have h_c₀ : c 0 = ![1, 1] := by
    rw [show c = evaluation_target_basis by rfl, evaluation_target_basis, basis_from_columns_apply]
    ext i
    fin_cases i <;> rfl
  have h_c₁ : c 1 = ![0, 1] := by
    rw [show c = evaluation_target_basis by rfl, evaluation_target_basis, basis_from_columns_apply]
    ext i
    fin_cases i <;> rfl
  have h_input : b.equivFun quadratic_sample = ![2, -1, 3] :=
    b.equivFun.apply_symm_apply _
  have h_out : c.equivFun (quadratic_evaluation quadratic_sample) = ![2, 2] := by
    rw [Basis.equivFun_apply]
    have h_product := (LinearMap.toMatrix_mulVec_repr b c quadratic_evaluation quadratic_sample).symm
    rw [show LinearMap.toMatrix b c quadratic_evaluation = _ from quadratic_evaluation_target_matrix,
      ← Basis.equivFun_apply b, h_input] at h_product
    refine h_product.trans ?_
    ext i
    fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two]
  refine ⟨b, c, quadratic_evaluation, quadratic_sample, Polynomial.degreeLT.basis_val,
    h_c₀, h_c₁, quadratic_evaluation_apply, quadratic_sample_value, h_input,
    quadratic_evaluation_target_matrix, h_out, quadratic_evaluation_sample⟩

/-- 两端同时换基. The input basis is changed from the powers to `1, X, X² - X`
and the output basis is changed to the standard one. -/
theorem quadratic_evaluation_change_both_bases :
    let b := Polynomial.degreeLT.basis ℝ 3
    let E := Pi.basisFun ℝ (Fin 2)
    let P : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1, -1; 0, 0, 1]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 1, 1]
    let A : Matrix (Fin 2) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 1]
    ∃ b' : Basis (Fin 3) ℝ QuadraticPolynomials,
      (∀ j : Fin 3, (b' j).val = ![1, Polynomial.X, Polynomial.X ^ 2 - Polynomial.X] j) ∧
      b.toMatrix b' = P ∧ E.toMatrix evaluation_target_basis = Q ∧
      LinearMap.toMatrix b evaluation_target_basis quadratic_evaluation = A ∧
      A * P = !![1, 0, 0; 0, 1, 0] ∧
      LinearMap.toMatrix b' E quadratic_evaluation = Q * A * P ∧
      LinearMap.toMatrix b' E quadratic_evaluation = !![1, 0, 0; 1, 1, 0] ∧
      quadratic_sample.val = 2 - Polynomial.X + 3 * Polynomial.X ^ 2 ∧
      b'.equivFun quadratic_sample = ![2, 2, 3] ∧
      (LinearMap.toMatrix b' E quadratic_evaluation) *ᵥ b'.equivFun quadratic_sample = ![2, 4] ∧
      quadratic_evaluation quadratic_sample = ![2, 4] := by
  intro b E P Q A
  have h_det : IsUnit P.det := by
    norm_num [P, Matrix.det_fin_three, Matrix.cons_val_two]
  let b' := b.map (P.toLinearEquiv b h_det)
  have hP : b.toMatrix b' = P := by
    rw [← LinearMap.toMatrix_toLin b b P]
    ext i j
    rw [Basis.toMatrix_apply, LinearMap.toMatrix_apply]
    rfl
  have h_bas (j : Fin 3) : (b' j).val = ![1, Polynomial.X, Polynomial.X ^ 2 - Polynomial.X] j := by
    have h_coeff : b.equivFun (b' j) = P.col j := by
      rw [Basis.equivFun_apply]
      ext i
      rw [← Basis.toMatrix_apply, hP, Matrix.col_apply]
    have h_vector : b' j = b.equivFun.symm (P.col j) := by
      rw [← h_coeff, LinearEquiv.symm_apply_apply]
    rw [h_vector, Basis.equivFun_symm_apply]
    change (Polynomial.degreeLT ℝ 3).subtype (∑ i : Fin 3, P.col j i • b i) = _
    simp only [map_sum, map_smul, Submodule.subtype_apply, b, Polynomial.degreeLT.basis_val]
    fin_cases j <;>
      norm_num [P, Matrix.col_apply, Fin.sum_univ_three, Matrix.cons_val_two, Algebra.smul_def,
        sub_eq_add_neg]
    ring
  have hA : LinearMap.toMatrix b evaluation_target_basis quadratic_evaluation = A :=
    quadratic_evaluation_target_matrix
  have hQ : E.toMatrix evaluation_target_basis = Q := evaluation_target_basis_to_standard
  have h_AP : A * P = !![1, 0, 0; 0, 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, P, Matrix.mul_apply, Fin.sum_univ_three, Matrix.cons_val_two]
  have h_change : LinearMap.toMatrix b' E quadratic_evaluation = Q * A * P := by
    rw [← basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix b' b E evaluation_target_basis
      quadratic_evaluation, hP, hQ, hA]
  have h_matrix : LinearMap.toMatrix b' E quadratic_evaluation = !![1, 0, 0; 1, 1, 0] := by
    rw [h_change, Matrix.mul_assoc, h_AP]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Q, Matrix.mul_apply, Fin.sum_univ_two, Matrix.cons_val_two]
  have h_coord : b'.equivFun quadratic_sample = ![2, 2, 3] := by
    apply b'.equivFun.symm.injective
    apply b.equivFun.injective
    rw [LinearEquiv.symm_apply_apply]
    have h_input : b.equivFun quadratic_sample = ![2, -1, 3] := b.equivFun.apply_symm_apply _
    have h_product := Basis.toMatrix_mulVec_repr b' b (b'.equivFun.symm ![2, 2, 3])
    rw [hP, ← Basis.equivFun_apply b', LinearEquiv.apply_symm_apply,
      ← Basis.equivFun_apply b] at h_product
    rw [h_input, ← h_product]
    ext i
    fin_cases i <;> norm_num [P, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two]
  have h_product : (LinearMap.toMatrix b' E quadratic_evaluation) *ᵥ b'.equivFun quadratic_sample =
      ![2, 4] := by
    rw [h_matrix, h_coord]
    ext i
    fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two]
  refine ⟨b', h_bas, hP, hQ, hA, h_AP, h_change, h_matrix, quadratic_sample_value, h_coord,
    h_product, quadratic_evaluation_sample⟩

end PolynomialExamples

/-- 翻折的两张坐标表. The reflection negates the second standard coordinate and
exchanges the two oblique coordinates, including the sample vector and its coordinates. -/
theorem reflection_in_standard_and_oblique_bases :
    let E := Pi.basisFun ℝ (Fin 2)
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, -1]
    ∃ (F : Basis (Fin 2) ℝ R2) (R : R2 →ₗ[ℝ] R2),
      F 0 = ![1, 1] ∧ F 1 = ![1, -1] ∧ (∀ x : R2, R x = ![x 0, -x 1]) ∧
      LinearMap.toMatrix E E R = A ∧ E.toMatrix F = P ∧
      P * P = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧ P⁻¹ = (1 / 2 : ℝ) • P ∧
      LinearMap.toMatrix F F R = P⁻¹ * A * P ∧
      LinearMap.toMatrix F F R = !![0, 1; 1, 0] ∧
      F.equivFun ![3, 1] = ![2, 1] ∧ F.equivFun (R ![3, 1]) = ![1, 2] ∧
      R ![3, 1] = ![3, -1] := by
  intro E A P
  let Q : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; 1 / 2, -(1 / 2)]
  have h_det : IsUnit P.det := by
    norm_num [P, Matrix.det_fin_two_of, isUnit_iff_ne_zero]
  have h_PQ : P * Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [P, Q, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
  let F := basis_from_columns P h_det
  let R := Matrix.toLin' A
  have h_EF : E.toMatrix F = P := basis_from_columns_to_standard P h_det
  have h_FE : F.toMatrix E = Q := standard_to_basis_from_columns P Q h_det h_PQ
  have h_reflect (x : R2) : R x = ![x 0, -x 1] := by
    ext i
    fin_cases i <;>
      simp [R, A, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h_A : LinearMap.toMatrix E E R = A := by
    rw [show LinearMap.toMatrix E E = LinearMap.toMatrix' from LinearMap.toMatrix_eq_toMatrix',
      show R = Matrix.toLin' A by rfl, LinearMap.toMatrix'_toLin']
  have h_square : P * P = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [P, Matrix.mul_apply, Matrix.one_apply, Matrix.smul_apply, Fin.sum_univ_two]
  have h_inverse : P⁻¹ = Q := Matrix.inv_eq_right_inv h_PQ
  have h_half : Q = (1 / 2 : ℝ) • P := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Q, P, Matrix.smul_apply]
  have h_change : LinearMap.toMatrix F F R = P⁻¹ * A * P := by
    rw [← basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix F E F E R, h_FE, h_EF, h_A, h_inverse]
  have h_matrix : LinearMap.toMatrix F F R = !![0, 1; 1, 0] := by
    rw [h_change, h_inverse]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Q, A, P, Matrix.mul_apply, Fin.sum_univ_two]
  have h_coord (v : R2) : F.equivFun v = Q *ᵥ v := by
    have h_repr : ⇑(E.repr v) = v := by
      ext i
      exact Pi.basisFun_repr _ _ _ _
    rw [Basis.equivFun_apply]
    simpa only [h_FE, h_repr] using (Basis.toMatrix_mulVec_repr E F v).symm
  have h_eval : R ![3, 1] = ![3, -1] := by
    rw [h_reflect]
    rfl
  refine ⟨F, R, ?_, ?_, h_reflect, h_A, h_EF, h_square, h_inverse.trans h_half, h_change, h_matrix,
    ?_, ?_, h_eval⟩
  · rw [basis_from_columns_apply]
    ext i
    fin_cases i <;> rfl
  · rw [basis_from_columns_apply]
    ext i
    fin_cases i <;> rfl
  · rw [h_coord]
    ext i
    fin_cases i <;> norm_num [Q, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [h_eval, h_coord]
    ext i
    fin_cases i <;> norm_num [Q, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end CoordinateExercises

end MathLibrary.LinearAlgebra
