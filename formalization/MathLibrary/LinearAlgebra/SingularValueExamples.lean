import MathLibrary.LinearAlgebra.SingularValues
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace MathLibrary.LinearAlgebra

open Matrix Module
open scoped Matrix

private theorem two_singular_values_of_gram {m : ℕ}
    (A : Matrix (Fin m) (Fin 2) ℝ) {a b : ℝ} (hab : b < a)
    {v w : Fin 2 → ℝ} (hv : v ≠ 0) (hw : w ≠ 0)
    (hAv : (Aᵀ * A) *ᵥ v = a • v) (hAw : (Aᵀ * A) *ᵥ w = b • w) :
    A.toEuclideanLin.singularValues 0 = Real.sqrt a ∧
      A.toEuclideanLin.singularValues 1 = Real.sqrt b := by
  let T := A.toEuclideanLin
  let G := T.adjoint ∘ₗ T
  have hG : G = (Aᵀ * A).toEuclideanLin := by
    have hadj : T.adjoint = Aᵀ.toEuclideanLin := by
      simpa [T, Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.toEuclideanLin_conjTranspose_eq_adjoint A).symm
    rw [show G = T.adjoint ∘ₗ T by rfl, hadj]
    exact (Matrix.toLpLin_mul_same (p := 2) Aᵀ A).symm
  have eig {c : ℝ} {x : Fin 2 → ℝ} (hx : x ≠ 0)
      (hAx : (Aᵀ * A) *ᵥ x = c • x) : End.HasEigenvalue G c := by
    let e := WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)
    have hvec : End.HasEigenvector G c (e.symm x) := by
      refine End.hasEigenvector_iff.mpr ⟨End.mem_eigenspace_iff.mpr ?_, ?_⟩
      · apply e.injective
        simpa [e, hG, Matrix.toLpLin_toLp] using hAx
      · intro h
        apply hx
        exact e.symm.injective (h.trans e.symm.map_zero.symm)
    exact End.hasEigenvalue_of_hasEigenvector hvec
  let hdim : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  let μ := T.isSymmetric_adjoint_comp_self.eigenvalues hdim
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, μ i = a :=
    T.isSymmetric_adjoint_comp_self.exists_eigenvalues_eq hdim (eig hv hAv)
  obtain ⟨j, hj⟩ : ∃ j : Fin 2, μ j = b :=
    T.isSymmetric_adjoint_comp_self.exists_eigenvalues_eq hdim (eig hw hAw)
  have horder : μ 1 ≤ μ 0 :=
    T.isSymmetric_adjoint_comp_self.eigenvalues_antitone hdim (by decide)
  have hne : i ≠ j := by
    intro eq
    rw [eq, hj] at hi
    exact hab.ne hi
  have ordered : μ 0 = a ∧ μ 1 = b := by
    fin_cases i <;> fin_cases j
    · exact (hne rfl).elim
    · exact ⟨hi, hj⟩
    · change μ 1 = a at hi
      change μ 0 = b at hj
      rw [hi, hj] at horder
      exact (hab.not_ge horder).elim
    · exact (hne rfl).elim
  exact ⟨(T.singularValues_fin hdim 0).trans (congrArg Real.sqrt ordered.1),
    (T.singularValues_fin hdim 1).trans (congrArg Real.sqrt ordered.2)⟩

private theorem hadamard_orthogonal (q : ℝ) (hq : q ^ 2 = 1 / 2) :
    let V : Matrix (Fin 2) (Fin 2) ℝ := q • !![1, 1; 1, -1]
    Vᵀ * V = 1 ∧ V * Vᵀ = 1 := by
  intro V
  have ht : Vᵀ = V := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [V, Matrix.transpose_apply]
  have hmul : V * V = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [V, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two] <;>
      nlinarith only [hq]
  simp [ht, hmul]

private theorem gram_two_eigenvectors (q : ℝ) (hq : q ≠ 0) {m : ℕ}
    (A : Matrix (Fin m) (Fin 2) ℝ) (d c a b : ℝ)
    (hG : Aᵀ * A = !![d, c; c, d]) (ha : d + c = a) (hb : d - c = b)
    (hab : b < a) :
    A.toEuclideanLin.singularValues 0 = Real.sqrt a ∧
      A.toEuclideanLin.singularValues 1 = Real.sqrt b := by
  let v : Fin 2 → ℝ := q • ![1, 1]
  let w : Fin 2 → ℝ := q • ![1, -1]
  have hv : v ≠ 0 := by
    intro h
    simpa [v, hq] using congrFun h 0
  have hw : w ≠ 0 := by
    intro h
    simpa [w, hq] using congrFun h 0
  apply two_singular_values_of_gram A hab hv hw
  · rw [hG, ← ha]
    funext i
    fin_cases i <;> simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  · rw [hG, ← hb]
    funext i
    fin_cases i <;> simp [w, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- The specified two-dimensional SVD, including the image of the unit circle in left
coordinates and the two actual ordered singular values. -/
theorem circle_image_singular_values :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; -2, -1]
    let q := (Real.sqrt 2)⁻¹
    let U : Matrix (Fin 2) (Fin 2) ℝ := q • !![1, -1; -1, -1]
    let V : Matrix (Fin 2) (Fin 2) ℝ := q • !![1, 1; 1, -1]
    let D : Matrix (Fin 2) (Fin 2) ℝ := !![3, 0; 0, 1]
    let circle := {x : Fin 2 → ℝ | (x 0) ^ 2 + (x 1) ^ 2 = 1}
    let ellipse := {y : Fin 2 → ℝ | ((Uᵀ *ᵥ y) 0 / 3) ^ 2 + ((Uᵀ *ᵥ y) 1) ^ 2 = 1}
    Aᵀ * A = !![5, 4; 4, 5] ∧ Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧
      A = U * D * Vᵀ ∧
      A.toEuclideanLin.singularValues 0 = 3 ∧ A.toEuclideanLin.singularValues 1 = 1 ∧
      (fun x ↦ A *ᵥ x) '' circle = ellipse ∧ Real.sqrt 5 ≠ 3 ∧ Real.sqrt 5 ≠ 1 := by
  intro A q U V D circle ellipse
  have qsq : q ^ 2 = 1 / 2 := by
    dsimp [q]
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have qne : q ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 (by norm_num)).ne'
  have hG : Aᵀ * A = !![5, 4; 4, 5] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
  obtain ⟨hV, hVi⟩ := hadamard_orthogonal q qsq
  have hU : Uᵀ * U = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
        Fin.sum_univ_two] <;> nlinarith only [qsq]
  have hAV : A * V = U * D := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, V, U, D, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hA : A = U * D * Vᵀ := by
    rw [← hAV, Matrix.mul_assoc]
    change A = A * (V * Vᵀ)
    change V * Vᵀ = 1 at hVi
    rw [hVi, Matrix.mul_one]
  have hs := gram_two_eigenvectors q qne A 5 4 9 1 hG (by norm_num) (by norm_num)
    (by norm_num)
  have hs0 : A.toEuclideanLin.singularValues 0 = 3 := hs.1.trans (by norm_num)
  have hs1 : A.toEuclideanLin.singularValues 1 = 1 := by
    simpa using hs.2
  have coords (x : Fin 2 → ℝ) :
      (Uᵀ *ᵥ (A *ᵥ x)) 0 / 3 = q * (x 0 + x 1) ∧
      (Uᵀ *ᵥ (A *ᵥ x)) 1 = q * (x 0 - x 1) := by
    constructor <;>
      simp [U, A, Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fin.sum_univ_two] <;> ring
  have identity (x : Fin 2 → ℝ) :
      ((Uᵀ *ᵥ (A *ᵥ x)) 0 / 3) ^ 2 + ((Uᵀ *ᵥ (A *ᵥ x)) 1) ^ 2 =
        (x 0) ^ 2 + (x 1) ^ 2 := by
    rw [(coords x).1, (coords x).2, mul_pow, mul_pow, qsq]
    ring
  have hImage : (fun x ↦ A *ᵥ x) '' circle = ellipse := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change ((Uᵀ *ᵥ (A *ᵥ x)) 0 / 3) ^ 2 + ((Uᵀ *ᵥ (A *ᵥ x)) 1) ^ 2 = 1
      exact (identity x).trans hx
    · intro hy
      let x : Fin 2 → ℝ := ![(-y 0 - 2 * y 1) / 3, (2 * y 0 + y 1) / 3]
      have hx : A *ᵥ x = y := by
        funext i
        fin_cases i <;> simp [A, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
      refine ⟨x, ?_, hx⟩
      change (x 0) ^ 2 + (x 1) ^ 2 = 1
      rw [← identity x, hx]
      exact hy
  have sqrt5 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  refine ⟨hG, hU, hV, hA, hs0, hs1, hImage, ?_, ?_⟩ <;>
    intro h <;> rw [h] at sqrt5 <;> norm_num at sqrt5

/-- The full SVD of the exercise's three-by-two matrix, including the specified
third left vector, and the Euclidean operator norm. -/
theorem tall_matrix_full_svd :
    let C : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 1, 1; 0, 1]
    let a := (Real.sqrt 2)⁻¹
    let b := (Real.sqrt 6)⁻¹
    let c := (Real.sqrt 3)⁻¹
    let U : Matrix (Fin 3) (Fin 3) ℝ := !![b, a, c; 2 * b, 0, -c; b, -a, c]
    let V : Matrix (Fin 2) (Fin 2) ℝ := a • !![1, 1; 1, -1]
    let D : Matrix (Fin 3) (Fin 2) ℝ := !![Real.sqrt 3, 0; 0, 1; 0, 0]
    Cᵀ * C = !![2, 1; 1, 2] ∧ Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧
      C * V = U * D ∧ C = U * D * Vᵀ ∧
      C.toEuclideanLin.singularValues 0 = Real.sqrt 3 ∧
      C.toEuclideanLin.singularValues 1 = 1 ∧
      ‖C.toEuclideanLin.toContinuousLinearMap‖ = Real.sqrt 3 := by
  intro C a b c U V D
  have asq : a ^ 2 = 1 / 2 := by
    dsimp [a]
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have bsq : b ^ 2 = 1 / 6 := by
    dsimp [b]
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have csq : c ^ 2 = 1 / 3 := by
    dsimp [c]
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have ane : a ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 (by norm_num)).ne'
  have hab : b * Real.sqrt 3 = a := by
    apply (sq_eq_sq₀ (by dsimp [b]; positivity) (by dsimp [a]; positivity)).mp
    rw [mul_pow, bsq, Real.sq_sqrt (by norm_num), asq]
    norm_num
  obtain ⟨hV, hVi⟩ := hadamard_orthogonal a asq
  have hU : Uᵀ * U = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
        Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> norm_num <;>
      nlinarith only [asq, bsq, csq]
  have hG : Cᵀ * C = !![2, 1; 1, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [C, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons] <;> norm_num
  have hCV : C * V = U * D := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [C, V, U, D, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three,
        Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
      norm_num <;> nlinarith only [hab]
  have hC : C = U * D * Vᵀ := by
    change V * Vᵀ = 1 at hVi
    rw [← hCV, Matrix.mul_assoc, hVi, Matrix.mul_one]
  have hs := gram_two_eigenvectors a ane C 2 1 3 1 hG (by norm_num) (by norm_num)
    (by norm_num)
  have hs1 : C.toEuclideanLin.singularValues 1 = 1 := by simpa using hs.2
  have hn : 0 < finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [finrank_euclideanSpace_fin]
    decide
  exact ⟨hG, hU, hV, hCV, hC, hs.1, hs1,
    (SingularValues.op_norm_eq_first_singular_value C.toEuclideanLin hn).1.trans hs.1⟩

end MathLibrary.LinearAlgebra
