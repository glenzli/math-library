import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MathLibrary.LinearAlgebra

open Matrix Module Polynomial
open scoped Matrix

private theorem mem_genEigenspace_coordinates {n : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (μ : K) (k : ℕ) (x : Fin n → K) :
    x ∈ End.genEigenspace A.toLin' μ k ↔ ((A - μ • 1) ^ k) *ᵥ x = 0 := by
  have shifted : (A - μ • 1).toLin' = A.toLin' - μ • (1 : End K (Fin n → K)) := by
    rw [map_sub, map_smul, Matrix.toLin'_one]
    rfl
  rw [End.mem_genEigenspace_nat, ← shifted, ← Matrix.toLin'_pow, LinearMap.mem_ker, Matrix.toLin'_apply]

private theorem mem_maxGenEigenspace_coordinates {n : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (μ : K) (x : Fin n → K) :
    x ∈ End.maxGenEigenspace A.toLin' μ ↔ ((A - μ • 1) ^ n) *ᵥ x = 0 := by
  rw [End.maxGenEigenspace_eq_genEigenspace_finrank, Module.finrank_pi, Fintype.card_fin]
  exact mem_genEigenspace_coordinates A μ n x

/-- The three kernels, maximal generalized eigenspace, and the specified chain
basis for the real four-dimensional exercise. -/
theorem jordan_four_coordinate_kernels_and_basis :
    let A : Matrix (Fin 4) (Fin 4) ℝ := !![3, 1, 0, 1; 0, 3, 1, 0; 0, 0, 3, 0; 0, 0, 0, 3]
    let U : Matrix (Fin 4) (Fin 4) ℝ := !![1, 0, 0, 0; 0, 1, 0, -1; 0, 0, 1, 0; 0, 0, 0, 1]
    let J : Matrix (Fin 4) (Fin 4) ℝ := !![3, 1, 0, 0; 0, 3, 1, 0; 0, 0, 3, 0; 0, 0, 0, 3]
    (∀ x : Fin 4 → ℝ, x ∈ End.genEigenspace A.toLin' 3 (1 : ℕ) ↔ x 1 + x 3 = 0 ∧ x 2 = 0) ∧
      (∀ x : Fin 4 → ℝ, x ∈ End.genEigenspace A.toLin' 3 (2 : ℕ) ↔ x 2 = 0) ∧
      End.genEigenspace A.toLin' 3 (3 : ℕ) = ⊤ ∧ End.maxGenEigenspace A.toLin' 3 = ⊤ ∧
      IsUnit U ∧ A * U = U * J := by
  intro A U J
  let B : Matrix (Fin 4) (Fin 4) ℝ := !![0, 1, 0, 1; 0, 0, 1, 0; 0, 0, 0, 0; 0, 0, 0, 0]
  have hB : A - (3 : ℝ) • 1 = B := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, B, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.ofNat_apply, Matrix.cons_val_two, Matrix.cons_val_three]
  have h1 (x : Fin 4 → ℝ) : B *ᵥ x = ![x 1 + x 3, x 2, 0, 0] := by
    funext i
    fin_cases i <;>
      simp only [B, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply]
    · change 0 * x 0 + 1 * x 1 + 0 * x 2 + 1 * x 3 = x 1 + x 3
      ring
    · change 0 * x 0 + 0 * x 1 + 1 * x 2 + 0 * x 3 = x 2
      ring
    · change 0 * x 0 + 0 * x 1 + 0 * x 2 + 0 * x 3 = 0
      ring
    · change 0 * x 0 + 0 * x 1 + 0 * x 2 + 0 * x 3 = 0
      ring
  have h2 (x : Fin 4 → ℝ) : B ^ 2 *ᵥ x = ![x 2, 0, 0, 0] := by
    rw [pow_succ, pow_one, ← Matrix.mulVec_mulVec, h1, h1]
    simp [Matrix.cons_val_two, Matrix.cons_val_three]
  have h3 (x : Fin 4 → ℝ) : B ^ 3 *ᵥ x = 0 := by
    rw [pow_succ', ← Matrix.mulVec_mulVec, h2, h1]
    funext i
    fin_cases i <;> simp [Matrix.cons_val_two, Matrix.cons_val_three]
  have hU : IsUnit U := by
    have hut : U.BlockTriangular id := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | rfl | norm_num at hij
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_upperTriangular hut]
    simp [U, Fin.prod_univ_four, Matrix.cons_val_two, Matrix.cons_val_three]
  have hAU : A * U = U * J := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [A, U, J, Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons] <;>
      norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  refine ⟨?_, ?_, ?_, ?_, hU, hAU⟩
  · intro x
    rw [mem_genEigenspace_coordinates A 3 1 x, hB, pow_one, h1]
    constructor
    · intro h
      exact ⟨congrFun h 0, congrFun h 1⟩
    · rintro ⟨h, k⟩
      funext i
      fin_cases i <;> simp [h, k, Matrix.cons_val_two, Matrix.cons_val_three]
  · intro x
    rw [mem_genEigenspace_coordinates A 3 2 x, hB, h2]
    constructor
    · intro h
      exact congrFun h 0
    · intro h
      funext i
      fin_cases i <;> simp [h, Matrix.cons_val_two, Matrix.cons_val_three]
  · apply top_unique
    intro x _
    rw [mem_genEigenspace_coordinates A 3 3 x, hB, h3]
  · apply top_unique
    intro x _
    rw [mem_maxGenEigenspace_coordinates, hB, pow_succ' B 3, ← Matrix.mulVec_mulVec,
      h3, Matrix.mulVec_zero]

set_option maxHeartbeats 800000 in
/-- The computed spectrum, two generalized eigenspaces, polynomial coordinate
projection, and change to the stated Jordan basis in the worked example. -/
theorem jordan_plane_line_projection_and_basis :
    let A : Matrix (Fin 3) (Fin 3) ℝ := !![2, 1, 0; 0, -1, 1; 0, 0, 2]
    let B := A - (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
    let P := (1 / 9 : ℝ) • B ^ 2
    let U : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 1; 0, 1, -3; 0, 3, 0]
    let J : Matrix (Fin 3) (Fin 3) ℝ := !![2, 1, 0; 0, 2, 0; 0, 0, -1]
    A.charpoly = (X - 2) ^ 2 * (X + 1) ∧
      (∀ x : Fin 3 → ℝ, x ∈ End.maxGenEigenspace A.toLin' 2 ↔ x 2 = 3 * x 1) ∧
      (∀ x : Fin 3 → ℝ, x ∈ End.maxGenEigenspace A.toLin' (-1) ↔ x 1 = -3 * x 0 ∧ x 2 = 0) ∧
      (∀ x : Fin 3 → ℝ, B ^ 2 *ᵥ x = (x 2 - 3 * x 1) • ![1, -3, 0]) ∧
      (∀ x : Fin 3 → ℝ, P *ᵥ x ∈ End.maxGenEigenspace A.toLin' (-1) ∧
        x - P *ᵥ x ∈ End.maxGenEigenspace A.toLin' 2) ∧
      IsUnit U ∧ A * U = U * J := by
  intro A B P U J
  let C : Matrix (Fin 3) (Fin 3) ℝ := A - (-1 : ℝ) • 1
  have hB : B = !![0, 1, 0; 0, -3, 1; 0, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, B, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.ofNat_apply, Matrix.cons_val_two]
  have hC : C = !![3, 1, 0; 0, 0, 1; 0, 0, 3] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, C, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.ofNat_apply, Matrix.cons_val_two]
  have applyB (x : Fin 3 → ℝ) : B *ᵥ x = ![x 1, x 2 - 3 * x 1, 0] := by
    rw [hB]
    funext i
    fin_cases i <;>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply]
    · change 0 * x 0 + 1 * x 1 + 0 * x 2 = x 1
      ring
    · change 0 * x 0 + (-3) * x 1 + 1 * x 2 = x 2 - 3 * x 1
      ring
    · change 0 * x 0 + 0 * x 1 + 0 * x 2 = 0
      ring
  have applyC (x : Fin 3 → ℝ) : C *ᵥ x = ![3 * x 0 + x 1, x 2, 3 * x 2] := by
    rw [hC]
    funext i
    fin_cases i <;>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply]
    · change 3 * x 0 + 1 * x 1 + 0 * x 2 = 3 * x 0 + x 1
      ring
    · change 0 * x 0 + 0 * x 1 + 1 * x 2 = x 2
      ring
    · change 0 * x 0 + 0 * x 1 + 3 * x 2 = 3 * x 2
      ring
  have applyB2 (x : Fin 3 → ℝ) : B ^ 2 *ᵥ x = (x 2 - 3 * x 1) • ![1, -3, 0] := by
    rw [pow_succ, pow_one, ← Matrix.mulVec_mulVec, applyB, applyB]
    funext i
    fin_cases i <;> simp [Matrix.cons_val_two]
    ring
  have applyB3 (x : Fin 3 → ℝ) : B ^ 3 *ᵥ x =
      ![-3 * (x 2 - 3 * x 1), 9 * (x 2 - 3 * x 1), 0] := by
    rw [pow_succ', ← Matrix.mulVec_mulVec, applyB2, applyB]
    funext i
    fin_cases i <;> simp [Matrix.cons_val_two] <;> ring
  have applyC3 (x : Fin 3 → ℝ) : C ^ 3 *ᵥ x =
      ![27 * x 0 + 9 * x 1 + 6 * x 2, 9 * x 2, 27 * x 2] := by
    rw [pow_succ, pow_succ, pow_one, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, applyC, applyC, applyC]
    funext i
    fin_cases i <;> simp [Matrix.cons_val_two] <;> ring
  have gplane (x : Fin 3 → ℝ) : x ∈ End.maxGenEigenspace A.toLin' 2 ↔
      x 2 = 3 * x 1 := by
    rw [mem_maxGenEigenspace_coordinates, show A - (2 : ℝ) • 1 = B by rfl, applyB3]
    constructor
    · intro h
      have h0 := congrFun h (0 : Fin 3)
      change -3 * (x 2 - 3 * x 1) = 0 at h0
      linarith
    · intro h
      funext i
      fin_cases i <;> simp [h, Matrix.cons_val_two]
  have gline (x : Fin 3 → ℝ) : x ∈ End.maxGenEigenspace A.toLin' (-1) ↔
      x 1 = -3 * x 0 ∧ x 2 = 0 := by
    rw [mem_maxGenEigenspace_coordinates, show A - (-1 : ℝ) • 1 = C by rfl, applyC3]
    constructor
    · intro h
      have h0 := congrFun h (0 : Fin 3)
      have h1 := congrFun h (1 : Fin 3)
      change 27 * x 0 + 9 * x 1 + 6 * x 2 = 0 at h0
      change 9 * x 2 = 0 at h1
      constructor <;> linarith
    · rintro ⟨h, k⟩
      funext i
      fin_cases i <;> simp [h, k, Matrix.cons_val_two]
      ring
  have upper : A.BlockTriangular id := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num at hij
  have hpoly : A.charpoly = (X - 2) ^ 2 * (X + 1) := by
    rw [Matrix.charpoly_of_upperTriangular A upper]
    simp [A, Fin.prod_univ_three, Matrix.cons_val_two, Polynomial.C_ofNat]
    ring
  have projection (x : Fin 3 → ℝ) : P *ᵥ x ∈ End.maxGenEigenspace A.toLin' (-1) ∧
      x - P *ᵥ x ∈ End.maxGenEigenspace A.toLin' 2 := by
    rw [gline, gplane]
    have hp : P *ᵥ x = ((x 2 - 3 * x 1) / 9) • ![1, -3, 0] := by
      rw [show P = (1 / 9 : ℝ) • B ^ 2 by rfl, Matrix.smul_mulVec, applyB2, smul_smul]
      congr 1
      ring
    rw [hp]
    simp [Matrix.cons_val_two]
    constructor <;> ring
  have hU : IsUnit U := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_three]
    norm_num [U, Matrix.cons_val_two]
  have hAU : A * U = U * J := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [A, U, J, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons] <;>
      norm_num [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  exact ⟨hpoly, gplane, gline, applyB2, projection, hU, hAU⟩

/-- The real eigenvalue and generalized eigenspace of the mixed example, with
its full complex diagonalization in the basis displayed in the solution. -/
theorem jordan_mixed_real_and_complex_basis :
    let A : Matrix (Fin 3) (Fin 3) ℝ := !![2, 1, 0; 0, 0, -1; 0, 1, 0]
    let C := A.map (algebraMap ℝ ℂ)
    let i := Complex.I
    let U : Matrix (Fin 3) (Fin 3) ℂ :=
      !![1, 1, 1; 0, i - 2, -i - 2; 0, -i * (i - 2), i * (-i - 2)]
    let J : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![2, i, -i]
    A.charpoly = (X - 2) * (X ^ 2 + 1) ∧
      (∀ μ : ℝ, End.HasEigenvalue A.toLin' μ ↔ μ = 2) ∧
      (∀ x : Fin 3 → ℝ, x ∈ End.maxGenEigenspace A.toLin' 2 ↔ x 1 = 0 ∧ x 2 = 0) ∧
      End.maxGenEigenspace A.toLin' 2 ≠ ⊤ ∧
      IsUnit U ∧ C * U = U * J := by
  intro A C i U J
  have hpoly : A.charpoly = (X - 2) * (X ^ 2 + 1) := by
    rw [Matrix.charpoly, Matrix.det_fin_three]
    simp [Matrix.charmatrix, A, Matrix.scalar_apply,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, RingHom.mapMatrix_apply,
      Polynomial.C_ofNat]
    ring
  have roots (μ : ℝ) : End.HasEigenvalue A.toLin' μ ↔ μ = 2 := by
    have hlin : (Matrix.toLin' A).charpoly = A.charpoly := by
      rw [← LinearMap.charpoly_toMatrix A.toLin' (Pi.basisFun ℝ (Fin 3)),
        LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']
    rw [End.hasEigenvalue_iff_isRoot_charpoly, hlin, hpoly]
    simp [Polynomial.IsRoot]
    constructor
    · intro h
      have hp := sq_nonneg μ
      rcases h with h | h
      · linarith
      · linarith
    · intro h
      left
      linarith
  let B := A - (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
  have hB : B = !![0, 1, 0; 0, -2, -1; 0, 1, -2] := by
    ext j k
    fin_cases j <;> fin_cases k <;>
      norm_num [A, B, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.ofNat_apply,
        Matrix.cons_val_two]
  have applyB (x : Fin 3 → ℝ) : B *ᵥ x = ![x 1, -2 * x 1 - x 2, x 1 - 2 * x 2] := by
    rw [hB]
    funext j
    fin_cases j <;> simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply]
    · change 0 * x 0 + 1 * x 1 + 0 * x 2 = x 1
      ring
    · change 0 * x 0 + (-2) * x 1 + (-1) * x 2 = -2 * x 1 - x 2
      ring
    · change 0 * x 0 + 1 * x 1 + (-2) * x 2 = x 1 - 2 * x 2
      ring
  have applyB3 (x : Fin 3 → ℝ) :
      B ^ 3 *ᵥ x = ![3 * x 1 + 4 * x 2, -2 * x 1 - 11 * x 2, 11 * x 1 - 2 * x 2] := by
    rw [pow_succ, pow_succ, pow_one, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      applyB, applyB, applyB]
    funext j
    fin_cases j <;> simp [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  have gaxis (x : Fin 3 → ℝ) : x ∈ End.maxGenEigenspace A.toLin' 2 ↔ x 1 = 0 ∧ x 2 = 0 := by
    rw [mem_maxGenEigenspace_coordinates, show A - (2 : ℝ) • 1 = B by rfl, applyB3]
    constructor
    · intro h
      have h1 := congrFun h (1 : Fin 3)
      have h2 := congrFun h (2 : Fin 3)
      change -2 * x 1 - 11 * x 2 = 0 at h1
      change 11 * x 1 - 2 * x 2 = 0 at h2
      constructor <;> linarith
    · rintro ⟨h, k⟩
      funext j
      fin_cases j <;> simp [h, k, Matrix.cons_val_two]
  have gproper : End.maxGenEigenspace A.toLin' 2 ≠ ⊤ := by
    intro h
    have hx : (![(0 : ℝ), 1, 0] : Fin 3 → ℝ) ∈ End.maxGenEigenspace A.toLin' 2 := by
      rw [h]
      exact Submodule.mem_top
    have hx1 := ((gaxis _).mp hx).1
    norm_num at hx1
  have sqi : i ^ 2 = -1 := Complex.I_sq
  have cube : i ^ 3 = -i := by
    rw [pow_succ, sqi, neg_one_mul]
  have hdet : U.det = 10 * i := by
    rw [Matrix.det_fin_three]
    simp [U, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linear_combination (-2 * i) * sqi
  have hi : i ≠ 0 := Complex.I_ne_zero
  have hU : IsUnit U := by
    rw [Matrix.isUnit_iff_isUnit_det, hdet, isUnit_iff_ne_zero]
    exact mul_ne_zero (by norm_num) hi
  have hC : C = !![(2 : ℂ), 1, 0; 0, 0, -1; 0, 1, 0] := by
    ext j k
    fin_cases j <;> fin_cases k <;>
      norm_num [C, A, Matrix.map_apply, Complex.coe_algebraMap, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
    exact map_ofNat (algebraMap ℝ ℂ) 2
  have hCU : C * U = U * J := by
    rw [hC]
    ext j k
    fin_cases j <;> fin_cases k <;>
      norm_num [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three, U, J, Matrix.diagonal_apply,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
      first
      | ring1
      | (ring_nf; simp [sqi, cube, sub_eq_add_neg])
  exact ⟨hpoly, roots, gaxis, gproper, hU, hCU⟩

end MathLibrary.LinearAlgebra
