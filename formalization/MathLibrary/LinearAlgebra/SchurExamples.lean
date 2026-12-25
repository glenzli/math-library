import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Ring

namespace MathLibrary.LinearAlgebra

open Filter Matrix Module Polynomial
open scoped Matrix Topology

/-- The specified orthogonal basis puts the eigenvalue minus one first
and gives the upper-triangular matrix in the exercise's solution. -/
theorem reordered_real_schur_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![2, 3; 0, -1]
    let q := (Real.sqrt 2)⁻¹
    let Q : Matrix (Fin 2) (Fin 2) ℝ := q • !![-1, 1; 1, 1]
    let T : Matrix (Fin 2) (Fin 2) ℝ := !![-1, -3; 0, 2]
    Qᵀ * Q = 1 ∧ A * Q = Q * T ∧ Qᵀ * A * Q = T := by
  intro A q Q T
  have hq : q ^ 2 = 1 / 2 := by
    dsimp [q]
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have horth : Qᵀ * Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Q, Matrix.transpose_apply, Matrix.mul_apply, Matrix.one_apply,
        Fin.sum_univ_two] <;> nlinarith only [hq]
  have hchange : A * Q = Q * T := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, Q, T, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  refine ⟨horth, hchange, ?_⟩
  rw [Matrix.mul_assoc, hchange, ← Matrix.mul_assoc, horth, Matrix.one_mul]

/-- The rotation by π/8 equalizes the two diagonal entries. The off-diagonal
product and the spectrum follow from the actual determinant and characteristic polynomial. -/
theorem rotated_two_dimensional_schur_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![2, -3; 1, 0]
    let c := Real.cos (Real.pi / 8)
    let s := Real.sin (Real.pi / 8)
    let Q : Matrix (Fin 2) (Fin 2) ℝ := !![c, -s; s, c]
    let T := Qᵀ * A * Q
    let C := A.map Complex.ofRealHom
    Qᵀ * Q = 1 ∧ T 0 0 = 1 ∧ T 1 1 = 1 ∧ T 0 1 * T 1 0 = -2 ∧
      ∀ z : ℂ, End.HasEigenvalue C.toLin' z ↔
        z = 1 + Complex.I * (Real.sqrt 2 : ℂ) ∨ z = 1 - Complex.I * (Real.sqrt 2 : ℂ) := by
  intro A c s Q T C
  have hunit : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq (Real.pi / 8)
  have hangle : 2 * (Real.pi / 8) = Real.pi / 4 := by ring
  have hdiag : c ^ 2 - s ^ 2 = 2 * s * c := by
    have eq : Real.cos (2 * (Real.pi / 8)) = Real.sin (2 * (Real.pi / 8)) := by
      rw [hangle, Real.cos_pi_div_four, Real.sin_pi_div_four]
    rw [Real.cos_two_mul, Real.sin_two_mul] at eq
    change 2 * c ^ 2 - 1 = 2 * s * c at eq
    linarith only [hunit, eq]
  have horth : Qᵀ * Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Q, Matrix.transpose_apply, Matrix.mul_apply, Matrix.one_apply,
        Fin.sum_univ_two] <;> nlinarith only [hunit]
  have h00 : T 0 0 = 1 := by
    change (Qᵀ * A * Q) 0 0 = 1
    norm_num [Q, A, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    nlinarith only [hunit, hdiag]
  have h11 : T 1 1 = 1 := by
    change (Qᵀ * A * Q) 1 1 = 1
    norm_num [Q, A, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    nlinarith only [hunit, hdiag]
  have hdetQ : Q.det = 1 := by
    rw [Matrix.det_fin_two]
    norm_num [Q]
    nlinarith only [hunit]
  have hdetA : A.det = 3 := by
    rw [Matrix.det_fin_two]
    norm_num [A]
  have hdetT : T.det = 3 := by
    change (Qᵀ * A * Q).det = 3
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdetQ, hdetA]
    norm_num
  have hoff : T 0 1 * T 1 0 = -2 := by
    rw [Matrix.det_fin_two, h00, h11] at hdetT
    linarith only [hdetT]
  have hC : C = !![(2 : ℂ), -3; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [C, A, Matrix.map_apply, Complex.ofRealHom]
  have hpoly : (Matrix.toLin' C).charpoly = (X - 1) ^ 2 + 2 := by
    rw [← LinearMap.charpoly_toMatrix C.toLin' (Pi.basisFun ℂ (Fin 2)),
      LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin', hC,
      Matrix.charpoly, Matrix.det_fin_two]
    norm_num [Matrix.charmatrix, Matrix.scalar_apply, RingHom.mapMatrix_apply,
      Polynomial.C_ofNat]
    ring
  let w : ℂ := Complex.I * (Real.sqrt 2 : ℂ)
  have hw : w ^ 2 = -2 := by
    have hsqrt : (↑(Real.sqrt 2) : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    rw [show w = Complex.I * (Real.sqrt 2 : ℂ) by rfl, mul_pow, Complex.I_sq, hsqrt]
    norm_num
  refine ⟨horth, h00, h11, hoff, fun z ↦ ?_⟩
  rw [End.hasEigenvalue_iff_isRoot_charpoly, hpoly]
  change ((X - 1) ^ 2 + 2 : Polynomial ℂ).eval z = 0 ↔ z = 1 + w ∨ z = 1 - w
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
  constructor
  · intro h
    have hm : (z - 1 - w) * (z - 1 + w) = 0 := by
      calc
        _ = (z - 1) ^ 2 - w ^ 2 := by ring
        _ = 0 := by rw [hw, sub_neg_eq_add, h]
    rcases mul_eq_zero.mp hm with h1 | h2
    · left
      linear_combination h1
    · right
      linear_combination h2
  · rintro (rfl | rfl) <;> linear_combination hw

private theorem half_diagonal_upper_power (M : ℝ) (k : ℕ) :
    let r : ℝ := 1 / 2
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![r, M; 0, r]
    A ^ k = !![r ^ k, (2 * M) * (k : ℝ) * r ^ k; 0, r ^ k] := by
  intro r A
  induction k with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, r, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
    ring

/-- Exact powers, decay of both coordinates, and strict first-step expansion
in the stated upper-triangular example. The norms use Euclidean coordinates. -/
theorem small_eigenvalues_transient_growth_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 4; 0, 1 / 2]
    let e : Fin 2 → ℝ := ![0, 1]
    let e₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 e
    (∀ k : ℕ, A ^ k *ᵥ e = ![4 * k * (2 : ℝ) ^ (1 - (k : ℤ)), (2 : ℝ) ^ (-(k : ℤ))]) ∧
      Tendsto (fun k : ℕ ↦ (A ^ k *ᵥ e) 0) atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ (A ^ k *ᵥ e) 1) atTop (𝓝 0) ∧
      ‖e₂‖ = 1 ∧ ‖A.toEuclideanLin e₂‖ = Real.sqrt (65 / 4) ∧
      ‖e₂‖ < ‖A.toEuclideanLin e₂‖ := by
  intro A e e₂
  have ha (k : ℕ) : A ^ k = !![(1 / 2) ^ k, 8 * (k : ℝ) * (1 / 2) ^ k; 0, (1 / 2) ^ k] := by
    simpa only [show (2 : ℝ) * 4 = 8 by norm_num] using half_diagonal_upper_power 4 k
  have hv (k : ℕ) : A ^ k *ᵥ e = ![8 * (k : ℝ) * (1 / 2) ^ k, (1 / 2) ^ k] := by
    rw [ha]
    funext i
    fin_cases i <;> simp [e, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hp (k : ℕ) : (2 : ℝ) ^ (-(k : ℤ)) = (1 / 2) ^ k := by
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    ring
  have powers (k : ℕ) :
      A ^ k *ᵥ e = ![4 * k * (2 : ℝ) ^ (1 - (k : ℤ)), (2 : ℝ) ^ (-(k : ℤ))] := by
    rw [hv, hp, sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), hp, zpow_one]
    congr 1
    ring
  have decay₁ : Tendsto (fun k : ℕ ↦ (A ^ k *ᵥ e) 0) atTop (𝓝 0) := by
    have h := tendsto_self_mul_const_pow_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    simpa [hv, mul_assoc] using h.const_mul (8 : ℝ)
  have decay₂ : Tendsto (fun k : ℕ ↦ (A ^ k *ᵥ e) 1) atTop (𝓝 0) := by
    simpa [hv] using tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have input : ‖e₂‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    norm_num [e₂, e, Fin.sum_univ_two]
  have output : ‖A.toEuclideanLin e₂‖ = Real.sqrt (65 / 4) := by
    change ‖(Matrix.toLpLin 2 2 A) (WithLp.toLp 2 e)‖ = Real.sqrt (65 / 4)
    rw [Matrix.toLpLin_toLp, Matrix.toLin'_apply, ← pow_one A, hv, EuclideanSpace.norm_eq]
    norm_num [Fin.sum_univ_two, Real.norm_eq_abs]
  refine ⟨powers, decay₁, decay₂, input, output, ?_⟩
  rw [input, output]
  simpa using Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 65 / 4)

end MathLibrary.LinearAlgebra
