import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-!
# Definite generalized eigenvalues and joint congruence

The positive definite metric gives a canonical change of coordinates. It sends
an actual matrix-pencil eigenvector to an ordinary Hermitian eigenvector.
-/

open Matrix Module
open scoped Matrix MatrixOrder ComplexOrder BigOperators InnerProductSpace

namespace MathLibrary.LinearAlgebra.DefiniteGeneralizedEigenvalues

variable {K : Type*} [RCLike K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The form with metric `B`, conjugate linear in the first coordinate. -/
def metric_inner (B : Matrix ι ι K) (x y : ι → K) : K := star x ⬝ᵥ (B *ᵥ y)

/-- A finite pencil eigenvector is nonzero and satisfies `Ax = μBx`. -/
def IsPencilEigenvector (A B : Matrix ι ι K) (μ : K) (x : ι → K) : Prop :=
  x ≠ 0 ∧ A *ᵥ x = μ • (B *ᵥ x)

/-- The inverse of the canonical positive square root of the metric matrix. -/
noncomputable def whitening (B : Matrix ι ι K) : Matrix ι ι K := (CFC.sqrt B)⁻¹

/-- The ordinary matrix for the generalized problem in Euclidean coordinates. -/
noncomputable def whitened_matrix (A B : Matrix ι ι K) : Matrix ι ι K :=
  whitening B * A * whitening B

private theorem sqrt_is_pos_def {B : Matrix ι ι K} (hB : B.PosDef) : (CFC.sqrt B).PosDef :=
  hB.isStrictlyPositive.sqrt.posDef

private theorem sqrt_sq {B : Matrix ι ι K} (hB : B.PosDef) : CFC.sqrt B * CFC.sqrt B = B :=
  CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg

/-- The canonical change of coordinates and its inverse are two-sided inverses. -/
theorem whitening_inverse {B : Matrix ι ι K} (hB : B.PosDef) :
    whitening B * CFC.sqrt B = 1 ∧ CFC.sqrt B * whitening B = 1 := by
  have hu := (Matrix.isUnit_iff_isUnit_det (A := CFC.sqrt B)).mp (sqrt_is_pos_def hB).isUnit
  exact ⟨Matrix.nonsing_inv_mul _ hu, Matrix.mul_nonsing_inv _ hu⟩

private theorem whitening_is_unit {B : Matrix ι ι K} (hB : B.PosDef) : IsUnit (whitening B) := by
  obtain ⟨h₁, h₂⟩ := whitening_inverse hB
  exact ⟨⟨whitening B, CFC.sqrt B, h₁, h₂⟩, rfl⟩

private theorem whitening_is_hermitian {B : Matrix ι ι K} (hB : B.PosDef) : (whitening B).IsHermitian :=
  (sqrt_is_pos_def hB).isHermitian.inv

private theorem whitening_mul_metric {B : Matrix ι ι K} (hB : B.PosDef) :
    whitening B * B = CFC.sqrt B := by
  calc
    whitening B * B = whitening B * (CFC.sqrt B * CFC.sqrt B) := congrArg _ (sqrt_sq hB).symm
    _ = CFC.sqrt B := by rw [← Matrix.mul_assoc, (whitening_inverse hB).1, Matrix.one_mul]

private theorem metric_mul_whitening {B : Matrix ι ι K} (hB : B.PosDef) :
    B * whitening B = CFC.sqrt B := by
  calc
    B * whitening B = (CFC.sqrt B * CFC.sqrt B) * whitening B := congrArg (· * whitening B) (sqrt_sq hB).symm
    _ = CFC.sqrt B := by rw [Matrix.mul_assoc, (whitening_inverse hB).2, Matrix.mul_one]

/-- The inverse square root takes the metric matrix to the identity by congruence. -/
theorem whitening_congruence {B : Matrix ι ι K} (hB : B.PosDef) :
    (whitening B)ᴴ * B * whitening B = 1 := by
  rw [(whitening_is_hermitian hB).eq, whitening_mul_metric hB, (whitening_inverse hB).2]

/-- Multiplication by the positive square root identifies the metric pairing
with the ordinary inner product, including the actual vector coordinates. -/
theorem metric_inner_eq_sqrt {B : Matrix ι ι K} (hB : B.PosDef) (x y : ι → K) :
    metric_inner B x y = star (CFC.sqrt B *ᵥ x) ⬝ᵥ (CFC.sqrt B *ᵥ y) := by
  unfold metric_inner
  rw [Matrix.star_mulVec, (sqrt_is_pos_def hB).isHermitian.eq, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, sqrt_sq hB]

/-- The norm of the new metric is the Euclidean norm in the new coordinates. -/
theorem metric_norm_eq_sqrt {B : Matrix ι ι K} (hB : B.PosDef) (x : ι → K) :
    Real.sqrt (RCLike.re (metric_inner B x x)) = ‖(WithLp.toLp 2 (CFC.sqrt B *ᵥ x) : EuclideanSpace K ι)‖ := by
  rw [metric_inner_eq_sqrt hB, dotProduct_comm]
  change Real.sqrt (RCLike.re ⟪WithLp.toLp 2 (CFC.sqrt B *ᵥ x),
    WithLp.toLp 2 (CFC.sqrt B *ᵥ x)⟫_K) = _
  rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re, Real.sqrt_sq (norm_nonneg _)]

/-- The standardized pencil matrix is Hermitian. -/
theorem whitened_is_hermitian {A B : Matrix ι ι K} (hA : A.IsHermitian) (hB : B.PosDef) :
    (whitened_matrix A B).IsHermitian := by
  unfold whitened_matrix
  simpa only [(whitening_is_hermitian hB).eq] using
    Matrix.isHermitian_conjTranspose_mul_mul (whitening B) hA

/-- Standardizing preserves exactly the solution equation under the canonical
change of coordinates. This equation is valid for every scalar in the field. -/
theorem pencil_equation_iff_whitened {A B : Matrix ι ι K} (hB : B.PosDef) (μ : K) (x : ι → K) :
    A *ᵥ x = μ • (B *ᵥ x) ↔
      whitened_matrix A B *ᵥ (CFC.sqrt B *ᵥ x) = μ • (CFC.sqrt B *ᵥ x) := by
  have hH : whitened_matrix A B * CFC.sqrt B = whitening B * A := by
    rw [whitened_matrix, Matrix.mul_assoc (whitening B * A), (whitening_inverse hB).1, Matrix.mul_one]
  have hx : whitened_matrix A B *ᵥ (CFC.sqrt B *ᵥ x) = whitening B *ᵥ (A *ᵥ x) := by
    rw [Matrix.mulVec_mulVec, hH, ← Matrix.mulVec_mulVec]
  have hy : CFC.sqrt B *ᵥ x = whitening B *ᵥ (B *ᵥ x) := by
    rw [Matrix.mulVec_mulVec, whitening_mul_metric hB]
  conv_rhs => rw [hx, hy, ← Matrix.mulVec_smul]
  exact (Matrix.mulVec_injective_of_isUnit (whitening_is_unit hB)).eq_iff.symm

/-- The normalized pencil operator and its Hermitian standardized matrix are
related by the same invertible change of coordinates for every `A`. -/
theorem whitened_matrix_eq_conj {A B : Matrix ι ι K} (hB : B.PosDef) :
    whitened_matrix A B = CFC.sqrt B * (B⁻¹ * A) * whitening B := by
  have hInv : B⁻¹ = whitening B * whitening B := by
    calc
      B⁻¹ = (CFC.sqrt B * CFC.sqrt B)⁻¹ := congrArg Inv.inv (sqrt_sq hB).symm
      _ = whitening B * whitening B := Matrix.mul_inv_rev _ _
  rw [hInv, whitened_matrix]
  conv_rhs => rw [← Matrix.mul_assoc (CFC.sqrt B), ← Matrix.mul_assoc (CFC.sqrt B),
    (whitening_inverse hB).2, Matrix.one_mul]

/-- A coordinate spectral value is witnessed by a nonzero vector in the actual
matrix multiplication equation. -/
private theorem mem_matrix_spectrum_iff (A : Matrix ι ι K) (μ : K) :
    μ ∈ spectrum K A ↔ ∃ x : ι → K, x ≠ 0 ∧ A *ᵥ x = μ • x := by
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨x, hx⟩ := h.exists_hasEigenvector
    exact ⟨x, hx.2, hx.apply_eq_smul⟩
  · rintro ⟨x, hx, he⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr he, hx⟩

/-- A pencil value is equivalent to an actual spectral value after whitening.
The reverse implication uses the inverse square root to recover the vector. -/
theorem pencil_eigenvalue_iff_spectrum {A B : Matrix ι ι K} (hB : B.PosDef) (μ : K) :
    (∃ x, IsPencilEigenvector A B μ x) ↔ μ ∈ spectrum K (whitened_matrix A B) := by
  rw [mem_matrix_spectrum_iff]
  have hR := Matrix.mulVec_injective_of_isUnit (sqrt_is_pos_def hB).isUnit
  have hC := Matrix.mulVec_injective_of_isUnit (whitening_is_unit hB)
  constructor
  · rintro ⟨x, hx, hAx⟩
    refine ⟨CFC.sqrt B *ᵥ x, ?_, (pencil_equation_iff_whitened hB μ x).mp hAx⟩
    exact fun hz => hx (hR (hz.trans (Matrix.mulVec_zero _).symm))
  · rintro ⟨z, hz, hHz⟩
    let x := whitening B *ᵥ z
    refine ⟨x, fun hx => hz (hC (hx.trans (Matrix.mulVec_zero _).symm)), ?_⟩
    apply (pencil_equation_iff_whitened hB μ _).mpr
    change whitened_matrix A B *ᵥ (CFC.sqrt B *ᵥ (whitening B *ᵥ z)) =
      μ • (CFC.sqrt B *ᵥ (whitening B *ᵥ z))
    have hz' : CFC.sqrt B *ᵥ (whitening B *ᵥ z) = z := by
      rw [Matrix.mulVec_mulVec, (whitening_inverse hB).2, Matrix.one_mulVec]
    rwa [hz']

/-- The entire finite spectrum of a definite Hermitian pencil consists of the
real Hermitian eigenvalue list, over either scalar field. -/
theorem pencil_eigenvalue_iff_real_list {A B : Matrix ι ι K} (hA : A.IsHermitian) (hB : B.PosDef) (μ : K) :
    (∃ x, IsPencilEigenvector A B μ x) ↔ ∃ i, μ = ((whitened_is_hermitian hA hB).eigenvalues i : K) := by
  rw [pencil_eigenvalue_iff_spectrum hB, (whitened_is_hermitian hA hB).spectrum_eq_image_range]
  constructor
  · rintro ⟨r, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, rfl⟩

/-- The characteristic polynomial of the normalized pencil counts the same
finite eigenvalues with their full algebraic multiplicities. -/
theorem pencil_charpoly {A B : Matrix ι ι K} (hA : A.IsHermitian) (hB : B.PosDef) :
    (B⁻¹ * A).charpoly = ∏ i, (Polynomial.X - Polynomial.C ((whitened_is_hermitian hA hB).eigenvalues i : K)) := by
  have h : (whitened_matrix A B).charpoly = (B⁻¹ * A).charpoly := by
    rw [whitened_matrix_eq_conj hB, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
      (whitening_inverse hB).1, Matrix.one_mul]
  exact h.symm.trans (whitened_is_hermitian hA hB).charpoly_eq

/-- The normalized generalized eigenvectors are the columns of one invertible
matrix simultaneously putting the metric and the form in the stated diagonal form. -/
theorem exists_pencil_eigenbasis {A B : Matrix ι ι K} (hA : A.IsHermitian) (hB : B.PosDef) :
    ∃ (S : Matrix ι ι K) (values : ι → ℝ), IsUnit S ∧ Sᴴ * B * S = 1 ∧
      Sᴴ * A * S = Matrix.diagonal (fun i => (values i : K)) ∧
      (∀ i, IsPencilEigenvector A B (values i : K) (S.col i)) ∧
      ∀ i j, metric_inner B (S.col i) (S.col j) = if i = j then 1 else 0 := by
  let H := whitened_matrix A B
  let hH := whitened_is_hermitian hA hB
  let Q : Matrix ι ι K := hH.eigenvectorUnitary
  let C := whitening B
  let S := C * Q
  let values := hH.eigenvalues
  have hQ : Qᴴ * Q = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hQ' : Q * Qᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hQH : Qᴴ * H * Q = Matrix.diagonal (fun i => (values i : K)) :=
    by simpa only [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose, Function.comp_apply] using
      hH.conjStarAlgAut_star_eigenvectorUnitary
  have hS : IsUnit S := (whitening_is_unit hB).mul ⟨⟨Q, Qᴴ, hQ', hQ⟩, rfl⟩
  have hSB : Sᴴ * B * S = 1 := by
    change (C * Q)ᴴ * B * (C * Q) = 1
    rw [Matrix.conjTranspose_mul]
    calc
      Qᴴ * Cᴴ * B * (C * Q) = Qᴴ * (Cᴴ * B * C) * Q := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [whitening_congruence hB, Matrix.mul_one, hQ]
  have hSA : Sᴴ * A * S = Matrix.diagonal (fun i => (values i : K)) := by
    change (C * Q)ᴴ * A * (C * Q) = _
    rw [Matrix.conjTranspose_mul, (whitening_is_hermitian hB).eq]
    calc
      Qᴴ * C * A * (C * Q) = Qᴴ * H * Q := by simp only [H, C, whitened_matrix, Matrix.mul_assoc]
      _ = _ := hQH
  have hcol (i j : ι) : metric_inner B (S.col i) (S.col j) = if i = j then 1 else 0 := by
    have he := congrFun (congrFun hSB i) j
    rw [Matrix.one_apply] at he
    rw [metric_inner, Matrix.dotProduct_mulVec]
    exact he
  refine ⟨S, values, hS, hSB, hSA, ?_, hcol⟩
  intro i
  have hi : S.col i ≠ 0 := by
    intro hz
    have he := hcol i i
    rw [hz, metric_inner, star_zero, zero_dotProduct, if_pos rfl] at he
    exact zero_ne_one he
  have hSH : IsUnit Sᴴ := hS.star
  have hMat : A * S = B * S * Matrix.diagonal (fun j => (values j : K)) := by
    apply (IsUnit.mul_left_cancel hSH)
    rw [← Matrix.mul_assoc, hSA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hSB, Matrix.one_mul]
  refine ⟨hi, ?_⟩
  funext j
  have he := congrFun (congrFun hMat j) i
  rw [Matrix.mul_diagonal] at he
  exact he.trans (mul_comm _ _)

end MathLibrary.LinearAlgebra.DefiniteGeneralizedEigenvalues
