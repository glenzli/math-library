import MathLibrary.LinearAlgebra.PolarDecomposition
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Lagrange

/-!
# Hermitian matrix functions and their divided differences

The scalar divided difference includes the derivative on a repeated eigenvalue.
Mixed spectral coordinates compare two distinct Hermitian matrix functions.
Finite Hermite interpolation transfers the polynomial derivative to a general
function differentiable at the spectral nodes.
-/

set_option autoImplicit false

namespace MathLibrary.LinearAlgebra.MatrixFunctionDerivatives

section ScalarAndMixedSpectralCoordinates

open Matrix Function RCLike
open scoped NNReal BigOperators Matrix.Norms.L2Operator
open MathLibrary.LinearAlgebra.PolarDecomposition (frobeniusSq frobeniusSq_eq_re_trace frobeniusSq_eq_norm_sq)

/-- The scalar first divided difference, including its confluent value. -/
noncomputable def firstDividedDifference (f : ℝ → ℝ) (x y : ℝ) : ℝ :=
  if x = y then deriv f x else (f x - f y) / (x - y)

@[simp]
theorem firstDividedDifference_self (f : ℝ → ℝ) (x : ℝ) :
    firstDividedDifference f x x = deriv f x := by
  simp [firstDividedDifference]

theorem firstDividedDifference_of_ne (f : ℝ → ℝ) {x y : ℝ} (h : x ≠ y) :
    firstDividedDifference f x y = (f x - f y) / (x - y) := by
  simp [firstDividedDifference, h]

theorem firstDividedDifference_comm (f : ℝ → ℝ) (x y : ℝ) :
    firstDividedDifference f x y = firstDividedDifference f y x := by
  by_cases h : x = y
  · subst y
    rfl
  · rw [firstDividedDifference_of_ne f h, firstDividedDifference_of_ne f (Ne.symm h),
      ← neg_sub (f x) (f y), ← neg_sub x y, neg_div_neg_eq]

theorem firstDividedDifference_pow (k : ℕ) (x y : ℝ) :
    firstDividedDifference (fun t => t ^ k) x y =
      ∑ j ∈ Finset.range k, x ^ (k - 1 - j) * y ^ j := by
  by_cases h : x = y
  · subst y
    rw [firstDividedDifference_self, (hasDerivAt_pow k x).deriv, ← geom_sum₂_self]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · rw [firstDividedDifference_of_ne _ h]
    apply (div_eq_iff (sub_ne_zero.mpr h)).2
    have he := geom_sum₂_mul x y k
    rw [← he]
    rw [geom_sum₂_comm x y k]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

section SpectralCoordinates

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Operator-norm matrices over an RCLike field also form a real normed space. -/
noncomputable scoped instance matrixRealOperatorNormedSpace :
    NormedSpace ℝ (Matrix n n 𝕜) where
  norm_smul_le a Z := by
    have hs : a • Z = (a : 𝕜) • Z := by
      ext i j
      simp only [Matrix.smul_apply, RCLike.real_smul_eq_coe_mul, smul_eq_mul]
    rw [hs, norm_smul, RCLike.norm_ofReal, Real.norm_eq_abs]

open scoped MatrixFunctionDerivatives

private theorem unitary_adjoint_mul (U : unitary (Matrix n n 𝕜)) : U.valᴴ * U.val = 1 :=
  Unitary.coe_star_mul_self U

private theorem unitary_mul_adjoint (U : unitary (Matrix n n 𝕜)) : U.val * U.valᴴ = 1 :=
  Unitary.coe_mul_star_self U

/-- The Hermitian matrix with given real spectral coordinates in a unitary basis. -/
noncomputable def unitaryDiagonal (U : unitary (Matrix n n 𝕜)) (s : n → ℝ) : Matrix n n 𝕜 :=
  U.val * Matrix.diagonal (fun i => (s i : 𝕜)) * U.valᴴ

theorem unitaryDiagonal_isHermitian (U : unitary (Matrix n n 𝕜)) (s : n → ℝ) :
    (unitaryDiagonal U s).IsHermitian := by
  change (unitaryDiagonal U s)ᴴ = unitaryDiagonal U s
  have hs : star (fun i => (s i : 𝕜)) = fun i => (s i : 𝕜) := by
    funext i
    simp [Pi.star_apply, RCLike.star_def]
  rw [unitaryDiagonal, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose, hs, Matrix.mul_assoc]

theorem unitaryDiagonal_eigenvalues (A : Matrix n n 𝕜) (hA : A.IsHermitian) :
    unitaryDiagonal hA.eigenvectorUnitary hA.eigenvalues = A :=
  hA.spectral_theorem.symm

theorem cfc_eq_unitaryDiagonal (A : Matrix n n 𝕜) (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f A = unitaryDiagonal hA.eigenvectorUnitary (f ∘ hA.eigenvalues) :=
  hA.cfc_eq f

private theorem true_norm_unitary [Nonempty n] (U : unitary (Matrix n n 𝕜)) :
    ‖U.val‖ = 1 :=
  CStarRing.norm_of_mem_unitary U.property

/-- Mixed spectral coordinates of a difference. Left and right bases may be unrelated. -/
theorem mixed_unitaryDiagonal_sub_apply (U V : unitary (Matrix n n 𝕜)) (a b : n → ℝ) (i j : n) :
    (U.valᴴ * (unitaryDiagonal U a - unitaryDiagonal V b) * V.val) i j =
      ((a i - b j : ℝ) : 𝕜) * (U.valᴴ * V.val) i j := by
  have hleft : U.valᴴ * unitaryDiagonal U a * V.val =
      Matrix.diagonal (fun k => (a k : 𝕜)) * (U.valᴴ * V.val) := by
    simp only [unitaryDiagonal, ← Matrix.mul_assoc, unitary_adjoint_mul, one_mul]
  have hright : U.valᴴ * unitaryDiagonal V b * V.val =
      (U.valᴴ * V.val) * Matrix.diagonal (fun k => (b k : 𝕜)) := by
    simp only [unitaryDiagonal, ← Matrix.mul_assoc]
    rw [Matrix.mul_assoc ((U.valᴴ * V.val) * Matrix.diagonal (fun k => (b k : 𝕜))),
      unitary_adjoint_mul, mul_one]
  rw [mul_sub, sub_mul, hleft, hright, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    RCLike.ofReal_sub, sub_mul, mul_comm ((U.valᴴ * V.val) i j)]

/-- Frobenius norm squared is invariant under changing each coordinate basis independently. -/
theorem frobeniusSq_unitary_coordinates (U V : unitary (Matrix n n 𝕜)) (Z : Matrix n n 𝕜) :
    frobeniusSq (U.valᴴ * Z * V.val) = frobeniusSq Z := by
  rw [frobeniusSq_eq_re_trace, frobeniusSq_eq_re_trace]
  have h : (U.valᴴ * Z * V.val)ᴴ * (U.valᴴ * Z * V.val) = V.valᴴ * (Zᴴ * Z) * V.val := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (V.valᴴ * Zᴴ), unitary_mul_adjoint, mul_one]
  rw [h, Matrix.trace_mul_comm, ← Matrix.mul_assoc, unitary_mul_adjoint, one_mul]

/-- The squared Frobenius Lipschitz inequality only needs the scalar inequality
on pairs drawn from the two spectra. -/
theorem frobeniusSq_cfc_sub_le (A B : Matrix n n 𝕜) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (f : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ i j, |f (hA.eigenvalues i) - f (hB.eigenvalues j)| ≤
      C * |hA.eigenvalues i - hB.eigenvalues j|) :
    frobeniusSq (cfc f A - cfc f B) ≤ C ^ 2 * frobeniusSq (A - B) := by
  let U := hA.eigenvectorUnitary
  let V := hB.eigenvectorUnitary
  have hsmall (i j : n) :
      ‖(U.valᴴ * (cfc f A - cfc f B) * V.val) i j‖ ^ 2 ≤
        C ^ 2 * ‖(U.valᴴ * (A - B) * V.val) i j‖ ^ 2 := by
    have h1 : (U.valᴴ * (cfc f A - cfc f B) * V.val) i j =
        ((f (hA.eigenvalues i) - f (hB.eigenvalues j) : ℝ) : 𝕜) * (U.valᴴ * V.val) i j := by
      rw [cfc_eq_unitaryDiagonal A hA f, cfc_eq_unitaryDiagonal B hB f]
      exact mixed_unitaryDiagonal_sub_apply U V _ _ i j
    have h2 : (U.valᴴ * (A - B) * V.val) i j =
        ((hA.eigenvalues i - hB.eigenvalues j : ℝ) : 𝕜) * (U.valᴴ * V.val) i j := by
      conv_lhs => rw [← unitaryDiagonal_eigenvalues A hA, ← unitaryDiagonal_eigenvalues B hB]
      exact mixed_unitaryDiagonal_sub_apply U V _ _ i j
    rw [h1, h2, norm_mul, norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal, ← mul_pow]
    refine (sq_le_sq₀ (mul_nonneg (abs_nonneg _) (norm_nonneg _))
      (mul_nonneg hC (mul_nonneg (abs_nonneg _) (norm_nonneg _)))).2 ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h i j) (norm_nonneg _)
  rw [← frobeniusSq_unitary_coordinates U V (cfc f A - cfc f B),
    ← frobeniusSq_unitary_coordinates U V (A - B)]
  unfold frobeniusSq
  simp only [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hsmall i j

end SpectralCoordinates

section Frobenius

open scoped Matrix.Norms.Frobenius

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- 「Frobenius 范数下的标量 Lipschitz 界」. A scalar Lipschitz bound on a set
containing both spectra gives the same bound in Frobenius norm. -/
theorem frobenius_cfc_sub_le (A B : Matrix n n 𝕜) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (f : ℝ → ℝ) (C : ℝ≥0) (s : Set ℝ)
    (ha : spectrum ℝ A ⊆ s) (hb : spectrum ℝ B ⊆ s)
    (hf : LipschitzOnWith C f s) :
    ‖cfc f A - cfc f B‖ ≤ (C : ℝ) * ‖A - B‖ := by
  have ha' (i : n) : hA.eigenvalues i ∈ s :=
    ha (by rw [hA.spectrum_real_eq_range_eigenvalues]; exact ⟨i, rfl⟩)
  have hb' (j : n) : hB.eigenvalues j ∈ s :=
    hb (by rw [hB.spectrum_real_eq_range_eigenvalues]; exact ⟨j, rfl⟩)
  have h (i j : n) := hf.dist_le_mul _ (ha' i) _ (hb' j)
  have hs := frobeniusSq_cfc_sub_le A B hA hB f C C.property
    (fun i j => by simpa only [Real.dist_eq] using h i j)
  rw [frobeniusSq_eq_norm_sq, frobeniusSq_eq_norm_sq, ← mul_pow] at hs
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg C.property (norm_nonneg _))).mp hs

end Frobenius

end ScalarAndMixedSpectralCoordinates

section FirstJetInterpolation

open Polynomial
open scoped Polynomial

/-- A finite set of real nodes admits simultaneous value and first-derivative interpolation. -/
theorem exists_polynomial_matching_first_jets (s : Finset ℝ) (f df : ℝ → ℝ) :
    ∃ p : ℝ[X], ∀ x ∈ s, p.eval x = f x ∧ p.derivative.eval x = df x := by
  classical
  let b (i : ℝ) := (Lagrange.basis s id i)^2
  let d (i : ℝ) := (X - C i) * b i
  let a (i : ℝ) := b i - C ((b i).derivative.eval i) * d i
  have hb_self (i : ℝ) (hi : i ∈ s) : (b i).eval i = 1 := by
    have hb : (Lagrange.basis s id i).eval i = 1 :=
      Lagrange.eval_basis_self (v := id) (fun _ _ _ _ h => h) hi
    simp [b, hb]
  have hb_ne (i j : ℝ) (hij : i ≠ j) (hj : j ∈ s) : (b i).eval j = 0 := by
    have hb : (Lagrange.basis s id i).eval j = 0 :=
      Lagrange.eval_basis_of_ne (v := id) hij hj
    simp [b, hb]
  have hb'_ne (i j : ℝ) (hij : i ≠ j) (hj : j ∈ s) : (b i).derivative.eval j = 0 := by
    have hb : (Lagrange.basis s id i).eval j = 0 :=
      Lagrange.eval_basis_of_ne (v := id) hij hj
    simp [b, pow_two, Polynomial.derivative_mul, hb]
  have hd_self (i : ℝ) : (d i).eval i = 0 := by simp [d]
  have hd_ne (i j : ℝ) (hij : i ≠ j) (hj : j ∈ s) : (d i).eval j = 0 := by
    simp [d, hb_ne i j hij hj]
  have hd'_self (i : ℝ) (hi : i ∈ s) : (d i).derivative.eval i = 1 := by
    simp [d, Polynomial.derivative_mul, Polynomial.derivative_sub, hb_self i hi]
  have hd'_ne (i j : ℝ) (hij : i ≠ j) (hj : j ∈ s) : (d i).derivative.eval j = 0 := by
    simp [d, Polynomial.derivative_mul, Polynomial.derivative_sub, hb_ne i j hij hj, hb'_ne i j hij hj]
  have ha_self (i : ℝ) (hi : i ∈ s) : (a i).eval i = 1 := by
    simp [a, hb_self i hi, hd_self i]
  have ha_ne (i j : ℝ) (hij : i ≠ j) (hj : j ∈ s) : (a i).eval j = 0 := by
    simp [a, hb_ne i j hij hj, hd_ne i j hij hj]
  have ha'_self (i : ℝ) (hi : i ∈ s) : (a i).derivative.eval i = 0 := by
    simp [a, Polynomial.derivative_sub, Polynomial.derivative_mul, hd'_self i hi]
  have ha'_ne (i j : ℝ) (hij : i ≠ j) (hj : j ∈ s) : (a i).derivative.eval j = 0 := by
    simp [a, Polynomial.derivative_sub, Polynomial.derivative_mul, hb'_ne i j hij hj, hd'_ne i j hij hj]
  refine ⟨∑ i ∈ s, (C (f i) * a i + C (df i) * d i), fun j hj => ⟨?_, ?_⟩⟩
  · rw [Polynomial.eval_finset_sum, Finset.sum_eq_single j]
    · simp [ha_self j hj, hd_self j]
    · intro i _ hij
      simp [ha_ne i j hij hj, hd_ne i j hij hj]
    · exact fun h => (h hj).elim
  · rw [map_sum, Polynomial.eval_finset_sum, Finset.sum_eq_single j]
    · simp [Polynomial.derivative_add, Polynomial.derivative_mul, ha'_self j hj, hd'_self j hj]
    · intro i _ hij
      simp [Polynomial.derivative_add, Polynomial.derivative_mul, ha'_ne i j hij hj, hd'_ne i j hij hj]
    · exact fun h => (h hj).elim

end FirstJetInterpolation

section PolynomialDerivatives

open Matrix RCLike Polynomial
open scoped BigOperators Matrix.Norms.L2Operator RightActions

open scoped MatrixFunctionDerivatives

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private noncomputable def conjugation (U : unitary (Matrix n n 𝕜)) :
    Matrix n n 𝕜 ≃⋆ₐ[ℝ] Matrix n n 𝕜 :=
  Unitary.conjStarAlgAut ℝ _ U

private theorem conjugation_apply (U : unitary (Matrix n n 𝕜)) (Z : Matrix n n 𝕜) :
    conjugation U Z = U.val * Z * U.valᴴ := rfl

private theorem conjugation_symm_apply (U : unitary (Matrix n n 𝕜)) (Z : Matrix n n 𝕜) :
    (conjugation U).symm Z = U.valᴴ * Z * U.val :=
  Unitary.conjStarAlgAut_symm_apply U Z

private theorem conjugation_symm_unitaryDiagonal (U : unitary (Matrix n n 𝕜)) (s : n → ℝ) :
    (conjugation U).symm (unitaryDiagonal U s) = Matrix.diagonal (fun i => (s i : 𝕜)) :=
  (conjugation U).symm_apply_apply _

/-- The real-linear action of the divided differences in a unitary eigenbasis. -/
noncomputable def dividedDifferenceOperator (U : unitary (Matrix n n 𝕜)) (s : n → ℝ) (f : ℝ → ℝ) :
    Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜 :=
  let W : Matrix n n 𝕜 →ₗ[ℝ] Matrix n n 𝕜 :=
    { toFun := fun Z => Matrix.of (fun i j => firstDividedDifference f (s i) (s j) • Z i j)
      map_add' := fun X Y => by
        ext i j
        simp only [Matrix.of_apply, Matrix.add_apply, smul_add]
      map_smul' := fun c X => by
        ext i j
        simp only [Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply]
        exact smul_comm _ _ _ }
  ((conjugation U).toAlgEquiv.toLinearMap.comp
    (W.comp (conjugation U).symm.toAlgEquiv.toLinearMap)).toContinuousLinearMap

theorem dividedDifferenceOperator_conjugation_apply (U : unitary (Matrix n n 𝕜)) (s : n → ℝ)
    (f : ℝ → ℝ) (E : Matrix n n 𝕜) (i j : n) :
    ((conjugation U).symm (dividedDifferenceOperator U s f E)) i j =
      firstDividedDifference f (s i) (s j) • ((conjugation U).symm E) i j := by
  change ((conjugation U).symm (conjugation U _)) i j = _
  rw [StarAlgEquiv.symm_apply_apply]
  rfl

/-- Entrywise divided-difference action between two coordinate changes. -/
theorem dividedDifferenceOperator_apply (U : unitary (Matrix n n 𝕜)) (s : n → ℝ)
    (f : ℝ → ℝ) (E : Matrix n n 𝕜) :
    dividedDifferenceOperator U s f E =
      U.val * (Matrix.of (fun i j => firstDividedDifference f (s i) (s j) •
        (U.valᴴ * E * U.val) i j)) * U.valᴴ := by
  change conjugation U (Matrix.of (fun i j => firstDividedDifference f (s i) (s j) •
    ((conjugation U).symm E) i j)) = _
  rw [conjugation_apply, conjugation_symm_apply]

theorem dividedDifferenceOperator_congr (U : unitary (Matrix n n 𝕜)) (s : n → ℝ)
    (f g : ℝ → ℝ) (hv : ∀ i, f (s i) = g (s i)) (hd : ∀ i, deriv f (s i) = deriv g (s i)) :
    dividedDifferenceOperator U s f = dividedDifferenceOperator U s g := by
  apply ContinuousLinearMap.ext
  intro E
  rw [dividedDifferenceOperator_apply, dividedDifferenceOperator_apply]
  congr 2
  ext i j
  by_cases h : s i = s j
  · simp [firstDividedDifference, h, hd]
  · simp [firstDividedDifference, h, hv]

private theorem dividedDifferenceOperator_add (U : unitary (Matrix n n 𝕜)) (s : n → ℝ)
    (f g : ℝ → ℝ) (hf : ∀ i, DifferentiableAt ℝ f (s i)) (hg : ∀ i, DifferentiableAt ℝ g (s i)) :
    dividedDifferenceOperator U s (fun t => f t + g t) =
        dividedDifferenceOperator U s f + dividedDifferenceOperator U s g := by
  apply ContinuousLinearMap.ext
  intro E
  apply (conjugation U).symm.injective
  apply Matrix.ext
  intro i j
  change ((conjugation U).symm
    ((dividedDifferenceOperator U s (fun t => f t + g t) E))) i j =
      ((conjugation U).symm ((dividedDifferenceOperator U s f + dividedDifferenceOperator U s g) E)) i j
  rw [ContinuousLinearMap.add_apply, map_add (conjugation U).symm, Matrix.add_apply,
    dividedDifferenceOperator_conjugation_apply, dividedDifferenceOperator_conjugation_apply,
    dividedDifferenceOperator_conjugation_apply, ← add_smul]
  congr 1
  by_cases h : s i = s j
  · simp only [firstDividedDifference, h, if_pos]
    exact deriv_add (hf j) (hg j)
  · simp only [firstDividedDifference, if_neg h]
    ring

private theorem dividedDifferenceOperator_const_mul (U : unitary (Matrix n n 𝕜)) (s : n → ℝ)
    (f : ℝ → ℝ) (hf : ∀ i, DifferentiableAt ℝ f (s i)) (a : ℝ) :
    dividedDifferenceOperator U s (fun t => a * f t) = a • dividedDifferenceOperator U s f := by
  apply ContinuousLinearMap.ext
  intro E
  apply (conjugation U).symm.injective
  apply Matrix.ext
  intro i j
  change ((conjugation U).symm (dividedDifferenceOperator U s (fun t => a * f t) E)) i j =
    ((conjugation U).symm ((a • dividedDifferenceOperator U s f) E)) i j
  rw [ContinuousLinearMap.smul_apply]
  have hm (X : Matrix n n 𝕜) : (conjugation U).symm (a • X) = a • (conjugation U).symm X :=
    map_smul (conjugation U).symm.toAlgEquiv.toLinearMap a X
  rw [hm, Matrix.smul_apply, dividedDifferenceOperator_conjugation_apply,
    dividedDifferenceOperator_conjugation_apply, smul_smul]
  congr 1
  by_cases h : s i = s j
  · simp [firstDividedDifference, h, deriv_const_mul a (hf j)]
  · simp only [firstDividedDifference, if_neg h]
    ring

private theorem diagonal_pow_ofReal (s : n → ℝ) (k : ℕ) :
    (Matrix.diagonal (fun i => (s i : 𝕜))) ^ k = Matrix.diagonal (fun i => ((s i ^ k : ℝ) : 𝕜)) := by
  simp [Matrix.diagonal_pow, RCLike.ofReal_pow]

/-- A matrix power has the divided-difference derivative, in any chosen unitary
diagonalization, including each repeated-eigenvalue block. -/
theorem hasFDerivAt_pow_dividedDifference (U : unitary (Matrix n n 𝕜)) (s : n → ℝ) (k : ℕ) :
    HasFDerivAt (fun X : Matrix n n 𝕜 => X ^ k)
      (dividedDifferenceOperator U s (fun t => t ^ k)) (unitaryDiagonal U s) := by
  let A := unitaryDiagonal U s
  let L : Matrix n n 𝕜 →L[𝕜] Matrix n n 𝕜 :=
    ∑ a ∈ Finset.range k, A ^ (k.pred - a) •> ContinuousLinearMap.id 𝕜 _ <• A ^ a
  have hp : HasFDerivAt (𝕜 := ℝ) (fun X => X ^ k) (L.restrictScalars ℝ) A :=
    (hasFDerivAt_pow' (𝕜 := 𝕜) (x := A) k).restrictScalars ℝ
  apply hp.congr_fderiv
  apply ContinuousLinearMap.ext
  intro E
  apply (conjugation U).symm.injective
  apply Matrix.ext
  intro i j
  change ((conjugation U).symm (L E)) i j =
    ((conjugation U).symm (dividedDifferenceOperator U s (fun t => t ^ k) E)) i j
  rw [dividedDifferenceOperator_conjugation_apply, firstDividedDifference_pow]
  simp only [L, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, op_smul_eq_mul, smul_eq_mul, map_sum (conjugation U).symm,
    Matrix.sum_apply, map_mul (conjugation U).symm, map_pow (conjugation U).symm, A,
    conjugation_symm_unitaryDiagonal, diagonal_pow_ofReal, Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [RCLike.real_smul_eq_coe_mul, RCLike.ofReal_mul]
  rw [Nat.pred_eq_sub_one]
  ring

/-- The derivative of actual polynomial evaluation in the matrix algebra. -/
theorem hasFDerivAt_polynomial_dividedDifference (U : unitary (Matrix n n 𝕜)) (s : n → ℝ)
    (p : ℝ[X]) :
    HasFDerivAt (fun X : Matrix n n 𝕜 => Polynomial.aeval X p)
      (dividedDifferenceOperator U s (fun t => p.eval t)) (unitaryDiagonal U s) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have heval : (fun X : Matrix n n 𝕜 => Polynomial.aeval X (p + q)) =
        fun X => Polynomial.aeval X p + Polynomial.aeval X q := by
      funext X
      exact map_add (aeval X) p q
    have hscalar : (fun t => (p + q).eval t) = fun t => p.eval t + q.eval t :=
      funext fun t => eval_add
    rw [heval, hscalar, dividedDifferenceOperator_add U s _ _
      (fun i => (p.hasDerivAt (s i)).differentiableAt)
      (fun i => (q.hasDerivAt (s i)).differentiableAt)]
    exact hp.add hq
  | monomial k a =>
    have heval : (fun X : Matrix n n 𝕜 => Polynomial.aeval X (Polynomial.monomial k a)) =
        fun X => a • X ^ k := by
      funext X
      rw [Polynomial.aeval_monomial, Algebra.smul_def]
    have hscalar : (fun t => (Polynomial.monomial k a).eval t) = fun t => a * t ^ k := by
      funext t
      rw [eval_monomial]
    rw [heval, hscalar, dividedDifferenceOperator_const_mul U s _ (fun _ => by fun_prop) a]
    exact (hasFDerivAt_pow_dividedDifference U s k).const_smul a

end PolynomialDerivatives

section SpectralStability

open Matrix RCLike Filter Asymptotics
open scoped Topology BigOperators Matrix.Norms.L2Operator

open scoped MatrixFunctionDerivatives

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private theorem unitary_column_norm_sq (U : unitary (Matrix n n 𝕜)) (j : n) :
    ∑ i, ‖U.val i j‖ ^ 2 = 1 := by
  have h := congrArg (fun Z : Matrix n n 𝕜 => re (Z j j)) (unitary_adjoint_mul U)
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, map_sum, RCLike.star_def,
    RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re, Matrix.one_apply_eq, RCLike.one_re] using h

private theorem column_norm_sq_le (Z : Matrix n n 𝕜) (j : n) :
    (∑ i, ‖Z i j‖ ^ 2) ≤ ‖Z‖ ^ 2 := by
  let e : EuclideanSpace 𝕜 n := EuclideanSpace.single j 1
  have he : ‖e‖ = 1 := by
    change ‖PiLp.single (β := fun _ : n => 𝕜) 2 j (1 : 𝕜)‖ = 1
    rw [PiLp.norm_single, norm_one]
  have h := Matrix.l2_opNorm_mulVec Z e
  rw [he, mul_one] at h
  have hs := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 h
  rw [EuclideanSpace.norm_sq_eq] at hs
  change (∑ i, ‖(Z *ᵥ Pi.single j 1) i‖ ^ 2) ≤ _ at hs
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using hs

/-- Each eigenvalue of a perturbed Hermitian matrix lies within the operator
norm of the perturbation from some original eigenvalue. -/
theorem exists_eigenvalue_abs_sub_le (A B : Matrix n n 𝕜)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (j : n) :
    ∃ i, |hA.eigenvalues i - hB.eigenvalues j| ≤ ‖A - B‖ := by
  let U := hA.eigenvectorUnitary
  let V := hB.eigenvectorUnitary
  let W := star U * V
  let Z := U.valᴴ * (A - B) * V.val
  let d (i : n) := |hA.eigenvalues i - hB.eigenvalues j|
  letI : Nonempty n := ⟨j⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ d Finset.univ_nonempty
  have hz (a : n) : ‖Z a j‖ = d a * ‖W.val a j‖ := by
    have h : Z a j =
        ((hA.eigenvalues a - hB.eigenvalues j : ℝ) : 𝕜) * W.val a j := by
      change (U.valᴴ * (A - B) * V.val) a j = _
      conv_lhs => rw [← unitaryDiagonal_eigenvalues A hA, ← unitaryDiagonal_eigenvalues B hB]
      exact mixed_unitaryDiagonal_sub_apply U V _ _ a j
    rw [h, norm_mul, RCLike.norm_ofReal]
  have hn : ‖Z‖ ≤ ‖A - B‖ := by
    calc
      _ ≤ ‖U.valᴴ * (A - B)‖ * ‖V.val‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖U.valᴴ‖ * ‖A - B‖) * ‖V.val‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ = _ := by
        rw [Matrix.l2_opNorm_conjTranspose, true_norm_unitary U, true_norm_unitary V, one_mul, mul_one]
  have hsq : (d i)^2 ≤ ‖A - B‖ ^ 2 := calc
    (d i)^2 = (d i)^2 * ∑ a, ‖W.val a j‖ ^ 2 := by rw [unitary_column_norm_sq W, mul_one]
    _ = ∑ a, (d i * ‖W.val a j‖) ^ 2 := by simp only [Finset.mul_sum, mul_pow]
    _ ≤ ∑ a, ‖Z a j‖ ^ 2 := by
      refine Finset.sum_le_sum fun a ha => ?_
      rw [hz a]
      exact (sq_le_sq₀ (mul_nonneg (abs_nonneg _) (norm_nonneg _))
        (mul_nonneg (abs_nonneg _) (norm_nonneg _))).2
        (mul_le_mul_of_nonneg_right (hi a ha) (norm_nonneg _))
    _ ≤ ‖Z‖ ^ 2 := column_norm_sq_le Z j
    _ ≤ ‖A - B‖ ^ 2 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hn
  exact ⟨i, (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp hsq⟩

private theorem eigenvalue_mem_real_spectrum (A : Matrix n n 𝕜) (hA : A.IsHermitian) (j : n) :
    hA.eigenvalues j ∈ spectrum ℝ A := by
  rw [hA.spectrum_real_eq_range_eigenvalues]
  exact ⟨j, rfl⟩

private theorem norm_cfc_le_of_eigenvalues (A : Matrix n n 𝕜) (hA : A.IsHermitian)
    (f : ℝ → ℝ) {C : ℝ} (hC : 0 ≤ C) (hf : ∀ i, ‖f (hA.eigenvalues i)‖ ≤ C) :
    ‖cfc f A‖ ≤ C := by
  by_cases hn : Nonempty n
  · letI := hn
    let U := hA.eigenvectorUnitary
    let D := Matrix.diagonal (fun i => (f (hA.eigenvalues i) : 𝕜))
    rw [cfc_eq_unitaryDiagonal A hA f]
    change ‖U.val * D * U.valᴴ‖ ≤ C
    calc
      _ ≤ ‖U.val * D‖ * ‖U.valᴴ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖U.val‖ * ‖D‖) * ‖U.valᴴ‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ = ‖D‖ := by
        rw [Matrix.l2_opNorm_conjTranspose, true_norm_unitary U, one_mul, mul_one]
      _ ≤ C := by
        change ‖Matrix.diagonal (fun i => (f (hA.eigenvalues i) : 𝕜))‖ ≤ C
        rw [Matrix.l2_opNorm_diagonal]
        refine (pi_norm_le_iff_of_nonneg hC).2 fun i => ?_
        simpa only [RCLike.norm_ofReal, Real.norm_eq_abs] using hf i
  · letI : IsEmpty n := not_nonempty_iff.mp hn
    rw [Subsingleton.elim (cfc f A) 0, norm_zero]
    exact hC

/-- A scalar remainder with zero value and zero first derivative at each
spectral node gives a little-o operator-norm remainder along Hermitian inputs. -/
theorem hasFDerivWithinAt_cfc_zero_jets (A : Matrix n n 𝕜) (hA : A.IsHermitian) (r : ℝ → ℝ)
    (hval : ∀ x ∈ spectrum ℝ A, r x = 0)
    (hderiv : ∀ x ∈ spectrum ℝ A, HasDerivAt r 0 x) :
    HasFDerivWithinAt (fun B : Matrix n n 𝕜 => cfc r B) (0 : Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜)
      {B | B.IsHermitian} A := by
  have hzero : cfc r A = 0 := by
    rw [cfc_eq_unitaryDiagonal A hA r]
    have hr : (r ∘ hA.eigenvalues) = fun _ => 0 :=
      funext fun i => hval _ (eigenvalue_mem_real_spectrum A hA i)
    rw [hr]
    simp [unitaryDiagonal]
  apply HasFDerivWithinAt.of_isLittleO
  simp only [hzero, sub_zero, ContinuousLinearMap.zero_apply, Asymptotics.isLittleO_iff]
  intro ε hε
  have hlocal (i : n) : ∃ δ : ℝ, 0 < δ ∧ ∀ t, dist t (hA.eigenvalues i) < δ →
      ‖r t‖ ≤ ε * ‖t - hA.eigenvalues i‖ := by
    have hi := eigenvalue_mem_real_spectrum A hA i
    have h := (hderiv _ hi).isLittleO.bound hε
    apply Metric.eventually_nhds_iff.mp
    simpa only [hval _ hi, smul_zero, sub_zero] using h
  choose δ hδ hδbound using hlocal
  have hnear (i : n) : ∀ᶠ B in 𝓝[{Z : Matrix n n 𝕜 | Z.IsHermitian}] A, ‖B - A‖ < δ i := by
    apply mem_nhdsWithin_of_mem_nhds
    refine Filter.mem_of_superset (Metric.ball_mem_nhds A (hδ i)) ?_
    intro B hB
    change dist B A < δ i at hB
    rwa [dist_eq_norm] at hB
  filter_upwards [self_mem_nhdsWithin, Filter.eventually_all.mpr hnear] with B hB hBnear
  refine norm_cfc_le_of_eigenvalues B hB r (mul_nonneg hε.le (norm_nonneg (B - A))) ?_
  intro j
  obtain ⟨i, hi⟩ := exists_eigenvalue_abs_sub_le A B hA hB j
  have hd : ‖hB.eigenvalues j - hA.eigenvalues i‖ ≤ ‖B - A‖ := by
    rw [Real.norm_eq_abs, abs_sub_comm, norm_sub_rev]
    exact hi
  have hd' : dist (hB.eigenvalues j) (hA.eigenvalues i) < δ i := by
    rw [dist_eq_norm]
    exact hd.trans_lt (hBnear i)
  exact (hδbound i _ hd').trans (mul_le_mul_of_nonneg_left hd hε.le)

end SpectralStability

section HermitianDerivatives

open Matrix RCLike Polynomial
open scoped Matrix.Norms.L2Operator

open scoped MatrixFunctionDerivatives

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private theorem spectrum_unitaryDiagonal (U : unitary (Matrix n n 𝕜)) (s : n → ℝ) :
    spectrum ℝ (unitaryDiagonal U s) = Set.range s := by
  ext x
  rw [← spectrum.algebraMap_mem_iff 𝕜, unitaryDiagonal, ← Matrix.star_eq_conjTranspose,
    Unitary.spectrum_star_right_conjugate, spectrum_diagonal]
  change ((x : ℝ) : 𝕜) ∈ Set.range (fun i => (s i : 𝕜)) ↔ _
  simp only [Set.mem_range, RCLike.ofReal_inj]

private theorem cfc_sub_hermitian (A : Matrix n n 𝕜) (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    cfc (fun x => f x - g x) A = cfc f A - cfc g A := by
  rw [cfc_eq_unitaryDiagonal A hA, cfc_eq_unitaryDiagonal A hA, cfc_eq_unitaryDiagonal A hA]
  unfold unitaryDiagonal
  simp only [Function.comp_apply, RCLike.ofReal_sub, ← Matrix.diagonal_sub, ← mul_sub, ← sub_mul]

/-- 「Hermitian 矩阵函数的 Fréchet 导数」 in an arbitrary unitary eigenbasis.
Only differentiability at the finitely many spectral nodes is needed. -/
theorem hasFDerivWithinAt_cfc_unitaryDiagonal (U : unitary (Matrix n n 𝕜)) (s : n → ℝ)
    (f : ℝ → ℝ) (hf : ∀ i, DifferentiableAt ℝ f (s i)) :
    HasFDerivWithinAt (fun B : Matrix n n 𝕜 => cfc f B) (dividedDifferenceOperator U s f)
      {B | B.IsHermitian} (unitaryDiagonal U s) := by
  classical
  let A := unitaryDiagonal U s
  let nodes := Finset.univ.image s
  obtain ⟨p, hp⟩ := exists_polynomial_matching_first_jets nodes f (deriv f)
  have hi (i : n) : s i ∈ nodes := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  let r := fun x => f x - p.eval x
  have hv : ∀ x ∈ spectrum ℝ A, r x = 0 := by
    intro x hx
    rw [spectrum_unitaryDiagonal U s] at hx
    obtain ⟨i, rfl⟩ := hx
    exact sub_eq_zero.mpr (hp (s i) (hi i)).1.symm
  have hd : ∀ x ∈ spectrum ℝ A, HasDerivAt r 0 x := by
    intro x hx
    rw [spectrum_unitaryDiagonal U s] at hx
    obtain ⟨i, rfl⟩ := hx
    have h := (hf i).hasDerivAt.sub (p.hasDerivAt (s i))
    simpa only [(hp (s i) (hi i)).2, sub_self] using h
  have hA : A.IsHermitian := unitaryDiagonal_isHermitian U s
  have hR := hasFDerivWithinAt_cfc_zero_jets A hA r hv hd
  have hP := (hasFDerivAt_polynomial_dividedDifference U s p).hasFDerivWithinAt
    (s := {B | B.IsHermitian})
  have hL : dividedDifferenceOperator U s (fun t => p.eval t) =
      dividedDifferenceOperator U s f :=
    dividedDifferenceOperator_congr U s _ _ (fun i => (hp (s i) (hi i)).1)
      (fun i => (Polynomial.deriv (x := s i) p).trans (hp (s i) (hi i)).2)
  have hs := hP.add hR
  rw [add_zero, hL] at hs
  refine hs.congr' ?_ hA
  intro B hB
  have hB' : B.IsHermitian := hB
  change cfc f B = Polynomial.aeval B p + cfc r B
  rw [show cfc r B = cfc f B - cfc (fun x => p.eval x) B from cfc_sub_hermitian B hB' f _,
    cfc_polynomial p B hB'.isSelfAdjoint]
  abel

theorem hasFDerivWithinAt_cfc (A : Matrix n n 𝕜) (hA : A.IsHermitian)
    (f : ℝ → ℝ) (hf : ∀ x ∈ spectrum ℝ A, DifferentiableAt ℝ f x) :
    HasFDerivWithinAt (fun B : Matrix n n 𝕜 => cfc f B)
      (dividedDifferenceOperator hA.eigenvectorUnitary hA.eigenvalues f)
      {B | B.IsHermitian} A := by
  have h := hasFDerivWithinAt_cfc_unitaryDiagonal hA.eigenvectorUnitary hA.eigenvalues f
    (fun i => hf _ (eigenvalue_mem_real_spectrum A hA i))
  rwa [unitaryDiagonal_eigenvalues A hA] at h

end HermitianDerivatives

section WholeSpectralBlocks

open Matrix RCLike Polynomial
open scoped Matrix.Norms.L2Operator BigOperators MatrixFunctionDerivatives

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private noncomputable def unitaryDiagonalAlgHom (U : unitary (Matrix n n 𝕜)) :
    (n → ℝ) →ₐ[ℝ] Matrix n n 𝕜 :=
  (conjugation U).toAlgEquiv.toAlgHom.comp
    ((Matrix.diagonalAlgHom (n := n) (α := 𝕜) ℝ).comp
      (Pi.algHom ℝ (fun _ : n => 𝕜) (fun i =>
        (Algebra.ofId ℝ 𝕜).comp (Pi.evalAlgHom ℝ (fun _ : n => ℝ) i))))

private theorem aeval_unitaryDiagonal (U : unitary (Matrix n n 𝕜)) (s : n → ℝ) (p : ℝ[X]) :
    Polynomial.aeval (unitaryDiagonal U s) p = unitaryDiagonal U (fun i => p.eval (s i)) := by
  change Polynomial.aeval (unitaryDiagonalAlgHom U s) p = _
  rw [Polynomial.aeval_algHom_apply]
  have h : (Polynomial.aeval s p : n → ℝ) = fun i => p.eval (s i) := by
    funext i
    rw [Polynomial.aeval_pi_apply₂]
    simp [Polynomial.aeval_def]
  rw [h]
  rfl

/-- Functional calculus in a prescribed unitary diagonalization, with no choice
of eigenvectors within a repeated spectral subspace required. -/
theorem cfc_unitaryDiagonal (U : unitary (Matrix n n 𝕜)) (s : n → ℝ) (f : ℝ → ℝ) :
    cfc f (unitaryDiagonal U s) = unitaryDiagonal U (f ∘ s) := by
  classical
  obtain ⟨p, hp⟩ := exists_polynomial_matching_first_jets (Finset.univ.image s) f (fun _ => 0)
  have h (i : n) : p.eval (s i) = f (s i) :=
    (hp (s i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)).1
  have he : (spectrum ℝ (unitaryDiagonal U s)).EqOn f (fun x => p.eval x) := by
    intro x hx
    rw [spectrum_unitaryDiagonal U s] at hx
    obtain ⟨i, rfl⟩ := hx
    exact (h i).symm
  rw [cfc_congr he, cfc_polynomial p _ (unitaryDiagonal_isHermitian U s).isSelfAdjoint,
    aeval_unitaryDiagonal]
  exact congrArg (unitaryDiagonal U) (funext h)

/-- The whole orthogonal spectral block for a given scalar, including repeated eigenvalues. -/
noncomputable def spectralProjector (U : unitary (Matrix n n 𝕜)) (s : n → ℝ) (x : ℝ) :
    Matrix n n 𝕜 := by
  classical
  exact unitaryDiagonal U (fun i => if s i = x then 1 else 0)

private theorem spectralProjector_coordinates (U : unitary (Matrix n n 𝕜)) (s : n → ℝ) (x : ℝ) :
    (conjugation U).symm (spectralProjector U s x) =
      Matrix.diagonal (fun i => if s i = x then (1 : 𝕜) else 0) := by
  classical
  rw [spectralProjector, conjugation_symm_unitaryDiagonal]
  congr 1
  funext i
  by_cases h : s i = x <;> simp [h]

theorem spectralProjector_isHermitian (U : unitary (Matrix n n 𝕜)) (s : n → ℝ) (x : ℝ) :
    (spectralProjector U s x).IsHermitian := by
  classical
  exact unitaryDiagonal_isHermitian U _

theorem spectralProjector_mul (U : unitary (Matrix n n 𝕜)) (s : n → ℝ) (x y : ℝ) :
    spectralProjector U s x * spectralProjector U s y =
      if x = y then spectralProjector U s x else 0 := by
  classical
  apply (conjugation U).symm.injective
  change (conjugation U).symm (spectralProjector U s x * spectralProjector U s y) =
    (conjugation U).symm (if x = y then spectralProjector U s x else 0)
  rw [map_mul (conjugation U).symm, spectralProjector_coordinates, spectralProjector_coordinates,
    Matrix.diagonal_mul_diagonal]
  split_ifs with h
  · subst y
    rw [spectralProjector_coordinates]
    congr 1
    funext i
    by_cases h : s i = x <;> simp [h]
  · rw [map_zero]
    have hz : (fun i => (if s i = x then (1 : 𝕜) else 0) * (if s i = y then 1 else 0)) =
        fun _ => 0 := by
      funext i
      by_cases hi : s i = x
      · simp [hi, h]
      · simp [hi]
    rw [hz, Matrix.diagonal_zero]

private theorem conjugation_symm_smul (U : unitary (Matrix n n 𝕜)) (r : ℝ) (Z : Matrix n n 𝕜) :
    (conjugation U).symm (r • Z) = r • (conjugation U).symm Z :=
  map_smul (conjugation U).symm.toAlgEquiv.toLinearMap r Z

/-- The derivative in whole spectral blocks. The index set contains each real
eigenvalue once, regardless of its multiplicity. -/
theorem dividedDifferenceOperator_eq_projector_sum (U : unitary (Matrix n n 𝕜)) (s : n → ℝ)
    (f : ℝ → ℝ) (E : Matrix n n 𝕜) :
    dividedDifferenceOperator U s f E =
      ∑ x ∈ Finset.univ.image s, ∑ y ∈ Finset.univ.image s, firstDividedDifference f x y •
        (spectralProjector U s x * E * spectralProjector U s y) := by
  classical
  apply (conjugation U).symm.injective
  apply Matrix.ext
  intro i j
  change ((conjugation U).symm (dividedDifferenceOperator U s f E)) i j =
    ((conjugation U).symm
      (∑ x ∈ Finset.univ.image s, ∑ y ∈ Finset.univ.image s, firstDividedDifference f x y •
        (spectralProjector U s x * E * spectralProjector U s y))) i j
  rw [dividedDifferenceOperator_conjugation_apply]
  simp only [map_sum (conjugation U).symm, Matrix.sum_apply, conjugation_symm_smul, Matrix.smul_apply,
    map_mul (conjugation U).symm, spectralProjector_coordinates, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [Finset.sum_eq_single (s i)]
  · rw [Finset.sum_eq_single (s j)]
    · simp
    · intro y _ hy
      simp [Ne.symm hy]
    · exact fun h => (h (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)).elim
  · intro x _ hx
    simp [Ne.symm hx]
  · exact fun h => (h (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)).elim

private theorem trace_conjugation (U : unitary (Matrix n n 𝕜)) (Z : Matrix n n 𝕜) :
    (conjugation U Z).trace = Z.trace := by
  rw [conjugation_apply, Matrix.trace_mul_cycle, unitary_adjoint_mul, one_mul]

private theorem trace_cfcDerivative (U : unitary (Matrix n n 𝕜)) (s : n → ℝ)
    (f : ℝ → ℝ) (E : Matrix n n 𝕜) :
    (dividedDifferenceOperator U s f E).trace =
      (cfc (deriv f) (unitaryDiagonal U s) * E).trace := by
  let e := (conjugation U).symm E
  rw [cfc_unitaryDiagonal]
  have hL : (dividedDifferenceOperator U s f E).trace =
      ∑ i, deriv f (s i) • e i i := by
    conv_lhs => rw [← (conjugation U).apply_symm_apply (dividedDifferenceOperator U s f E),
      trace_conjugation, Matrix.trace]
    simp only [diag_apply, dividedDifferenceOperator_conjugation_apply, firstDividedDifference_self, e]
  have hR : (unitaryDiagonal U (deriv f ∘ s) * E).trace =
      ∑ i, deriv f (s i) • e i i := by
    conv_lhs => rw [← (conjugation U).apply_symm_apply (unitaryDiagonal U (deriv f ∘ s) * E),
      trace_conjugation]
    rw [map_mul (conjugation U).symm, conjugation_symm_unitaryDiagonal, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.diagonal_mul, Function.comp_apply,
      RCLike.real_smul_eq_coe_mul, e]
  exact hL.trans hR.symm

/-- The trace differentiates by ordinary multiplication with the scalar
derivative applied to the matrix; the non-diagonal spectral blocks vanish. -/
theorem hasFDerivWithinAt_trace_cfc (U : unitary (Matrix n n 𝕜)) (s : n → ℝ) (f : ℝ → ℝ)
    (hf : ∀ i, DifferentiableAt ℝ f (s i)) :
    ∃ L : Matrix n n 𝕜 →L[ℝ] 𝕜,
      HasFDerivWithinAt (fun B : Matrix n n 𝕜 => (cfc f B).trace) L {B | B.IsHermitian}
        (unitaryDiagonal U s) ∧
        ∀ E, L E = (cfc (deriv f) (unitaryDiagonal U s) * E).trace := by
  let tr := (Matrix.traceLinearMap n ℝ 𝕜).toContinuousLinearMap
  exact ⟨tr.comp (dividedDifferenceOperator U s f),
    tr.hasFDerivAt.comp_hasFDerivWithinAt _ (hasFDerivWithinAt_cfc_unitaryDiagonal U s f hf),
    trace_cfcDerivative U s f⟩

end WholeSpectralBlocks

section SpectralSubspaces

open Matrix RCLike
open scoped BigOperators Matrix.Norms.L2Operator MatrixFunctionDerivatives

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The spectral projectors indexed by distinct eigenvalues resolve the identity. -/
theorem sum_spectralProjector (U : unitary (Matrix n n 𝕜)) (s : n → ℝ) :
    ∑ x ∈ Finset.univ.image s, spectralProjector U s x = 1 := by
  classical
  apply (conjugation U).symm.injective
  change (conjugation U).symm (∑ x ∈ Finset.univ.image s, spectralProjector U s x) =
    (conjugation U).symm 1
  rw [map_one (conjugation U).symm, map_sum (conjugation U).symm]
  ext i j
  simp only [Matrix.sum_apply, spectralProjector_coordinates, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hij : i = j
  · simp [hij, eq_comm, Finset.mem_image_of_mem s (Finset.mem_univ j)]
  · simp [hij]

theorem spectralProjector_mul_unitaryDiagonal (U : unitary (Matrix n n 𝕜)) (s : n → ℝ) (x : ℝ) :
    spectralProjector U s x * unitaryDiagonal U s = (x : 𝕜) • spectralProjector U s x := by
  classical
  apply (conjugation U).symm.injective
  change (conjugation U).symm (spectralProjector U s x * unitaryDiagonal U s) =
    (conjugation U).symm ((x : 𝕜) • spectralProjector U s x)
  have hsmul (Z : Matrix n n 𝕜) : (conjugation U).symm ((x : 𝕜) • Z) =
      (x : 𝕜) • (conjugation U).symm Z := by
    simp only [← RCLike.real_smul_eq_coe_smul, conjugation_symm_smul]
  rw [map_mul (conjugation U).symm, hsmul, spectralProjector_coordinates,
    conjugation_symm_unitaryDiagonal, Matrix.diagonal_mul_diagonal]
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst j
    by_cases hi : s i = x <;> simp [hi]
  · simp [hij]

theorem unitaryDiagonal_mul_spectralProjector (U : unitary (Matrix n n 𝕜)) (s : n → ℝ) (x : ℝ) :
    unitaryDiagonal U s * spectralProjector U s x = (x : 𝕜) • spectralProjector U s x := by
  have h := congrArg Matrix.conjTranspose (spectralProjector_mul_unitaryDiagonal U s x)
  change (spectralProjector U s x * unitaryDiagonal U s)ᴴ = ((x : 𝕜) • spectralProjector U s x)ᴴ at h
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul,
    (spectralProjector_isHermitian U s x).eq, (unitaryDiagonal_isHermitian U s).eq,
    RCLike.star_def, RCLike.conj_ofReal] using h

/-- The range of the spectral projector is the entire eigenspace. Together with
self-adjointness and idempotence, this identifies the orthogonal projection. -/
theorem range_spectralProjector (U : unitary (Matrix n n 𝕜)) (s : n → ℝ) (t : ℝ) :
    (spectralProjector U s t).toEuclideanLin.range =
      Module.End.eigenspace (unitaryDiagonal U s).toEuclideanLin (t : 𝕜) := by
  classical
  let A := unitaryDiagonal U s
  let P := spectralProjector U s
  ext x
  rw [Module.End.mem_eigenspace_iff]
  constructor
  · rintro ⟨y, rfl⟩
    have h : (A * P t).toEuclideanLin y = ((t : 𝕜) • P t).toEuclideanLin y :=
      congrArg (fun M : Matrix n n 𝕜 => M.toEuclideanLin y) (unitaryDiagonal_mul_spectralProjector U s t)
    rw [Matrix.toLpLin_mul_same, map_smul, LinearMap.smul_apply] at h
    exact h
  · intro hx
    have hall (a : ℝ) (ha : a ≠ t) : (P a).toEuclideanLin x = 0 := by
      have h : (P a * A).toEuclideanLin x = ((a : 𝕜) • P a).toEuclideanLin x :=
        congrArg (fun M : Matrix n n 𝕜 => M.toEuclideanLin x) (spectralProjector_mul_unitaryDiagonal U s a)
      rw [Matrix.toLpLin_mul_same, map_smul, LinearMap.smul_apply, LinearMap.comp_apply] at h
      change A.toEuclideanLin x = (t : 𝕜) • x at hx
      rw [hx, map_smul] at h
      have hz : ((t : 𝕜) - (a : 𝕜)) • (P a).toEuclideanLin x = 0 := by
        rw [sub_smul, h, sub_self]
      exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (fun h => ha (RCLike.ofReal_injective h).symm))
    have hs : (∑ a ∈ Finset.univ.image s, (P a).toEuclideanLin x) = x := by
      have h : (∑ a ∈ Finset.univ.image s, P a).toEuclideanLin x = (1 : Matrix n n 𝕜).toEuclideanLin x :=
        congrArg (fun M : Matrix n n 𝕜 => M.toEuclideanLin x) (sum_spectralProjector U s)
      simpa only [map_sum, LinearMap.sum_apply, Matrix.toLpLin_one, LinearMap.id_apply] using h
    refine ⟨x, ?_⟩
    by_cases ht : t ∈ Finset.univ.image s
    · rw [Finset.sum_eq_single t] at hs
      · exact hs
      · exact fun a _ ha => hall a ha
      · exact fun h => (h ht).elim
    · have hz : ∑ a ∈ Finset.univ.image s, (P a).toEuclideanLin x = 0 :=
        Finset.sum_eq_zero fun a ha => hall a (fun h => ht (h ▸ ha))
      rw [hz] at hs
      rw [← hs, map_zero]

/-- Functional calculus as a sum over whole eigenspace projections. -/
theorem cfc_unitaryDiagonal_eq_projector_sum (U : unitary (Matrix n n 𝕜)) (s : n → ℝ) (f : ℝ → ℝ) :
    cfc f (unitaryDiagonal U s) =
      ∑ x ∈ Finset.univ.image s, f x • spectralProjector U s x := by
  classical
  rw [cfc_unitaryDiagonal]
  apply (conjugation U).symm.injective
  change (conjugation U).symm (unitaryDiagonal U (f ∘ s)) =
    (conjugation U).symm (∑ x ∈ Finset.univ.image s, f x • spectralProjector U s x)
  rw [conjugation_symm_unitaryDiagonal, map_sum (conjugation U).symm]
  ext i j
  simp only [Matrix.sum_apply, conjugation_symm_smul, spectralProjector_coordinates,
    Matrix.smul_apply, Matrix.diagonal_apply, Function.comp_apply]
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl, Finset.sum_eq_single (s i)]
    · simp [RCLike.real_smul_eq_coe_mul]
    · intro x _ hx
      simp [Ne.symm hx]
    · exact fun h => (h (Finset.mem_image_of_mem s (Finset.mem_univ i))).elim
  · simp [hij]

/-- Commutation with the input matrix makes the divided-difference derivative
equal to ordinary multiplication by the scalar derivative evaluated at that matrix. -/
theorem dividedDifferenceOperator_of_commute (U : unitary (Matrix n n 𝕜)) (s : n → ℝ)
    (f : ℝ → ℝ) (E : Matrix n n 𝕜) (h : Commute (unitaryDiagonal U s) E) :
    dividedDifferenceOperator U s f E = cfc (deriv f) (unitaryDiagonal U s) * E := by
  apply (conjugation U).symm.injective
  apply Matrix.ext
  intro i j
  change ((conjugation U).symm (dividedDifferenceOperator U s f E)) i j =
    ((conjugation U).symm (cfc (deriv f) (unitaryDiagonal U s) * E)) i j
  rw [dividedDifferenceOperator_conjugation_apply, cfc_unitaryDiagonal, map_mul (conjugation U).symm,
    conjugation_symm_unitaryDiagonal, Matrix.diagonal_mul]
  by_cases hij : s i = s j
  · simp [firstDividedDifference, hij, Function.comp_apply, RCLike.real_smul_eq_coe_mul]
  · have hc : Matrix.diagonal (fun a => (s a : 𝕜)) * (conjugation U).symm E =
        (conjugation U).symm E * Matrix.diagonal (fun a => (s a : 𝕜)) := by
      have he : (conjugation U).symm (unitaryDiagonal U s * E) =
          (conjugation U).symm (E * unitaryDiagonal U s) := congrArg (conjugation U).symm h.eq
      simpa only [map_mul (conjugation U).symm, conjugation_symm_unitaryDiagonal] using he
    have he : (s i : 𝕜) * ((conjugation U).symm E) i j =
        ((conjugation U).symm E) i j * (s j : 𝕜) := by
      have he := congrArg (fun M : Matrix n n 𝕜 => M i j) hc
      simpa only [Matrix.diagonal_mul, Matrix.mul_diagonal] using he
    have hz : (((s i - s j : ℝ) : 𝕜) * ((conjugation U).symm E) i j) = 0 := by
      rw [RCLike.ofReal_sub, sub_mul, he, mul_comm ((conjugation U).symm E i j), sub_self]
    have hzero := (mul_eq_zero.mp hz).resolve_left
      (RCLike.ofReal_ne_zero.mpr (sub_ne_zero.mpr hij))
    rw [hzero, smul_zero, mul_zero]

end SpectralSubspaces

section Examples

open Matrix RCLike
open scoped NNReal Filter Topology Matrix.Norms.L2Operator MatrixFunctionDerivatives

section Cubic

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The cubic remainder is the sum of precisely the terms with at least two perturbations. -/
theorem cube_linear_expansion (A E : Matrix n n 𝕜) :
    (A + E)^3 = A^3 + (A^2 * E + A * E * A + E * A^2) +
      (A * E^2 + E * A * E + E^2 * A + E^3) := by
  noncomm_ring

/-- 「习题 21.1」. The cubic first-order error is quadratic in the operator norm. -/
theorem cube_linear_remainder_le (A E : Matrix n n 𝕜) (hE : ‖E‖ ≤ 1) :
    ‖(A + E)^3 - A^3 - (A^2 * E + A * E * A + E * A^2)‖ ≤
      (3 * ‖A‖ + 1) * ‖E‖ ^ 2 := by
  have h :
      (A + E)^3 - A^3 - (A^2 * E + A * E * A + E * A^2) =
        A * E^2 + E * A * E + E^2 * A + E^3 := by rw [cube_linear_expansion]; abel
  rw [h]
  have hsq : ‖E^2‖ ≤ ‖E‖^2 := by simpa only [pow_two] using norm_mul_le E E
  have h1 : ‖A * E^2‖ ≤ ‖A‖ * ‖E‖^2 :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hsq (norm_nonneg _))
  have h2 : ‖E * A * E‖ ≤ ‖A‖ * ‖E‖^2 := by
    calc
      _ ≤ ‖E * A‖ * ‖E‖ := norm_mul_le _ _
      _ ≤ (‖E‖ * ‖A‖) * ‖E‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ = _ := by ring
  have h3 : ‖E^2 * A‖ ≤ ‖A‖ * ‖E‖^2 := by
    rw [mul_comm ‖A‖]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hsq (norm_nonneg _))
  have h4 : ‖E^3‖ ≤ ‖E‖^2 := by
    rw [show (3 : ℕ) = 1 + 2 by decide, pow_add, pow_one]
    exact (norm_mul_le E (E^2)).trans ((mul_le_mul_of_nonneg_left hsq (norm_nonneg _)).trans
      (mul_le_of_le_one_left (sq_nonneg _) hE))
  exact (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)) h4).trans
      (by ring_nf; linarith))

theorem cube_firstDividedDifference (x y : ℝ) :
    firstDividedDifference (fun t => t^3) x y = x^2 + x*y + y^2 := by
  rw [firstDividedDifference_pow]
  norm_num [Finset.sum_range_succ]

end Cubic

section AbsoluteValue

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.Frobenius in
/-- 「习题 21.4」. Matrix absolute value has Frobenius Lipschitz constant one. -/
theorem frobenius_cfc_abs_sub_le (A B : Matrix n n 𝕜) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ‖cfc (abs : ℝ → ℝ) A - cfc (abs : ℝ → ℝ) B‖ ≤ ‖A - B‖ := by
  have hL : LipschitzOnWith 1 (abs : ℝ → ℝ) Set.univ := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x _ y _
    simp only [Real.dist_eq, NNReal.coe_one, one_mul]
    exact abs_abs_sub_abs_le_abs_sub _ _
  simpa using frobenius_cfc_sub_le A B hA hB (abs : ℝ → ℝ) 1 Set.univ
    (Set.subset_univ _) (Set.subset_univ _) hL

/-- The same matrix function is not differentiable at zero in any positive
dimension. Restricting to the scalar identity line retains the two scalar directions. -/
theorem not_fderivWithinAt_cfc_abs_zero [Nonempty n] :
    ¬ DifferentiableWithinAt ℝ (fun B : Matrix n n 𝕜 => cfc (abs : ℝ → ℝ) B)
      {B | B.IsHermitian} (0 : Matrix n n 𝕜) := by
  intro h
  obtain ⟨L, hL⟩ := h
  let C := (ContinuousLinearMap.id ℝ ℝ).smulRight (1 : Matrix n n 𝕜)
  have hC (r : ℝ) : C r = r • (1 : Matrix n n 𝕜) := rfl
  have hmem : ∀ᶠ r in 𝓝 (0 : ℝ), C r ∈ {B : Matrix n n 𝕜 | B.IsHermitian} :=
    Filter.Eventually.of_forall fun r => by
      change (C r).IsHermitian
      rw [hC]
      exact Matrix.isHermitian_one.smul (IsSelfAdjoint.all r)
  have hc := hL.comp_hasFDerivAt_of_eq (x := (0 : ℝ)) C.hasFDerivAt hmem (map_zero C).symm
  let i := Classical.choice (inferInstance : Nonempty n)
  let e : Matrix n n 𝕜 →ₗ[ℝ] 𝕜 :=
    { toFun := fun M => M i i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let p : Matrix n n 𝕜 →L[ℝ] ℝ := RCLike.reCLM.comp e.toContinuousLinearMap
  have hd := p.hasFDerivAt.comp 0 hc
  have habs : p ∘ ((fun B : Matrix n n 𝕜 => cfc (abs : ℝ → ℝ) B) ∘ C) =
      (abs : ℝ → ℝ) := by
    funext r
    change p (cfc (abs : ℝ → ℝ) (C r)) = |r|
    rw [hC, ← Algebra.algebraMap_eq_smul_one, cfc_algebraMap, Algebra.algebraMap_eq_smul_one]
    change re (((|r| : ℝ) • (1 : Matrix n n 𝕜)) i i) = |r|
    rw [Matrix.smul_apply, Matrix.one_apply_eq, RCLike.real_smul_eq_coe_mul, mul_one, RCLike.ofReal_re]
  rw [habs] at hd
  exact not_differentiableAt_abs_zero hd.differentiableAt

end AbsoluteValue

section TwoCoordinates

variable {𝕜 : Type*} [RCLike 𝕜]

private def twoEigenvalues : Fin 2 → ℝ := ![1, 4]

private theorem dividedDifferenceOperator_one_at {n : Type*} [Fintype n] [DecidableEq n]
    (s : n → ℝ) (f : ℝ → ℝ) (E : Matrix n n 𝕜) (i j : n) :
    dividedDifferenceOperator (1 : unitary (Matrix n n 𝕜)) s f E i j =
      firstDividedDifference f (s i) (s j) • E i j := by
  rw [dividedDifferenceOperator_apply]
  simp

private theorem unitaryDiagonal_one {n : Type*} [Fintype n] [DecidableEq n] (s : n → ℝ) :
    unitaryDiagonal (1 : unitary (Matrix n n 𝕜)) s = Matrix.diagonal (fun i => (s i : 𝕜)) := by
  simp [unitaryDiagonal]

private theorem twoEigenvalues_sqrt (i : Fin 2) : √(twoEigenvalues i) = (![1, 2] : Fin 2 → ℝ) i := by
  fin_cases i
  · simp [twoEigenvalues]
  · change √(4 : ℝ) = 2
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num

/-- 「为什么不是简单相乘」. The derivative acts by 1/3 on both
off-diagonal entries of the specified real symmetric perturbation. -/
theorem sqrt_off_diagonal_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
    let E : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    ∃ L : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ,
      HasFDerivWithinAt (fun B : Matrix (Fin 2) (Fin 2) ℝ => cfc Real.sqrt B) L {B | B.IsHermitian} A ∧
      L E = !![0, 1/3; 1/3, 0] ∧ cfc (deriv Real.sqrt) A * E = !![0, 1/2; 1/4, 0] ∧
      ¬ (cfc (deriv Real.sqrt) A * E).IsHermitian := by
  intro A E
  let U : unitary (Matrix (Fin 2) (Fin 2) ℝ) := 1
  have hA : unitaryDiagonal U twoEigenvalues = A := unitaryDiagonal_one twoEigenvalues
  have hf (i : Fin 2) : HasDerivAt Real.sqrt (1 / (2 * √(twoEigenvalues i))) (twoEigenvalues i) :=
    Real.hasDerivAt_sqrt (by fin_cases i <;> norm_num [twoEigenvalues])
  have hL := hasFDerivWithinAt_cfc_unitaryDiagonal U twoEigenvalues Real.sqrt
    (fun i => (hf i).differentiableAt)
  rw [hA] at hL
  have hd : cfc (deriv Real.sqrt) A * E = !![0, 1/2; 1/4, 0] := by
    rw [← hA, cfc_unitaryDiagonal, unitaryDiagonal_one]
    ext i j
    rw [Matrix.diagonal_mul]
    change deriv Real.sqrt (twoEigenvalues i) * E i j = _
    rw [(hf i).deriv, twoEigenvalues_sqrt]
    fin_cases i <;> fin_cases j <;> norm_num [E]
  have hs : √(4 : ℝ) = 2 := twoEigenvalues_sqrt 1
  refine ⟨_, hL, ?_, hd, ?_⟩
  · ext i j
    rw [dividedDifferenceOperator_one_at]
    fin_cases i <;> fin_cases j <;> norm_num [E, firstDividedDifference, twoEigenvalues, hs]
  · rw [hd]
    intro h
    have hh := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ => X 0 1) h.eq
    norm_num [Matrix.conjTranspose_apply] at hh

/-- 「习题 21.3」. Logarithmic derivative at diag(1,4), with the same
logarithmic divided difference in both off-diagonal positions. -/
theorem log_diagonal_example :
    let A : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.diagonal ![1, 4]
    ∃ L : Matrix (Fin 2) (Fin 2) 𝕜 →L[ℝ] Matrix (Fin 2) (Fin 2) 𝕜,
      HasFDerivWithinAt (fun B : Matrix (Fin 2) (Fin 2) 𝕜 => cfc Real.log B) L {B | B.IsHermitian} A ∧
      (∀ E, L E = !![E 0 0, (Real.log 4 / 3) • E 0 1; (Real.log 4 / 3) • E 1 0, (1/4 : ℝ) • E 1 1]) ∧
      ∀ E : Matrix (Fin 2) (Fin 2) 𝕜, E.IsHermitian → E 0 1 ≠ 0 →
        ¬ (cfc (deriv Real.log) A * E).IsHermitian := by
  intro A
  let U : unitary (Matrix (Fin 2) (Fin 2) 𝕜) := 1
  have hA : unitaryDiagonal U twoEigenvalues = A := by
    rw [unitaryDiagonal_one]
    congr 1
    funext i
    fin_cases i <;> norm_num [twoEigenvalues, RCLike.ofReal_ofNat]
  have hf (i : Fin 2) : DifferentiableAt ℝ Real.log (twoEigenvalues i) :=
    (Real.hasDerivAt_log (by fin_cases i <;> norm_num [twoEigenvalues])).differentiableAt
  have hL := hasFDerivWithinAt_cfc_unitaryDiagonal U twoEigenvalues Real.log hf
  rw [hA] at hL
  refine ⟨_, hL, ?_, ?_⟩
  · intro E
    ext i j
    rw [dividedDifferenceOperator_one_at]
    fin_cases i <;> fin_cases j <;>
      norm_num [firstDividedDifference, twoEigenvalues, Real.deriv_log]
  · intro E hE hEne h
    rw [← hA, cfc_unitaryDiagonal, unitaryDiagonal_one] at h
    have he := congrArg (fun X : Matrix (Fin 2) (Fin 2) 𝕜 => X 0 1) hE.eq
    change star (E 1 0) = E 0 1 at he
    have hm := congrArg (fun X : Matrix (Fin 2) (Fin 2) 𝕜 => X 0 1) h.eq
    let d : Fin 2 → 𝕜 := fun i => (deriv Real.log (twoEigenvalues i) : ℝ)
    change star (((Matrix.diagonal d : Matrix (Fin 2) (Fin 2) 𝕜) * E) 1 0) =
      ((Matrix.diagonal d : Matrix (Fin 2) (Fin 2) 𝕜) * E) 0 1 at hm
    rw [Matrix.diagonal_mul, Matrix.diagonal_mul, StarMul.star_mul, he] at hm
    norm_num [d, twoEigenvalues, Real.deriv_log] at hm
    have hf : ((4 : ℝ) : 𝕜)⁻¹ = 1 := by
      apply mul_left_cancel₀ hEne
      simpa only [mul_one, RCLike.star_def, RCLike.conj_ofReal] using hm
    rw [← RCLike.ofReal_inv, ← RCLike.ofReal_one] at hf
    exact (by norm_num : (4 : ℝ)⁻¹ ≠ 1) (RCLike.ofReal_injective hf)

end TwoCoordinates

end Examples

section RepeatedEigenspaces

open Matrix RCLike
open scoped Matrix.Norms.L2Operator MatrixFunctionDerivatives

variable {𝕜 : Type*} [RCLike 𝕜]

private abbrev blockIndex := Fin 2 ⊕ Fin 1

private def twoPlusOneValues (x y : ℝ) : blockIndex → ℝ :=
  Sum.elim (fun _ => x) (fun _ => y)

/-- In the two-plus-one decomposition, the repeated block is multiplied by
the scalar derivative and both mixed blocks by the same divided difference. -/
theorem repeated_block_action (x y : ℝ) (f : ℝ → ℝ)
    (X : Matrix (Fin 2) (Fin 2) 𝕜) (Y : Matrix (Fin 2) (Fin 1) 𝕜)
    (Z : Matrix (Fin 1) (Fin 2) 𝕜) (z : Matrix (Fin 1) (Fin 1) 𝕜) :
    dividedDifferenceOperator (1 : unitary (Matrix blockIndex blockIndex 𝕜))
      (twoPlusOneValues x y) f (Matrix.fromBlocks X Y Z z) =
      Matrix.fromBlocks (deriv f x • X) (firstDividedDifference f x y • Y)
        (firstDividedDifference f x y • Z) (deriv f y • z) := by
  ext i j
  rw [dividedDifferenceOperator_one_at]
  rcases i with i | i <;> rcases j with j | j
  · simp [twoPlusOneValues, Matrix.smul_apply]
  · simp [twoPlusOneValues, Matrix.smul_apply]
  · simp [twoPlusOneValues, Matrix.smul_apply, firstDividedDifference_comm f y x]
  · simp [twoPlusOneValues, Matrix.smul_apply]

/-- The action above is the actual derivative of the Hermitian functional calculus. -/
theorem hasFDerivWithinAt_repeated_block (x y : ℝ) (f : ℝ → ℝ)
    (hx : DifferentiableAt ℝ f x) (hy : DifferentiableAt ℝ f y) :
    HasFDerivWithinAt (fun B : Matrix blockIndex blockIndex 𝕜 => cfc f B)
      (dividedDifferenceOperator 1 (twoPlusOneValues x y) f) {B | B.IsHermitian}
      (Matrix.diagonal (fun i => (twoPlusOneValues x y i : 𝕜))) := by
  have h := hasFDerivWithinAt_cfc_unitaryDiagonal
    (1 : unitary (Matrix blockIndex blockIndex 𝕜)) (twoPlusOneValues x y) f
    (by intro i; cases i <;> assumption)
  rwa [unitaryDiagonal_one] at h

private theorem change_twoPlusOne_coordinates (W : Matrix (Fin 2) (Fin 2) 𝕜)
    (X : Matrix (Fin 2) (Fin 2) 𝕜) (Y : Matrix (Fin 2) (Fin 1) 𝕜)
    (Z : Matrix (Fin 1) (Fin 2) 𝕜) (z : Matrix (Fin 1) (Fin 1) 𝕜) :
    let B := Matrix.fromBlocks W (0 : Matrix (Fin 2) (Fin 1) 𝕜)
      (0 : Matrix (Fin 1) (Fin 2) 𝕜) (1 : Matrix (Fin 1) (Fin 1) 𝕜)
    Bᴴ * Matrix.fromBlocks X Y Z z * B = Matrix.fromBlocks (Wᴴ * X * W) (Wᴴ * Y) (Z * W) z := by
  intro B
  simp [B, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]

/-- 「习题 21.5」. Arbitrary unitary coordinate changes in the repeated
eigenspace perform the same coordinate change on the derivative. -/
theorem repeated_block_unitary_change (x y : ℝ) (f : ℝ → ℝ)
    (W : unitary (Matrix (Fin 2) (Fin 2) 𝕜))
    (X : Matrix (Fin 2) (Fin 2) 𝕜) (Y : Matrix (Fin 2) (Fin 1) 𝕜)
    (Z : Matrix (Fin 1) (Fin 2) 𝕜) (z : Matrix (Fin 1) (Fin 1) 𝕜) :
    let B := Matrix.fromBlocks W.val (0 : Matrix (Fin 2) (Fin 1) 𝕜)
      (0 : Matrix (Fin 1) (Fin 2) 𝕜) (1 : Matrix (Fin 1) (Fin 1) 𝕜)
    let D := dividedDifferenceOperator (1 : unitary (Matrix blockIndex blockIndex 𝕜))
      (twoPlusOneValues x y) f
    B ∈ unitary (Matrix blockIndex blockIndex 𝕜) ∧
      D (Bᴴ * Matrix.fromBlocks X Y Z z * B) = Bᴴ * D (Matrix.fromBlocks X Y Z z) * B := by
  intro B D
  have hB : B ∈ unitary (Matrix blockIndex blockIndex 𝕜) := by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    change Bᴴ * B = 1
    have hW : W.valᴴ * W.val = 1 := unitary_adjoint_mul W
    rw [← Matrix.fromBlocks_one]
    simp [B, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, hW]
  refine ⟨hB, ?_⟩
  change dividedDifferenceOperator (1 : unitary (Matrix blockIndex blockIndex 𝕜))
      (twoPlusOneValues x y) f (Bᴴ * Matrix.fromBlocks X Y Z z * B) =
    Bᴴ * dividedDifferenceOperator (1 : unitary (Matrix blockIndex blockIndex 𝕜))
      (twoPlusOneValues x y) f (Matrix.fromBlocks X Y Z z) * B
  rw [change_twoPlusOne_coordinates W.val X Y Z z, repeated_block_action,
    repeated_block_action, change_twoPlusOne_coordinates W.val]
  simp only [Matrix.mul_smul, Matrix.smul_mul]

end RepeatedEigenspaces

end MathLibrary.LinearAlgebra.MatrixFunctionDerivatives
