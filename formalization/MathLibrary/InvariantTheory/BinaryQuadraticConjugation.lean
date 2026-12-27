import Mathlib.Algebra.CharP.Invertible
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.QuadraticForm.Basic

open scoped Matrix

namespace MathLibrary.InvariantTheory

open Matrix

noncomputable section

variable {K : Type*} [Field K] [NeZero (2 : K)]

local instance : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne _)

/-- Math Workspace anchor: h-212c67f7d4dd66a9

Actual quadratic forms on the two-dimensional coordinate space. -/
abbrev BinaryQuadraticForm (K : Type*) [Field K] := QuadraticForm K (Fin 2 → K)

/-- Math Workspace anchor: h-212c67f7d4dd66a9

The traceless endomorphism matrices in dimension two, as a linear subspace. -/
def binaryTracelessMatrices (K : Type*) [Field K] : Submodule K (Matrix (Fin 2) (Fin 2) K) :=
  (Matrix.traceLinearMap (Fin 2) K K).ker

private def binaryQuadraticMatrixMap : BinaryQuadraticForm K →ₗ[K] Matrix (Fin 2) (Fin 2) K :=
  (LinearMap.toMatrix₂' K).toLinearMap.comp QuadraticMap.associated

private theorem quadraticMapOf_toMatrix' (f : BinaryQuadraticForm K) :
    f.toMatrix'.toQuadraticMap' = f := by
  rw [Matrix.toQuadraticMap', QuadraticMap.toMatrix', Matrix.toLinearMap₂'_toMatrix',
    QuadraticMap.toQuadraticMap_associated]

private theorem toMatrix'_of_symmetric_matrix (M : Matrix (Fin 2) (Fin 2) K) (hM : M.IsSymm) :
    M.toQuadraticMap'.toMatrix' = M := by
  have hB (v w : Fin 2 → K) : Matrix.toLinearMap₂' K M v w = Matrix.toLinearMap₂' K M w v := by
    simp only [Matrix.toLinearMap₂'_apply']
    calc
      v ⬝ᵥ (M *ᵥ w) = (v ᵥ* M) ⬝ᵥ w := dotProduct_mulVec _ _ _
      _ = w ⬝ᵥ (M *ᵥ v) := by rw [← mulVec_transpose, hM.eq, dotProduct_comm]
  rw [Matrix.toQuadraticMap', QuadraticMap.toMatrix', QuadraticMap.associated_left_inverse K hB,
    LinearMap.toMatrix'_toLinearMap₂']

/-- Math Workspace anchor: h-212c67f7d4dd66a9

The form with ordinary coefficients A, B and C in the order x², xy, y². -/
def binaryQuadraticOfCoefficients (A B C : K) : BinaryQuadraticForm K :=
  (!![A, B / 2; B / 2, C] : Matrix (Fin 2) (Fin 2) K).toQuadraticMap'

/-- Math Workspace anchor: h-212c67f7d4dd66a9

The actual symmetric matrix of the form with ordinary coefficients uses B/2 off the diagonal. -/
theorem binaryQuadraticOfCoefficients_toMatrix (A B C : K) :
    (binaryQuadraticOfCoefficients A B C).toMatrix' = !![A, B / 2; B / 2, C] := by
  apply toMatrix'_of_symmetric_matrix
  apply Matrix.IsSymm.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Math Workspace anchor: h-212c67f7d4dd66a9

Evaluation in the coordinate variables is the ordinary binary quadratic expression. -/
theorem binaryQuadraticOfCoefficients_apply (A B C : K) (z : Fin 2 → K) :
    binaryQuadraticOfCoefficients A B C z = A * z 0 ^ 2 + B * z 0 * z 1 + C * z 1 ^ 2 := by
  rw [binaryQuadraticOfCoefficients, Matrix.toQuadraticMap',
    LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toLinearMap₂'_apply']
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  field_simp [NeZero.ne (2 : K)]
  ring

private def matrixOrdinaryCoefficients : Matrix (Fin 2) (Fin 2) K →ₗ[K] (Fin 3 → K) where
  toFun M := ![M 0 0, 2 * M 0 1, M 1 1]
  map_add' M N := by
    ext i
    fin_cases i <;> simp [mul_add]
  map_smul' a M := by
    ext i
    fin_cases i <;> simp [mul_left_comm]

/-- Math Workspace anchor: h-212c67f7d4dd66a9

The linear coordinate chart on the space of actual binary quadratic forms. -/
def binaryQuadraticCoefficients : BinaryQuadraticForm K ≃ₗ[K] (Fin 3 → K) where
  toFun f := matrixOrdinaryCoefficients (binaryQuadraticMatrixMap f)
  invFun c := binaryQuadraticOfCoefficients (c 0) (c 1) (c 2)
  map_add' := (matrixOrdinaryCoefficients.comp binaryQuadraticMatrixMap).map_add
  map_smul' := (matrixOrdinaryCoefficients.comp binaryQuadraticMatrixMap).map_smul
  left_inv f := by
    change (!![f.toMatrix' 0 0, (2 * f.toMatrix' 0 1) / 2;
      (2 * f.toMatrix' 0 1) / 2, f.toMatrix' 1 1] : Matrix (Fin 2) (Fin 2) K).toQuadraticMap' = f
    have hmat : (!![f.toMatrix' 0 0, (2 * f.toMatrix' 0 1) / 2;
        (2 * f.toMatrix' 0 1) / 2, f.toMatrix' 1 1] : Matrix (Fin 2) (Fin 2) K) = f.toMatrix' := by
      have hs := (QuadraticMap.isSymm_toMatrix' f).apply 0 1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hs, NeZero.ne (2 : K)]
    rw [hmat, quadraticMapOf_toMatrix']
  right_inv c := by
    ext i
    change matrixOrdinaryCoefficients ((binaryQuadraticOfCoefficients (c 0) (c 1) (c 2)).toMatrix') i = c i
    rw [binaryQuadraticOfCoefficients_toMatrix]
    fin_cases i <;> simp [matrixOrdinaryCoefficients]
    field_simp [NeZero.ne (2 : K)]

/-- Math Workspace anchor: h-212c67f7d4dd66a9

The coefficients in this chart give the values of the quadratic form on every vector. -/
theorem binaryQuadratic_eval_coefficients (f : BinaryQuadraticForm K) (z : Fin 2 → K) :
    f z = (binaryQuadraticCoefficients f) 0 * z 0 ^ 2 +
      (binaryQuadraticCoefficients f) 1 * z 0 * z 1 +
      (binaryQuadraticCoefficients f) 2 * z 1 ^ 2 := by
  have hf := (binaryQuadraticCoefficients (K := K)).symm_apply_apply f
  rw [← hf]
  rw [binaryQuadraticCoefficients.apply_symm_apply]
  exact binaryQuadraticOfCoefficients_apply _ _ _ z

/-- Math Workspace anchor: h-212c67f7d4dd66a9

The skew matrix J fixes the sign convention in the conjugation correspondence. -/
def binaryQuadraticJ (K : Type*) [Field K] : Matrix (Fin 2) (Fin 2) K := !![0, 1; -1, 0]

omit [NeZero (2 : K)] in
private theorem J_mul_neg_J :
    binaryQuadraticJ K * (-binaryQuadraticJ K) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [binaryQuadraticJ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

omit [NeZero (2 : K)] in
private theorem neg_J_mul_J :
    (-binaryQuadraticJ K) * binaryQuadraticJ K = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [binaryQuadraticJ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

omit [NeZero (2 : K)] in
private theorem trace_J_mul_of_symmetric (S : Matrix (Fin 2) (Fin 2) K) (hS : S.IsSymm) :
    (binaryQuadraticJ K * S).trace = 0 := by
  rw [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply]
  simp [Fin.sum_univ_two, binaryQuadraticJ, hS.apply 0 1]

omit [NeZero (2 : K)] in
private theorem symmetric_neg_J_mul_of_trace_zero (M : Matrix (Fin 2) (Fin 2) K)
    (hM : M.trace = 0) : ((-binaryQuadraticJ K) * M).IsSymm := by
  have htr : M 0 0 = -(M 1 1) := eq_neg_of_add_eq_zero_left (Matrix.trace_fin_two M ▸ hM)
  apply Matrix.IsSymm.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [binaryQuadraticJ, Matrix.mul_apply, Fin.sum_univ_two, htr]

/-- Math Workspace anchor: h-212c67f7d4dd66a9

Proposition 16.1. The map f ↦ J Q_f is a linear equivalence onto the traceless matrices,
with inverse obtained by the symmetric matrix -J M. -/
def binaryQuadraticTracelessEquiv : BinaryQuadraticForm K ≃ₗ[K] binaryTracelessMatrices K where
  toFun f := ⟨binaryQuadraticJ K * f.toMatrix', trace_J_mul_of_symmetric _ (QuadraticMap.isSymm_toMatrix' f)⟩
  invFun M := ((-binaryQuadraticJ K) * M.val).toQuadraticMap'
  map_add' f h := by
    apply Subtype.ext
    change binaryQuadraticJ K * binaryQuadraticMatrixMap (f + h) =
      binaryQuadraticJ K * binaryQuadraticMatrixMap f + binaryQuadraticJ K * binaryQuadraticMatrixMap h
    rw [map_add, Matrix.mul_add]
  map_smul' a f := by
    apply Subtype.ext
    change binaryQuadraticJ K * binaryQuadraticMatrixMap (a • f) =
      a • (binaryQuadraticJ K * binaryQuadraticMatrixMap f)
    rw [map_smul, Matrix.mul_smul]
  left_inv f := by
    change ((-binaryQuadraticJ K) * (binaryQuadraticJ K * f.toMatrix')).toQuadraticMap' = f
    rw [← Matrix.mul_assoc, neg_J_mul_J, one_mul, quadraticMapOf_toMatrix']
  right_inv M := by
    apply Subtype.ext
    change binaryQuadraticJ K * (((-binaryQuadraticJ K) * M.val).toQuadraticMap').toMatrix' = M.val
    rw [toMatrix'_of_symmetric_matrix _ (symmetric_neg_J_mul_of_trace_zero _ M.property),
      ← Matrix.mul_assoc, J_mul_neg_J, one_mul]

/-- Math Workspace anchor: h-212c67f7d4dd66a9

Actual right substitution by z ↦ g z for an element of SL(2). -/
def binaryQuadraticSubstitute (f : BinaryQuadraticForm K)
    (g : Matrix.SpecialLinearGroup (Fin 2) K) : BinaryQuadraticForm K :=
  f.comp (Matrix.toLin' (g : Matrix (Fin 2) (Fin 2) K))

omit [NeZero (2 : K)] in
/-- Math Workspace anchor: h-212c67f7d4dd66a9

The right action evaluates a quadratic form on the substituted column vector. -/
theorem binaryQuadraticSubstitute_apply (f : BinaryQuadraticForm K)
    (g : Matrix.SpecialLinearGroup (Fin 2) K) (z : Fin 2 → K) :
    binaryQuadraticSubstitute f g z = f ((g : Matrix (Fin 2) (Fin 2) K) *ᵥ z) :=
  rfl

omit [NeZero (2 : K)] in
/-- Math Workspace anchor: h-212c67f7d4dd66a9

Successive substitutions follow the order of the right action. -/
theorem binaryQuadraticSubstitute_mul (f : BinaryQuadraticForm K)
    (g h : Matrix.SpecialLinearGroup (Fin 2) K) :
    binaryQuadraticSubstitute (binaryQuadraticSubstitute f g) h = binaryQuadraticSubstitute f (g * h) := by
  ext z
  simp only [binaryQuadraticSubstitute_apply, Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul]

omit [NeZero (2 : K)] in
/-- Math Workspace anchor: h-212c67f7d4dd66a9

The signed J relation for actual special linear matrices. -/
theorem binaryQuadraticJ_mul_transpose (g : Matrix.SpecialLinearGroup (Fin 2) K) :
    binaryQuadraticJ K * (g : Matrix (Fin 2) (Fin 2) K)ᵀ =
      (↑g⁻¹ : Matrix (Fin 2) (Fin 2) K) * binaryQuadraticJ K := by
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [binaryQuadraticJ, Matrix.mul_apply, Fin.sum_univ_two]

/-- Math Workspace anchor: h-212c67f7d4dd66a9

The substitution f · g corresponds to g⁻¹ M_f g under the stated linear equivalence. -/
theorem binaryQuadraticTracelessEquiv_substitute (f : BinaryQuadraticForm K)
    (g : Matrix.SpecialLinearGroup (Fin 2) K) :
    (binaryQuadraticTracelessEquiv (binaryQuadraticSubstitute f g)).val =
      (↑g⁻¹ : Matrix (Fin 2) (Fin 2) K) * (binaryQuadraticTracelessEquiv f).val *
        (g : Matrix (Fin 2) (Fin 2) K) := by
  change binaryQuadraticJ K * (binaryQuadraticSubstitute f g).toMatrix' =
    (↑g⁻¹ : Matrix (Fin 2) (Fin 2) K) * (binaryQuadraticJ K * f.toMatrix') *
      (g : Matrix (Fin 2) (Fin 2) K)
  rw [binaryQuadraticSubstitute, QuadraticMap.toMatrix'_comp, LinearMap.toMatrix'_toLin']
  simp only [← Matrix.mul_assoc, binaryQuadraticJ_mul_transpose]

/-- Math Workspace anchor: h-212c67f7d4dd66a9

The ordinary binary discriminant B² − 4AC in the actual coefficient chart. -/
def binaryQuadraticDiscriminant (f : BinaryQuadraticForm K) : K :=
  let c := binaryQuadraticCoefficients f
  c 1 ^ 2 - 4 * c 0 * c 2

/-- Math Workspace anchor: h-212c67f7d4dd66a9

In ordinary coefficient coordinates the discriminant is exactly B² − 4AC. -/
theorem binaryQuadraticDiscriminant_ofCoefficients (A B C : K) :
    binaryQuadraticDiscriminant (binaryQuadraticOfCoefficients A B C) = B ^ 2 - 4 * A * C := by
  have hc : binaryQuadraticCoefficients (binaryQuadraticOfCoefficients A B C) = ![A, B, C] :=
    binaryQuadraticCoefficients.apply_symm_apply ![A, B, C]
  rw [binaryQuadraticDiscriminant, hc]
  rfl

/-- Math Workspace anchor: h-212c67f7d4dd66a9

The ordinary discriminant is minus four times the determinant of the symmetric form matrix. -/
theorem binaryQuadraticDiscriminant_eq_neg_four_det (f : BinaryQuadraticForm K) :
    binaryQuadraticDiscriminant f = -4 * f.toMatrix'.det := by
  have hs := (QuadraticMap.isSymm_toMatrix' f).apply 0 1
  change (2 * f.toMatrix' 0 1) ^ 2 - 4 * f.toMatrix' 0 0 * f.toMatrix' 1 1 = -4 * f.toMatrix'.det
  rw [Matrix.det_fin_two, hs]
  ring

/-- Math Workspace anchor: h-212c67f7d4dd66a9

Multiplication by J preserves the determinant. -/
theorem binaryQuadraticTracelessEquiv_det (f : BinaryQuadraticForm K) :
    (binaryQuadraticTracelessEquiv f).val.det = f.toMatrix'.det := by
  change (binaryQuadraticJ K * f.toMatrix').det = _
  rw [Matrix.det_mul]
  have hJ : (binaryQuadraticJ K).det = 1 := by
    norm_num [binaryQuadraticJ, Matrix.det_fin_two]
  rw [hJ, one_mul]

/-- Math Workspace anchor: h-212c67f7d4dd66a9

In the traceless model, the square is Δ₂(f)/4 times the identity. -/
theorem binaryQuadraticTracelessEquiv_sq (f : BinaryQuadraticForm K) :
    (binaryQuadraticTracelessEquiv f).val ^ 2 =
      (binaryQuadraticDiscriminant f / 4) • (1 : Matrix (Fin 2) (Fin 2) K) := by
  let M := (binaryQuadraticTracelessEquiv f).val
  have htrace : M.trace = 0 := (binaryQuadraticTracelessEquiv f).property
  have hdisc : M.discr = binaryQuadraticDiscriminant f := by
    rw [Matrix.discr_fin_two, htrace, binaryQuadraticDiscriminant_eq_neg_four_det,
      show M.det = f.toMatrix'.det from binaryQuadraticTracelessEquiv_det f]
    ring
  have h := Matrix.sub_scalar_sq_eq_discr (m := M)
  simpa only [htrace, zero_div, map_zero (Matrix.scalar (Fin 2)), sub_zero, hdisc,
    Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal] using h

/-- Math Workspace anchor: h-212c67f7d4dd66a9

The zero discriminant fibre consists exactly of forms with square-zero matrix image. -/
theorem binaryQuadraticTracelessEquiv_square_zero_iff (f : BinaryQuadraticForm K) :
    (binaryQuadraticTracelessEquiv f).val ^ 2 = 0 ↔ binaryQuadraticDiscriminant f = 0 := by
  rw [binaryQuadraticTracelessEquiv_sq]
  constructor
  · intro h
    have hzero : binaryQuadraticDiscriminant f / 4 = 0 := by
      simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 0 0) h
    have h4 : (4 : K) ≠ 0 := by
      rw [show (4 : K) = 2 ^ 2 by norm_num]
      exact pow_ne_zero _ (NeZero.ne _)
    exact (div_eq_zero_iff.mp hzero).resolve_right h4
  · intro h
    simp [h]

/-- Math Workspace anchor: h-212c67f7d4dd66a9

The ordinary discriminant is invariant under the actual special-linear substitution. -/
theorem binaryQuadraticDiscriminant_substitute (f : BinaryQuadraticForm K)
    (g : Matrix.SpecialLinearGroup (Fin 2) K) :
    binaryQuadraticDiscriminant (binaryQuadraticSubstitute f g) = binaryQuadraticDiscriminant f := by
  rw [binaryQuadraticDiscriminant_eq_neg_four_det, binaryQuadraticDiscriminant_eq_neg_four_det,
    ← binaryQuadraticTracelessEquiv_det (binaryQuadraticSubstitute f g),
    binaryQuadraticTracelessEquiv_substitute, Matrix.det_mul, Matrix.det_mul,
    Matrix.SpecialLinearGroup.det_coe, Matrix.SpecialLinearGroup.det_coe, mul_one, one_mul,
    binaryQuadraticTracelessEquiv_det]

end

end MathLibrary.InvariantTheory
