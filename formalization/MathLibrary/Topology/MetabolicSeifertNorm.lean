import MathLibrary.Topology.SeifertBasisChange
import MathLibrary.Topology.SeifertEnlargement
import MathLibrary.Topology.SeifertPairingSpecialization

/-!
# The normalized determinant of a metabolic Seifert block matrix

The input is a Seifert matrix already expressed in a split integral basis.
Exchanging the two blocks of columns gives the determinant and its reciprocal norm factorization.
-/

namespace MathLibrary.Topology

noncomputable section

open scoped Matrix

private def exchange_blocks {ι R : Type*} [Zero R] [One R] [DecidableEq ι] :
    Matrix (ι ⊕ ι) (ι ⊕ ι) R :=
  Matrix.fromBlocks 0 1 1 0

private theorem exchange_blocks_det {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] :
    (exchange_blocks (ι := ι) (R := R)).det = (-1 : R) ^ Fintype.card ι := by
  let U : Matrix (ι ⊕ ι) (ι ⊕ ι) R := Matrix.fromBlocks 1 1 0 1
  have hU : U.det = 1 := by
    simp [U]
  have product : U * exchange_blocks = Matrix.fromBlocks 1 1 1 0 := by
    dsimp [U, exchange_blocks]
    rw [Matrix.fromBlocks_multiply]
    simp
  have h := congrArg Matrix.det product
  rw [Matrix.det_mul, hU, one_mul, Matrix.det_fromBlocks_one₁₁] at h
  simpa [Matrix.det_neg] using h

/-- Swapping the two ordered column blocks has sign (-1) to the block size. -/
theorem seifert_exchange_blocks_sign {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Equiv.Perm.sign (Equiv.sumComm ι ι) = (-1 : ℤˣ) ^ Fintype.card ι := by
  have exchange : (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ).submatrix id (Equiv.sumComm ι ι) =
      exchange_blocks := by
    funext i j
    cases i <;> cases j <;> simp [exchange_blocks, Matrix.one_apply]
  have h := Matrix.det_permute' (Equiv.sumComm ι ι) (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ)
  rw [exchange, exchange_blocks_det, Matrix.det_one, mul_one] at h
  apply Units.ext
  simpa using h.symm

/-- The determinant of a matrix whose upper left block is zero, with equal block sizes. -/
theorem seifert_off_diagonal_block_det {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (F G C : Matrix ι ι R) :
    (Matrix.fromBlocks 0 F G C).det = (-1 : R) ^ Fintype.card ι * F.det * G.det := by
  let M : Matrix (ι ⊕ ι) (ι ⊕ ι) R := Matrix.fromBlocks 0 F G C
  have exchange : M * exchange_blocks = Matrix.fromBlocks F 0 C G := by
    dsimp [M, exchange_blocks]
    rw [Matrix.fromBlocks_multiply]
    simp
  have hsign := congrArg Matrix.det exchange
  rw [Matrix.det_mul, exchange_blocks_det, Matrix.det_fromBlocks_zero₁₂] at hsign
  let s := (-1 : R) ^ Fintype.card ι
  have hs : s * s = 1 := by
    dsimp [s]
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  calc
    M.det = (s * s) * M.det := by rw [hs, one_mul]
    _ = s * (M.det * s) := by ring
    _ = s * (F.det * G.det) := by rw [hsign]
    _ = s * F.det * G.det := by rw [mul_assoc]

/-- The given integral metabolic form, after choosing the split basis. -/
def metabolic_seifert_matrix {ι : Type*} (P Q S : Matrix ι ι ℤ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ :=
  Matrix.fromBlocks 0 P Q S

private theorem metabolic_intersection_blocks {ι : Type*} (P Q S : Matrix ι ι ℤ) :
    metabolic_seifert_matrix P Q S - (metabolic_seifert_matrix P Q S).transpose =
      Matrix.fromBlocks 0 (P - Q.transpose) (-(P - Q.transpose).transpose) (S - S.transpose) := by
  funext i j
  cases i <;> cases j <;> simp [metabolic_seifert_matrix]

/-- The skew intersection determinant is the square of the integral off-diagonal determinant. -/
theorem metabolic_seifert_intersection_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Q S : Matrix ι ι ℤ) :
    (metabolic_seifert_matrix P Q S - (metabolic_seifert_matrix P Q S).transpose).det =
      (P - Q.transpose).det ^ 2 := by
  rw [metabolic_intersection_blocks, seifert_off_diagonal_block_det, Matrix.det_neg, Matrix.det_transpose]
  let s := (-1 : ℤ) ^ Fintype.card ι
  have hs : s * s = 1 := by
    dsimp [s]
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  let d := (P - Q.transpose).det
  change s * d * (s * d) = d ^ 2
  calc
    _ = (s * s) * d ^ 2 := by ring
    _ = _ := by rw [hs, one_mul]

/-- The integral intersection matrix is invertible precisely when its upper off-diagonal block is. -/
theorem metabolic_seifert_intersection_isUnit_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Q S : Matrix ι ι ℤ) :
    IsUnit (metabolic_seifert_matrix P Q S - (metabolic_seifert_matrix P Q S).transpose) ↔
      IsUnit (P - Q.transpose) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det,
    metabolic_seifert_intersection_det, isUnit_pow_iff (by decide : (2 : ℕ) ≠ 0)]

/-- The square formula forces an invertible integral intersection matrix to have determinant one. -/
theorem metabolic_seifert_intersection_det_eq_one_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Q S : Matrix ι ι ℤ)
    (h : IsUnit (metabolic_seifert_matrix P Q S - (metabolic_seifert_matrix P Q S).transpose)) :
    (metabolic_seifert_matrix P Q S - (metabolic_seifert_matrix P Q S).transpose).det = 1 := by
  have unit := (Matrix.isUnit_iff_isUnit_det _).mp h
  have nonnegative : 0 ≤ (metabolic_seifert_matrix P Q S - (metabolic_seifert_matrix P Q S).transpose).det := by
    rw [metabolic_seifert_intersection_det]
    exact sq_nonneg _
  rcases Int.isUnit_iff.mp unit with h | h
  · exact h
  · omega

/-- Determinant one also suffices for invertibility of the upper off-diagonal block. -/
theorem metabolic_seifert_intersection_block_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Q S : Matrix ι ι ℤ)
    (h : (metabolic_seifert_matrix P Q S - (metabolic_seifert_matrix P Q S).transpose).det = 1) :
    IsUnit (P - Q.transpose) := by
  apply (metabolic_seifert_intersection_isUnit_iff P Q S).mp
  rw [Matrix.isUnit_iff_isUnit_det, h]
  exact isUnit_one

local notation "Λ" => LaurentPolynomial ℤ
local notation "t" => (LaurentPolynomial.T 1 : Λ)
local notation "tInv" => (LaurentPolynomial.T (-1) : Λ)

/-- The upper off-diagonal Laurent block in the metabolic presentation. -/
def metabolic_seifert_F {ι : Type*} (P Q : Matrix ι ι ℤ) : Matrix ι ι Λ :=
  P.map LaurentPolynomial.C - t • Q.transpose.map LaurentPolynomial.C

/-- The lower off-diagonal Laurent block in the metabolic presentation. -/
def metabolic_seifert_G {ι : Type*} (P Q : Matrix ι ι ℤ) : Matrix ι ι Λ :=
  Q.map LaurentPolynomial.C - t • P.transpose.map LaurentPolynomial.C

/-- The displayed metabolic Laurent blocks are those of the actual Seifert matrix. -/
theorem metabolic_seifert_laurent_blocks {ι : Type*} (P Q S : Matrix ι ι ℤ) :
    seifert_laurent_matrix (metabolic_seifert_matrix P Q S) =
      Matrix.fromBlocks 0 (metabolic_seifert_F P Q) (metabolic_seifert_G P Q) (seifert_laurent_matrix S) := by
  funext i j
  cases i <;> cases j <;> simp [seifert_laurent_matrix, metabolic_seifert_matrix,
    metabolic_seifert_F, metabolic_seifert_G]

/-- The lower block is minus t times the transposed coefficient conjugate of the upper block. -/
theorem metabolic_seifert_G_reciprocal {ι : Type*} (P Q : Matrix ι ι ℤ) :
    metabolic_seifert_G P Q = (-t) • (metabolic_seifert_F P Q).transpose.map LaurentPolynomial.invert := by
  have h : t * tInv = 1 := by
    rw [← LaurentPolynomial.T_add]
    norm_num [LaurentPolynomial.T_zero]
  funext i j
  change LaurentPolynomial.C (Q i j) - t * LaurentPolynomial.C (P j i) =
    (-t) * LaurentPolynomial.invert (LaurentPolynomial.C (P j i) - t * LaurentPolynomial.C (Q i j))
  rw [map_sub, map_mul, LaurentPolynomial.invert_C, LaurentPolynomial.invert_C, LaurentPolynomial.invert_T]
  calc
    _ = (-t) * LaurentPolynomial.C (P j i) + (t * tInv) * LaurentPolynomial.C (Q i j) := by
      rw [h]
      ring
    _ = _ := by ring

/-- This is the Laurent determinant before the symmetric normalization. -/
theorem metabolic_seifert_laurent_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Q S : Matrix ι ι ℤ) :
    (seifert_laurent_matrix (metabolic_seifert_matrix P Q S)).det =
      t ^ Fintype.card ι * (metabolic_seifert_F P Q).det *
        LaurentPolynomial.invert (metabolic_seifert_F P Q).det := by
  let F := metabolic_seifert_F P Q
  have det_G : (metabolic_seifert_G P Q).det =
      (-t) ^ Fintype.card ι * LaurentPolynomial.invert F.det := by
    rw [metabolic_seifert_G_reciprocal, Matrix.det_smul]
    change (-t) ^ Fintype.card ι *
      ((LaurentPolynomial.invert (R := ℤ)).toRingEquiv.toRingHom.mapMatrix F.transpose).det = _
    rw [← RingHom.map_det, Matrix.det_transpose]
    rfl
  rw [metabolic_seifert_laurent_blocks, seifert_off_diagonal_block_det, det_G]
  have power : (-1 : Λ) ^ Fintype.card ι * (-t) ^ Fintype.card ι = t ^ Fintype.card ι := by
    rw [← mul_pow, neg_mul_neg, one_mul]
  calc
    _ = ((-1 : Λ) ^ Fintype.card ι * (-t) ^ Fintype.card ι) * F.det *
        LaurentPolynomial.invert F.det := by ring
    _ = _ := by rw [power]

/-- The norm factor comes from a determinant over the ordinary integral polynomial ring. -/
def metabolic_seifert_norm_factor {ι : Type*} [Fintype ι] [DecidableEq ι] (P Q : Matrix ι ι ℤ) :
    Polynomial ℤ :=
  (P.map (Polynomial.C : ℤ →+* Polynomial ℤ) - (Polynomial.X : Polynomial ℤ) •
    Q.transpose.map Polynomial.C).det

/-- Passing the polynomial norm factor to Laurent coefficients gives the actual upper block determinant. -/
theorem metabolic_seifert_norm_factor_toLaurent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Q : Matrix ι ι ℤ) :
    Polynomial.toLaurent (metabolic_seifert_norm_factor P Q) = (metabolic_seifert_F P Q).det := by
  unfold metabolic_seifert_norm_factor
  rw [RingHom.map_det]
  congr 1
  funext i j
  change Polynomial.toLaurent (Polynomial.C (P i j) - Polynomial.X * Polynomial.C (Q j i)) = _
  simp [metabolic_seifert_F, Matrix.smul_apply, smul_eq_mul]

/-- Remove t to the half-size power to normalize the Seifert determinant. -/
def seifert_normalized_laurent_det {ι : Type*} [Fintype ι] [DecidableEq ι] (V : Matrix ι ι ℤ) : Λ :=
  LaurentPolynomial.T (-((Fintype.card ι / 2 : ℕ) : ℤ)) * (seifert_laurent_matrix V).det

/-- The normalized determinant is the reciprocal Laurent norm of the integral polynomial factor. -/
theorem metabolic_seifert_normalized_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Q S : Matrix ι ι ℤ) :
    seifert_normalized_laurent_det (metabolic_seifert_matrix P Q S) =
      Polynomial.toLaurent (metabolic_seifert_norm_factor P Q) *
        LaurentPolynomial.invert (Polynomial.toLaurent (metabolic_seifert_norm_factor P Q)) := by
  rw [seifert_normalized_laurent_det, metabolic_seifert_laurent_det,
    metabolic_seifert_norm_factor_toLaurent, Fintype.card_sum]
  have half : (Fintype.card ι + Fintype.card ι) / 2 = Fintype.card ι := by omega
  have power : (LaurentPolynomial.T (Fintype.card ι : ℤ) : Λ) = t ^ Fintype.card ι := by
    rw [LaurentPolynomial.T_pow, mul_one]
  have cancel : LaurentPolynomial.T (-(Fintype.card ι : ℤ)) * t ^ Fintype.card ι = (1 : Λ) := by
    rw [← power, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]
  rw [half, ← mul_assoc, ← mul_assoc, cancel, one_mul]

private theorem metabolic_F_evaluated {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Q : Matrix ι ι ℤ) (u : ℤˣ) :
    (LaurentPolynomial.eval₂ (RingHom.id ℤ) u).mapMatrix (metabolic_seifert_F P Q) =
      P - (u : ℤ) • Q.transpose := by
  funext i j
  change (LaurentPolynomial.eval₂ (RingHom.id ℤ) u)
    (LaurentPolynomial.C (P i j) - t * LaurentPolynomial.C (Q j i)) = _
  simp only [map_sub, map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul, RingHom.id_apply, zpow_one]

/-- Evaluation of the polynomial norm factor computes the determinant of the evaluated block. -/
theorem metabolic_seifert_norm_factor_eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Q : Matrix ι ι ℤ) (u : ℤˣ) :
    (metabolic_seifert_norm_factor P Q).eval (u : ℤ) = (P - (u : ℤ) • Q.transpose).det := by
  have h := LaurentPolynomial.eval₂_toLaurent (RingHom.id ℤ) u (metabolic_seifert_norm_factor P Q)
  rw [metabolic_seifert_norm_factor_toLaurent, RingHom.map_det, metabolic_F_evaluated] at h
  exact h.symm

/-- The norm factor evaluates to an integral unit at one. -/
theorem metabolic_seifert_norm_factor_eval_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Q S : Matrix ι ι ℤ)
    (h : (metabolic_seifert_matrix P Q S - (metabolic_seifert_matrix P Q S).transpose).det = 1) :
    (metabolic_seifert_norm_factor P Q).eval 1 = 1 ∨ (metabolic_seifert_norm_factor P Q).eval 1 = -1 := by
  have block := metabolic_seifert_intersection_block_isUnit P Q S h
  have hval : (metabolic_seifert_norm_factor P Q).eval 1 = (P - Q.transpose).det := by
    simpa using metabolic_seifert_norm_factor_eval P Q (1 : ℤˣ)
  rw [hval]
  exact Int.isUnit_iff.mp ((Matrix.isUnit_iff_isUnit_det _).mp block)

/-- The two evaluations at ±1 have the same residue modulo two, so the factor value is odd. -/
theorem metabolic_seifert_norm_factor_eval_minus_one_odd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Q S : Matrix ι ι ℤ)
    (h : (metabolic_seifert_matrix P Q S - (metabolic_seifert_matrix P Q S).transpose).det = 1) :
    Odd ((metabolic_seifert_norm_factor P Q).eval (-1)) := by
  let f := metabolic_seifert_norm_factor P Q
  let e := Int.castRingHom (ZMod 2)
  have same : e (f.eval (-1)) = e (f.eval 1) := by
    rw [← Polynomial.eval_map_apply (p := f) e (-1), ← Polynomial.eval_map_apply (p := f) e 1]
    rw [show e (-1) = e 1 by decide]
  apply ZMod.intCast_eq_one_iff_odd.mp
  change e (f.eval (-1)) = 1
  rw [same]
  obtain h₁ | h₁ := metabolic_seifert_norm_factor_eval_one P Q S h
  · rw [show f.eval 1 = 1 from h₁, map_one]
  · rw [show f.eval 1 = -1 from h₁]
    decide

/-- At minus one, the normalized determinant is the square of the integral factor value. -/
theorem metabolic_seifert_normalized_minus_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Q S : Matrix ι ι ℤ) :
    seifert_laurent_at_minus_one (seifert_normalized_laurent_det (metabolic_seifert_matrix P Q S)) =
      (metabolic_seifert_norm_factor P Q).eval (-1) ^ 2 := by
  rw [metabolic_seifert_normalized_norm, map_mul, seifert_laurent_minus_one_invert, ← pow_two]
  have h := LaurentPolynomial.eval₂_toLaurent (RingHom.id ℤ) (-1 : ℤˣ) (metabolic_seifert_norm_factor P Q)
  exact congrArg (· ^ (2 : ℕ)) h

/-- The normalized determinant at minus one is the square of a nonnegative odd integer. -/
theorem metabolic_seifert_normalized_odd_square {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Q S : Matrix ι ι ℤ)
    (h : (metabolic_seifert_matrix P Q S - (metabolic_seifert_matrix P Q S).transpose).det = 1) :
    ∃ n : ℤ, 0 ≤ n ∧ Odd n ∧
      seifert_laurent_at_minus_one (seifert_normalized_laurent_det (metabolic_seifert_matrix P Q S)) = n ^ 2 := by
  let a := (metabolic_seifert_norm_factor P Q).eval (-1)
  refine ⟨|a|, abs_nonneg _, odd_abs.mpr (metabolic_seifert_norm_factor_eval_minus_one_odd P Q S h), ?_⟩
  rw [metabolic_seifert_normalized_minus_one, sq_abs]

/-- An actual integer basis change preserves the normalized Laurent determinant. -/
theorem seifert_normalized_det_basis_change {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.GeneralLinearGroup ι ℤ) (V : Matrix ι ι ℤ) :
    seifert_normalized_laurent_det (seifert_basis_change U V) = seifert_normalized_laurent_det V := by
  have det_mapped : ((Matrix.GeneralLinearGroup.map LaurentPolynomial.C U).val).det =
      LaurentPolynomial.C U.val.det := by
    change ((LaurentPolynomial.C).mapMatrix U.val).det = _
    rw [RingHom.map_det]
  unfold seifert_normalized_laurent_det
  rw [seifert_basis_change_laurent, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_mapped]
  have hU : IsUnit U.val.det := U.det.isUnit
  obtain h | h := Int.isUnit_iff.mp hU <;> simp [h]

/-- Each actual basic enlargement preserves the normalized Laurent determinant. -/
theorem seifert_normalized_det_enlargement {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (u v : ι → ℤ) (c : ℤ) (ε : Bool) :
    seifert_normalized_laurent_det (seifert_enlargement V u v c ε) = seifert_normalized_laurent_det V := by
  unfold seifert_normalized_laurent_det
  rw [seifert_enlargement_laurent_det, Fintype.card_sum, Fintype.card_fin,
    ← mul_assoc, ← LaurentPolynomial.T_add]
  have shift : -(((Fintype.card ι + 2) / 2 : ℕ) : ℤ) + 1 = -((Fintype.card ι / 2 : ℕ) : ℤ) := by omega
  rw [shift]

end

end MathLibrary.Topology
