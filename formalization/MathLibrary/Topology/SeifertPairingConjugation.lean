import MathLibrary.Topology.SeifertPairing

/-!
# Conjugation of Seifert column modules under transpose and negative transpose

The two settings use the same deck conjugation on the column quotients. Reversing
surface orientation conjugates the value, while the negative transpose gives the negative conjugate.
-/

namespace MathLibrary.Topology

noncomputable section

open scoped Matrix

local notation "Λ" => LaurentPolynomial ℤ
local notation "K" => FractionRing Λ
local notation "embed" => (algebraMap Λ K)
local notation "t" => (LaurentPolynomial.T 1 : Λ)
local notation "tInv" => (LaurentPolynomial.T (-1) : Λ)

private def laurent_conj : Λ →+* Λ := LaurentPolynomial.invert (R := ℤ)

local notation "ω" => laurent_conj

local instance : RingHomInvPair ω ω :=
  ⟨RingHom.ext LaurentPolynomial.involutive_invert, RingHom.ext LaurentPolynomial.involutive_invert⟩

private def conjugate_column {ι : Type*} : (ι → Λ) →ₛₗ[ω] (ι → Λ) where
  toFun x := ω ∘ x
  map_add' x y := funext fun i => map_add ω (x i) (y i)
  map_smul' a x := funext fun i => map_mul ω a (x i)

private theorem conjugate_column_involutive {ι : Type*} :
    Function.Involutive (conjugate_column (ι := ι)) := by
  intro x
  exact funext fun i => LaurentPolynomial.involutive_invert (x i)

private theorem conjugate_column_mulVec {ι : Type*} [Fintype ι]
    (A : Matrix ι ι Λ) (x : ι → Λ) :
    conjugate_column (A.mulVec x) = (A.map ω).mulVec (conjugate_column x) :=
  funext fun i => (ω).map_mulVec A x i

/-- Conjugating columns descends through relation matrices differing by a Laurent unit. -/
def seifert_quotient_conjugation_equiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι Λ) (s : Λˣ) (hB : B = (s : Λ) • A.map ω) :
    matrix_column_relation_quotient A ≃ₛₗ[ω] matrix_column_relation_quotient B := by
  let P := LinearMap.range (Matrix.toLin' A)
  let Q := LinearMap.range (Matrix.toLin' B)
  have hforward : P ≤ Q.comap conjugate_column := by
    rintro _ ⟨v, rfl⟩
    refine ⟨(↑s⁻¹ : Λ) • conjugate_column v, ?_⟩
    change B.mulVec ((↑s⁻¹ : Λ) • conjugate_column v) = conjugate_column (A.mulVec v)
    rw [hB, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul,
      Units.mul_inv, one_smul, conjugate_column_mulVec]
  have hbackward : Q ≤ P.comap conjugate_column := by
    rintro _ ⟨v, rfl⟩
    refine ⟨ω s • conjugate_column v, ?_⟩
    change A.mulVec (ω s • conjugate_column v) = conjugate_column (B.mulVec v)
    have expanded : B.mulVec v = (s : Λ) • conjugate_column (A.mulVec (conjugate_column v)) := by
      rw [hB, Matrix.smul_mulVec, conjugate_column_mulVec, conjugate_column_involutive]
    rw [expanded, LinearMap.map_smulₛₗ, conjugate_column_involutive, Matrix.mulVec_smul]
  refine LinearEquiv.ofLinear (P.mapQ Q _ hforward) (Q.mapQ P _ hbackward) ?_ ?_
  all_goals
    apply LinearMap.ext
    intro x
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [LinearMap.comp_apply, Submodule.mapQ_apply, Submodule.mapQ_apply, LinearMap.id_apply,
      conjugate_column_involutive]

@[simp]
theorem seifert_quotient_conjugation_equiv_apply_mk {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι Λ) (s : Λˣ) (hB : B = (s : Λ) • A.map ω) (x : ι → Λ) :
    seifert_quotient_conjugation_equiv A B s hB (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (LaurentPolynomial.invert ∘ x) := rfl

private theorem t_mul_t_inv : t * tInv = 1 := by
  rw [← LaurentPolynomial.T_add]
  norm_num [LaurentPolynomial.T_zero]

private def shift_unit : Λˣ := Units.mkOfMulEqOne t tInv t_mul_t_inv

/-- Reversing surface orientation transposes the Laurent relation matrix. -/
theorem seifert_reversal_relation_transpose {ι : Type*} (V : Matrix ι ι ℤ) :
    seifert_laurent_matrix V.transpose = (seifert_laurent_matrix V).transpose := by
  funext i j
  simp [seifert_laurent_matrix]

/-- The mirror operation is negation of the transpose in the Laurent relation matrix. -/
theorem seifert_mirror_relation_transpose {ι : Type*} (V : Matrix ι ι ℤ) :
    seifert_laurent_matrix (-V.transpose) = -(seifert_laurent_matrix V).transpose := by
  funext i j
  simp [seifert_laurent_matrix]
  ring

/-- Transposing a relation matrix scales its Laurent conjugate by the unit minus t. -/
theorem seifert_reversal_relation_conj {ι : Type*} (V : Matrix ι ι ℤ) :
    seifert_laurent_matrix V.transpose =
      (-t) • (seifert_laurent_matrix V).map LaurentPolynomial.invert := by
  rw [seifert_reversal_relation_transpose]
  funext i j
  have a := congrFun (congrFun (seifert_laurent_matrix_adjoint V) j) i
  change LaurentPolynomial.invert (seifert_laurent_matrix V i j) =
    (-tInv) * seifert_laurent_matrix V j i at a
  change seifert_laurent_matrix V j i = (-t) * LaurentPolynomial.invert (seifert_laurent_matrix V i j)
  rw [a, ← mul_assoc, neg_mul_neg, t_mul_t_inv, one_mul]

/-- The mirror relation matrix scales the Laurent conjugate by t. -/
theorem seifert_mirror_relation_conj {ι : Type*} (V : Matrix ι ι ℤ) :
    seifert_laurent_matrix (-V.transpose) =
      t • (seifert_laurent_matrix V).map LaurentPolynomial.invert := by
  rw [seifert_mirror_relation_transpose, ← seifert_reversal_relation_transpose,
    seifert_reversal_relation_conj]
  funext i j
  simp [Matrix.smul_apply]

/-- Coefficient conjugation on the true Laurent cokernel for surface reversal. -/
def seifert_reversal_conjugation {ι : Type*} [Fintype ι] [DecidableEq ι] (V : Matrix ι ι ℤ) :
    matrix_column_relation_quotient (seifert_laurent_matrix V) ≃ₛₗ[ω]
      matrix_column_relation_quotient (seifert_laurent_matrix V.transpose) :=
  seifert_quotient_conjugation_equiv _ _ (-shift_unit) (seifert_reversal_relation_conj V)

/-- Coefficient conjugation on the true Laurent cokernel for the mirror convention. -/
def seifert_mirror_conjugation {ι : Type*} [Fintype ι] [DecidableEq ι] (V : Matrix ι ι ℤ) :
    matrix_column_relation_quotient (seifert_laurent_matrix V) ≃ₛₗ[ω]
      matrix_column_relation_quotient (seifert_laurent_matrix (-V.transpose)) :=
  seifert_quotient_conjugation_equiv _ _ shift_unit (seifert_mirror_relation_conj V)

/-- The two Laurent determinants differ by an actual Laurent unit. -/
theorem seifert_mirror_determinant_associated {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) : Associated (seifert_laurent_matrix V).det
      (seifert_laurent_matrix (-V.transpose)).det := by
  refine ⟨(-1 : Λˣ) ^ Fintype.card ι, ?_⟩
  simp [seifert_mirror_relation_transpose, Matrix.det_neg, Matrix.det_transpose, mul_comm]

/-- The mirror determinant agrees exactly when the skew intersection determinant is one. -/
theorem seifert_mirror_determinant_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (hV : (V - V.transpose).det = 1) :
    (seifert_laurent_matrix (-V.transpose)).det = (seifert_laurent_matrix V).det := by
  have skew : (V - V.transpose).transpose = -(V - V.transpose) := by
    rw [Matrix.transpose_sub, Matrix.transpose_transpose, neg_sub]
  have sign := Matrix.det_transpose (V - V.transpose)
  rw [skew, Matrix.det_neg, hV, mul_one] at sign
  have laurent_sign : (-1 : Λ) ^ Fintype.card ι = 1 := by
    simpa only [map_pow, map_neg, map_one] using congrArg (Int.castRingHom Λ) sign
  rw [seifert_mirror_relation_transpose, Matrix.det_neg, Matrix.det_transpose, laurent_sign, one_mul]

private theorem seifert_fraction_reversal {ι : Type*} (V : Matrix ι ι ℤ) :
    seifert_fraction_matrix V.transpose = (seifert_fraction_matrix V).transpose := by
  unfold seifert_fraction_matrix
  rw [seifert_reversal_relation_transpose]
  rfl

private theorem seifert_fraction_mirror {ι : Type*} (V : Matrix ι ι ℤ) :
    seifert_fraction_matrix (-V.transpose) = -(seifert_fraction_matrix V).transpose := by
  unfold seifert_fraction_matrix
  rw [seifert_mirror_relation_transpose]
  funext i j
  exact map_neg embed _

/-- Under surface reversal the intersection determinant is unchanged. -/
theorem seifert_reversal_intersection_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) : (V.transpose - V.transpose.transpose).det = (V - V.transpose).det := by
  rw [← Matrix.transpose_sub, Matrix.det_transpose]

/-- Under the mirror convention the actual intersection matrix is unchanged. -/
theorem seifert_mirror_intersection_matrix {ι : Type*} (V : Matrix ι ι ℤ) :
    -V.transpose - (-V.transpose).transpose = V - V.transpose := by
  funext i j
  simp
  ring

/-- The fraction pairing matrix under reversal is the transpose of the original. -/
theorem seifert_reversal_pairing_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) : seifert_pairing_matrix V.transpose = (seifert_pairing_matrix V).transpose := by
  unfold seifert_pairing_matrix
  rw [seifert_fraction_reversal, ← Matrix.transpose_nonsing_inv, Matrix.transpose_smul]

/-- The mirror gives a minus sign times the transposed fraction pairing matrix. -/
theorem seifert_mirror_pairing_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (hV : (V - V.transpose).det = 1) :
    seifert_pairing_matrix (-V.transpose) = -(seifert_pairing_matrix V).transpose := by
  let A := seifert_fraction_matrix V
  have unit : IsUnit A.transpose.det := by
    rw [Matrix.det_transpose]
    exact seifert_fraction_matrix_det_unit V hV
  have hinv : (-(A.transpose))⁻¹ = -(A.transpose⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [neg_mul_neg, Matrix.mul_nonsing_inv _ unit]
  unfold seifert_pairing_matrix
  rw [seifert_fraction_mirror, hinv, ← Matrix.transpose_nonsing_inv,
    Matrix.transpose_smul, smul_neg]

/-- Hermitian symmetry identifies the reversed matrix with coefficient conjugation. -/
theorem seifert_reversal_pairing_matrix_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (hV : (V - V.transpose).det = 1) :
    seifert_pairing_matrix V.transpose = (seifert_pairing_matrix V).map seifert_fraction_involution := by
  rw [seifert_reversal_pairing_matrix]
  have h := seifert_pairing_matrix_hermitian V hV
  unfold Matrix.IsHermitian at h
  funext i j
  exact (congrFun (congrFun h j) i).symm

/-- The mirror matrix is the negative coefficient conjugate of the original pairing matrix. -/
theorem seifert_mirror_pairing_matrix_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (hV : (V - V.transpose).det = 1) :
    seifert_pairing_matrix (-V.transpose) = -(seifert_pairing_matrix V).map seifert_fraction_involution := by
  rw [seifert_mirror_pairing_matrix V hV, ← seifert_reversal_pairing_matrix,
    seifert_reversal_pairing_matrix_conj V hV]

private theorem embedded_conjugate {ι : Type*} (x : ι → Λ) :
    embed ∘ LaurentPolynomial.invert ∘ x = seifert_fraction_involution ∘ embed ∘ x :=
  funext fun i => (seifert_fraction_involution_embed (x i)).symm

private theorem double_embedded_conjugate {ι : Type*} (x : ι → Λ) :
    seifert_fraction_involution ∘ embed ∘ LaurentPolynomial.invert ∘ x = embed ∘ x := by
  rw [embedded_conjugate]
  exact funext fun i => seifert_fraction_involutive (embed (x i))

private theorem transposed_readout {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (x y : ι → Λ) :
    (embed ∘ x) ⬝ᵥ (seifert_pairing_matrix V).transpose.mulVec (seifert_fraction_involution ∘ embed ∘ y) =
      seifert_pairing_value V y x := by
  change _ = (seifert_fraction_involution ∘ embed ∘ y) ⬝ᵥ (seifert_pairing_matrix V).mulVec (embed ∘ x)
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]

/-- On representatives, the reversed value is the original value with arguments exchanged. -/
theorem seifert_reversal_pairing_value {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (x y : ι → Λ) :
    seifert_pairing_value V.transpose (LaurentPolynomial.invert ∘ x) (LaurentPolynomial.invert ∘ y) =
      seifert_pairing_value V y x := by
  change (seifert_fraction_involution ∘ embed ∘ LaurentPolynomial.invert ∘ x) ⬝ᵥ
      (seifert_pairing_matrix V.transpose).mulVec (embed ∘ LaurentPolynomial.invert ∘ y) = _
  rw [seifert_reversal_pairing_matrix, double_embedded_conjugate, embedded_conjugate]
  exact transposed_readout V x y

/-- The mirror value has the opposite sign of the exchanged original value on representatives. -/
theorem seifert_mirror_pairing_value {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (hV : (V - V.transpose).det = 1) (x y : ι → Λ) :
    seifert_pairing_value (-V.transpose) (LaurentPolynomial.invert ∘ x) (LaurentPolynomial.invert ∘ y) =
      -seifert_pairing_value V y x := by
  change (seifert_fraction_involution ∘ embed ∘ LaurentPolynomial.invert ∘ x) ⬝ᵥ
      (seifert_pairing_matrix (-V.transpose)).mulVec (embed ∘ LaurentPolynomial.invert ∘ y) = _
  rw [seifert_mirror_pairing_matrix V hV, double_embedded_conjugate, embedded_conjugate,
    Matrix.neg_mulVec, dotProduct_neg, transposed_readout]

/-- Reversal conjugates the actual quotient pairing. -/
theorem seifert_reversal_pairing_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (hV : (V - V.transpose).det = 1)
    (x y : matrix_column_relation_quotient (seifert_laurent_matrix V)) :
    seifert_blanchfield_pairing V.transpose ((seifert_reversal_intersection_det V).trans hV)
      (seifert_reversal_conjugation V x) (seifert_reversal_conjugation V y) =
      seifert_value_quotient_conj (seifert_blanchfield_pairing V hV x y) := by
  rw [← seifert_blanchfield_pairing_hermitian V hV x y]
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  unfold seifert_reversal_conjugation
  rw [seifert_quotient_conjugation_equiv_apply_mk, seifert_quotient_conjugation_equiv_apply_mk,
    seifert_blanchfield_pairing_apply_mk, seifert_blanchfield_pairing_apply_mk,
    seifert_reversal_pairing_value]

/-- The mirror gives the negative conjugate of the actual quotient pairing. -/
theorem seifert_mirror_pairing_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (hV : (V - V.transpose).det = 1)
    (x y : matrix_column_relation_quotient (seifert_laurent_matrix V)) :
    seifert_blanchfield_pairing (-V.transpose) (by rw [seifert_mirror_intersection_matrix, hV])
      (seifert_mirror_conjugation V x) (seifert_mirror_conjugation V y) =
      -seifert_value_quotient_conj (seifert_blanchfield_pairing V hV x y) := by
  rw [← seifert_blanchfield_pairing_hermitian V hV x y]
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  unfold seifert_mirror_conjugation
  rw [seifert_quotient_conjugation_equiv_apply_mk, seifert_quotient_conjugation_equiv_apply_mk,
    seifert_blanchfield_pairing_apply_mk, seifert_blanchfield_pairing_apply_mk,
    seifert_mirror_pairing_value V hV]
  rfl

end

end MathLibrary.Topology
