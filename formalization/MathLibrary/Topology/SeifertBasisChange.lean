import MathLibrary.Topology.SeifertPairing
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Integral basis changes of Seifert pairings

Column presentations transform by a congruence. The induced map from the
new quotient to the old quotient acts on columns by the inverse transpose.
-/

namespace MathLibrary.Topology

noncomputable section

open scoped Matrix

local notation "Λ" => LaurentPolynomial ℤ
local notation "K" => FractionRing Λ
local notation "embed" => (algebraMap Λ K)

private def congruent_matrix {ι R : Type*} [Fintype ι] [CommRing R]
    (P M : Matrix ι ι R) : Matrix ι ι R :=
  P.transpose * M * P

private theorem congruent_matrix_transpose {ι R : Type*} [Fintype ι] [CommRing R]
    (P M : Matrix ι ι R) :
    (congruent_matrix P M).transpose = congruent_matrix P M.transpose := by
  simp only [congruent_matrix, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

private theorem congruent_matrix_sub {ι R : Type*} [Fintype ι] [CommRing R]
    (P M N : Matrix ι ι R) :
    congruent_matrix P (M - N) = congruent_matrix P M - congruent_matrix P N := by
  simp only [congruent_matrix, Matrix.mul_sub, Matrix.sub_mul]

private theorem congruent_matrix_smul {ι R : Type*} [Fintype ι] [CommRing R]
    (P M : Matrix ι ι R) (a : R) :
    congruent_matrix P (a • M) = a • congruent_matrix P M := by
  simp only [congruent_matrix, Matrix.mul_smul, Matrix.smul_mul]

private theorem congruent_matrix_map {ι R S : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [CommRing S] (f : R →+* S) (P M : Matrix ι ι R) :
    (congruent_matrix P M).map f = congruent_matrix (P.map f) (M.map f) := by
  change f.mapMatrix (P.transpose * M * P) =
    (f.mapMatrix P).transpose * f.mapMatrix M * f.mapMatrix P
  rw [map_mul, map_mul]
  rfl

private def transpose_unit {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (P : GL ι R) : GL ι R where
  val := (P : Matrix ι ι R).transpose
  inv := ((P⁻¹ : GL ι R) : Matrix ι ι R).transpose
  val_inv := by rw [← Matrix.transpose_mul, P.inv_mul, Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul, P.mul_inv, Matrix.transpose_one]

private def pullback_equiv {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (P : GL ι R) : (ι → R) ≃ₗ[R] (ι → R) :=
  (Matrix.GeneralLinearGroup.toLin (transpose_unit P⁻¹)).toLinearEquiv

private theorem pullback_equiv_apply {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (P : GL ι R) (v : ι → R) :
    pullback_equiv P v = (((P⁻¹ : GL ι R) : Matrix ι ι R).transpose).mulVec v := rfl

private theorem pullback_equiv_symm_apply {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (P : GL ι R) (v : ι → R) :
    (pullback_equiv P).symm v = ((P : Matrix ι ι R).transpose).mulVec v := rfl

private theorem pullback_congruent_action {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (P : GL ι R) (M : Matrix ι ι R) (v : ι → R) :
    pullback_equiv P ((congruent_matrix P.val M).mulVec v) = M.mulVec (P.val.mulVec v) := by
  have cancels : ((P⁻¹ : GL ι R) : Matrix ι ι R).transpose * P.val.transpose = 1 := by
    rw [← Matrix.transpose_mul, P.mul_inv, Matrix.transpose_one]
  rw [pullback_equiv_apply, Matrix.mulVec_mulVec, congruent_matrix, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, cancels, Matrix.one_mul, ← Matrix.mulVec_mulVec]

private theorem pullback_congruent_relations {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (P : GL ι R) (M : Matrix ι ι R) :
    (LinearMap.range (Matrix.toLin' (congruent_matrix P.val M))).map
      (pullback_equiv P).toLinearMap = LinearMap.range (Matrix.toLin' M) := by
  ext v
  constructor
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
    refine ⟨P.val.mulVec w, ?_⟩
    exact (pullback_congruent_action P M w).symm
  · rintro ⟨w, rfl⟩
    let u := ((P⁻¹ : GL ι R) : Matrix ι ι R).mulVec w
    refine ⟨(congruent_matrix P.val M).mulVec u, ⟨u, rfl⟩, ?_⟩
    change pullback_equiv P ((congruent_matrix P.val M).mulVec u) = M.mulVec w
    have lift : P.val.mulVec u = w := by
      change P.val.mulVec (((P⁻¹ : GL ι R) : Matrix ι ι R).mulVec w) = w
      rw [Matrix.mulVec_mulVec, P.mul_inv, Matrix.one_mulVec]
    rw [pullback_congruent_action, lift]

/-- The integer Seifert matrix after changing the ordered basis by U. -/
def seifert_basis_change {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : GL ι ℤ) (V : Matrix ι ι ℤ) : Matrix ι ι ℤ :=
  congruent_matrix U.val V

local notation "UΛ" => Matrix.GeneralLinearGroup.map LaurentPolynomial.C

theorem seifert_basis_change_laurent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : GL ι ℤ) (V : Matrix ι ι ℤ) :
    seifert_laurent_matrix (seifert_basis_change U V) =
      (UΛ U).val.transpose * seifert_laurent_matrix V * (UΛ U).val := by
  change (seifert_basis_change U V).map LaurentPolynomial.C -
    (LaurentPolynomial.T 1 : Λ) • (seifert_basis_change U V).transpose.map LaurentPolynomial.C =
    congruent_matrix (UΛ U).val (seifert_laurent_matrix V)
  rw [seifert_basis_change, congruent_matrix_transpose, congruent_matrix_map, congruent_matrix_map,
    ← congruent_matrix_smul, ← congruent_matrix_sub]
  rfl

theorem seifert_basis_change_intersection_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : GL ι ℤ) (V : Matrix ι ι ℤ) (hV : (V - V.transpose).det = 1) :
    (seifert_basis_change U V - (seifert_basis_change U V).transpose).det = 1 := by
  rw [seifert_basis_change, congruent_matrix_transpose, ← congruent_matrix_sub, congruent_matrix,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hV, mul_one]
  have unit : IsUnit U.val.det := U.det.isUnit
  rcases Int.isUnit_iff.mp unit with h | h <;> simp [h]

/-- Actual column quotients, in the direction from the new basis to the old basis. -/
def seifert_basis_change_equiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : GL ι ℤ) (V : Matrix ι ι ℤ) :
    matrix_column_relation_quotient (seifert_laurent_matrix (seifert_basis_change U V)) ≃ₗ[Λ]
      matrix_column_relation_quotient (seifert_laurent_matrix V) :=
  Submodule.Quotient.equiv _ _ (pullback_equiv (UΛ U)) (by
    rw [seifert_basis_change_laurent]
    exact pullback_congruent_relations (UΛ U) (seifert_laurent_matrix V))

theorem seifert_basis_change_equiv_apply_mk {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : GL ι ℤ) (V : Matrix ι ι ℤ) (v : ι → Λ) :
    seifert_basis_change_equiv U V (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (((UΛ U)⁻¹).val.transpose.mulVec v) := rfl

theorem seifert_basis_change_equiv_symm_apply_mk {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : GL ι ℤ) (V : Matrix ι ι ℤ) (v : ι → Λ) :
    (seifert_basis_change_equiv U V).symm (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk ((UΛ U).val.transpose.mulVec v) := rfl

private abbrev fraction_basis {ι : Type*} [Fintype ι] [DecidableEq ι] (U : GL ι ℤ) : GL ι K :=
  Matrix.GeneralLinearGroup.map embed (UΛ U)

theorem seifert_basis_change_fraction_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : GL ι ℤ) (V : Matrix ι ι ℤ) :
    seifert_fraction_matrix (seifert_basis_change U V) =
      (fraction_basis U).val.transpose * seifert_fraction_matrix V * (fraction_basis U).val := by
  change (seifert_laurent_matrix (seifert_basis_change U V)).map embed =
    congruent_matrix (fraction_basis U).val (seifert_fraction_matrix V)
  rw [seifert_basis_change_laurent]
  exact congruent_matrix_map embed _ _

/-- Over the actual fraction field, the two factors are the inverse and the inverse transpose. -/
theorem seifert_basis_change_pairing_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : GL ι ℤ) (V : Matrix ι ι ℤ) (hV : (V - V.transpose).det = 1) :
    seifert_pairing_matrix (seifert_basis_change U V) =
      ((fraction_basis U)⁻¹).val * seifert_pairing_matrix V * ((fraction_basis U)⁻¹).val.transpose := by
  let P := fraction_basis U
  let M := seifert_fraction_matrix V
  have cancels : P.val.transpose * (P⁻¹ : GL ι K).val.transpose = 1 := by
    rw [← Matrix.transpose_mul, P.inv_mul, Matrix.transpose_one]
  have inverse : (seifert_fraction_matrix (seifert_basis_change U V))⁻¹ =
      (P⁻¹ : GL ι K).val * M⁻¹ * (P⁻¹ : GL ι K).val.transpose := by
    apply Matrix.inv_eq_right_inv
    rw [seifert_basis_change_fraction_matrix]
    change (P.val.transpose * M * P.val) * ((P⁻¹ : GL ι K).val * M⁻¹ *
      (P⁻¹ : GL ι K).val.transpose) = 1
    calc
      _ = P.val.transpose * (M * (P.val * (P⁻¹ : GL ι K).val) * M⁻¹) *
          (P⁻¹ : GL ι K).val.transpose := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [P.mul_inv, Matrix.mul_one,
          Matrix.mul_nonsing_inv _ (seifert_fraction_matrix_det_unit V hV),
          Matrix.mul_one, cancels]
  change (embed (LaurentPolynomial.T 1 : Λ) - 1) •
    (seifert_fraction_matrix (seifert_basis_change U V))⁻¹ =
    (P⁻¹ : GL ι K).val * ((embed (LaurentPolynomial.T 1 : Λ) - 1) • M⁻¹) *
      (P⁻¹ : GL ι K).val.transpose
  rw [inverse, Matrix.mul_smul, Matrix.smul_mul]

private abbrev inverse_transpose_laurent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : GL ι ℤ) : Matrix ι ι Λ := ((UΛ U)⁻¹).val.transpose

private theorem inverse_transpose_laurent_fixed {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : GL ι ℤ) :
    (inverse_transpose_laurent U).map LaurentPolynomial.invert = inverse_transpose_laurent U := by
  change (((UΛ U)⁻¹).val.transpose).map LaurentPolynomial.invert = ((UΛ U)⁻¹).val.transpose
  rw [← map_inv]
  funext i j
  exact LaurentPolynomial.invert_C _

private theorem inverse_transpose_laurent_to_fraction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : GL ι ℤ) :
    (inverse_transpose_laurent U).map embed = ((fraction_basis U)⁻¹).val.transpose := by
  change ((UΛ U)⁻¹).val.transpose.map embed =
    ((Matrix.GeneralLinearGroup.map embed (UΛ U))⁻¹).val.transpose
  rw [← map_inv]
  rfl

private def to_fraction_column {ι : Type*} (v : ι → Λ) : ι → K := embed ∘ v

private def to_conjugate_fraction_column {ι : Type*} (v : ι → Λ) : ι → K :=
  fun i => embed (LaurentPolynomial.invert (v i))

private theorem fraction_pullback {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : GL ι ℤ) (v : ι → Λ) :
    to_fraction_column ((inverse_transpose_laurent U).mulVec v) =
      ((fraction_basis U)⁻¹).val.transpose.mulVec (to_fraction_column v) := by
  funext i
  change embed ((inverse_transpose_laurent U).mulVec v i) = _
  rw [RingHom.map_mulVec, inverse_transpose_laurent_to_fraction]
  rfl

private theorem conjugate_fraction_pullback {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : GL ι ℤ) (v : ι → Λ) :
    to_conjugate_fraction_column ((inverse_transpose_laurent U).mulVec v) =
      ((fraction_basis U)⁻¹).val.transpose.mulVec (to_conjugate_fraction_column v) := by
  funext i
  have commutes := RingHom.map_mulVec (LaurentPolynomial.invert (R := ℤ)).toRingEquiv.toRingHom
    (inverse_transpose_laurent U) v i
  change LaurentPolynomial.invert ((inverse_transpose_laurent U).mulVec v i) =
    ((inverse_transpose_laurent U).map LaurentPolynomial.invert).mulVec
      (LaurentPolynomial.invert ∘ v) i at commutes
  rw [inverse_transpose_laurent_fixed U] at commutes
  change embed (LaurentPolynomial.invert ((inverse_transpose_laurent U).mulVec v i)) = _
  rw [commutes, RingHom.map_mulVec, inverse_transpose_laurent_to_fraction]
  rfl

private theorem pairing_value_formula {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (x y : ι → Λ) :
    seifert_pairing_value V x y =
      to_conjugate_fraction_column x ⬝ᵥ (seifert_pairing_matrix V).mulVec (to_fraction_column y) := by
  unfold seifert_pairing_value
  congr 1
  funext i
  exact seifert_fraction_involution_embed (x i)

theorem seifert_basis_change_pairing_value {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : GL ι ℤ) (V : Matrix ι ι ℤ) (hV : (V - V.transpose).det = 1) (x y : ι → Λ) :
    seifert_pairing_value (seifert_basis_change U V) x y =
      seifert_pairing_value V ((inverse_transpose_laurent U).mulVec x)
        ((inverse_transpose_laurent U).mulVec y) := by
  rw [pairing_value_formula, pairing_value_formula, seifert_basis_change_pairing_matrix U V hV,
    fraction_pullback, conjugate_fraction_pullback]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]

/-- Changing an integral basis preserves the same value in the actual fraction quotient. -/
theorem seifert_basis_change_preserves_pairing {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : GL ι ℤ) (V : Matrix ι ι ℤ) (hV : (V - V.transpose).det = 1)
    (x y : matrix_column_relation_quotient (seifert_laurent_matrix (seifert_basis_change U V))) :
    seifert_blanchfield_pairing (seifert_basis_change U V)
        (seifert_basis_change_intersection_det U V hV) x y =
      seifert_blanchfield_pairing V hV (seifert_basis_change_equiv U V x)
        (seifert_basis_change_equiv U V y) := by
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [seifert_blanchfield_pairing_apply_mk, seifert_basis_change_equiv_apply_mk,
    seifert_basis_change_equiv_apply_mk, seifert_blanchfield_pairing_apply_mk,
    seifert_basis_change_pairing_value U V hV]

end

end MathLibrary.Topology
