import MathLibrary.Topology.SeifertModuleUnits
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The fraction-field matrix of the Seifert pairing

The Laurent involution extends to the fraction field. The adjoint convention
is conjugate transpose, and vectors are columns.
-/

namespace MathLibrary.Topology

noncomputable section

open scoped Matrix

local notation "Λ" => LaurentPolynomial ℤ
local notation "K" => FractionRing Λ
local notation "embed" => (algebraMap Λ K)
local notation "t" => (LaurentPolynomial.T 1 : Λ)
local notation "tInv" => (LaurentPolynomial.T (-1) : Λ)
local notation "τ" => embed t
local notation "τInv" => embed tInv

/-- The fraction-field extension of the Laurent involution sending t to t inverse. -/
def seifert_fraction_involution : K ≃+* K :=
  IsFractionRing.ringEquivOfRingEquiv (LaurentPolynomial.invert (R := ℤ)).toRingEquiv

theorem seifert_fraction_involution_embed (p : Λ) :
    seifert_fraction_involution (embed p) = embed (LaurentPolynomial.invert p) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _

theorem seifert_fraction_involutive : Function.Involutive seifert_fraction_involution := by
  have same_inverse : seifert_fraction_involution.symm = seifert_fraction_involution := by
    unfold seifert_fraction_involution
    rw [IsFractionRing.ringEquivOfRingEquiv_symm]
    rfl
  intro a
  simpa only [same_inverse] using seifert_fraction_involution.symm_apply_apply a

local instance laurentSeifertStar : StarRing Λ where
  star := LaurentPolynomial.invert
  star_involutive := LaurentPolynomial.involutive_invert
  star_mul a b := (map_mul LaurentPolynomial.invert a b).trans (mul_comm _ _)
  star_add := map_add LaurentPolynomial.invert

local instance fractionSeifertStar : StarRing K where
  star := seifert_fraction_involution
  star_involutive := seifert_fraction_involutive
  star_mul a b := (map_mul seifert_fraction_involution a b).trans (mul_comm _ _)
  star_add := map_add seifert_fraction_involution

private theorem t_inv_mul_t : tInv * t = 1 := by
  rw [← LaurentPolynomial.T_add]
  norm_num [LaurentPolynomial.T_zero]

private theorem tau_inv_mul_tau : τInv * τ = (1 : K) := by
  rw [← map_mul, t_inv_mul_t, map_one]

private theorem star_tau : star τ = τInv := by
  change seifert_fraction_involution τ = τInv
  rw [seifert_fraction_involution_embed, LaurentPolynomial.invert_T]

theorem seifert_laurent_matrix_adjoint {ι : Type*} (V : Matrix ι ι ℤ) :
    (seifert_laurent_matrix V)ᴴ = (-tInv) • seifert_laurent_matrix V := by
  funext i j
  change LaurentPolynomial.invert (seifert_laurent_matrix V j i) = _
  simp only [seifert_laurent_matrix, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.map_apply, Matrix.transpose_apply, map_sub, map_mul, LaurentPolynomial.invert_C,
    LaurentPolynomial.invert_T]
  change LaurentPolynomial.C (V j i) - tInv * LaurentPolynomial.C (V i j) =
    -tInv * (LaurentPolynomial.C (V i j) - t * LaurentPolynomial.C (V j i))
  calc
    _ = -tInv * (LaurentPolynomial.C (V i j) - t * LaurentPolynomial.C (V j i)) +
        (1 - tInv * t) * LaurentPolynomial.C (V j i) := by ring
    _ = _ := by rw [t_inv_mul_t, sub_self, zero_mul, add_zero]

/-- The Laurent relation matrix viewed over its actual fraction field. -/
def seifert_fraction_matrix {ι : Type*} (V : Matrix ι ι ℤ) : Matrix ι ι K :=
  (seifert_laurent_matrix V).map embed

theorem seifert_fraction_matrix_adjoint {ι : Type*} (V : Matrix ι ι ℤ) :
    (seifert_fraction_matrix V)ᴴ = (-τInv) • seifert_fraction_matrix V := by
  funext i j
  change seifert_fraction_involution (embed (seifert_laurent_matrix V j i)) = _
  rw [seifert_fraction_involution_embed]
  have h := congrFun (congrFun (seifert_laurent_matrix_adjoint V) i) j
  change LaurentPolynomial.invert (seifert_laurent_matrix V j i) =
    (-tInv) * seifert_laurent_matrix V i j at h
  rw [h, map_mul, map_neg]
  rfl

theorem seifert_fraction_matrix_det_unit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (hV : (V - V.transpose).det = 1) :
    IsUnit (seifert_fraction_matrix V).det := by
  apply isUnit_iff_ne_zero.mpr
  change ((embed).mapMatrix (seifert_laurent_matrix V)).det ≠ 0
  rw [← RingHom.map_det]
  intro h
  apply seifert_laurent_det_ne_zero V hV
  apply IsFractionRing.injective Λ K
  simpa only [map_zero] using h

/-- The matrix (t minus one) times the inverse relation matrix over the fraction field. -/
def seifert_pairing_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) : Matrix ι ι K :=
  (τ - 1) • (seifert_fraction_matrix V)⁻¹

private def minus_tau_inv_unit : Kˣ :=
  Units.mkOfMulEqOne (-τInv) (-τ) (by rw [neg_mul_neg, tau_inv_mul_tau])

private theorem star_tau_sub_one : star (τ - (1 : K)) = τInv - 1 := by
  rw [star_sub, star_tau, star_one]

private theorem tau_hermitian_scalar : (τInv - 1) * (-τ) = τ - (1 : K) := by
  rw [sub_mul, mul_neg, tau_inv_mul_tau, one_mul]
  ring

theorem seifert_pairing_matrix_hermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (hV : (V - V.transpose).det = 1) :
    (seifert_pairing_matrix V).IsHermitian := by
  have adjoint :
      (seifert_fraction_matrix V)ᴴ = minus_tau_inv_unit • seifert_fraction_matrix V :=
    seifert_fraction_matrix_adjoint V
  change (seifert_pairing_matrix V)ᴴ = seifert_pairing_matrix V
  rw [seifert_pairing_matrix, Matrix.conjTranspose_smul, Matrix.conjTranspose_nonsing_inv,
    adjoint, Matrix.inv_smul' (seifert_fraction_matrix V) minus_tau_inv_unit
      (seifert_fraction_matrix_det_unit V hV), star_tau_sub_one]
  change (τInv - 1) • ((-τ) • (seifert_fraction_matrix V)⁻¹) =
    (τ - 1) • (seifert_fraction_matrix V)⁻¹
  rw [smul_smul, tau_hermitian_scalar]

theorem seifert_pairing_matrix_mul_relation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (hV : (V - V.transpose).det = 1) :
    seifert_pairing_matrix V * seifert_fraction_matrix V = (τ - 1) • (1 : Matrix ι ι K) := by
  rw [seifert_pairing_matrix, Matrix.smul_mul,
    Matrix.nonsing_inv_mul _ (seifert_fraction_matrix_det_unit V hV)]

theorem seifert_relation_adjoint_mul_pairing_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (hV : (V - V.transpose).det = 1) :
    (seifert_fraction_matrix V)ᴴ * seifert_pairing_matrix V =
      (τInv - 1) • (1 : Matrix ι ι K) := by
  have coefficient : -(τInv : K) * (τ - 1) = τInv - 1 := by
    rw [mul_sub, neg_mul, tau_inv_mul_tau, mul_one]
    ring
  rw [seifert_fraction_matrix_adjoint, seifert_pairing_matrix, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_nonsing_inv _ (seifert_fraction_matrix_det_unit V hV), smul_smul, coefficient]

private def fraction_vector {ι : Type*} (v : ι → Λ) : ι → K :=
  embed ∘ v

private theorem fraction_vector_add {ι : Type*} (v w : ι → Λ) :
    fraction_vector (v + w) = fraction_vector v + fraction_vector w := by
  funext i
  exact map_add embed (v i) (w i)

private theorem fraction_vector_star {ι : Type*} (v : ι → Λ) :
    star (fraction_vector v) = fraction_vector (star v) := by
  funext i
  exact seifert_fraction_involution_embed (v i)

private theorem fraction_vector_mulVec {ι : Type*} [Fintype ι] (V : Matrix ι ι ℤ) (w : ι → Λ) :
    fraction_vector ((seifert_laurent_matrix V).mulVec w) =
      (seifert_fraction_matrix V).mulVec (fraction_vector w) := by
  funext i
  exact (embed).map_mulVec (seifert_laurent_matrix V) w i

private theorem fraction_vector_dotProduct {ι : Type*} [Fintype ι] (v w : ι → Λ) :
    embed (v ⬝ᵥ w) = fraction_vector v ⬝ᵥ fraction_vector w :=
  RingHom.map_dotProduct embed v w

/-- The fraction-field expression on two chosen Laurent column representatives. -/
def seifert_pairing_value {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (x y : ι → Λ) : K :=
  star (fraction_vector x) ⬝ᵥ (seifert_pairing_matrix V).mulVec (fraction_vector y)

theorem seifert_pairing_value_add_right_relation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (hV : (V - V.transpose).det = 1) (x y w : ι → Λ) :
    seifert_pairing_value V x (y + (seifert_laurent_matrix V).mulVec w) =
      seifert_pairing_value V x y + embed ((t - 1) * (star x ⬝ᵥ w)) := by
  unfold seifert_pairing_value
  rw [fraction_vector_add, fraction_vector_mulVec, Matrix.mulVec_add, dotProduct_add]
  congr 1
  rw [Matrix.mulVec_mulVec, seifert_pairing_matrix_mul_relation V hV, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, fraction_vector_star, ← fraction_vector_dotProduct,
    smul_eq_mul, map_mul, map_sub, map_one]

theorem seifert_pairing_value_add_left_relation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (hV : (V - V.transpose).det = 1) (x y w : ι → Λ) :
    seifert_pairing_value V (x + (seifert_laurent_matrix V).mulVec w) y =
      seifert_pairing_value V x y + embed ((tInv - 1) * (star w ⬝ᵥ y)) := by
  unfold seifert_pairing_value
  rw [fraction_vector_add, fraction_vector_mulVec, star_add, add_dotProduct]
  congr 1
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    seifert_relation_adjoint_mul_pairing_matrix V hV, Matrix.vecMul_smul, Matrix.vecMul_one,
    smul_dotProduct, fraction_vector_star, ← fraction_vector_dotProduct, smul_eq_mul,
    map_mul, map_sub, map_one]

theorem seifert_pairing_value_hermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (hV : (V - V.transpose).det = 1) (x y : ι → Λ) :
    seifert_pairing_value V y x = seifert_fraction_involution (seifert_pairing_value V x y) := by
  change seifert_pairing_value V y x = star (seifert_pairing_value V x y)
  unfold seifert_pairing_value
  rw [Matrix.star_dotProduct, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    (seifert_pairing_matrix_hermitian V hV).eq]

/-- The fraction field modulo the integral Laurent submodule. -/
abbrev seifert_fraction_value_quotient :=
  K ⧸ LinearMap.range (Algebra.linearMap Λ K)

private theorem value_class_add_integral (a : K) (p : Λ) :
    (Submodule.Quotient.mk (a + embed p) : seifert_fraction_value_quotient) =
      Submodule.Quotient.mk a := by
  rw [Submodule.Quotient.mk_add]
  have zero : (Submodule.Quotient.mk (embed p) : seifert_fraction_value_quotient) = 0 :=
    (Submodule.Quotient.mk_eq_zero (LinearMap.range (Algebra.linearMap Λ K))).mpr ⟨p, rfl⟩
  rw [zero, add_zero]

/-- The two quotient variables are well-defined by the two Laurent relation identities. -/
def seifert_blanchfield_pairing {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (hV : (V - V.transpose).det = 1)
    (x y : matrix_column_relation_quotient (seifert_laurent_matrix V)) :
    seifert_fraction_value_quotient := by
  refine Quotient.liftOn₂ x y (fun a b => Submodule.Quotient.mk (seifert_pairing_value V a b)) ?_
  intro a b a' b' ha hb
  let P := LinearMap.range (Matrix.toLin' (seifert_laurent_matrix V))
  change P.quotientRel a a' at ha
  change P.quotientRel b b' at hb
  rw [P.quotientRel_def] at ha hb
  change (Submodule.Quotient.mk (seifert_pairing_value V a b) : seifert_fraction_value_quotient) =
    Submodule.Quotient.mk (seifert_pairing_value V a' b')
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  rw [Matrix.toLin'_apply] at hu hv
  have ax : a = a' + (seifert_laurent_matrix V).mulVec u := by
    rw [hu]
    abel
  have by_eq : b = b' + (seifert_laurent_matrix V).mulVec v := by
    rw [hv]
    abel
  rw [ax, by_eq, seifert_pairing_value_add_left_relation V hV, value_class_add_integral,
    seifert_pairing_value_add_right_relation V hV, value_class_add_integral]

theorem seifert_blanchfield_pairing_apply_mk {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (hV : (V - V.transpose).det = 1) (x y : ι → Λ) :
    seifert_blanchfield_pairing V hV (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (seifert_pairing_value V x y) := rfl

/-- The fraction involution respects the Laurent submodule in the quotient. -/
def seifert_value_quotient_conj : seifert_fraction_value_quotient → seifert_fraction_value_quotient :=
  Quotient.map' seifert_fraction_involution (by
    intro a b hab
    rw [Submodule.quotientRel_def] at hab ⊢
    obtain ⟨p, hp⟩ := hab
    change embed p = a - b at hp
    refine ⟨LaurentPolynomial.invert p, ?_⟩
    change embed (LaurentPolynomial.invert p) =
      seifert_fraction_involution a - seifert_fraction_involution b
    rw [← seifert_fraction_involution_embed, hp, map_sub])

theorem seifert_blanchfield_pairing_hermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (hV : (V - V.transpose).det = 1)
    (x y : matrix_column_relation_quotient (seifert_laurent_matrix V)) :
    seifert_blanchfield_pairing V hV y x =
      seifert_value_quotient_conj (seifert_blanchfield_pairing V hV x y) := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [seifert_blanchfield_pairing_apply_mk, seifert_blanchfield_pairing_apply_mk]
  change Submodule.Quotient.mk (seifert_pairing_value V b a) =
    (Submodule.Quotient.mk (seifert_fraction_involution (seifert_pairing_value V a b)) :
      seifert_fraction_value_quotient)
  rw [seifert_pairing_value_hermitian V hV]

theorem seifert_value_quotient_conj_involutive : Function.Involutive seifert_value_quotient_conj := by
  intro x
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change (Submodule.Quotient.mk (seifert_fraction_involution (seifert_fraction_involution a)) :
    seifert_fraction_value_quotient) = Submodule.Quotient.mk a
  rw [seifert_fraction_involutive a]

private theorem fraction_vector_smul {ι : Type*} (a : Λ) (v : ι → Λ) :
    fraction_vector (a • v) = (embed a) • fraction_vector v := by
  funext i
  exact map_mul embed a (v i)

private theorem pairing_value_add_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (x z y : ι → Λ) :
    seifert_pairing_value V (x + z) y = seifert_pairing_value V x y + seifert_pairing_value V z y := by
  simp only [seifert_pairing_value, fraction_vector_add, star_add, add_dotProduct]

private theorem pairing_value_add_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (x y z : ι → Λ) :
    seifert_pairing_value V x (y + z) = seifert_pairing_value V x y + seifert_pairing_value V x z := by
  simp only [seifert_pairing_value, fraction_vector_add, Matrix.mulVec_add, dotProduct_add]

private theorem pairing_value_smul_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (a : Λ) (x y : ι → Λ) :
    seifert_pairing_value V (a • x) y = LaurentPolynomial.invert a • seifert_pairing_value V x y := by
  unfold seifert_pairing_value
  rw [fraction_vector_smul, star_smul, smul_dotProduct]
  have coefficient : star (embed a) = embed (LaurentPolynomial.invert a) :=
    seifert_fraction_involution_embed a
  rw [coefficient, Algebra.smul_def (LaurentPolynomial.invert a), smul_eq_mul]

private theorem pairing_value_smul_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (a : Λ) (x y : ι → Λ) :
    seifert_pairing_value V x (a • y) = a • seifert_pairing_value V x y := by
  unfold seifert_pairing_value
  rw [fraction_vector_smul, Matrix.mulVec_smul, dotProduct_smul, Algebra.smul_def a, smul_eq_mul]

theorem seifert_blanchfield_pairing_add_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (hV : (V - V.transpose).det = 1)
    (x z y : matrix_column_relation_quotient (seifert_laurent_matrix V)) :
    seifert_blanchfield_pairing V hV (x + z) y =
      seifert_blanchfield_pairing V hV x y + seifert_blanchfield_pairing V hV z y := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  simp only [← Submodule.Quotient.mk_add,
    seifert_blanchfield_pairing_apply_mk, pairing_value_add_left]

theorem seifert_blanchfield_pairing_add_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (hV : (V - V.transpose).det = 1)
    (x y z : matrix_column_relation_quotient (seifert_laurent_matrix V)) :
    seifert_blanchfield_pairing V hV x (y + z) =
      seifert_blanchfield_pairing V hV x y + seifert_blanchfield_pairing V hV x z := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  simp only [← Submodule.Quotient.mk_add,
    seifert_blanchfield_pairing_apply_mk, pairing_value_add_right]

theorem seifert_blanchfield_pairing_smul_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (hV : (V - V.transpose).det = 1) (a : Λ)
    (x y : matrix_column_relation_quotient (seifert_laurent_matrix V)) :
    seifert_blanchfield_pairing V hV (a • x) y =
      LaurentPolynomial.invert a • seifert_blanchfield_pairing V hV x y := by
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  simp only [← Submodule.Quotient.mk_smul,
    seifert_blanchfield_pairing_apply_mk, pairing_value_smul_left]

theorem seifert_blanchfield_pairing_smul_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (hV : (V - V.transpose).det = 1) (a : Λ)
    (x y : matrix_column_relation_quotient (seifert_laurent_matrix V)) :
    seifert_blanchfield_pairing V hV x (a • y) =
      a • seifert_blanchfield_pairing V hV x y := by
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  simp only [← Submodule.Quotient.mk_smul,
    seifert_blanchfield_pairing_apply_mk, pairing_value_smul_right]

end

end MathLibrary.Topology
