import MathLibrary.Topology.SeifertPairing

/-!
# Perfectness of the integral Laurent Seifert pairing

The proof uses the scalar inverse on the relation quotient and keeps the
fraction-field linear representatives separate from their Laurent classes.
-/

namespace MathLibrary.Topology

noncomputable section

open scoped Matrix

local notation "Λ" => LaurentPolynomial ℤ
local notation "K" => FractionRing Λ
local notation "embed" => (algebraMap Λ K)
local notation "t" => (LaurentPolynomial.T 1 : Λ)
private def laurent_conjugation_hom : Λ →+* Λ :=
  (LaurentPolynomial.invert (R := ℤ)).toRingEquiv

local notation "ω" => laurent_conjugation_hom

local instance laurentConjugationInvPair : RingHomInvPair ω ω :=
  ⟨RingHom.ext LaurentPolynomial.involutive_invert,
    RingHom.ext LaurentPolynomial.involutive_invert⟩

private abbrev seifert_column_module {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) :=
  matrix_column_relation_quotient (seifert_laurent_matrix V)

private def lift_vector {ι : Type*} (v : ι → Λ) : ι → K := embed ∘ v

private def lift_conj_vector {ι : Type*} (v : ι → Λ) : ι → K :=
  fun i => embed (LaurentPolynomial.invert (v i))

private theorem pairing_value_formula {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (x y : ι → Λ) :
    seifert_pairing_value V x y = lift_conj_vector x ⬝ᵥ (seifert_pairing_matrix V).mulVec
      (lift_vector y) := by
  unfold seifert_pairing_value
  congr 1
  funext i
  exact seifert_fraction_involution_embed (x i)

private theorem lift_vector_mulVec {ι : Type*} [Fintype ι] (V : Matrix ι ι ℤ) (v : ι → Λ) :
    lift_vector ((seifert_laurent_matrix V).mulVec v) =
      (seifert_fraction_matrix V).mulVec (lift_vector v) := by
  funext i
  exact (embed).map_mulVec _ _ _

private theorem fraction_relation_mul_pairing {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (hV : (V - V.transpose).det = 1) :
    seifert_fraction_matrix V * seifert_pairing_matrix V =
      (embed t - 1) • (1 : Matrix ι ι K) := by
  rw [seifert_pairing_matrix, Matrix.mul_smul,
    Matrix.mul_nonsing_inv _ (seifert_fraction_matrix_det_unit V hV)]

private theorem lift_conj_coordinate {ι : Type*} [DecidableEq ι] (i : ι) :
    lift_conj_vector (Pi.single (M := fun _ : ι => Λ) i 1) = Pi.single i (1 : K) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [lift_conj_vector]
  · simp [lift_conj_vector, h]

/-- If the pairings against all left classes vanish, the right class is zero. -/
theorem seifert_blanchfield_right_regular {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (hV : (V - V.transpose).det = 1) (y : seifert_column_module V)
    (hy : ∀ x, seifert_blanchfield_pairing V hV x y = 0) : y = 0 := by
  classical
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  let b := (seifert_pairing_matrix V).mulVec (lift_vector v)
  have integral (i : ι) : ∃ a : Λ, embed a = b i := by
    have value := hy (Submodule.Quotient.mk (Pi.single i 1))
    rw [seifert_blanchfield_pairing_apply_mk, pairing_value_formula] at value
    change (Submodule.Quotient.mk (lift_conj_vector (Pi.single i 1) ⬝ᵥ b) :
      seifert_fraction_value_quotient) = 0 at value
    rw [lift_conj_coordinate, single_dotProduct, one_mul] at value
    exact (Submodule.Quotient.mk_eq_zero _).mp value
  choose w hw using integral
  have lifts : lift_vector w = b := funext hw
  have hrel : (seifert_laurent_matrix V).mulVec w = (t - 1) • v := by
    funext i
    apply IsFractionRing.injective Λ K
    have relation :
        lift_vector ((seifert_laurent_matrix V).mulVec w) =
          (embed t - 1) • lift_vector v := by
      rw [lift_vector_mulVec, lifts]
      dsimp only [b]
      rw [Matrix.mulVec_mulVec, fraction_relation_mul_pairing V hV, Matrix.smul_mulVec,
        Matrix.one_mulVec]
    have coord := congrFun relation i
    change embed ((seifert_laurent_matrix V).mulVec w i) =
      (embed t - 1) * embed (v i) at coord
    change embed ((seifert_laurent_matrix V).mulVec w i) = embed ((t - 1) * v i)
    rw [map_mul, map_sub, map_one]
    exact coord
  have kills : (t - 1) • (Submodule.Quotient.mk v : seifert_column_module V) = 0 := by
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact ⟨w, hrel⟩
  obtain ⟨_, _, col, _, column, _⟩ := seifert_t_sub_one_inverses V hV
  apply col.injective
  rw [(column _).1, kills, map_zero]

/-- The left radical vanishes by the Hermitian identity on the actual quotient. -/
theorem seifert_blanchfield_left_regular {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (hV : (V - V.transpose).det = 1) (x : seifert_column_module V)
    (hx : ∀ y, seifert_blanchfield_pairing V hV x y = 0) : x = 0 := by
  apply seifert_blanchfield_right_regular V hV
  intro y
  rw [seifert_blanchfield_pairing_hermitian V hV x y, hx]
  change (Submodule.Quotient.mk (seifert_fraction_involution (0 : K)) :
    seifert_fraction_value_quotient) = 0
  rw [map_zero, Submodule.Quotient.mk_zero]

private def seifert_dual_at {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (hV : (V - V.transpose).det = 1) (x : seifert_column_module V) :
    seifert_column_module V →ₗ[Λ] seifert_fraction_value_quotient where
  toFun := seifert_blanchfield_pairing V hV x
  map_add' := seifert_blanchfield_pairing_add_right V hV x
  map_smul' := fun a y => seifert_blanchfield_pairing_smul_right V hV a x y

/-- The pairing regarded as a conjugate-linear map to the actual module dual. -/
def seifert_blanchfield_dual_map {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (hV : (V - V.transpose).det = 1) :
    seifert_column_module V →ₛₗ[ω] (seifert_column_module V →ₗ[Λ] seifert_fraction_value_quotient) where
  toFun := seifert_dual_at V hV
  map_add' x z := LinearMap.ext fun y => seifert_blanchfield_pairing_add_left V hV x z y
  map_smul' a x := LinearMap.ext fun y => seifert_blanchfield_pairing_smul_left V hV a x y

theorem seifert_blanchfield_dual_injective {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (hV : (V - V.transpose).det = 1) :
    Function.Injective (seifert_blanchfield_dual_map V hV) := by
  intro x z equal
  apply sub_eq_zero.mp
  apply seifert_blanchfield_left_regular V hV
  intro y
  have hz : seifert_blanchfield_dual_map V hV (x - z) = 0 := by rw [map_sub, equal, sub_self]
  exact LinearMap.congr_fun hz y

private theorem lift_coordinate {ι : Type*} [DecidableEq ι] (i : ι) :
    lift_vector (Pi.single (M := fun _ : ι => Λ) i 1) = Pi.single i (1 : K) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [lift_vector]
  · simp [lift_vector, h]

private theorem lift_vector_add {ι : Type*} (x y : ι → Λ) :
    lift_vector (x + y) = lift_vector x + lift_vector y := by
  funext i
  exact map_add embed (x i) (y i)

private theorem lift_vector_smul {ι : Type*} (a : Λ) (v : ι → Λ) :
    lift_vector (a • v) = (embed a) • lift_vector v := by
  funext i
  exact map_mul embed a (v i)

private theorem lift_vector_dotProduct {ι : Type*} [Fintype ι] (x y : ι → Λ) :
    embed (x ⬝ᵥ y) = lift_vector x ⬝ᵥ lift_vector y :=
  RingHom.map_dotProduct embed x y

private def row_values {ι : Type*} [Fintype ι] (r : ι → K) :
    (ι → Λ) →ₗ[Λ] seifert_fraction_value_quotient where
  toFun v := Submodule.Quotient.mk (r ⬝ᵥ lift_vector v)
  map_add' x y := by
    simp only [lift_vector_add, dotProduct_add, Submodule.Quotient.mk_add]
  map_smul' a v := by
    change (Submodule.Quotient.mk (r ⬝ᵥ lift_vector (a • v)) : seifert_fraction_value_quotient) =
      a • Submodule.Quotient.mk (r ⬝ᵥ lift_vector v)
    rw [lift_vector_smul, dotProduct_smul, ← Submodule.Quotient.mk_smul,
      Algebra.smul_def a, smul_eq_mul]

/-- Lift the values of a quotient functional on the finite coordinate generators. -/
theorem seifert_dual_row_lift {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (ell : seifert_column_module V →ₗ[Λ] seifert_fraction_value_quotient) :
    ∃ r : ι → K, ∀ v : ι → Λ,
      ell (Submodule.Quotient.mk v) = Submodule.Quotient.mk (r ⬝ᵥ lift_vector v) := by
  classical
  have lift i := Submodule.Quotient.mk_surjective _ (ell (Submodule.Quotient.mk (Pi.single i 1)))
  choose r hr using lift
  use r
  let f := ell.comp (LinearMap.range (Matrix.toLin' (seifert_laurent_matrix V))).mkQ
  have equal : f = row_values r := by
    apply (Pi.basisFun Λ ι).ext
    intro i
    rw [Pi.basisFun_apply]
    change ell (Submodule.Quotient.mk (Pi.single i 1)) =
      Submodule.Quotient.mk (r ⬝ᵥ lift_vector (Pi.single i 1))
    rw [lift_coordinate, dotProduct_single, mul_one]
    exact (hr i).symm
  exact fun v => LinearMap.congr_fun equal v

/-- A lifted row times the relation matrix has integral Laurent coordinates. -/
theorem seifert_dual_row_relation_integral {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (ell : seifert_column_module V →ₗ[Λ] seifert_fraction_value_quotient)
    (r : ι → K) (hr : ∀ v : ι → Λ,
      ell (Submodule.Quotient.mk v) = Submodule.Quotient.mk (r ⬝ᵥ lift_vector v)) :
    ∃ a : ι → Λ, lift_vector a = r ᵥ* seifert_fraction_matrix V := by
  classical
  have integral (i : ι) : ∃ a : Λ, embed a = (r ᵥ* seifert_fraction_matrix V) i := by
    let e := Pi.single (M := fun _ : ι => Λ) i 1
    have zero : (Submodule.Quotient.mk ((seifert_laurent_matrix V).mulVec e) :
        seifert_column_module V) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨e, rfl⟩
    have value := (hr ((seifert_laurent_matrix V).mulVec e)).symm
    rw [zero, map_zero, lift_vector_mulVec, Matrix.dotProduct_mulVec] at value
    dsimp only [e] at value
    rw [lift_coordinate, dotProduct_single, mul_one] at value
    exact (Submodule.Quotient.mk_eq_zero _).mp value
  choose a ha using integral
  exact ⟨a, funext ha⟩

private theorem lift_row_adjugate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (a : ι → Λ) :
    lift_vector (a ᵥ* (seifert_laurent_matrix V).adjugate) =
      lift_vector a ᵥ* (seifert_fraction_matrix V).adjugate := by
  have adjugate : ((seifert_laurent_matrix V).adjugate).map embed =
      (seifert_fraction_matrix V).adjugate :=
    RingHom.map_adjugate embed (seifert_laurent_matrix V)
  funext i
  change embed ((a ᵥ* (seifert_laurent_matrix V).adjugate) i) = _
  rw [RingHom.map_vecMul, adjugate]
  rfl

private theorem det_smul_inverse_adjugate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Matrix ι ι K) (hunit : IsUnit F.det) : F.det • F⁻¹ = F.adjugate := by
  rw [Matrix.nonsing_inv_apply _ hunit, smul_smul, hunit.mul_val_inv, one_smul]

/-- Each linear functional on the relation module is represented by a pairing class. -/
theorem seifert_blanchfield_dual_surjective {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (hV : (V - V.transpose).det = 1) :
    Function.Surjective (seifert_blanchfield_dual_map V hV) := by
  classical
  intro ell
  obtain ⟨r, hr⟩ := seifert_dual_row_lift V ell
  obtain ⟨a, ha⟩ := seifert_dual_row_relation_integral V ell r hr
  let M := seifert_laurent_matrix V
  let F := seifert_fraction_matrix V
  have hunit : IsUnit F.det := seifert_fraction_matrix_det_unit V hV
  have hdet : F.det = embed M.det := by
    change ((embed).mapMatrix M).det = embed M.det
    exact (RingHom.map_det embed M).symm
  have eval : LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ) M.det = 1 :=
    (seifert_laurent_det_eval_one V).trans hV
  obtain ⟨h, hh⟩ := laurent_factor_of_eval_one eval
  have r_eq : r = lift_vector a ᵥ* F⁻¹ := by
    rw [ha, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hunit, Matrix.vecMul_one]
  have coefficient : (embed (-h)) * (embed t - 1) = 1 - F.det := by
    have fraction_det : F.det = 1 + (embed t - 1) * embed h := by
      rw [hdet, hh, map_add, map_one, map_mul, map_sub, map_one]
    rw [fraction_det, map_neg]
    ring
  let x : ι → Λ := fun i => LaurentPolynomial.invert ((-h) * a i)
  have conj_x : lift_conj_vector x = (embed (-h)) • lift_vector a := by
    funext i
    change embed (LaurentPolynomial.invert (LaurentPolynomial.invert ((-h) * a i))) =
      embed (-h) * embed (a i)
    rw [LaurentPolynomial.involutive_invert, map_mul]
  have x_row : lift_conj_vector x ᵥ* seifert_pairing_matrix V = (1 - F.det) • r := by
    rw [conj_x, seifert_pairing_matrix, Matrix.smul_vecMul, Matrix.vecMul_smul]
    change (embed (-h)) • ((embed t - 1) • (lift_vector a ᵥ* F⁻¹)) = _
    rw [smul_smul, coefficient, ← r_eq]
  let integral : ι → Λ := a ᵥ* M.adjugate
  have integral_row : lift_vector integral = F.det • r := by
    rw [r_eq, ← Matrix.vecMul_smul, det_smul_inverse_adjugate _ hunit]
    exact lift_row_adjugate V a
  have split : r = (lift_conj_vector x ᵥ* seifert_pairing_matrix V) + lift_vector integral := by
    rw [x_row, integral_row, ← add_smul, sub_add_cancel, one_smul]
  refine ⟨Submodule.Quotient.mk x, ?_⟩
  apply LinearMap.ext
  intro y
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  change seifert_blanchfield_pairing V hV (Submodule.Quotient.mk x) (Submodule.Quotient.mk v) =
    ell (Submodule.Quotient.mk v)
  rw [seifert_blanchfield_pairing_apply_mk, pairing_value_formula, Matrix.dotProduct_mulVec,
    hr v, split, add_dotProduct, ← lift_vector_dotProduct, Submodule.Quotient.mk_add]
  have negligible :
      (Submodule.Quotient.mk (embed (integral ⬝ᵥ v)) : seifert_fraction_value_quotient) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨integral ⬝ᵥ v, rfl⟩
  rw [negligible, add_zero]

/-- The actual conjugate-linear map furnished by the pairing is a bijection. -/
theorem seifert_blanchfield_perfect {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (hV : (V - V.transpose).det = 1) :
    Function.Bijective (seifert_blanchfield_dual_map V hV) :=
  ⟨seifert_blanchfield_dual_injective V hV, seifert_blanchfield_dual_surjective V hV⟩

/-- Perfectness as a conjugate-linear equivalence onto the actual Laurent module dual. -/
def seifert_blanchfield_dual_equiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (hV : (V - V.transpose).det = 1) :
    seifert_column_module V ≃ₛₗ[ω] (seifert_column_module V →ₗ[Λ] seifert_fraction_value_quotient) :=
  LinearEquiv.ofBijective (seifert_blanchfield_dual_map V hV) (seifert_blanchfield_perfect V hV)

theorem seifert_blanchfield_dual_equiv_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (hV : (V - V.transpose).det = 1) (x y : seifert_column_module V) :
    seifert_blanchfield_dual_equiv V hV x y = seifert_blanchfield_pairing V hV x y := rfl

end

end MathLibrary.Topology
