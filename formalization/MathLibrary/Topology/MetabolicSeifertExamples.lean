import MathLibrary.Topology.MetabolicSeifertLagrangian

/-!
# Two metabolic Seifert computations

The first example splits the integral coordinates and evaluates the reciprocal norm.
The second example computes the actual cyclic end modules and inverse entries of the
metabolic presentation with upper and lower coefficients 2 and 1.
-/

namespace MathLibrary.Topology

noncomputable section

open scoped Matrix

local notation "Λ" => LaurentPolynomial ℤ
local notation "t" => (LaurentPolynomial.T 1 : Λ)
local notation "tInv" => (LaurentPolynomial.T (-1) : Λ)
local notation "K" => FractionRing Λ
local notation "embed" => (algebraMap Λ K)

private abbrev one_block {R : Type*} (a : R) : Matrix (Fin 1) (Fin 1) R :=
  fun _ _ => a

private def split_integer_coordinates : (ℤ × ℤ) ≃ₗ[ℤ] (Fin 1 ⊕ Fin 1 → ℤ) :=
  ((LinearEquiv.funUnique (Fin 1) ℤ ℤ).symm.prodCongr (LinearEquiv.funUnique (Fin 1) ℤ ℤ).symm).trans
    (LinearEquiv.sumArrowLequivProdArrow (Fin 1) (Fin 1) ℤ ℤ).symm

private theorem split_integer_coordinates_apply (a b : ℤ) :
    split_integer_coordinates (a, b) = Sum.elim (fun _ => a) (fun _ => b) := by
  funext i
  cases i <;> rfl

/-- The first integral coordinate line of the genus-one example. -/
def genus_one_seifert_first_line : Submodule ℤ (Fin 1 ⊕ Fin 1 → ℤ) :=
  (LinearMap.range (LinearMap.inl ℤ ℤ ℤ)).map split_integer_coordinates.toLinearMap

/-- The complementary integral coordinate line. -/
def genus_one_seifert_second_line : Submodule ℤ (Fin 1 ⊕ Fin 1 → ℤ) :=
  (LinearMap.range (LinearMap.inr ℤ ℤ ℤ)).map split_integer_coordinates.toLinearMap

theorem genus_one_seifert_first_line_span : genus_one_seifert_first_line =
    Submodule.span ℤ {Pi.single (Sum.inl (0 : Fin 1) : Fin 1 ⊕ Fin 1) (1 : ℤ)} := by
  ext u
  have scalar (a : ℤ) : split_integer_coordinates (a, 0) =
      a • Pi.single (Sum.inl (0 : Fin 1) : Fin 1 ⊕ Fin 1) (1 : ℤ) := by
    rw [split_integer_coordinates_apply]
    funext i
    cases i with
    | inl i =>
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      simp
    | inr i => simp
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨a, (scalar a).symm⟩
  · rintro ⟨a, rfl⟩
    exact ⟨(a, 0), ⟨a, rfl⟩, scalar a⟩

theorem genus_one_seifert_coordinate_lines_complementary :
    IsCompl genus_one_seifert_first_line genus_one_seifert_second_line :=
  (Submodule.orderIsoMapComap split_integer_coordinates).isCompl_iff.mp LinearMap.isCompl_range_inl_inr

/-- The integral matrix of exercise 40.1 in its two one-dimensional blocks. -/
def genus_one_metabolic_seifert_matrix (p q r : ℤ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℤ :=
  metabolic_seifert_matrix (one_block p) (one_block q) (one_block r)

/-- The bilinear form is zero on the entire first integral coordinate line. -/
theorem genus_one_seifert_first_line_isotropic (p q r : ℤ) (x y : Fin 1 ⊕ Fin 1 → ℤ)
    (hx : x ∈ genus_one_seifert_first_line) (hy : y ∈ genus_one_seifert_first_line) :
    x ⬝ᵥ (genus_one_metabolic_seifert_matrix p q r).mulVec y = 0 := by
  obtain ⟨_, ⟨a, rfl⟩, rfl⟩ := hx
  obtain ⟨_, ⟨b, rfl⟩, rfl⟩ := hy
  change split_integer_coordinates (a, 0) ⬝ᵥ
    (genus_one_metabolic_seifert_matrix p q r).mulVec (split_integer_coordinates (b, 0)) = 0
  rw [split_integer_coordinates_apply, split_integer_coordinates_apply,
    genus_one_metabolic_seifert_matrix, metabolic_seifert_matrix, Matrix.fromBlocks_mulVec]
  simp [dotProduct, Fintype.sum_sum_type, Matrix.mulVec]

/-- The intersection determinant is one under the hypothesis p − q = ±1. -/
theorem genus_one_seifert_intersection_det (p q r : ℤ) (h : p - q = 1 ∨ p - q = -1) :
    (genus_one_metabolic_seifert_matrix p q r - (genus_one_metabolic_seifert_matrix p q r).transpose).det = 1 := by
  rw [genus_one_metabolic_seifert_matrix, metabolic_seifert_intersection_det, Matrix.det_fin_one]
  change (p - q) ^ 2 = 1
  obtain hp | hp := h <;> norm_num [hp]

private theorem genus_one_factor (p q : ℤ) :
    Polynomial.toLaurent (metabolic_seifert_norm_factor (one_block p) (one_block q)) =
      LaurentPolynomial.C p - t * LaurentPolynomial.C q := by
  rw [metabolic_seifert_norm_factor_toLaurent, Matrix.det_fin_one]
  rfl

/-- The explicitly expanded normalized norm of the genus-one matrix. -/
theorem genus_one_seifert_normalized_norm (p q r : ℤ) :
    seifert_normalized_laurent_det (genus_one_metabolic_seifert_matrix p q r) =
      LaurentPolynomial.C (p ^ 2 + q ^ 2) - LaurentPolynomial.C (p * q) * (t + tInv) := by
  rw [genus_one_metabolic_seifert_matrix, metabolic_seifert_normalized_norm, genus_one_factor,
    map_sub, map_mul, LaurentPolynomial.invert_C, LaurentPolynomial.invert_C, LaurentPolynomial.invert_T,
    map_add, map_pow, map_pow, map_mul]
  have product : t * tInv = 1 := by
    rw [← LaurentPolynomial.T_add]
    norm_num [LaurentPolynomial.T_zero]
  calc
    _ = LaurentPolynomial.C p ^ 2 + LaurentPolynomial.C q ^ 2 * (t * tInv) -
        LaurentPolynomial.C p * LaurentPolynomial.C q * (t + tInv) := by ring
    _ = _ := by rw [product, mul_one]

/-- Its negative-one evaluation is the integer square of p + q. -/
theorem genus_one_seifert_normalized_minus_one (p q r : ℤ) :
    seifert_laurent_at_minus_one (seifert_normalized_laurent_det (genus_one_metabolic_seifert_matrix p q r)) =
      (p + q) ^ 2 := by
  have h := metabolic_seifert_norm_factor_eval (one_block p) (one_block q) (-1 : ℤˣ)
  simp only [Units.coe_neg_one, Matrix.det_fin_one, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.transpose_apply, one_block] at h
  have value : (metabolic_seifert_norm_factor (one_block p) (one_block q)).eval (-1) = p + q := by
    rw [h]
    simp
  rw [genus_one_metabolic_seifert_matrix, metabolic_seifert_normalized_minus_one, value]

/-- The last diagonal entry has no effect on the normalized polynomial. -/
theorem genus_one_seifert_norm_independent_of_diagonal (p q r s : ℤ) :
    seifert_normalized_laurent_det (genus_one_metabolic_seifert_matrix p q r) =
      seifert_normalized_laurent_det (genus_one_metabolic_seifert_matrix p q s) := by
  rw [genus_one_seifert_normalized_norm, genus_one_seifert_normalized_norm]

local notation "evalOne" => LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)

/-- Under p − q = ±1 the normalized determinant at one is one. -/
theorem genus_one_seifert_normalized_one (p q r : ℤ) (h : p - q = 1 ∨ p - q = -1) :
    evalOne (seifert_normalized_laurent_det (genus_one_metabolic_seifert_matrix p q r)) = 1 := by
  rw [seifert_normalized_laurent_det, map_mul, seifert_laurent_det_eval_one,
    genus_one_seifert_intersection_det p q r h, LaurentPolynomial.eval₂_T]
  simp

/-- The square at minus one is the square of the odd integer p + q. -/
theorem genus_one_seifert_minus_one_odd_square (p q r : ℤ) (h : p - q = 1 ∨ p - q = -1) :
    Odd (p + q) ∧
      seifert_laurent_at_minus_one (seifert_normalized_laurent_det (genus_one_metabolic_seifert_matrix p q r)) =
        (p + q) ^ 2 := by
  refine ⟨?_, genus_one_seifert_normalized_minus_one p q r⟩
  obtain hp | hp := h
  · exact ⟨q, by omega⟩
  · exact ⟨q - 1, by omega⟩

private def singleton_coordinate {R : Type*} [CommRing R] : (Fin 1 → R) ≃ₗ[R] R :=
  LinearEquiv.funUnique (Fin 1) R R

private theorem singleton_mulVec {R : Type*} [CommRing R]
    (A : Matrix (Fin 1) (Fin 1) R) (v : Fin 1 → R) : A.mulVec v 0 = A 0 0 * v 0 := by
  simp [Matrix.mulVec, dotProduct]

/-- The actual column quotient of a one-by-one matrix is the principal cyclic quotient. -/
def one_coordinate_column_quotient_equiv {R : Type*} [CommRing R] (A : Matrix (Fin 1) (Fin 1) R) :
    matrix_column_relation_quotient A ≃ₗ[R] R ⧸ Ideal.span {A 0 0} := by
  apply Submodule.Quotient.equiv _ _ singleton_coordinate
  ext y
  rw [Submodule.mem_map, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨v 0, by change (Matrix.toLin' A v) 0 = _; rw [Matrix.toLin'_apply, singleton_mulVec]⟩
  · rintro ⟨a, rfl⟩
    refine ⟨A.mulVec (fun _ => a), ⟨(fun _ => a), rfl⟩, ?_⟩
    change (A.mulVec (fun _ => a)) 0 = A 0 0 * a
    exact singleton_mulVec A (fun _ => a)

@[simp]
theorem one_coordinate_column_quotient_equiv_mk {R : Type*} [CommRing R]
    (A : Matrix (Fin 1) (Fin 1) R) (v : Fin 1 → R) :
    one_coordinate_column_quotient_equiv A (Submodule.Quotient.mk v) = Ideal.Quotient.mk _ (v 0) := rfl

private abbrev P := (one_block (2 : ℤ))
private abbrev Q := (one_block (1 : ℤ))
private abbrev S := (one_block (3 : ℤ))
private abbrev V := genus_one_metabolic_seifert_matrix 2 1 3

private theorem example_intersection : (V - (V).transpose).det = 1 :=
  genus_one_seifert_intersection_det 2 1 3 (Or.inl (by norm_num))

/-- The three exact Laurent coefficients in the matrix of exercise 40.2. -/
theorem metabolic_genus_one_example_blocks :
    metabolic_seifert_F P Q 0 0 = 2 - t ∧
      metabolic_seifert_G P Q 0 0 = 1 - 2 * t ∧ seifert_laurent_matrix S 0 0 = 3 * (1 - t) := by
  constructor
  · simp [metabolic_seifert_F, Matrix.smul_apply, smul_eq_mul]
  · constructor
    · simp [metabolic_seifert_G, Matrix.smul_apply, smul_eq_mul]
    · simp [seifert_laurent_matrix, Matrix.smul_apply, smul_eq_mul]
      ring

/-- The lower end in exercise 40.2 has the actual principal relation 1 − 2t. -/
def metabolic_genus_one_example_lower_cyclic :
    matrix_column_relation_quotient (metabolic_seifert_G P Q) ≃ₗ[Λ] Λ ⧸ Ideal.span {1 - 2 * t} := by
  refine (one_coordinate_column_quotient_equiv (metabolic_seifert_G P Q)).trans
    (Submodule.quotEquivOfEq _ _ ?_)
  change Ideal.span {metabolic_seifert_G P Q 0 0} = Ideal.span {1 - 2 * t}
  rw [metabolic_genus_one_example_blocks.2.1]

/-- The upper end in exercise 40.2 has the actual principal relation 2 − t. -/
def metabolic_genus_one_example_upper_cyclic :
    matrix_column_relation_quotient (metabolic_seifert_F P Q) ≃ₗ[Λ] Λ ⧸ Ideal.span {2 - t} := by
  refine (one_coordinate_column_quotient_equiv (metabolic_seifert_F P Q)).trans
    (Submodule.quotEquivOfEq _ _ ?_)
  change Ideal.span {metabolic_seifert_F P Q 0 0} = Ideal.span {2 - t}
  rw [metabolic_genus_one_example_blocks.1]

/-- In the actual upper cyclic quotient, t − 1 is equal to one. -/
theorem metabolic_genus_one_example_t_sub_one :
    Ideal.Quotient.mk (Ideal.span {(2 - t : Λ)}) (t - 1) = 1 := by
  apply sub_eq_zero.mp
  rw [← map_one (Ideal.Quotient.mk (Ideal.span {(2 - t : Λ)})), ← map_sub, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton]
  refine ⟨-1, ?_⟩
  ring

private theorem singleton_inverse_entry (A : Matrix (Fin 1) (Fin 1) K) (h : IsUnit A.det) :
    A⁻¹ 0 0 = (A 0 0)⁻¹ := by
  have product := congrFun (congrFun (Matrix.mul_nonsing_inv A h) 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply, if_true] at product
  have hn : A 0 0 ≠ 0 := by simpa only [Matrix.det_fin_one] using h.ne_zero
  apply (mul_eq_one_iff_eq_inv₀ hn).mp
  rwa [mul_comm]

/-- The lower two entries of the inverse in the actual fraction field. -/
theorem metabolic_genus_one_example_inverse_entries :
    (seifert_fraction_matrix V)⁻¹ (Sum.inr 0) (Sum.inr 0) = 0 ∧
      (seifert_fraction_matrix V)⁻¹ (Sum.inr 0) (Sum.inl 0) = (embed (2 - t))⁻¹ := by
  change (seifert_fraction_matrix (metabolic_seifert_matrix P Q S))⁻¹ (Sum.inr 0) (Sum.inr 0) = 0 ∧
    (seifert_fraction_matrix (metabolic_seifert_matrix P Q S))⁻¹ (Sum.inr 0) (Sum.inl 0) = _
  rw [metabolic_seifert_fraction_inverse P Q S example_intersection]
  constructor
  · rfl
  · change ((embed).mapMatrix (metabolic_seifert_F P Q))⁻¹ 0 0 = _
    rw [singleton_inverse_entry _ (metabolic_seifert_fraction_block_det_units P Q S example_intersection).1]
    change (embed (metabolic_seifert_F P Q 0 0))⁻¹ = _
    rw [metabolic_genus_one_example_blocks.1]

/-- Multiplication by t − 1 in the actual upper column quotient is the identity. -/
theorem metabolic_genus_one_example_upper_t_sub_one (x : matrix_column_relation_quotient (metabolic_seifert_F P Q)) :
    (t - 1) • x = x := by
  let e := metabolic_genus_one_example_upper_cyclic
  apply e.injective
  rw [map_smul]
  change Ideal.Quotient.mk (Ideal.span {(2 - t : Λ)}) (t - 1) * e x = e x
  rw [metabolic_genus_one_example_t_sub_one, one_mul]

/-- The actual pairing with the lower generator is the class of (t − 1)x/(2 − t). -/
theorem metabolic_genus_one_example_lower_pairing (w : Fin 1 ⊕ Fin 1 → Λ) :
    seifert_blanchfield_pairing V example_intersection
      (metabolic_seifert_lower_map P Q S (Submodule.Quotient.mk (fun _ : Fin 1 => 1))) (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk (embed (t - 1) * embed (w (Sum.inl 0)) / embed (2 - t)) := by
  change seifert_blanchfield_pairing (metabolic_seifert_matrix P Q S) example_intersection _ _ = _
  rw [metabolic_seifert_lower_map_mk]
  change (Submodule.Quotient.mk (seifert_pairing_value (metabolic_seifert_matrix P Q S)
    (Sum.elim (0 : Fin 1 → Λ) (fun _ : Fin 1 => 1)) w) : seifert_fraction_value_quotient) = _
  rw [metabolic_seifert_lower_pairing_value P Q S example_intersection]
  have conjugate : seifert_fraction_involution ∘ embed ∘ (fun _ : Fin 1 => (1 : Λ)) =
      (fun _ : Fin 1 => (1 : K)) := by
    funext i
    simp
  rw [conjugate]
  congr 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul,
    Function.comp_apply, one_mul]
  rw [singleton_inverse_entry _ (metabolic_seifert_fraction_block_det_units P Q S example_intersection).1]
  change (embed t - 1) * ((embed (metabolic_seifert_F P Q 0 0))⁻¹ * embed (w (Sum.inl 0))) = _
  simp only [metabolic_genus_one_example_blocks.1, map_sub, map_one, div_eq_mul_inv]
  ring

/-- The short exact sequence and self-orthogonal submodule for the concrete form. -/
theorem metabolic_genus_one_example_exact_and_orthogonal :
    (Function.Injective (metabolic_seifert_lower_map P Q S) ∧
      LinearMap.range (metabolic_seifert_lower_map P Q S) = LinearMap.ker (metabolic_seifert_upper_map P Q S) ∧
      Function.Surjective (metabolic_seifert_upper_map P Q S)) ∧
    metabolic_seifert_last_columns P Q S = metabolic_seifert_orthogonal_complement P Q S example_intersection :=
  ⟨metabolic_seifert_short_exact P Q S example_intersection,
    metabolic_seifert_last_columns_eq_orthogonal P Q S example_intersection⟩

end

end MathLibrary.Topology
