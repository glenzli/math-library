import MathLibrary.Topology.SeifertPairing

/-!
# Concrete Seifert pairing calculations

The ordered trefoil entries are read in the fraction field and then in the
Laurent-value quotient. The elementary enlargement is inverted over the
integral Laurent ring itself.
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
local notation "D" => trefoil_seifert_relation
local notation "Δ" => embed D

theorem trefoil_seifert_intersection_det :
    (trefoil_seifert_matrix - trefoil_seifert_matrix.transpose).det = 1 := by
  have h := seifert_laurent_det_eval_one trefoil_seifert_matrix
  rw [trefoil_seifert_det] at h
  rw [← h]
  norm_num [trefoil_seifert_relation, LaurentPolynomial.eval₂_T, map_add, map_sub]

theorem trefoil_seifert_relation_invert :
    LaurentPolynomial.invert D = LaurentPolynomial.T (-2) * D := by
  simp only [trefoil_seifert_relation, map_add, map_sub, map_one, LaurentPolynomial.invert_T,
    mul_add, mul_sub, mul_one, ← LaurentPolynomial.T_add]
  norm_num [LaurentPolynomial.T_zero]
  ring

private theorem trefoil_fraction_det_formula : Δ = (τ - 1) ^ 2 + τ := by
  have t_squared : (LaurentPolynomial.T 2 : Λ) = t ^ 2 := by
    norm_num [LaurentPolynomial.T_pow]
  rw [trefoil_seifert_relation, t_squared, map_add, map_sub, map_one, map_pow]
  ring

private theorem trefoil_fraction_det_nonzero : Δ ≠ 0 := by
  intro zero
  apply seifert_laurent_det_ne_zero trefoil_seifert_matrix trefoil_seifert_intersection_det
  apply IsFractionRing.injective Λ K
  rw [trefoil_seifert_det, zero, map_zero]

theorem trefoil_seifert_fraction_matrix :
    seifert_fraction_matrix trefoil_seifert_matrix = !![τ - 1, 1; -τ, τ - 1] := by
  rw [seifert_fraction_matrix, trefoil_seifert_laurent_matrix]
  funext i j
  fin_cases i <;> fin_cases j <;> simp

theorem trefoil_seifert_fraction_inverse :
    (seifert_fraction_matrix trefoil_seifert_matrix)⁻¹ =
      Δ⁻¹ • (!![τ - 1, -1; τ, τ - 1] : Matrix (Fin 2) (Fin 2) K) := by
  apply Matrix.inv_eq_right_inv
  have product :
      seifert_fraction_matrix trefoil_seifert_matrix * (!![τ - 1, -1; τ, τ - 1] :
        Matrix (Fin 2) (Fin 2) K) = Δ • (1 : Matrix (Fin 2) (Fin 2) K) := by
    rw [trefoil_seifert_fraction_matrix, Matrix.mul_fin_two, Matrix.one_fin_two]
    funext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.smul_apply, smul_eq_mul, trefoil_fraction_det_formula] <;> ring
  rw [Matrix.mul_smul, product, smul_smul, inv_mul_cancel₀ trefoil_fraction_det_nonzero, one_smul]

theorem trefoil_seifert_pairing_matrix :
    seifert_pairing_matrix trefoil_seifert_matrix =
      ((τ - 1) / Δ) • (!![τ - 1, -1; τ, τ - 1] : Matrix (Fin 2) (Fin 2) K) := by
  rw [seifert_pairing_matrix, trefoil_seifert_fraction_inverse, smul_smul, div_eq_mul_inv]

private theorem embed_basis_column {ι : Type*} [DecidableEq ι] (i : ι) :
    (fun j => embed (Pi.single (M := fun _ : ι => Λ) i 1 j)) =
      Pi.single (M := fun _ : ι => K) i 1 := by
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [h]

private theorem conjugate_basis_column {ι : Type*} [DecidableEq ι] (i : ι) :
    (fun j => seifert_fraction_involution (embed (Pi.single (M := fun _ : ι => Λ) i 1 j))) =
      Pi.single (M := fun _ : ι => K) i 1 := by
  rw [show (fun j => seifert_fraction_involution (embed (Pi.single (M := fun _ : ι => Λ) i 1 j))) =
      seifert_fraction_involution ∘ (fun j => embed (Pi.single (M := fun _ : ι => Λ) i 1 j)) by rfl,
    embed_basis_column]
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [h]

/-- A pairing on coordinate classes reads the corresponding ordered matrix entry. -/
theorem seifert_pairing_value_coordinate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (i j : ι) :
    seifert_pairing_value V (Pi.single i 1) (Pi.single j 1) = seifert_pairing_matrix V i j := by
  unfold seifert_pairing_value
  change (fun k => seifert_fraction_involution (embed ((Pi.single (M := fun _ : ι => Λ) i 1) k))) ⬝ᵥ
    (seifert_pairing_matrix V).mulVec (fun k => embed ((Pi.single (M := fun _ : ι => Λ) j 1) k)) = _
  rw [conjugate_basis_column, embed_basis_column, Matrix.mulVec_single_one, single_dotProduct,
    one_mul, Matrix.col_apply]

theorem trefoil_pairing_value_coordinates :
    seifert_pairing_value trefoil_seifert_matrix (Pi.single 0 1) (Pi.single 1 1) = -(τ - 1) / Δ ∧
      seifert_pairing_value trefoil_seifert_matrix (Pi.single 1 1) (Pi.single 0 1) = τ * (τ - 1) / Δ := by
  rw [seifert_pairing_value_coordinate, seifert_pairing_value_coordinate, trefoil_seifert_pairing_matrix]
  constructor
  · change ((τ - 1) / Δ) * (-1) = -(τ - 1) / Δ
    ring
  · change ((τ - 1) / Δ) * τ = τ * (τ - 1) / Δ
    ring

theorem trefoil_pairing_fraction_hermitian :
    seifert_fraction_involution (-(τ - 1) / Δ) = τ * (τ - 1) / Δ := by
  rw [← trefoil_pairing_value_coordinates.1,
    ← seifert_pairing_value_hermitian trefoil_seifert_matrix trefoil_seifert_intersection_det,
    trefoil_pairing_value_coordinates.2]

private abbrev trefoil_column_class (i : Fin 2) :
    matrix_column_relation_quotient (seifert_laurent_matrix trefoil_seifert_matrix) :=
  Submodule.Quotient.mk (Pi.single i 1)

theorem trefoil_pairing_off_diagonal :
    seifert_blanchfield_pairing trefoil_seifert_matrix trefoil_seifert_intersection_det
        (trefoil_column_class 0) (trefoil_column_class 1) =
      Submodule.Quotient.mk (-(τ - 1) / Δ) ∧
    seifert_blanchfield_pairing trefoil_seifert_matrix trefoil_seifert_intersection_det
        (trefoil_column_class 1) (trefoil_column_class 0) =
      Submodule.Quotient.mk (τ * (τ - 1) / Δ) := by
  constructor <;> rw [seifert_blanchfield_pairing_apply_mk]
  · rw [trefoil_pairing_value_coordinates.1]
  · rw [trefoil_pairing_value_coordinates.2]

theorem trefoil_pairing_off_diagonal_hermitian :
    seifert_value_quotient_conj (Submodule.Quotient.mk (-(τ - 1) / Δ)) =
      Submodule.Quotient.mk (τ * (τ - 1) / Δ) := by
  rw [← trefoil_pairing_off_diagonal.1,
    ← seifert_blanchfield_pairing_hermitian trefoil_seifert_matrix trefoil_seifert_intersection_det,
    trefoil_pairing_off_diagonal.2]

/-- The enlargement with epsilon one of the zero-size matrix. -/
def seifert_zero_enlargement (c : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![c, 1; 0, 0]

theorem seifert_zero_enlargement_laurent_matrix (c : ℤ) :
    seifert_laurent_matrix (seifert_zero_enlargement c) =
      !![LaurentPolynomial.C c * (1 - t), 1; -t, 0] := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [seifert_laurent_matrix, seifert_zero_enlargement, Matrix.smul_apply, smul_eq_mul]
  all_goals ring

theorem seifert_zero_enlargement_det (c : ℤ) :
    (seifert_laurent_matrix (seifert_zero_enlargement c)).det = t := by
  rw [seifert_zero_enlargement_laurent_matrix, Matrix.det_fin_two_of]
  ring

theorem seifert_zero_enlargement_inverse (c : ℤ) :
    (seifert_laurent_matrix (seifert_zero_enlargement c))⁻¹ =
      !![0, -tInv; 1, LaurentPolynomial.C c * (1 - t) * tInv] := by
  apply Matrix.inv_eq_right_inv
  have cancel : t * tInv = 1 := by
    rw [← LaurentPolynomial.T_add]
    norm_num [LaurentPolynomial.T_zero]
  rw [seifert_zero_enlargement_laurent_matrix, Matrix.mul_fin_two, Matrix.one_fin_two]
  simp [cancel]

theorem seifert_zero_enlargement_intersection_det (c : ℤ) :
    (seifert_zero_enlargement c - (seifert_zero_enlargement c).transpose).det = 1 := by
  rw [← seifert_laurent_det_eval_one, seifert_zero_enlargement_det]
  simp [LaurentPolynomial.eval₂_T]

theorem seifert_zero_enlargement_module_zero (c : ℤ)
    (x : matrix_column_relation_quotient (seifert_laurent_matrix (seifert_zero_enlargement c))) :
    x = 0 := by
  let M := seifert_laurent_matrix (seifert_zero_enlargement c)
  have unit : IsUnit M.det := by
    rw [seifert_zero_enlargement_det]
    exact LaurentPolynomial.isUnit_T _
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨M⁻¹.mulVec v, ?_⟩
  rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ unit, Matrix.one_mulVec]

theorem seifert_zero_enlargement_pairing_integral (c : ℤ) :
    seifert_pairing_matrix (seifert_zero_enlargement c) =
      ((t - 1) • (seifert_laurent_matrix (seifert_zero_enlargement c))⁻¹).map embed := by
  let V := seifert_zero_enlargement c
  let M := seifert_laurent_matrix V
  have unit : IsUnit M.det := by
    rw [seifert_zero_enlargement_det]
    exact LaurentPolynomial.isUnit_T _
  have inverse : (seifert_fraction_matrix V)⁻¹ = M⁻¹.map embed := by
    apply Matrix.inv_eq_right_inv
    change (embed).mapMatrix M * (embed).mapMatrix M⁻¹ = 1
    rw [← map_mul, Matrix.mul_nonsing_inv _ unit, map_one]
  change seifert_pairing_matrix V = ((t - 1) • M⁻¹).map embed
  rw [seifert_pairing_matrix, inverse]
  funext i j
  change (τ - 1) * embed (M⁻¹ i j) = embed ((t - 1) * M⁻¹ i j)
  rw [map_mul, map_sub, map_one]

theorem seifert_zero_enlargement_pairing_zero (c : ℤ)
    (x y : matrix_column_relation_quotient (seifert_laurent_matrix (seifert_zero_enlargement c))) :
    seifert_blanchfield_pairing (seifert_zero_enlargement c)
      (seifert_zero_enlargement_intersection_det c) x y = 0 := by
  rw [seifert_zero_enlargement_module_zero c x]
  let V := seifert_zero_enlargement c
  let hV := seifert_zero_enlargement_intersection_det c
  let value := seifert_blanchfield_pairing V hV 0 y
  change value = 0
  have add : value = value + value := by
    simpa only [zero_add] using seifert_blanchfield_pairing_add_left V hV 0 0 y
  have cancel : value - value = value + value - value := congrArg (fun z => z - value) add
  simpa only [sub_self, add_sub_cancel_right] using cancel.symm

end

end MathLibrary.Topology
