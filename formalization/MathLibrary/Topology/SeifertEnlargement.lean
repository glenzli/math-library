import MathLibrary.Topology.SeifertPairing
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Basic enlargements of Seifert matrices

In each enlargement, the last two coordinates form an invertible Laurent corner.
Its Schur correction is zero, so inclusion of the old columns induces an equivalence
of the column relation quotients. The corresponding inverse over the fraction field
has the original inverse as its old-coordinate block.
-/

namespace MathLibrary.Topology

noncomputable section

open scoped Matrix

private def include_block {ι κ R : Type*} [CommRing R] :
    (ι → R) →ₗ[R] (Sum ι κ → R) :=
  LinearMap.pi (Sum.elim (fun i => LinearMap.proj i) (fun _ => 0))

private theorem include_block_apply {ι κ R : Type*} [CommRing R] (x : ι → R) :
    include_block (κ := κ) x = Sum.elim x 0 := by
  funext i
  cases i <;> rfl

private def eliminate_block {ι κ R : Type*} [CommRing R] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (B : Matrix ι κ R) (E : Matrix κ κ R) :
    (Sum ι κ → R) →ₗ[R] (ι → R) :=
  let left : (Sum ι κ → R) →ₗ[R] (ι → R) :=
    LinearMap.pi fun i => LinearMap.proj (Sum.inl i)
  let right : (Sum ι κ → R) →ₗ[R] (κ → R) :=
    LinearMap.pi fun j => LinearMap.proj (Sum.inr j)
  left - (Matrix.toLin' B).comp ((Matrix.toLin' E).comp right)

private theorem eliminate_block_apply {ι κ R : Type*} [CommRing R] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (B : Matrix ι κ R) (E : Matrix κ κ R) (x : Sum ι κ → R) :
    eliminate_block B E x = x ∘ Sum.inl - B.mulVec (E.mulVec (x ∘ Sum.inr)) := by
  simp only [eliminate_block, LinearMap.sub_apply, LinearMap.comp_apply, Matrix.toLin'_apply]
  rfl

private theorem block_mulVec_elim {ι κ R : Type*} [CommRing R]
    [Fintype ι] [Fintype κ] (A : Matrix ι ι R) (B : Matrix ι κ R)
    (C : Matrix κ ι R) (D : Matrix κ κ R) (x : ι → R) (y : κ → R) :
    (Matrix.fromBlocks A B C D).mulVec (Sum.elim x y) =
      Sum.elim (A.mulVec x + B.mulVec y) (C.mulVec x + D.mulVec y) := by
  rw [Matrix.fromBlocks_mulVec]
  rfl

/-- Adding an invertible relation block with zero Schur correction preserves the old column quotient. -/
def seifert_elimination_equiv {ι κ R : Type*} [CommRing R]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι ι R) (B : Matrix ι κ R) (C : Matrix κ ι R) (D E : Matrix κ κ R)
    (T : Matrix (ι ⊕ κ) (ι ⊕ κ) R) (hT : T = Matrix.fromBlocks A B C D)
    (hDE : D * E = 1) (hED : E * D = 1) (hzero : B * E * C = 0) :
    matrix_column_relation_quotient A ≃ₗ[R]
      matrix_column_relation_quotient T := by
  subst T
  let P := LinearMap.range (Matrix.toLin' A)
  let Q := LinearMap.range (Matrix.toLin' (Matrix.fromBlocks A B C D))
  have correction (v : ι → R) : B.mulVec (E.mulVec (C.mulVec v)) = 0 := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hzero, Matrix.zero_mulVec]
  have de (v : κ → R) : D.mulVec (E.mulVec v) = v := by
    rw [Matrix.mulVec_mulVec, hDE, Matrix.one_mulVec]
  have ed (v : κ → R) : E.mulVec (D.mulVec v) = v := by
    rw [Matrix.mulVec_mulVec, hED, Matrix.one_mulVec]
  have hi : P ≤ Q.comap (include_block (κ := κ)) := by
    rintro _ ⟨v, rfl⟩
    refine ⟨Sum.elim v (-E.mulVec (C.mulVec v)), ?_⟩
    rw [Matrix.toLin'_apply, block_mulVec_elim, include_block_apply]
    simp only [Matrix.toLin'_apply, Matrix.mulVec_neg, correction, neg_zero, add_zero, de,
      add_neg_cancel]
  have hp : Q ≤ P.comap (eliminate_block B E) := by
    rintro _ ⟨v, rfl⟩
    refine ⟨v ∘ Sum.inl, ?_⟩
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, eliminate_block_apply, Matrix.fromBlocks_mulVec]
    change A.mulVec (v ∘ Sum.inl) =
      (A.mulVec (v ∘ Sum.inl) + B.mulVec (v ∘ Sum.inr)) -
        B.mulVec (E.mulVec (C.mulVec (v ∘ Sum.inl) + D.mulVec (v ∘ Sum.inr)))
    rw [Matrix.mulVec_add, Matrix.mulVec_add, correction, ed, zero_add, add_sub_cancel_right]
  refine LinearEquiv.ofLinear (P.mapQ Q _ hi) (Q.mapQ P _ hp) ?_ ?_
  · apply LinearMap.ext
    intro x
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [LinearMap.comp_apply, Submodule.mapQ_apply, Submodule.mapQ_apply, LinearMap.id_apply,
      Submodule.Quotient.eq]
    refine ⟨Sum.elim 0 (-E.mulVec (v ∘ Sum.inr)), ?_⟩
    rw [Matrix.toLin'_apply, block_mulVec_elim, include_block_apply, eliminate_block_apply]
    funext i
    cases i <;> simp [Matrix.mulVec_neg, de]
  · apply LinearMap.ext
    intro x
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [LinearMap.comp_apply, Submodule.mapQ_apply, Submodule.mapQ_apply, LinearMap.id_apply,
      eliminate_block_apply, include_block_apply]
    change Submodule.Quotient.mk (v - B.mulVec (E.mulVec 0)) = Submodule.Quotient.mk v
    rw [Matrix.mulVec_zero, Matrix.mulVec_zero, sub_zero]

@[simp]
theorem seifert_elimination_equiv_apply_mk {ι κ R : Type*} [CommRing R]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι ι R) (B : Matrix ι κ R) (C : Matrix κ ι R) (D E : Matrix κ κ R)
    (T : Matrix (ι ⊕ κ) (ι ⊕ κ) R) (hT : T = Matrix.fromBlocks A B C D)
    (hDE : D * E = 1) (hED : E * D = 1) (hzero : B * E * C = 0) (x : ι → R) :
    seifert_elimination_equiv A B C D E T hT hDE hED hzero (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (Sum.elim x 0) := by
  subst T
  change Submodule.Quotient.mk (include_block x) = _
  rw [include_block_apply]

@[simp]
theorem seifert_elimination_equiv_symm_apply_mk {ι κ R : Type*} [CommRing R]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι ι R) (B : Matrix ι κ R) (C : Matrix κ ι R) (D E : Matrix κ κ R)
    (T : Matrix (ι ⊕ κ) (ι ⊕ κ) R) (hT : T = Matrix.fromBlocks A B C D)
    (hDE : D * E = 1) (hED : E * D = 1) (hzero : B * E * C = 0) (x : Sum ι κ → R) :
    (seifert_elimination_equiv A B C D E T hT hDE hED hzero).symm (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (x ∘ Sum.inl - B.mulVec (E.mulVec (x ∘ Sum.inr))) := by
  subst T
  change Submodule.Quotient.mk (eliminate_block B E x) = _
  rw [eliminate_block_apply]

local notation "Λ" => LaurentPolynomial ℤ
local notation "K" => FractionRing Λ
local notation "e" => (algebraMap Λ K)
local notation "t" => (LaurentPolynomial.T 1 : Λ)
local notation "tInv" => (LaurentPolynomial.T (-1) : Λ)

private def first_column {R ι : Type*} [Zero R] (x : ι → R) : Matrix ι (Fin 2) R :=
  fun i => ![x i, 0]

/-- A basic enlargement. The Boolean flag records the two integer choices of ε. -/
def seifert_enlargement {ι : Type*} (V : Matrix ι ι ℤ)
    (u v : ι → ℤ) (c : ℤ) (ε : Bool) : Matrix (ι ⊕ Fin 2) (ι ⊕ Fin 2) ℤ :=
  Matrix.fromBlocks V (first_column u) (first_column v).transpose
    !![c, if ε then 1 else 0; if ε then 0 else 1, 0]

private def corner {R : Type*} [Ring R] (s d : R) (ε : Bool) : Matrix (Fin 2) (Fin 2) R :=
  if ε then !![d, 1; -s, 0] else !![d, -s; 1, 0]

private def corner_inverse {R : Type*} [Ring R] (sInv d : R) (ε : Bool) :
    Matrix (Fin 2) (Fin 2) R :=
  if ε then !![0, -sInv; 1, d * sInv] else !![0, 1; -sInv, d * sInv]

private theorem t_mul_t_inv : t * tInv = 1 := by
  rw [← LaurentPolynomial.T_add]
  norm_num [LaurentPolynomial.T_zero]

private theorem corner_mul_inverse {R : Type*} [CommRing R] {s sInv : R}
    (h : s * sInv = 1) (d : R) (ε : Bool) :
    corner s d ε * corner_inverse sInv d ε = 1 := by
  have hd : s * (d * sInv) = d := by
    rw [mul_left_comm, h, mul_one]
  cases ε <;> simp [corner, corner_inverse, Matrix.one_fin_two, h, hd]

private theorem corner_inverse_mul {R : Type*} [CommRing R] {s sInv : R}
    (h : s * sInv = 1) (d : R) (ε : Bool) :
    corner_inverse sInv d ε * corner s d ε = 1 := by
  have hd : d * sInv * s = d := by rw [mul_assoc, mul_comm sInv s, h, mul_one]
  cases ε <;> simp [corner, corner_inverse, Matrix.one_fin_two,
    h, hd, mul_comm sInv s, mul_comm sInv d]

private theorem schur_zero {R ι : Type*} [CommRing R] (a b : ι → R) (sInv d : R) (ε : Bool) :
    first_column a * corner_inverse sInv d ε * (first_column b).transpose = 0 := by
  funext i j
  cases ε <;> simp [Matrix.mul_apply, Fin.sum_univ_two, first_column, corner_inverse]

private theorem corner_det {R : Type*} [CommRing R] (s d : R) (ε : Bool) :
    (corner s d ε).det = s := by
  cases ε <;> simp [corner, Matrix.det_fin_two]

private def shifted_column {ι : Type*} (u v : ι → ℤ) : ι → Λ :=
  fun i => LaurentPolynomial.C (u i) - t * LaurentPolynomial.C (v i)

private def shifted_diagonal (c : ℤ) : Λ := (1 - t) * LaurentPolynomial.C c

/-- The block relation matrix in (39.3). -/
private theorem seifert_enlargement_laurent_matrix {ι : Type*} (V : Matrix ι ι ℤ)
    (u v : ι → ℤ) (c : ℤ) (ε : Bool) :
    seifert_laurent_matrix (seifert_enlargement V u v c ε) =
      Matrix.fromBlocks (seifert_laurent_matrix V) (first_column (shifted_column u v))
        (first_column (shifted_column v u)).transpose (corner t (shifted_diagonal c) ε) := by
  funext i j
  rcases i with i | i <;> rcases j with j | j
  · rfl
  · fin_cases j <;> simp [seifert_laurent_matrix, seifert_enlargement, first_column, shifted_column]
  · fin_cases i <;> simp [seifert_laurent_matrix, seifert_enlargement, first_column, shifted_column]
  · cases ε <;> fin_cases i <;> fin_cases j <;>
      simp [seifert_laurent_matrix, seifert_enlargement, corner, shifted_diagonal, sub_mul]

/-- Both off-diagonal coefficients of the Laurent corner are units. -/
theorem seifert_enlargement_corner_units {ι : Type*} (V : Matrix ι ι ℤ)
    (u v : ι → ℤ) (c : ℤ) (ε : Bool) :
    IsUnit (seifert_laurent_matrix (seifert_enlargement V u v c ε) (Sum.inr 0) (Sum.inr 1)) ∧
    IsUnit (seifert_laurent_matrix (seifert_enlargement V u v c ε) (Sum.inr 1) (Sum.inr 0)) := by
  have ht : IsUnit t := (isUnit_iff_exists_inv.mpr ⟨tInv, t_mul_t_inv⟩)
  cases ε <;> simp [seifert_enlargement_laurent_matrix, corner, ht.neg]

/-- The eliminated corner contributes exactly one Laurent factor t to the determinant. -/
theorem seifert_enlargement_laurent_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (u v : ι → ℤ) (c : ℤ) (ε : Bool) :
    (seifert_laurent_matrix (seifert_enlargement V u v c ε)).det =
      t * (seifert_laurent_matrix V).det := by
  let d := shifted_diagonal c
  let D := corner t d ε
  let E := corner_inverse tInv d ε
  letI : Invertible D := ⟨E, corner_inverse_mul t_mul_t_inv d ε, corner_mul_inverse t_mul_t_inv d ε⟩
  rw [seifert_enlargement_laurent_matrix]
  change (Matrix.fromBlocks (seifert_laurent_matrix V) (first_column (shifted_column u v))
    (first_column (shifted_column v u)).transpose D).det = _
  rw [Matrix.det_fromBlocks₂₂]
  change D.det * ((seifert_laurent_matrix V) -
    first_column (shifted_column u v) * E * (first_column (shifted_column v u)).transpose).det = _
  rw [schur_zero, sub_zero, corner_det]

/-- In particular, the intersection determinant hypothesis is unchanged. -/
theorem seifert_enlargement_intersection_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (u v : ι → ℤ) (c : ℤ) (ε : Bool) :
    ((seifert_enlargement V u v c ε) - (seifert_enlargement V u v c ε).transpose).det =
      (V - V.transpose).det := by
  rw [← seifert_laurent_det_eval_one, ← seifert_laurent_det_eval_one V,
    seifert_enlargement_laurent_det, map_mul]
  simp [LaurentPolynomial.eval₂_T]

/-- Inclusion of the original columns gives the equivalence of actual Laurent quotients. -/
def seifert_enlargement_equiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (u v : ι → ℤ) (c : ℤ) (ε : Bool) :
    matrix_column_relation_quotient (seifert_laurent_matrix V) ≃ₗ[Λ]
      matrix_column_relation_quotient (seifert_laurent_matrix (seifert_enlargement V u v c ε)) :=
  seifert_elimination_equiv _ _ _ _ _ _ (seifert_enlargement_laurent_matrix V u v c ε)
    (corner_mul_inverse t_mul_t_inv _ ε) (corner_inverse_mul t_mul_t_inv _ ε)
    (schur_zero _ _ tInv _ ε)

@[simp]
theorem seifert_enlargement_equiv_apply_mk {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (u v : ι → ℤ) (c : ℤ) (ε : Bool) (x : ι → Λ) :
    seifert_enlargement_equiv V u v c ε (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (Sum.elim x 0) := by
  unfold seifert_enlargement_equiv
  rw [seifert_elimination_equiv_apply_mk]

/-- The inverse quotient map eliminates the two new generators, using the inverse of k₀. -/
@[simp]
theorem seifert_enlargement_equiv_symm_apply_mk {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (u v : ι → ℤ) (c : ℤ) (ε : Bool) (x : ι ⊕ Fin 2 → Λ) :
    (seifert_enlargement_equiv V u v c ε).symm (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (fun i => x (Sum.inl i) -
        (LaurentPolynomial.C (u i) - t * LaurentPolynomial.C (v i)) *
          ((if ε then -tInv else 1) * x (Sum.inr 1))) := by
  unfold seifert_enlargement_equiv
  rw [seifert_elimination_equiv_symm_apply_mk]
  congr 1
  funext i
  cases ε <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, first_column,
    corner_inverse, shifted_column, Function.comp_apply]

private theorem inverse_block_old_coords {ι κ R : Type*} [CommRing R]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι ι R) (B : Matrix ι κ R) (C : Matrix κ ι R) (D E : Matrix κ κ R)
    (hDE : D * E = 1) (hzero : B * E * C = 0) (hA : IsUnit A.det)
    (hfull : IsUnit (Matrix.fromBlocks A B C D).det) (y : ι → R) :
    (Matrix.fromBlocks A B C D)⁻¹.mulVec (Sum.elim y 0) ∘ Sum.inl = A⁻¹.mulVec y := by
  let x := A⁻¹.mulVec y
  let z : Sum ι κ → R := Sum.elim x (-E.mulVec (C.mulVec x))
  have top : A.mulVec x = y := by
    dsimp [x]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA, Matrix.one_mulVec]
  have correction : B.mulVec (E.mulVec (C.mulVec x)) = 0 := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hzero, Matrix.zero_mulVec]
  have bottom : D.mulVec (E.mulVec (C.mulVec x)) = C.mulVec x := by
    rw [Matrix.mulVec_mulVec, hDE, Matrix.one_mulVec]
  have solve : (Matrix.fromBlocks A B C D).mulVec z = Sum.elim y 0 := by
    dsimp [z]
    rw [block_mulVec_elim]
    simp only [Matrix.mulVec_neg, correction, neg_zero, add_zero, bottom, add_neg_cancel, top]
  have unique := congrArg (Matrix.fromBlocks A B C D)⁻¹.mulVec solve
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hfull, Matrix.one_mulVec] at unique
  rw [← unique]
  rfl

/-- The inverse of the actual fraction relation matrix has the original old-coordinate block. -/
theorem seifert_enlargement_inverse_old_coords {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (hV : (V - V.transpose).det = 1)
    (u v : ι → ℤ) (c : ℤ) (ε : Bool) (y : ι → K) :
    (seifert_fraction_matrix (seifert_enlargement V u v c ε))⁻¹.mulVec (Sum.elim y 0) ∘ Sum.inl =
      (seifert_fraction_matrix V)⁻¹.mulVec y := by
  let B := first_column (shifted_column u v)
  let C := (first_column (shifted_column v u)).transpose
  let D := corner t (shifted_diagonal c) ε
  let E := corner_inverse tInv (shifted_diagonal c) ε
  have hwide : seifert_fraction_matrix (seifert_enlargement V u v c ε) =
      Matrix.fromBlocks (seifert_fraction_matrix V) (B.map e) (C.map e) (D.map e) := by
    unfold seifert_fraction_matrix
    rw [seifert_enlargement_laurent_matrix, Matrix.fromBlocks_map]
  have hfull := seifert_fraction_matrix_det_unit (seifert_enlargement V u v c ε)
    ((seifert_enlargement_intersection_det V u v c ε).trans hV)
  rw [hwide] at hfull ⊢
  refine inverse_block_old_coords _ _ _ _ (E.map e) ?_ ?_
    (seifert_fraction_matrix_det_unit V hV) hfull y
  · change (e).mapMatrix D * (e).mapMatrix E = 1
    rw [← map_mul, corner_mul_inverse t_mul_t_inv, map_one]
  · have correction : B * E * C = 0 := schur_zero _ _ tInv _ ε
    have mapped := congrArg (fun A : Matrix ι ι Λ => A.map e) correction
    simpa only [Matrix.map_mul, Matrix.map_zero e (map_zero e)] using mapped

private theorem embed_inclusion {ι κ : Type*} (x : ι → Λ) :
    e ∘ Sum.elim x (0 : κ → Λ) = Sum.elim (e ∘ x) (0 : κ → K) := by
  funext i
  cases i <;> simp [Function.comp_apply]

/-- The rational values already agree on old representatives, before quotienting by Laurent values. -/
theorem seifert_enlargement_pairing_value {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (hV : (V - V.transpose).det = 1)
    (u v : ι → ℤ) (c : ℤ) (ε : Bool) (x y : ι → Λ) :
    seifert_pairing_value (seifert_enlargement V u v c ε) (Sum.elim x 0) (Sum.elim y 0) =
      seifert_pairing_value V x y := by
  change
    (seifert_fraction_involution ∘ e ∘ Sum.elim x 0) ⬝ᵥ
        (seifert_pairing_matrix (seifert_enlargement V u v c ε)).mulVec (e ∘ Sum.elim y 0) =
      (seifert_fraction_involution ∘ e ∘ x) ⬝ᵥ (seifert_pairing_matrix V).mulVec (e ∘ y)
  rw [embed_inclusion, embed_inclusion]
  have old := congrFun (seifert_enlargement_inverse_old_coords V hV u v c ε (e ∘ y))
  simp only [seifert_pairing_matrix, Matrix.smul_mulVec, dotProduct, Fintype.sum_sum_type,
    Function.comp_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, map_zero, zero_mul,
    Finset.sum_const_zero, add_zero, Pi.smul_apply] at *
  apply Finset.sum_congr rfl
  intro i _
  rw [old i]

/-- The actual pairing on the two Laurent relation quotients is preserved by inclusion. -/
theorem seifert_enlargement_preserves_pairing {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (hV : (V - V.transpose).det = 1)
    (u v : ι → ℤ) (c : ℤ) (ε : Bool)
    (x y : matrix_column_relation_quotient (seifert_laurent_matrix V)) :
    seifert_blanchfield_pairing (seifert_enlargement V u v c ε)
      ((seifert_enlargement_intersection_det V u v c ε).trans hV)
      (seifert_enlargement_equiv V u v c ε x) (seifert_enlargement_equiv V u v c ε y) =
      seifert_blanchfield_pairing V hV x y := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [seifert_enlargement_equiv_apply_mk, seifert_enlargement_equiv_apply_mk,
    seifert_blanchfield_pairing_apply_mk, seifert_blanchfield_pairing_apply_mk,
    seifert_enlargement_pairing_value V hV]

end

end MathLibrary.Topology
