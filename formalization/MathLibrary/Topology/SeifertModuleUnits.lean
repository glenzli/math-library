import MathLibrary.Topology.CommutatorPresentation
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Scalar inverses in integral Laurent relation modules

Cramer's rule and evaluation at one give the inverse on the actual column
and row quotients. The explicit trefoil relation also gives its inverse in
the cyclic Laurent quotient.
-/

namespace MathLibrary.Topology

noncomputable section

/-- The relation quotient with columns of the matrix as the relation vectors. -/
abbrev matrix_column_relation_quotient {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (M : Matrix ι ι R) :=
  (ι → R) ⧸ LinearMap.range (Matrix.toLin' M)

/-- Cramer's rule supplies a relation vector for the determinant times every vector. -/
theorem matrix_relation_det_annihilates {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (M : Matrix ι ι R) (x : matrix_column_relation_quotient M) : M.det • x = 0 := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range (Matrix.toLin' M)) x
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  refine ⟨M.cramer v, ?_⟩
  rw [Matrix.toLin'_apply, Matrix.mulVec_cramer]

private def scalar_equiv_of_annihilator {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    {d c h : R} (hd : d = 1 + c * h) (annihilates : ∀ x : A, d • x = 0) : A ≃ₗ[R] A := by
  have product : c * (-h) = 1 - d := by
    rw [hd]
    ring
  refine
    { toFun := fun x => c • x
      invFun := fun x => (-h) • x
      left_inv := by
        intro x
        change (-h) • (c • x) = x
        rw [smul_smul, mul_comm (-h), product, sub_smul, one_smul, annihilates, sub_zero]
      right_inv := by
        intro x
        change c • ((-h) • x) = x
        rw [smul_smul, product, sub_smul, one_smul, annihilates, sub_zero]
      map_add' := smul_add c
      map_smul' := fun r x => smul_comm c r x }

/-- The inverse of multiplication by c on the relation quotient is multiplication by -h. -/
def matrix_relation_scalar_equiv {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (M : Matrix ι ι R) (c h : R) (hd : M.det = 1 + c * h) :
    matrix_column_relation_quotient M ≃ₗ[R] matrix_column_relation_quotient M :=
  scalar_equiv_of_annihilator hd (matrix_relation_det_annihilates M)

/-- The row relations are the columns of the transpose. -/
abbrev matrix_row_relation_quotient {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (M : Matrix ι ι R) :=
  matrix_column_relation_quotient M.transpose

local notation "Λ" => LaurentPolynomial ℤ
local notation "t" => (LaurentPolynomial.T 1 : Λ)
local notation "evalAtOne" => LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)

theorem laurent_factor_of_eval_one {D : Λ} (hD : evalAtOne D = 1) :
    ∃ h : Λ, D = 1 + (t - 1) * h := by
  let I := Ideal.span {(t - 1 : Λ)}
  have evaluation :
      commutatorLaurentQuotientEquivInt (Ideal.Quotient.mk I (D - 1)) = 0 := by
    change evalAtOne (D - 1) = 0
    rw [map_sub, hD, map_one, sub_self]
  have reduced : Ideal.Quotient.mk I (D - 1) = 0 := by
    apply commutatorLaurentQuotientEquivInt.injective
    rw [evaluation, map_zero]
  have in_ideal : D - 1 ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp reduced
  obtain ⟨h, hh⟩ := Ideal.mem_span_singleton.mp in_ideal
  exact ⟨h, by calc
    D = 1 + (D - 1) := by ring
    _ = 1 + (t - 1) * h := by rw [hh]⟩

/-- The integral Laurent relation matrix V minus t times the transpose of V. -/
def seifert_laurent_matrix {ι : Type*} (V : Matrix ι ι ℤ) : Matrix ι ι Λ :=
  V.map LaurentPolynomial.C - t • V.transpose.map LaurentPolynomial.C

theorem seifert_laurent_det_eval_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) :
    evalAtOne (seifert_laurent_matrix V).det = (V - V.transpose).det := by
  have evaluated : (evalAtOne).mapMatrix (seifert_laurent_matrix V) = V - V.transpose := by
    funext i j
    change evalAtOne (seifert_laurent_matrix V i j) = _
    simp [seifert_laurent_matrix, Matrix.smul_apply, smul_eq_mul, LaurentPolynomial.eval₂_T]
  rw [RingHom.map_det, evaluated]

theorem seifert_laurent_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (hV : (V - V.transpose).det = 1) : (seifert_laurent_matrix V).det ≠ 0 := by
  intro zero
  have h := seifert_laurent_det_eval_one V
  rw [zero, map_zero, hV] at h
  exact zero_ne_one h

/-- A single Laurent coefficient supplies both the column and row quotient inverses. -/
theorem seifert_t_sub_one_inverses {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (hV : (V - V.transpose).det = 1) :
    let M := seifert_laurent_matrix V
    ∃ h : Λ, M.det = 1 + (t - 1) * h ∧
      ∃ col : matrix_column_relation_quotient M ≃ₗ[Λ] matrix_column_relation_quotient M,
      ∃ row : matrix_row_relation_quotient M ≃ₗ[Λ] matrix_row_relation_quotient M,
        (∀ x, col x = (t - 1) • x ∧ col.symm x = (-h) • x) ∧
        (∀ x, row x = (t - 1) • x ∧ row.symm x = (-h) • x) := by
  let M := seifert_laurent_matrix V
  have eval : evalAtOne M.det = 1 := (seifert_laurent_det_eval_one V).trans hV
  obtain ⟨h, hd⟩ := laurent_factor_of_eval_one eval
  have hdt : M.transpose.det = 1 + (t - 1) * h := by
    rw [Matrix.det_transpose]
    exact hd
  exact ⟨h, hd, matrix_relation_scalar_equiv M (t - 1) h hd,
    matrix_relation_scalar_equiv M.transpose (t - 1) h hdt,
    fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩

/-- The Laurent polynomial of the cyclic trefoil presentation. -/
def trefoil_seifert_relation : Λ := (LaurentPolynomial.T 2 : Λ) - t + 1

private abbrev trefoil_seifert_ideal : Ideal Λ := Ideal.span {trefoil_seifert_relation}

private theorem trefoil_det_annihilates (x : Λ ⧸ trefoil_seifert_ideal) :
    trefoil_seifert_relation • x = 0 := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk trefoil_seifert_ideal (trefoil_seifert_relation * a) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (trefoil_seifert_ideal.mul_mem_right a (Ideal.subset_span (Set.mem_singleton _)))

private theorem trefoil_seifert_factor :
    trefoil_seifert_relation = 1 + (t - 1) * t := by
  have square : (LaurentPolynomial.T 2 : Λ) = t ^ 2 := by
    norm_num [LaurentPolynomial.T_pow]
  rw [trefoil_seifert_relation, square]
  ring

/-- The given integer Seifert matrix for the trefoil example. -/
def trefoil_seifert_matrix : Matrix (Fin 2) (Fin 2) ℤ := !![-1, 1; 0, -1]

theorem trefoil_seifert_laurent_matrix :
    seifert_laurent_matrix trefoil_seifert_matrix = !![t - 1, 1; -t, t - 1] := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [seifert_laurent_matrix, trefoil_seifert_matrix, Matrix.smul_apply, smul_eq_mul] <;> ring

theorem trefoil_seifert_det :
    (seifert_laurent_matrix trefoil_seifert_matrix).det = trefoil_seifert_relation := by
  rw [trefoil_seifert_laurent_matrix, Matrix.det_fin_two_of, trefoil_seifert_factor]
  ring

private theorem trefoil_mulVec_coordinates (v : Fin 2 → Λ) :
    (seifert_laurent_matrix trefoil_seifert_matrix).mulVec v 0 = (t - 1) * v 0 + v 1 ∧
      (seifert_laurent_matrix trefoil_seifert_matrix).mulVec v 1 = -t * v 0 + (t - 1) * v 1 := by
  rw [trefoil_seifert_laurent_matrix]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private def trefoil_elimination : (Fin 2 → Λ) →ₗ[Λ] Λ ⧸ trefoil_seifert_ideal :=
  (Ideal.Quotient.mkₐ Λ trefoil_seifert_ideal).toLinearMap.comp
    (LinearMap.proj 1 - (t - 1) • LinearMap.proj 0)

private theorem trefoil_elimination_apply (v : Fin 2 → Λ) :
    trefoil_elimination v = Ideal.Quotient.mk trefoil_seifert_ideal (v 1 - (t - 1) * v 0) := rfl

private theorem trefoil_elimination_surjective : Function.Surjective trefoil_elimination := by
  intro q
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  refine ⟨![0, a], ?_⟩
  rw [trefoil_elimination_apply]
  simp

private theorem trefoil_elimination_kernel :
    LinearMap.range (Matrix.toLin' (seifert_laurent_matrix trefoil_seifert_matrix)) =
      LinearMap.ker trefoil_elimination := by
  ext v
  rw [LinearMap.mem_ker, trefoil_elimination_apply, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton]
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨-w 0, ?_⟩
    rw [Matrix.toLin'_apply, (trefoil_mulVec_coordinates w).1, (trefoil_mulVec_coordinates w).2,
      trefoil_seifert_factor]
    ring
  · rintro ⟨b, hb⟩
    let w : Fin 2 → Λ := ![-b, v 0 + (t - 1) * b]
    refine ⟨w, ?_⟩
    rw [Matrix.toLin'_apply]
    funext i
    fin_cases i
    · change (seifert_laurent_matrix trefoil_seifert_matrix).mulVec w 0 = v 0
      rw [(trefoil_mulVec_coordinates w).1]
      simp [w]
    · change (seifert_laurent_matrix trefoil_seifert_matrix).mulVec w 1 = v 1
      rw [(trefoil_mulVec_coordinates w).2, eq_add_of_sub_eq hb, trefoil_seifert_factor]
      simp [w]
      ring

/-- Elimination of the first generator and its relations gives the actual cyclic quotient. -/
def trefoil_seifert_cyclic_equiv :
    matrix_column_relation_quotient (seifert_laurent_matrix trefoil_seifert_matrix) ≃ₗ[Λ]
      Λ ⧸ trefoil_seifert_ideal :=
  (Submodule.quotEquivOfEq _ _ trefoil_elimination_kernel).trans
    (trefoil_elimination.quotKerEquivOfSurjective trefoil_elimination_surjective)

theorem trefoil_seifert_cyclic_equiv_apply_mk (v : Fin 2 → Λ) :
    trefoil_seifert_cyclic_equiv (Submodule.Quotient.mk v) =
      Ideal.Quotient.mk trefoil_seifert_ideal (v 1 - (t - 1) * v 0) := by
  simp only [trefoil_seifert_cyclic_equiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk, trefoil_elimination_apply]

/-- The explicit inverse on the cyclic trefoil module is multiplication by -t. -/
def trefoil_t_sub_one_equiv : (Λ ⧸ trefoil_seifert_ideal) ≃ₗ[Λ] Λ ⧸ trefoil_seifert_ideal :=
  scalar_equiv_of_annihilator trefoil_seifert_factor trefoil_det_annihilates

theorem trefoil_t_sub_one_equiv_formulas (x : Λ ⧸ trefoil_seifert_ideal) :
    trefoil_t_sub_one_equiv x = (t - 1) • x ∧
      trefoil_t_sub_one_equiv.symm x = (-t) • x :=
  ⟨rfl, rfl⟩

/-- The ambient Laurent scalar has zero evaluation at one. -/
theorem laurent_t_sub_one_not_unit : ¬ IsUnit (t - 1 : Λ) := by
  intro h
  have evaluated : evalAtOne (t - 1) = 0 := by
    simp [LaurentPolynomial.eval₂_T]
  have image := h.map evalAtOne
  rw [evaluated] at image
  exact not_isUnit_zero image

end

end MathLibrary.Topology
