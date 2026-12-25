import MathLibrary.Topology.BurauRepresentation
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Algebraic elimination for the Laurent presentation of a closure

For a free-group substitution preserving total exponent and the ordered boundary word,
we compare its square closure presentation with its restriction to closed chains.
The parameter n is the number of strands minus one.
-/

namespace MathLibrary.Topology

noncomputable section

local notation "Λ" => LaurentPolynomial ℤ

private theorem projected_fox_generator_list {ι : Type*} [DecidableEq ι] {n : ℕ}
    (labels : Fin n → ι) (j : ι) :
    projected_fox j (List.ofFn (fun i => FreeGroup.of (labels i))).prod =
      ∑ k : Fin n, LaurentPolynomial.T (k.val : ℤ) * (if labels k = j then 1 else 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.ofFn_succ, List.prod_cons, projected_fox_mul, projected_fox_of,
        word_monomial_eq, exponent_sum_of, ih, Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.cast_zero, LaurentPolynomial.T_zero, one_mul, Fin.val_succ]
      rw [Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      rw [← mul_assoc, ← LaurentPolynomial.T_add]
      have hk : 1 + (k.val : ℤ) = ((k.val + 1 : ℕ) : ℤ) := by omega
      rw [hk]

/-- The ordered product of the positive free generators. -/
def burau_boundary_word (n : ℕ) : FreeGroup (Fin n) :=
  (List.ofFn (fun i : Fin n => FreeGroup.of i)).prod

/-- The Fox derivative of the ordered boundary word is indexed by the prefix level. -/
theorem projected_burau_boundary_word {n : ℕ} (i : Fin n) :
    projected_fox i (burau_boundary_word n) = LaurentPolynomial.T (i.val : ℤ) := by
  simpa [burau_boundary_word, mul_ite] using projected_fox_generator_list id i

/-- The coefficient vector of the boundary word. -/
def burau_boundary_vector (n : ℕ) : Fin n → Λ :=
  fun i => LaurentPolynomial.T (i.val : ℤ)

theorem burau_jacobian_fixes_boundary {n : ℕ} (f : FreeGroup (Fin n) →* FreeGroup (Fin n))
    (hf : ∀ w, exponent_sum (f w) = exponent_sum w)
    (hboundary : f (burau_boundary_word n) = burau_boundary_word n) :
    (burau_jacobian f).mulVec (burau_boundary_vector n) = burau_boundary_vector n := by
  funext j
  have h := projected_fox_chain_rule f hf j (burau_boundary_word n)
  rw [hboundary, projected_burau_boundary_word] at h
  simpa only [Matrix.mulVec, dotProduct, burau_jacobian, burau_boundary_vector,
    projected_burau_boundary_word] using h.symm

/-- The algebraic word imposed by identifying the outgoing and incoming generator. -/
def burau_closure_relator {n : ℕ} (f : FreeGroup (Fin n) →* FreeGroup (Fin n)) (i : Fin n) :
    FreeGroup (Fin n) :=
  f (FreeGroup.of i) * (FreeGroup.of i)⁻¹

theorem burau_closure_exponent {n : ℕ} (f : FreeGroup (Fin n) →* FreeGroup (Fin n))
    (hf : ∀ w, exponent_sum (f w) = exponent_sum w) (i : Fin n) :
    exponent_sum (burau_closure_relator f i) = 0 := by
  simp [burau_closure_relator, hf]

theorem burau_closure_relator_matrix {n : ℕ} (f : FreeGroup (Fin n) →* FreeGroup (Fin n))
    (hf : ∀ w, exponent_sum (f w) = exponent_sum w) :
    ((fun i j => projected_fox i (burau_closure_relator f j)) : Matrix (Fin n) (Fin n) Λ) =
      burau_jacobian f - (1 : Matrix (Fin n) (Fin n) Λ) := by
  funext i j
  rw [burau_closure_relator, projected_fox_append_inv_of, hf, exponent_sum_of, sub_self,
    LaurentPolynomial.T_zero, one_mul]
  simp [burau_jacobian, Matrix.sub_apply, Matrix.one_apply, eq_comm]

/-- The first n columns of the relation matrix in the closed-chain coordinates. -/
def burau_cut_matrix {n : ℕ} (f : FreeGroup (Fin (n + 1)) →* FreeGroup (Fin (n + 1))) :
    Matrix (Fin n) (Fin n) Λ :=
  fun i j => (burau_jacobian f - 1) i.castSucc j.castSucc

/-- The coefficients obtained by dividing the retained terms by the last boundary coefficient. -/
def burau_closure_shift (n : ℕ) : Fin n → Λ :=
  fun j => LaurentPolynomial.T ((j.val : ℤ) - (n : ℤ))

/-- The last relation column is the negative of a Laurent combination of the retained columns. -/
theorem burau_closure_last_column {n : ℕ}
    (f : FreeGroup (Fin (n + 1)) →* FreeGroup (Fin (n + 1)))
    (hf : ∀ w, exponent_sum (f w) = exponent_sum w)
    (hboundary : f (burau_boundary_word (n + 1)) = burau_boundary_word (n + 1))
    (i : Fin (n + 1)) :
    (burau_jacobian f - 1) i (Fin.last n) =
      -(∑ j : Fin n, (burau_jacobian f - 1) i j.castSucc * burau_closure_shift n j) := by
  have fixed : (burau_jacobian f - 1).mulVec (burau_boundary_vector (n + 1)) = 0 := by
    rw [Matrix.sub_mulVec, burau_jacobian_fixes_boundary f hf hboundary,
      Matrix.one_mulVec, sub_self]
  have equation :
      (∑ j : Fin n, (burau_jacobian f - 1) i j.castSucc * LaurentPolynomial.T (j.val : ℤ)) +
        (burau_jacobian f - 1) i (Fin.last n) * LaurentPolynomial.T (n : ℤ) = 0 := by
    simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, burau_boundary_vector,
      Fin.val_castSucc, Fin.val_last, Pi.zero_apply] using congrFun fixed i
  have scaled := congrArg (fun z : Λ => z * LaurentPolynomial.T (-(n : ℤ))) equation
  simp only [add_mul, Finset.sum_mul, mul_assoc, ← LaurentPolynomial.T_add, add_neg_cancel,
    LaurentPolynomial.T_zero, mul_one, zero_mul] at scaled
  simpa only [burau_closure_shift, sub_eq_add_neg] using eq_neg_of_add_eq_zero_right scaled

/-- Dropping the last column leaves the relation span in the closed-chain coordinates unchanged. -/
theorem burau_closure_span {n : ℕ}
    (f : FreeGroup (Fin (n + 1)) →* FreeGroup (Fin (n + 1)))
    (hf : ∀ w, exponent_sum (f w) = exponent_sum w)
    (hboundary : f (burau_boundary_word (n + 1)) = burau_boundary_word (n + 1)) :
    Submodule.span Λ (Set.range (fun (j : Fin (n + 1)) (i : Fin n) =>
        (burau_jacobian f - 1) i.castSucc j)) =
      Submodule.span Λ (Set.range (burau_cut_matrix f).col) := by
  have omitted :
      (fun i : Fin n => (burau_jacobian f - 1) i.castSucc (Fin.last n)) =
        -(∑ j : Fin n, burau_closure_shift n j • (burau_cut_matrix f).col j) := by
    funext i
    simpa only [Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply,
      burau_cut_matrix, mul_comm] using burau_closure_last_column f hf hboundary i.castSucc
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    refine Fin.lastCases ?_ (fun k => Submodule.subset_span ⟨k, rfl⟩) j
    change (fun i : Fin n => (burau_jacobian f - 1) i.castSucc (Fin.last n)) ∈
      Submodule.span Λ (Set.range (burau_cut_matrix f).col)
    rw [omitted]
    exact Submodule.neg_mem _ (Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span ⟨j.castSucc, rfl⟩

/-- The quotient arising from the algebraic closure relators has the square presentation. -/
def burau_closure_presentation {n : ℕ}
    (f : FreeGroup (Fin (n + 1)) →* FreeGroup (Fin (n + 1)))
    (hf : ∀ w, exponent_sum (f w) = exponent_sum w)
    (hboundary : f (burau_boundary_word (n + 1)) = burau_boundary_word (n + 1)) :
    alexander_relation_module (burau_closure_relator f) (burau_closure_exponent f hf) ≃ₗ[Λ]
      (Fin n → Λ) ⧸ LinearMap.range (Fintype.linearCombination Λ (burau_cut_matrix f).col) := by
  refine (alexander_relation_coordinates (burau_closure_relator f)
    (burau_closure_exponent f hf)).trans (Submodule.quotEquivOfEq _ _ ?_)
  rw [Fintype.range_linearCombination, Fintype.range_linearCombination]
  have column : (fun (j : Fin (n + 1)) (i : Fin n) =>
      projected_fox i.castSucc (burau_closure_relator f j)) =
      (fun j i => (burau_jacobian f - 1) i.castSucc j) := by
    funext j i
    exact congrFun (congrFun (burau_closure_relator_matrix f hf) i.castSucc) j
  rw [column]
  exact burau_closure_span f hf hboundary

/-- The matrix of the actual restriction in the basis of closed-chain differences. -/
def reduced_burau_matrix {n : ℕ}
    (f : FreeGroup (Fin (n + 1)) →* FreeGroup (Fin (n + 1)))
    (hf : ∀ w, exponent_sum (f w) = exponent_sum w) : Matrix (Fin n) (Fin n) Λ :=
  LinearMap.toMatrix (closed_chain_basis n) (closed_chain_basis n) (reduced_burau_map f hf)

theorem reduced_burau_matrix_apply {n : ℕ}
    (f : FreeGroup (Fin (n + 1)) →* FreeGroup (Fin (n + 1)))
    (hf : ∀ w, exponent_sum (f w) = exponent_sum w) (i j : Fin n) :
    reduced_burau_matrix f hf i j =
      burau_jacobian f i.castSucc j.castSucc - burau_jacobian f i.castSucc (Fin.last n) := by
  rw [reduced_burau_matrix, LinearMap.toMatrix_apply]
  have coordinate (x : LinearMap.ker (first_boundary (n + 1))) :
      (closed_chain_basis n).repr x i = x.val i.castSucc := by
    rw [closed_chain_basis, Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm,
      Pi.basisFun_repr]
    rfl
  rw [coordinate]
  change ((burau_jacobian f).mulVec ((closed_chain_basis n j).val)) i.castSucc = _
  rw [closed_basis_vector, Matrix.mulVec_sub, Matrix.mulVec_single_one, Matrix.mulVec_single_one]
  rfl

/-- Closed-chain basis differences introduce a rank-one change to the cut matrix. -/
theorem burau_closure_basis_factor {n : ℕ}
    (f : FreeGroup (Fin (n + 1)) →* FreeGroup (Fin (n + 1)))
    (hf : ∀ w, exponent_sum (f w) = exponent_sum w)
    (hboundary : f (burau_boundary_word (n + 1)) = burau_boundary_word (n + 1)) :
    reduced_burau_matrix f hf - 1 =
      burau_cut_matrix f * (1 + Matrix.vecMulVec (burau_closure_shift n) (fun _ => 1)) := by
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_vecMulVec]
  funext i j
  have entry :
      (reduced_burau_matrix f hf - 1) i j =
        burau_cut_matrix f i j - (burau_jacobian f - 1) i.castSucc (Fin.last n) := by
    rw [Matrix.sub_apply, reduced_burau_matrix_apply]
    simp only [burau_cut_matrix, Matrix.sub_apply, Matrix.one_apply, Fin.castSucc_inj,
      Fin.castSucc_ne_last, if_false, sub_zero]
    ring
  rw [entry, burau_closure_last_column f hf hboundary i.castSucc, sub_neg_eq_add]
  simp only [Matrix.add_apply, Matrix.vecMulVec_apply, mul_one, Matrix.mulVec, dotProduct,
    burau_cut_matrix]

/-- The sum of the boundary levels, with highest exponent n. -/
def burau_geometric_factor (n : ℕ) : Λ :=
  ∑ j : Fin (n + 1), LaurentPolynomial.T (j.val : ℤ)

theorem burau_shift_sum (n : ℕ) :
    1 + ∑ j, burau_closure_shift n j =
      LaurentPolynomial.T (-(n : ℤ)) * burau_geometric_factor n := by
  rw [burau_geometric_factor, Fin.sum_univ_castSucc, mul_add, Finset.mul_sum]
  simp only [Fin.val_castSucc, Fin.val_last, ← LaurentPolynomial.T_add, neg_add_cancel,
    LaurentPolynomial.T_zero, burau_closure_shift]
  rw [add_comm (1 : Λ)]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  omega

/-- The signed Laurent factor between the two determinant conventions is a unit. -/
theorem burau_closure_sign_unit (n : ℕ) :
    IsUnit (((-1 : Λ) ^ n) * LaurentPolynomial.T (-(n : ℤ))) := by
  exact (isUnit_one.neg.pow n).mul (LaurentPolynomial.isUnit_T _)

/-- The determinant identity holds inside the integer Laurent polynomial ring. -/
theorem burau_closure_determinant {n : ℕ}
    (f : FreeGroup (Fin (n + 1)) →* FreeGroup (Fin (n + 1)))
    (hf : ∀ w, exponent_sum (f w) = exponent_sum w)
    (hboundary : f (burau_boundary_word (n + 1)) = burau_boundary_word (n + 1)) :
    Matrix.det (1 - reduced_burau_matrix f hf) =
      (((-1 : Λ) ^ n) * LaurentPolynomial.T (-(n : ℤ))) *
        Matrix.det (burau_cut_matrix f) * burau_geometric_factor n := by
  have rank_one : Matrix.det
      ((1 : Matrix (Fin n) (Fin n) Λ) +
        Matrix.vecMulVec (burau_closure_shift n) (fun _ => 1)) =
      LaurentPolynomial.T (-(n : ℤ)) * burau_geometric_factor n := by
    rw [Matrix.vecMulVec_eq Unit, Matrix.det_one_add_replicateCol_mul_replicateRow]
    simpa only [dotProduct, one_mul] using burau_shift_sum n
  rw [← neg_sub, Matrix.det_neg, burau_closure_basis_factor f hf hboundary, Matrix.det_mul,
    rank_one, Fintype.card_fin]
  ring

theorem burau_closure_geometric_dvd {n : ℕ}
    (f : FreeGroup (Fin (n + 1)) →* FreeGroup (Fin (n + 1)))
    (hf : ∀ w, exponent_sum (f w) = exponent_sum w)
    (hboundary : f (burau_boundary_word (n + 1)) = burau_boundary_word (n + 1)) :
    burau_geometric_factor n ∣ Matrix.det (1 - reduced_burau_matrix f hf) := by
  rw [burau_closure_determinant f hf hboundary, mul_comm]
  exact dvd_mul_right _ _

end

end MathLibrary.Topology
