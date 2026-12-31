import MathLibrary.CommutativeAlgebra.IntegralKrullDimension
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.LinearCombination

namespace MathLibrary.CommutativeAlgebra.LaurentNormalization

open Polynomial
open LaurentPolynomial (T)

variable (k : Type*) [Field k]

/-- The specified parameter of the Laurent ring, `t + t⁻¹`. -/
noncomputable def parameter : LaurentPolynomial k := T 1 + T (-1)

/-- Substitution of the specified parameter for the polynomial variable. -/
noncomputable def parameter_map : k[X] →ₐ[k] LaurentPolynomial k :=
  aeval (parameter k)

private theorem pow_coeff_succ (n : ℕ) (z : ℤ) :
    (parameter k ^ (n + 1)) z = (parameter k ^ n) (z - 1) + (parameter k ^ n) (z + 1) := by
  rw [pow_succ]
  change (parameter k ^ n * (T 1 + T (-1)) : LaurentPolynomial k) z = _
  rw [mul_add]
  change
    (parameter k ^ n * AddMonoidAlgebra.single 1 1 : LaurentPolynomial k) z +
      (parameter k ^ n * AddMonoidAlgebra.single (-1) 1 : LaurentPolynomial k) z = _
  rw [AddMonoidAlgebra.mul_single_apply, AddMonoidAlgebra.mul_single_apply]
  simp [sub_eq_add_neg]

private theorem pow_top_coeff (n : ℕ) :
    (parameter k ^ n) (n : ℤ) = 1 ∧ ∀ z : ℤ, (n : ℤ) < z → (parameter k ^ n) z = 0 := by
  induction n with
  | zero =>
      constructor
      · rw [pow_zero, Nat.cast_zero, ← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply, if_pos rfl]
      · intro z hz
        have hz' : (0 : ℤ) ≠ z := ne_of_lt (by simpa using hz)
        simp only [pow_zero, ← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply, if_neg hz']
  | succ n ih =>
      constructor
      · rw [pow_coeff_succ, Nat.cast_succ, add_sub_cancel_right, ih.1, ih.2 _ (by omega), add_zero]
      · intro z hz
        rw [pow_coeff_succ, ih.2 _ (by omega), ih.2 _ (by omega), add_zero]

private theorem eval_coeff (p : k[X]) (z : ℤ) :
    (parameter_map k p) z =
      ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * (parameter k ^ i) z := by
  rw [parameter_map, aeval_eq_sum_range]
  let coeff : LaurentPolynomial k →+ k :=
    { toFun := fun f => f z
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  change coeff (∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i • parameter k ^ i) = _
  rw [map_sum]
  rfl

/-- Math Workspace anchor: h-edbda10b31742fdc
The top possible Laurent coefficient after substituting `t + t⁻¹` is the leading coefficient. -/
theorem parameter_top_coefficient (p : k[X]) :
    (parameter_map k p) (p.natDegree : ℤ) = p.leadingCoeff ∧
      ∀ z : ℤ, (p.natDegree : ℤ) < z → (parameter_map k p) z = 0 := by
  constructor
  · rw [eval_coeff, Finset.sum_eq_single p.natDegree]
    · rw [(pow_top_coeff k _).1, mul_one, coeff_natDegree]
    · intro i hi hne
      have hlt : i < p.natDegree := lt_of_le_of_ne
        (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hne
      rw [(pow_top_coeff k i).2 _ (by exact_mod_cast hlt), mul_zero]
    · exact fun h => (h (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim
  · intro z hz
    rw [eval_coeff, Finset.sum_eq_zero]
    intro i hi
    have hi' : i ≤ p.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [(pow_top_coeff k i).2 _ (lt_of_le_of_lt (by exact_mod_cast hi') hz), mul_zero]

/-- Math Workspace anchor: h-edbda10b31742fdc
The specified parameter is transcendental, expressed by injective polynomial evaluation. -/
theorem parameter_injective : Function.Injective (parameter_map k) := by
  apply (injective_iff_map_eq_zero (parameter_map k)).mpr
  intro p hp
  have h := (parameter_top_coefficient k p).1
  rw [hp] at h
  exact leadingCoeff_eq_zero.mp h.symm

private theorem product_t_inv : (T 1 * T (-1) : LaurentPolynomial k) = 1 := by
  rw [← LaurentPolynomial.T_add]
  exact LaurentPolynomial.T_zero

private noncomputable def relation_tail : (k[X])[X] := C (X : k[X]) * X - 1

private noncomputable def relation : (k[X])[X] := X ^ 2 - relation_tail k

private theorem relation_tail_degree :
    (relation_tail k).natDegree < ((X : (k[X])[X]) ^ 2).natDegree := by
  have h : (relation_tail k).natDegree ≤ 1 := by
    change (C (X : k[X]) * X - 1 : (k[X])[X]).natDegree ≤ 1
    exact (natDegree_sub_le _ _).trans <|
      max_le_iff.mpr ⟨natDegree_mul_le.trans (by simp), by simp⟩
  rw [natDegree_X_pow]
  exact h.trans_lt (by decide)

private theorem relation_monic : (relation k).Monic :=
  (monic_X.pow 2).sub_of_left (degree_lt_degree (relation_tail_degree k))

private theorem relation_degree : (relation k).natDegree = 2 := by
  rw [relation, natDegree_sub_eq_left_of_natDegree_lt (relation_tail_degree k), natDegree_X_pow]

private abbrev Model := AdjoinRoot (relation k)

@[implicit_reducible]
private noncomputable def parameter_algebra : Algebra (k[X]) (LaurentPolynomial k) :=
  (parameter_map k).toRingHom.toAlgebra

section parameterAlgebra

attribute [local instance] parameter_algebra

private theorem adjoin_t_top :
    Algebra.adjoin (k[X]) ({T 1} : Set (LaurentPolynomial k)) = ⊤ := by
  let S := Algebra.adjoin (k[X]) ({T 1} : Set (LaurentPolynomial k))
  have ht : T 1 ∈ S := Algebra.subset_adjoin (Set.mem_singleton _)
  have hu : parameter k ∈ S := by
    have h := S.algebraMap_mem (X : k[X])
    change parameter_map k X ∈ S at h
    simpa only [parameter_map, aeval_X] using h
  have htinv : T (-1) ∈ S := by
    have h := S.sub_mem hu ht
    simpa only [parameter, add_sub_cancel_left] using h
  have hC (a : k) : LaurentPolynomial.C a ∈ S := by
    have h := S.algebraMap_mem (C a)
    change parameter_map k (C a) ∈ S at h
    simpa only [parameter_map, aeval_C, LaurentPolynomial.C_eq_algebraMap] using h
  apply top_unique
  intro f _
  refine f.induction_on' (fun p q hp hq => S.add_mem hp hq) ?_
  intro n a
  refine S.mul_mem (hC a) ?_
  cases n with
  | ofNat n => simpa only [LaurentPolynomial.T_pow, mul_one] using S.pow_mem ht n
  | negSucc n =>
      simpa only [LaurentPolynomial.T_pow, mul_neg, mul_one] using S.pow_mem htinv (n + 1)

private noncomputable def from_model : Model k →ₐ[k[X]] LaurentPolynomial k := by
  refine AdjoinRoot.liftAlgHom (relation k) (Algebra.ofId _ _) (T 1) ?_
  simp only [relation, relation_tail, eval₂_sub, eval₂_pow, eval₂_X, eval₂_mul, eval₂_C, eval₂_one]
  change (T 1 : LaurentPolynomial k) ^ 2 - (parameter_map k X * T 1 - 1) = 0
  rw [parameter_map, aeval_X, parameter]
  linear_combination -product_t_inv k

private theorem from_model_t :
    from_model k (AdjoinRoot.root (relation k)) = T 1 :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

private theorem from_model_surjective : Function.Surjective (from_model k) := by
  have h : Algebra.adjoin (k[X]) ({T 1} : Set (LaurentPolynomial k)) ≤ (from_model k).range :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr ⟨AdjoinRoot.root _, from_model_t k⟩)
  rw [adjoin_t_top] at h
  intro f
  exact h (show f ∈ (⊤ : Subalgebra (k[X]) (LaurentPolynomial k)) by simp)

/-- Math Workspace anchor: h-edbda10b31742fdc
The Laurent ring is spanned by `1,t` over the subring defined by the parameter. -/
theorem span_one_t (f : LaurentPolynomial k) :
    ∃ a b : k[X], f = parameter_map k a + parameter_map k b * T 1 := by
  let basis : Module.Basis (Fin 2) (k[X]) (Model k) :=
    (AdjoinRoot.powerBasis' (relation_monic k)).basis.reindex (finCongr (relation_degree k))
  have hb (i : Fin 2) : basis i = AdjoinRoot.root (relation k) ^ (i : ℕ) := by
    rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
    rfl
  obtain ⟨m, rfl⟩ := from_model_surjective k f
  refine ⟨basis.repr m 0, basis.repr m 1, ?_⟩
  have hre := basis.sum_repr m
  rw [Fin.sum_univ_two] at hre
  have he := congrArg (from_model k) hre
  rw [map_add, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, hb, hb] at he
  have h0 : AdjoinRoot.root (relation k) ^ ((0 : Fin 2) : ℕ) = 1 := pow_zero _
  have h1 : AdjoinRoot.root (relation k) ^ ((1 : Fin 2) : ℕ) = AdjoinRoot.root (relation k) :=
    pow_one _
  rw [h0, h1, map_one, from_model_t, (from_model k).commutes, (from_model k).commutes, mul_one] at he
  exact he.symm

/-- Math Workspace anchor: h-edbda10b31742fdc
The actual polynomial map with the specified parameter is finite. -/
theorem finite_over_parameter : (parameter_map k).toRingHom.Finite := by
  have hcomp : (from_model k).toRingHom.comp (algebraMap (k[X]) (Model k)) =
      (parameter_map k).toRingHom :=
    RingHom.ext (from_model k).commutes
  rw [← hcomp]
  exact (RingHom.Finite.of_surjective _ (from_model_surjective k)).comp
    (RingHom.finite_algebraMap.mpr (relation_monic k).finite_adjoinRoot)

end parameterAlgebra

/-- Math Workspace anchor: h-edbda10b31742fdc
The Laurent polynomial ring has Krull dimension one. -/
theorem krull_dimension : ringKrullDim (LaurentPolynomial k) = 1 := by
  rw [IntegralKrullDimension.krull_dim_eq_of_integral_injective _
      (finite_over_parameter k).to_isIntegral (parameter_injective k)]
  apply IsPrincipalIdealRing.ringKrullDim_eq_one
  intro hf
  obtain ⟨p, hp⟩ := hf.mul_inv_cancel (Polynomial.X_ne_zero (R := k))
  exact Polynomial.not_isUnit_X (IsUnit.of_mul_eq_one p hp)

/-- Math Workspace anchor: h-edbda10b31742fdc
The inverse of the original variable is not integral over the original polynomial subring. -/
theorem inv_not_integral_over_polynomials : ¬ IsIntegral (k[X]) (T (-1) : LaurentPolynomial k) := by
  rintro ⟨p, hmon, hp⟩
  change p.eval₂ Polynomial.toLaurent (T (-1) : LaurentPolynomial k) = 0 at hp
  have hr := (Polynomial.eval₂_reverse_eq_zero_iff Polynomial.toLaurent
    (T (-1) : LaurentPolynomial k) p).mpr hp
  have hpol : Polynomial.toLaurent (p.reverse.eval (X : k[X])) = 0 := by
    simpa only [LaurentPolynomial.invOf_T, neg_neg, ← Polynomial.toLaurent_X, Polynomial.eval₂_at_apply]
      using hr
  have h0 := congrArg (Polynomial.evalRingHom (0 : k)) (Polynomial.toLaurent_eq_zero.mp hpol)
  rw [← Polynomial.eval₂_at_apply, Polynomial.coe_evalRingHom, Polynomial.eval_X,
    Polynomial.eval₂_at_zero, Polynomial.coeff_zero_reverse, hmon.leadingCoeff] at h0
  exact one_ne_zero (by simpa only [map_one, Polynomial.eval_zero] using h0)

/-- Math Workspace anchor: h-edbda10b31742fdc
The Laurent ring is not a finite module over the original polynomial subring. -/
theorem not_finite_over_polynomials : ¬ Module.Finite (k[X]) (LaurentPolynomial k) := by
  intro h
  letI := h
  exact inv_not_integral_over_polynomials k (IsIntegral.of_finite _ _)

end MathLibrary.CommutativeAlgebra.LaurentNormalization
