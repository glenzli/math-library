import MathLibrary.Topology.AlexanderPresentation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Projected Fox Jacobians and the two Artin blocks

The substitutions here are homomorphisms of free groups with designated generators.
-/

namespace MathLibrary.Topology

noncomputable section

variable {ι : Type*} [DecidableEq ι]

local notation "F" => FreeGroup ι
local notation "Λ" => LaurentPolynomial ℤ

omit [DecidableEq ι] in
private theorem word_monomial_of_exponent_preserving (f : F →* F)
    (hf : ∀ w, exponent_sum (f w) = exponent_sum w) (w : F) :
    word_monomial (f w) = word_monomial w := by
  rw [word_monomial_eq, word_monomial_eq, hf]

/-- A substitution preserving total exponent obeys the projected Fox chain rule. -/
theorem projected_fox_chain_rule [Fintype ι] (f : F →* F)
    (hf : ∀ w, exponent_sum (f w) = exponent_sum w) (j : ι) (w : F) :
    projected_fox j (f w) =
      ∑ i, projected_fox j (f (FreeGroup.of i)) * projected_fox i w := by
  induction w using FreeGroup.induction_on with
  | C1 =>
      simp
  | of i =>
      simp [projected_fox_of, mul_ite]
  | inv_of i ih =>
      have hmon : word_monomial ((f (FreeGroup.of i))⁻¹) =
          word_monomial ((FreeGroup.of i)⁻¹) := by
        rw [← map_inv f, word_monomial_of_exponent_preserving f hf]
      rw [map_inv, projected_fox_inv, hmon, ih]
      simp_rw [projected_fox_inv, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro a _
      ring
  | mul u v hu hv =>
      rw [map_mul, projected_fox_mul, word_monomial_of_exponent_preserving f hf, hu, hv]
      simp_rw [projected_fox_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro a _
      ring

/-- The column for i contains the projected derivative of the image of generator i. -/
def burau_jacobian (f : F →* F) : Matrix ι ι Λ :=
  fun j i => projected_fox j (f (FreeGroup.of i))

theorem burau_jacobian_id :
    burau_jacobian (MonoidHom.id F) = (1 : Matrix ι ι Λ) := by
  funext j i
  simp [burau_jacobian, Matrix.one_apply, eq_comm]

/-- The right substitution acts first, as in multiplication of the column matrices. -/
theorem burau_jacobian_comp [Fintype ι] (f g : F →* F)
    (hf : ∀ w, exponent_sum (f w) = exponent_sum w) :
    burau_jacobian (f.comp g) = burau_jacobian f * burau_jacobian g := by
  funext j i
  exact projected_fox_chain_rule f hf j (g (FreeGroup.of i))

theorem burau_jacobian_sum [Fintype ι] (f : F →* F)
    (hf : ∀ w, exponent_sum (f w) = exponent_sum w) (i : ι) :
    (∑ j, burau_jacobian f j i) = 1 := by
  have h := projected_fox_endpoint (f (FreeGroup.of i))
  rw [word_monomial_eq, hf, exponent_sum_of] at h
  have hzero : (LaurentPolynomial.T 1 - 1 : Λ) *
      ((∑ j, burau_jacobian f j i) - 1) = 0 := by
    rw [mul_sub, mul_one]
    exact sub_eq_zero.mpr h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left laurent_t_sub_one_ne_zero)

/-- The Jacobian of any exponent-preserving substitution preserves the closed-chain kernel. -/
theorem burau_preserves_closed {n : ℕ} (f : FreeGroup (Fin n) →* FreeGroup (Fin n))
    (hf : ∀ w, exponent_sum (f w) = exponent_sum w)
    (v : Fin n → Λ) (hv : v ∈ LinearMap.ker (first_boundary n)) :
    (burau_jacobian f).mulVec v ∈ LinearMap.ker (first_boundary n) := by
  rw [mem_closed_chains] at hv ⊢
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, burau_jacobian_sum f hf, one_mul]
  exact hv

/-- Positive Artin substitution on the ordered pair of labels i,j. -/
def artin_twist (i j : ι) : F →* F :=
  FreeGroup.lift fun k =>
    if k = i then FreeGroup.of i * FreeGroup.of j * (FreeGroup.of i)⁻¹
    else if k = j then FreeGroup.of i else FreeGroup.of k

/-- Negative Artin substitution on the same ordered pair of labels. -/
def artin_untwist (i j : ι) : F →* F :=
  FreeGroup.lift fun k =>
    if k = i then FreeGroup.of j
    else if k = j then (FreeGroup.of j)⁻¹ * FreeGroup.of i * FreeGroup.of j
    else FreeGroup.of k

omit [DecidableEq ι] in
private theorem exponent_preserved_on_words (f : F →* F)
    (h : ∀ k, exponent_sum (f (FreeGroup.of k)) = 1) (w : F) :
    exponent_sum (f w) = exponent_sum w := by
  have hh : exponent_hom.comp f = (exponent_hom : F →* Multiplicative ℤ) := by
    apply FreeGroup.ext_hom
    intro k
    change exponent_sum (f (FreeGroup.of k)) = exponent_sum (FreeGroup.of k)
    rw [h, exponent_sum_of]
  exact DFunLike.congr_fun hh w

theorem exponent_sum_artin_twist (i j : ι) (w : F) :
    exponent_sum (artin_twist i j w) = exponent_sum w := by
  apply exponent_preserved_on_words
  intro k
  rw [artin_twist, FreeGroup.lift_apply_of]
  split
  · norm_num
  · split <;> simp

theorem exponent_sum_artin_untwist (i j : ι) (w : F) :
    exponent_sum (artin_untwist i j w) = exponent_sum w := by
  apply exponent_preserved_on_words
  intro k
  rw [artin_untwist, FreeGroup.lift_apply_of]
  split
  · simp
  · split <;> norm_num

theorem artin_twist_untwist (i j : ι) (h : i ≠ j) :
    (artin_twist i j).comp (artin_untwist i j) = MonoidHom.id F := by
  apply FreeGroup.ext_hom
  intro k
  by_cases hi : k = i
  · subst k
    simp [artin_untwist, artin_twist, Ne.symm h, mul_assoc]
  · by_cases hj : k = j
    · subst k
      simp [artin_untwist, artin_twist, Ne.symm h, mul_assoc]
    · simp [artin_untwist, artin_twist, hi, hj]

theorem artin_untwist_twist (i j : ι) (h : i ≠ j) :
    (artin_untwist i j).comp (artin_twist i j) = MonoidHom.id F := by
  apply FreeGroup.ext_hom
  intro k
  by_cases hi : k = i
  · subst k
    simp [artin_untwist, artin_twist, Ne.symm h, mul_assoc]
  · by_cases hj : k = j
    · subst k
      simp [artin_untwist, artin_twist, Ne.symm h]
    · simp [artin_untwist, artin_twist, hi, hj]

theorem artin_twist_pair_word (i j : ι) (h : i ≠ j) :
    artin_twist i j (FreeGroup.of i * FreeGroup.of j) =
      FreeGroup.of i * FreeGroup.of j := by
  simp [artin_twist, Ne.symm h, mul_assoc]

theorem artin_untwist_pair_word (i j : ι) (h : i ≠ j) :
    artin_untwist i j (FreeGroup.of i * FreeGroup.of j) =
      FreeGroup.of i * FreeGroup.of j := by
  simp [artin_untwist, Ne.symm h, mul_assoc]

omit [DecidableEq ι] in
private theorem preserves_generator_word (f : F →* F) (labels : List ι)
    (h : ∀ k ∈ labels, f (FreeGroup.of k) = FreeGroup.of k) :
    f (labels.map FreeGroup.of).prod = (labels.map FreeGroup.of).prod := by
  induction labels with
  | nil => simp
  | cons k rest ih =>
      simp only [List.map_cons, List.prod_cons, map_mul]
      rw [h k (List.mem_cons_self ..), ih (fun a ha => h a (List.mem_cons_of_mem k ha))]

/-- Both substitutions preserve an ordered boundary word with the two labels consecutive. -/
theorem artin_pair_ordered_boundary (i j : ι) (h : i ≠ j) (front back : List ι)
    (hfront : ∀ a ∈ front, a ≠ i ∧ a ≠ j) (hback : ∀ a ∈ back, a ≠ i ∧ a ≠ j) :
    let w := (front.map FreeGroup.of).prod * (FreeGroup.of i * FreeGroup.of j) *
      (back.map FreeGroup.of).prod
    artin_twist i j w = w ∧ artin_untwist i j w = w := by
  have hp (labels : List ι) (hl : ∀ a ∈ labels, a ≠ i ∧ a ≠ j) :
      artin_twist i j (labels.map FreeGroup.of).prod = (labels.map FreeGroup.of).prod :=
    preserves_generator_word _ labels fun a ha => by
      simp [artin_twist, (hl a ha).1, (hl a ha).2]
  have hn (labels : List ι) (hl : ∀ a ∈ labels, a ≠ i ∧ a ≠ j) :
      artin_untwist i j (labels.map FreeGroup.of).prod = (labels.map FreeGroup.of).prod :=
    preserves_generator_word _ labels fun a ha => by
      simp [artin_untwist, (hl a ha).1, (hl a ha).2]
  dsimp
  constructor
  · rw [map_mul, map_mul, hp front hfront, artin_twist_pair_word i j h, hp back hback]
  · rw [map_mul, map_mul, hn front hfront, artin_untwist_pair_word i j h, hn back hback]


/-- The local Artin substitutions are inverse free-group automorphisms. -/
def artin_twist_equiv (i j : ι) (h : i ≠ j) : F ≃* F where
  toFun := artin_twist i j
  invFun := artin_untwist i j
  left_inv w := DFunLike.congr_fun (artin_untwist_twist i j h) w
  right_inv w := DFunLike.congr_fun (artin_twist_untwist i j h) w
  map_mul' := map_mul (artin_twist i j)

/-- Restriction of the projected Jacobian to the closed-chain submodule. -/
def reduced_burau_map {n : ℕ} (f : FreeGroup (Fin n) →* FreeGroup (Fin n))
    (hf : ∀ w, exponent_sum (f w) = exponent_sum w) :
    LinearMap.ker (first_boundary n) →ₗ[Λ] LinearMap.ker (first_boundary n) :=
  ((Matrix.toLin' (burau_jacobian f)).comp (LinearMap.ker (first_boundary n)).subtype).codRestrict
    (LinearMap.ker (first_boundary n)) (fun v => by
      simpa only [LinearMap.comp_apply, Submodule.subtype_apply, Matrix.toLin'_apply]
        using burau_preserves_closed f hf v.val v.property)

theorem burau_jacobian_artin_inverse [Fintype ι] (i j : ι) (h : i ≠ j) :
    burau_jacobian (artin_twist i j) * burau_jacobian (artin_untwist i j) = 1 ∧
      burau_jacobian (artin_untwist i j) * burau_jacobian (artin_twist i j) = 1 := by
  constructor
  · rw [← burau_jacobian_comp _ _ (exponent_sum_artin_twist i j),
      artin_twist_untwist i j h, burau_jacobian_id]
  · rw [← burau_jacobian_comp _ _ (exponent_sum_artin_untwist i j),
      artin_untwist_twist i j h, burau_jacobian_id]

private theorem projected_twist_column (i j a : ι) :
    projected_fox a (FreeGroup.of i * FreeGroup.of j * (FreeGroup.of i)⁻¹) =
      (1 - LaurentPolynomial.T 1) * (if i = a then 1 else 0) +
        LaurentPolynomial.T 1 * (if j = a then 1 else 0) := by
  have h : exponent_sum (FreeGroup.of i * FreeGroup.of j) - 1 = 1 := by simp
  rw [projected_fox_append_inv_of, projected_fox_append_of, h, exponent_sum_of,
    projected_fox_of]
  ring

private theorem projected_untwist_column (i j a : ι) :
    projected_fox a ((FreeGroup.of j)⁻¹ * FreeGroup.of i * FreeGroup.of j) =
      LaurentPolynomial.T (-1) * (if i = a then 1 else 0) +
        (1 - LaurentPolynomial.T (-1)) * (if j = a then 1 else 0) := by
  have hj : exponent_sum ((FreeGroup.of j)⁻¹) = -1 := by simp
  have hji : exponent_sum ((FreeGroup.of j)⁻¹ * FreeGroup.of i) = 0 := by simp
  rw [projected_fox_append_of, projected_fox_append_of, hji, hj, projected_fox_inv,
    word_monomial_eq, hj, projected_fox_of, LaurentPolynomial.T_zero, one_mul]
  ring

theorem burau_twist_pair_entries (i j a : ι) (h : i ≠ j) :
    burau_jacobian (artin_twist i j) a i =
        (1 - LaurentPolynomial.T 1) * (if i = a then 1 else 0) +
          LaurentPolynomial.T 1 * (if j = a then 1 else 0) ∧
      burau_jacobian (artin_twist i j) a j = if i = a then 1 else 0 := by
  constructor
  · unfold burau_jacobian artin_twist
    rw [FreeGroup.lift_apply_of, if_pos rfl]
    exact projected_twist_column i j a
  · unfold burau_jacobian artin_twist
    rw [FreeGroup.lift_apply_of, if_neg (Ne.symm h), if_pos rfl, projected_fox_of]

theorem burau_untwist_pair_entries (i j a : ι) (h : i ≠ j) :
    burau_jacobian (artin_untwist i j) a i = (if j = a then 1 else 0) ∧
      burau_jacobian (artin_untwist i j) a j =
        LaurentPolynomial.T (-1) * (if i = a then 1 else 0) +
          (1 - LaurentPolynomial.T (-1)) * (if j = a then 1 else 0) := by
  constructor
  · unfold burau_jacobian artin_untwist
    rw [FreeGroup.lift_apply_of, if_pos rfl, projected_fox_of]
  · unfold burau_jacobian artin_untwist
    rw [FreeGroup.lift_apply_of, if_neg (Ne.symm h), if_pos rfl]
    exact projected_untwist_column i j a

theorem burau_pair_unchanged_column (i j a k : ι) (hi : k ≠ i) (hj : k ≠ j) :
    burau_jacobian (artin_twist i j) a k = (if k = a then 1 else 0) ∧
      burau_jacobian (artin_untwist i j) a k = if k = a then 1 else 0 := by
  simp [burau_jacobian, artin_twist, artin_untwist, hi, hj]

theorem burau_two_positive_block :
    burau_jacobian (artin_twist (0 : Fin 2) 1) =
      !![1 - (LaurentPolynomial.T 1 : Λ), 1; LaurentPolynomial.T 1, 0] := by
  have h₀ (a : Fin 2) := (burau_twist_pair_entries 0 1 a (by decide)).1
  have h₁ (a : Fin 2) := (burau_twist_pair_entries 0 1 a (by decide)).2
  funext j i
  fin_cases i <;> fin_cases j <;> norm_num [h₀, h₁, Fin.ext_iff]

theorem burau_two_negative_block :
    burau_jacobian (artin_untwist (0 : Fin 2) 1) =
      !![0, (LaurentPolynomial.T (-1) : Λ); 1, 1 - LaurentPolynomial.T (-1)] := by
  have h₀ (a : Fin 2) := (burau_untwist_pair_entries 0 1 a (by decide)).1
  have h₁ (a : Fin 2) := (burau_untwist_pair_entries 0 1 a (by decide)).2
  funext j i
  fin_cases i <;> fin_cases j <;> norm_num [h₀, h₁, Fin.ext_iff]

theorem burau_two_fixed_boundary :
    (burau_jacobian (artin_twist (0 : Fin 2) 1)).mulVec ![1, LaurentPolynomial.T 1] =
        ![1, LaurentPolynomial.T 1] ∧
      (burau_jacobian (artin_untwist (0 : Fin 2) 1)).mulVec ![1, LaurentPolynomial.T 1] =
        ![1, LaurentPolynomial.T 1] := by
  have ht : (LaurentPolynomial.T (-1) : Λ) * LaurentPolynomial.T 1 = 1 := by
    rw [← LaurentPolynomial.T_add]
    norm_num [LaurentPolynomial.T_zero]
  constructor
  · rw [burau_two_positive_block]
    funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [burau_two_negative_block]
    funext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_mul, ht]

/-- Both blocks fix the adjacent boundary coordinates at any integer level. -/
theorem burau_two_fixed_boundary_levels (k : ℤ) :
    (burau_jacobian (artin_twist (0 : Fin 2) 1)).mulVec
        ![LaurentPolynomial.T k, LaurentPolynomial.T (k + 1)] =
        ![LaurentPolynomial.T k, LaurentPolynomial.T (k + 1)] ∧
      (burau_jacobian (artin_untwist (0 : Fin 2) 1)).mulVec
        ![LaurentPolynomial.T k, LaurentPolynomial.T (k + 1)] =
        ![LaurentPolynomial.T k, LaurentPolynomial.T (k + 1)] := by
  have hv : ![(LaurentPolynomial.T k : Λ), LaurentPolynomial.T (k + 1)] =
      (LaurentPolynomial.T k : Λ) • ![(1 : Λ), LaurentPolynomial.T 1] := by
    funext i
    fin_cases i
    · change (LaurentPolynomial.T k : Λ) = LaurentPolynomial.T k * 1
      exact (mul_one _).symm
    · change (LaurentPolynomial.T (k + 1) : Λ) = LaurentPolynomial.T k * LaurentPolynomial.T 1
      exact LaurentPolynomial.T_add k 1
  constructor
  · rw [hv, Matrix.mulVec_smul, burau_two_fixed_boundary.1]
  · rw [hv, Matrix.mulVec_smul, burau_two_fixed_boundary.2]

end

end MathLibrary.Topology
