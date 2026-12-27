import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.AdjoinRoot
import MathLibrary.Combinatorics.LatinSquares.AffineConstructions.SlopeSquares

namespace MathLibrary.Combinatorics.LatinSquares.BinaryArrays

/-- The four binary addresses in row order. -/
def binary_addresses : Fin 4 → ZMod 2 × ZMod 2 :=
  ![(0, 0), (0, 1), (1, 0), (1, 1)]

/-- Each address occurs in exactly one of the four rows. -/
theorem binary_addresses_bijective : Function.Bijective binary_addresses := by
  unfold Function.Bijective Function.Injective Function.Surjective
  decide

/-- The symbol at the address (x,y) is x+y in the two-element field. -/
def binary_square : ZMod 2 × ZMod 2 → ZMod 2 :=
  slope_square 1

/-- The specified array, using two address columns and one binary symbol column. -/
def binary_array : Fin 4 → Sum Bool Unit → ZMod 2 := fun r ↦
  array_of_squares (fun _ : Unit ↦ binary_square) (binary_addresses r)

/-- The displayed four rows, their even parity, and the array dimensions. -/
theorem binary_array_data :
    (∀ r : Fin 4,
      (binary_array r (.inl false), binary_array r (.inl true), binary_array r (.inr ())) =
        ![(0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0)] r) ∧
    (∀ r : Fin 4, binary_array r (.inl false) + binary_array r (.inl true) +
      binary_array r (.inr ()) = 0) ∧
    Fintype.card (Fin 4) = 4 ∧ Fintype.card (Sum Bool Unit) = 3 ∧ Fintype.card (ZMod 2) = 2 := by
  refine ⟨by decide, by decide, ?_⟩
  simp [Fintype.card_sum, ZMod.card]

/-- The binary array satisfies the strength-two, index-one orthogonal-array condition. -/
theorem binary_array_is_orthogonal : IsOrthogonalArray binary_array := by
  have hLatin : IsLatinSquare binary_square := unit_slope_square_is_latin isUnit_one
  have hfamily : IsMutuallyOrthogonal (fun _ : Unit ↦ binary_square) := by
    refine ⟨fun _ ↦ hLatin, ?_⟩
    intro i j hij
    exact (hij (Subsingleton.elim i j)).elim
  exact (orthogonal_array_reindex_rows_iff _ (Equiv.ofBijective _ binary_addresses_bijective)).mpr
    ((array_of_squares_is_orthogonal_iff _).mpr hfamily)

/-- Reading the symbol column using the first two columns as addresses recovers
the displayed order-two Latin square. -/
theorem binary_array_address_square :
    squares_of_array binary_array binary_array_is_orthogonal () = binary_square ∧
      ∀ i j : Fin 2, binary_square (i, j) = !![0, 1; 1, 0] i j := by
  refine ⟨?_, by decide⟩
  funext p
  exact congrArg binary_square
    ((address_equiv binary_array binary_array_is_orthogonal).apply_symm_apply p)

/-- An array on the two symbols cannot have four columns with the same strength
and index, irrespective of its choice of rows. -/
theorem binary_array_cannot_have_four_columns {R : Type*} [Fintype R]
    (A : R → Fin 4 → ZMod 2) : ¬ IsOrthogonalArray A := by
  intro hA
  have hbound := (orthogonal_array_column_bound A hA (by simp) (by simp [ZMod.card])).1
  simp only [Fintype.card_fin, ZMod.card] at hbound
  omega

open Polynomial

noncomputable section

/-- The quadratic used to construct the four-element field. -/
def gf4_polynomial : Polynomial (ZMod 2) := X ^ 2 + X + 1

/-- The defining polynomial has degree two. -/
theorem gf4_polynomial_natDegree : gf4_polynomial.natDegree = 2 := by
  have h₂ : (X ^ 2 : Polynomial (ZMod 2)).natDegree = 2 := by simp
  have hX : (X : Polynomial (ZMod 2)).natDegree < (X ^ 2 : Polynomial (ZMod 2)).natDegree := by
    rw [natDegree_X, h₂]
    decide
  have h₂X : (X ^ 2 + X : Polynomial (ZMod 2)).natDegree = 2 :=
    (natDegree_add_eq_left_of_natDegree_lt hX).trans h₂
  have h₁ : (1 : Polynomial (ZMod 2)).natDegree < (X ^ 2 + X : Polynomial (ZMod 2)).natDegree := by
    rw [natDegree_one, h₂X]
    decide
  rw [gf4_polynomial, natDegree_add_eq_left_of_natDegree_lt h₁, h₂X]

/-- Neither element of the two-element field is a root, so the quadratic is irreducible. -/
theorem gf4_polynomial_irreducible : Irreducible gf4_polynomial := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [gf4_polynomial_natDegree]
    decide
  · have h : ∀ x : ZMod 2, x ^ 2 + x + 1 ≠ 0 := by decide
    intro x hx
    apply h x
    simpa only [IsRoot, gf4_polynomial, eval_add, eval_pow, eval_X, eval_one] using hx

instance gf4_irreducible_fact : Fact (Irreducible gf4_polynomial) :=
  ⟨gf4_polynomial_irreducible⟩

/-- The actual quotient of the polynomial ring by X²+X+1. -/
abbrev FourElementField := AdjoinRoot gf4_polynomial

/-- The image of X in the quotient field. -/
def gf4_alpha : FourElementField := AdjoinRoot.root gf4_polynomial

/-- The quotient has the standard power basis with generator alpha. -/
def gf4_power_basis : PowerBasis (ZMod 2) FourElementField :=
  AdjoinRoot.powerBasis gf4_polynomial_irreducible.ne_zero

instance gf4_finite : Finite FourElementField :=
  Finite.of_injective gf4_power_basis.basis.equivFun gf4_power_basis.basis.equivFun.injective

/-- The power basis gives exactly four elements. -/
theorem gf4_card : Nat.card FourElementField = 4 := by
  rw [Nat.card_congr gf4_power_basis.basis.equivFun.toEquiv]
  change Nat.card (Fin gf4_polynomial.natDegree → ZMod 2) = 4
  rw [gf4_polynomial_natDegree, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  decide

/-- The base-field embedding gives characteristic two. -/
theorem gf4_add_self (x : FourElementField) : x + x = 0 := by
  have hone : (1 : FourElementField) + 1 = 0 := by
    simpa only [map_add, map_one, map_zero] using
      congrArg (AdjoinRoot.of gf4_polynomial) (show (1 : ZMod 2) + 1 = 0 by decide)
  calc
    x + x = ((1 : FourElementField) + 1) * x := by rw [add_mul, one_mul]
    _ = 0 := by rw [hone, zero_mul]

/-- Reducing the defining relation gives alpha² = alpha + 1. -/
theorem gf4_alpha_sq : gf4_alpha ^ 2 = gf4_alpha + 1 := by
  have hroot : gf4_alpha ^ 2 + gf4_alpha + 1 = 0 := by
    simpa only [gf4_polynomial, gf4_alpha, eval₂_add, eval₂_X_pow, eval₂_X, eval₂_one] using
      AdjoinRoot.eval₂_root gf4_polynomial
  apply add_right_cancel (c := gf4_alpha + 1)
  calc
    gf4_alpha ^ 2 + (gf4_alpha + 1) = 0 := by rw [← add_assoc, hroot]
    _ = (gf4_alpha + 1) + (gf4_alpha + 1) := (gf4_add_self _).symm

/-- Alpha and alpha + 1 multiply to one. -/
theorem gf4_alpha_mul_alpha_add_one : gf4_alpha * (gf4_alpha + 1) = 1 := by
  calc
    gf4_alpha * (gf4_alpha + 1) = gf4_alpha ^ 2 + gf4_alpha := by ring
    _ = 1 := by rw [gf4_alpha_sq, add_comm gf4_alpha 1, add_assoc, gf4_add_self, add_zero]

/-- The other nontrivial square reduces to alpha. -/
theorem gf4_alpha_add_one_sq : (gf4_alpha + 1) ^ 2 = gf4_alpha := by
  calc
    (gf4_alpha + 1) ^ 2 = gf4_alpha ^ 2 + (gf4_alpha + gf4_alpha) + 1 := by ring
    _ = gf4_alpha := by rw [gf4_add_self, add_zero, gf4_alpha_sq, add_assoc, gf4_add_self, add_zero]

theorem gf4_alpha_nonzero : gf4_alpha ≠ 0 := by
  intro h
  have hprod := gf4_alpha_mul_alpha_add_one
  rw [h, zero_mul] at hprod
  exact zero_ne_one hprod

theorem gf4_alpha_add_one_nonzero : gf4_alpha + 1 ≠ 0 := by
  intro h
  have hprod := gf4_alpha_mul_alpha_add_one
  rw [h, mul_zero] at hprod
  exact zero_ne_one hprod

/-- The four distinct listed values exhaust the quotient. -/
theorem gf4_elements (x : FourElementField) :
    x = 0 ∨ x = 1 ∨ x = gf4_alpha ∨ x = gf4_alpha + 1 := by
  classical
  letI := Fintype.ofFinite FourElementField
  let E : Finset FourElementField := {0, 1, gf4_alpha, gf4_alpha + 1}
  have hα₁ : gf4_alpha ≠ 1 := fun h ↦ gf4_alpha_add_one_nonzero
    (by rw [h, gf4_add_self])
  have hβ₁ : gf4_alpha + 1 ≠ 1 := by
    intro h
    exact gf4_alpha_nonzero (add_right_cancel (h.trans (zero_add (1 : FourElementField)).symm))
  have hβα : gf4_alpha + 1 ≠ gf4_alpha := by
    intro h
    exact one_ne_zero (add_left_cancel (h.trans (add_zero gf4_alpha).symm))
  have h₀ : (0 : FourElementField) ∉ ({1, gf4_alpha, gf4_alpha + 1} : Finset FourElementField) := by
    simp [gf4_alpha_nonzero.symm, gf4_alpha_add_one_nonzero.symm]
  have h₁ : (1 : FourElementField) ∉ ({gf4_alpha, gf4_alpha + 1} : Finset FourElementField) := by
    simp [hα₁.symm, hβ₁.symm]
  have hα : gf4_alpha ∉ ({gf4_alpha + 1} : Finset FourElementField) := by
    simpa only [Finset.mem_singleton] using hβα.symm
  have hE : E.card = 4 := by
    dsimp [E]
    rw [Finset.card_insert_of_notMem h₀, Finset.card_insert_of_notMem h₁,
      Finset.card_insert_of_notMem hα, Finset.card_singleton]
  have huniv : E = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [hE, Finset.card_univ, ← Nat.card_eq_fintype_card, gf4_card]
  have hx : x ∈ E := huniv.symm ▸ Finset.mem_univ x
  simpa only [E, Finset.mem_insert, Finset.mem_singleton] using hx

/-- The nonzero elements are 1, alpha, and alpha + 1, with the indicated inverses. -/
theorem gf4_nonzero_elements_and_inverses :
    (∀ a : FourElementField, a ≠ 0 → a = 1 ∨ a = gf4_alpha ∨ a = gf4_alpha + 1) ∧
    (1 : FourElementField)⁻¹ = 1 ∧ gf4_alpha⁻¹ = gf4_alpha + 1 ∧
    (gf4_alpha + 1)⁻¹ = gf4_alpha := by
  refine ⟨fun a ha ↦ (gf4_elements a).resolve_left ha, inv_one, ?_, ?_⟩
  · exact inv_eq_of_mul_eq_one_right gf4_alpha_mul_alpha_add_one
  · exact inv_eq_of_mul_eq_one_right (by
      rw [mul_comm]
      exact gf4_alpha_mul_alpha_add_one)

universe u

/-- All three nonzero slopes give distinct pairwise orthogonal Latin squares,
and the established upper bound rules out a larger family. -/
theorem gf4_slope_family_maximum :
    IsMutuallyOrthogonal (nonzero_slope_family (F := FourElementField)) ∧
    Function.Injective (nonzero_slope_family (F := FourElementField)) ∧
    Nat.card {a : FourElementField // a ≠ 0} = 3 ∧
    (∀ {I : Type u} [Finite I] (L : I → FourElementField × FourElementField → FourElementField),
      IsMutuallyOrthogonal L → Nat.card I ≤ 3) := by
  obtain ⟨horth, hcard, hmax⟩ := finite_field_slope_family_maximum (F := FourElementField)
  have hthree : Nat.card {a : FourElementField // a ≠ 0} = 3 := by rw [hcard, gf4_card]
  refine ⟨horth, nonzero_slope_family_injective, hthree, ?_⟩
  intro I _ L hL
  exact hthree ▸ hmax L hL

/-- The pair of symbols (1,alpha) for slopes alpha and alpha + 1 occurs exactly
at row alpha + 1 and column zero. -/
theorem gf4_ordered_pair_cell (p : FourElementField × FourElementField) :
    (slope_square gf4_alpha p, slope_square (gf4_alpha + 1) p) = (1, gf4_alpha) ↔
      p = (gf4_alpha + 1, 0) := by
  have hne : gf4_alpha ≠ gf4_alpha + 1 := by
    intro h
    exact zero_ne_one (add_left_cancel ((add_zero gf4_alpha).trans h))
  let e := slope_pair_equiv gf4_alpha (gf4_alpha + 1) hne
  have hcell : e (gf4_alpha + 1, 0) = (1, gf4_alpha) := by
    change (gf4_alpha * (gf4_alpha + 1) + 0, (gf4_alpha + 1) * (gf4_alpha + 1) + 0) = _
    rw [add_zero, add_zero, gf4_alpha_mul_alpha_add_one, ← pow_two, gf4_alpha_add_one_sq]
  change e p = (1, gf4_alpha) ↔ p = (gf4_alpha + 1, 0)
  rw [← hcell]
  exact e.injective.eq_iff

end

end MathLibrary.Combinatorics.LatinSquares.BinaryArrays
