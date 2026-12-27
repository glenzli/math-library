import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring
import MathLibrary.Combinatorics.LatinSquares.OrthogonalArrays

namespace MathLibrary.Combinatorics.LatinSquares

universe v

/-- Fill the cell with row x and column y by a * x + y. -/
def slope_square {R : Type*} [Mul R] [Add R] (a : R) (p : R × R) : R :=
  a * p.1 + p.2

/-- A unit slope gives a Latin square over a ring. A fixed row is a translation,
and a fixed column is multiplication by the unit followed by a translation. -/
theorem unit_slope_square_is_latin {R : Type*} [Ring R] {a : R} (ha : IsUnit a) :
    IsLatinSquare (slope_square a) := by
  obtain ⟨u, rfl⟩ := ha
  refine ⟨fun x ↦ (Equiv.addLeft ((u : R) * x)).bijective, fun y ↦ ?_⟩
  exact (Equiv.addRight y).bijective.comp u.mulLeft.bijective

/-- For distinct field slopes, the two symbol values determine the cell.
Subtract the equations to find the row, then substitute to find the column. -/
def slope_pair_equiv {F : Type*} [Field F] (a b : F) (hab : a ≠ b) : F × F ≃ F × F where
  toFun p := (slope_square a p, slope_square b p)
  invFun uv :=
    let x := (uv.1 - uv.2) * (a - b)⁻¹
    (x, uv.1 - a * x)
  left_inv := by
    rintro ⟨x, y⟩
    have hx : (slope_square a (x, y) - slope_square b (x, y)) * (a - b)⁻¹ = x := by
      dsimp [slope_square]
      rw [show a * x + y - (b * x + y) = (a - b) * x by ring]
      rw [mul_comm (a - b) x, mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hab), mul_one]
    dsimp only
    rw [hx]
    refine Prod.ext rfl ?_
    change slope_square a (x, y) - a * x = y
    dsimp [slope_square]
    ring
  right_inv := by
    rintro ⟨u, v⟩
    let x := (u - v) * (a - b)⁻¹
    have hx : (a - b) * x = u - v := by
      dsimp [x]
      rw [mul_comm (u - v), ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hab), one_mul]
    change (a * x + (u - a * x), b * x + (u - a * x)) = (u, v)
    refine Prod.ext ?_ ?_
    · change a * x + (u - a * x) = u
      ring
    · change b * x + (u - a * x) = v
      calc
        b * x + (u - a * x) = u - (a - b) * x := by ring
        _ = v := by
          rw [hx]
          ring

/-- The slope construction indexed by all nonzero elements of the field. -/
def nonzero_slope_family {F : Type*} [Field F] (a : {a : F // a ≠ 0}) : F × F → F :=
  slope_square a.val

/-- Reading the cell (1, 0) distinguishes any two slopes. -/
theorem nonzero_slope_family_injective {F : Type*} [Field F] :
    Function.Injective (nonzero_slope_family (F := F)) := by
  intro a b hab
  apply Subtype.ext
  simpa [nonzero_slope_family, slope_square] using congrFun hab (1, 0)

/-- Every nonzero slope gives a Latin square. Pairing different slopes gives the
bijection with explicit inverse. -/
theorem nonzero_slopes_mutually_orthogonal {F : Type*} [Field F] :
    IsMutuallyOrthogonal (nonzero_slope_family (F := F)) := by
  refine ⟨fun a ↦ unit_slope_square_is_latin (isUnit_iff_ne_zero.mpr a.property), ?_⟩
  intro a b hab
  exact (slope_pair_equiv a.val b.val (fun h ↦ hab (Subtype.ext h))).bijective

/-- The nonzero slopes of a finite field give exactly q - 1 mutually orthogonal
Latin squares and no family has more. Here q is the cardinality of the field. -/
theorem finite_field_slope_family_maximum {F : Type*} [Field F] [Finite F] :
    IsMutuallyOrthogonal (nonzero_slope_family (F := F)) ∧
    Nat.card {a : F // a ≠ 0} = Nat.card F - 1 ∧
    (∀ {I : Type v} [Finite I] (L : I → F × F → F), IsMutuallyOrthogonal L →
      Nat.card I ≤ Nat.card {a : F // a ≠ 0}) := by
  classical
  letI := Fintype.ofFinite F
  have hF : 2 ≤ Fintype.card F := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  have hcount : Fintype.card {a : F // a ≠ 0} = Fintype.card F - 1 := by
    rw [Fintype.card_subtype_compl (fun a : F ↦ a = 0), Fintype.card_subtype_eq]
  refine ⟨nonzero_slopes_mutually_orthogonal, ?_, ?_⟩
  · simpa only [Nat.card_eq_fintype_card] using hcount
  · intro I _ L hL
    letI := Fintype.ofFinite I
    simp only [Nat.card_eq_fintype_card]
    rw [hcount]
    exact mutually_orthogonal_card_le L hL hF

/-- The two slope squares over the three-element field have these two tables
in the order 0, 1, 2 for both rows and columns. -/
theorem zmod_three_slope_tables :
    (∀ x y : Fin 3, slope_square (1 : ZMod 3) (x, y) =
        !![0, 1, 2; 1, 2, 0; 2, 0, 1] x y) ∧
    (∀ x y : Fin 3, slope_square (2 : ZMod 3) (x, y) =
        !![0, 1, 2; 2, 0, 1; 1, 2, 0] x y) := by
  decide

/-- For slopes 1 and 2 modulo 3, the ordered symbol pair (2, 1) comes from cell (2, 0). -/
theorem zmod_three_pair_two_one :
    (slope_pair_equiv (1 : ZMod 3) 2 (by decide)).symm (2, 1) = (2, 0) := by
  decide

/-- An order-three family cannot contain a third mutually orthogonal Latin square. -/
theorem zmod_three_family_card_le_two {I : Type*} [Fintype I]
    (L : I → ZMod 3 × ZMod 3 → ZMod 3) (hL : IsMutuallyOrthogonal L) :
    Fintype.card I ≤ 2 := by
  simpa only [ZMod.card] using
    (mutually_orthogonal_card_le L hL (by
      rw [ZMod.card]
      decide))

/-- Modulo 4 the slopes 1 and 3 are units, but their difference is a nonunit.
The cells (0, 0) and (2, 2) give the same ordered pair. -/
theorem zmod_four_unit_slopes_fail_orthogonality :
    let stacked := fun p : ZMod 4 × ZMod 4 ↦
      (slope_square 1 p, slope_square 3 p)
    IsLatinSquare (slope_square (1 : ZMod 4)) ∧
    IsLatinSquare (slope_square (3 : ZMod 4)) ∧
    ¬ IsUnit ((3 : ZMod 4) - 1) ∧
    stacked (0, 0) = (0, 0) ∧ stacked (2, 2) = (0, 0) ∧
    ¬ Function.Bijective stacked := by
  let stacked := fun p : ZMod 4 × ZMod 4 ↦
    (slope_square 1 p, slope_square 3 p)
  have h₀ : stacked (0, 0) = (0, 0) := by decide
  have h₂ : stacked (2, 2) = (0, 0) := by decide
  have hne : ((0, 0) : ZMod 4 × ZMod 4) ≠ (2, 2) := by decide
  refine ⟨unit_slope_square_is_latin isUnit_one,
    unit_slope_square_is_latin ((ZMod.isUnit_iff_coprime 3 4).mpr (by decide)),
    ?_, h₀, h₂, fun h ↦ hne (h.1 (h₀.trans h₂.symm))⟩
  rw [show (3 : ZMod 4) - 1 = ↑(2 : ℕ) by decide, ZMod.isUnit_iff_coprime]
  decide

/-- Modulo 5 the slopes 2 and 3 give orthogonal Latin squares, and cell (2, 0)
is the unique source of the ordered pair (4, 1). -/
theorem zmod_five_slopes_two_three :
    let stacked := fun p : ZMod 5 × ZMod 5 ↦
      (slope_square 2 p, slope_square 3 p)
    IsLatinSquare (slope_square (2 : ZMod 5)) ∧
    IsLatinSquare (slope_square (3 : ZMod 5)) ∧
    Function.Bijective stacked ∧
    (∀ p, stacked p = (4, 1) ↔ p = (2, 0)) := by
  letI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let e := slope_pair_equiv (2 : ZMod 5) 3 (by decide)
  have hcell : e (2, 0) = (4, 1) := by decide
  refine ⟨unit_slope_square_is_latin (isUnit_iff_ne_zero.mpr (by decide)),
    unit_slope_square_is_latin (isUnit_iff_ne_zero.mpr (by decide)), e.bijective, ?_⟩
  intro p
  change e p = (4, 1) ↔ p = (2, 0)
  rw [← hcell]
  exact e.injective.eq_iff

/-- Stacking the slope-2 square with its translate by 1 misses the pair (0, 0). -/
theorem zmod_five_shifted_pair_omits_zero :
    let stacked := fun p : ZMod 5 × ZMod 5 ↦
      (slope_square 2 p, slope_square 2 p + 1)
    (∀ p, stacked p ≠ (0, 0)) ∧ ¬ Function.Surjective stacked := by
  let stacked := fun p : ZMod 5 × ZMod 5 ↦
    (slope_square 2 p, slope_square 2 p + 1)
  have hmissing (p) : stacked p ≠ (0, 0) := by
    intro hp
    have hfirst : slope_square (2 : ZMod 5) p = 0 := congrArg Prod.fst hp
    have hsecond : slope_square (2 : ZMod 5) p + 1 = 0 := congrArg Prod.snd hp
    rw [hfirst, zero_add] at hsecond
    exact (by decide : (1 : ZMod 5) ≠ 0) hsecond
  refine ⟨hmissing, ?_⟩
  intro h
  obtain ⟨p, hp⟩ := h (0, 0)
  exact hmissing p hp

end MathLibrary.Combinatorics.LatinSquares
