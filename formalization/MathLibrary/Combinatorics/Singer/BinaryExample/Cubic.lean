import MathLibrary.Combinatorics.Singer.Construction.SingerDifferenceSet
import MathLibrary.Combinatorics.Singer.TraceKernel
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.FinCases

/-!
# The binary cubic Singer example

The extension is the actual quotient by `X³ + X + 1`, and the generator is
the class of `X`. Its three trace-zero residue labels are 1, 2 and 4.
-/

namespace MathLibrary.Combinatorics.Singer.BinaryExample

open Polynomial
open scoped Pointwise

noncomputable section

/-- The polynomial defining the binary cubic extension. -/
def cubicPolynomial : (ZMod 2)[X] := X ^ 3 + X + 1

theorem cubic_polynomial_degree : cubicPolynomial.natDegree = 3 := by
  have hsmall : (X + 1 : (ZMod 2)[X]).natDegree ≤ 1 :=
    (natDegree_add_le X 1).trans (by simp)
  rw [cubicPolynomial, add_assoc,
    natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_pow]; omega), natDegree_X_pow]

theorem cubic_polynomial_irreducible : Irreducible cubicPolynomial := by
  refine irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [cubic_polynomial_degree]
    decide
  · intro x
    change cubicPolynomial.eval x ≠ 0
    fin_cases x <;> simp only [cubicPolynomial, eval_add, eval_X_pow, eval_X, eval_one] <;> decide

instance cubicPolynomialFact : Fact (Irreducible cubicPolynomial) := ⟨cubic_polynomial_irreducible⟩

/-- The quotient model of the eight-element field. -/
abbrev BinaryCubic := AdjoinRoot cubicPolynomial

instance binaryCubicFiniteModule : Module.Finite (ZMod 2) BinaryCubic :=
  (AdjoinRoot.powerBasis cubic_polynomial_irreducible.ne_zero).finite

instance binaryCubicFinite : Finite BinaryCubic := Module.finite_of_finite (ZMod 2)

theorem binary_cubic_degree : Module.finrank (ZMod 2) BinaryCubic = 3 := by
  rw [(AdjoinRoot.powerBasis cubic_polynomial_irreducible.ne_zero).finrank,
    AdjoinRoot.powerBasis_dim, cubic_polynomial_degree]

theorem binary_cubic_card : Nat.card BinaryCubic = 8 := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), binary_cubic_degree, Nat.card_zmod]
  decide

/-- The class of `X` in the original quotient model. -/
def theta : BinaryCubic := AdjoinRoot.root cubicPolynomial

theorem theta_cubic_relation : theta ^ 3 + theta + 1 = 0 := by
  simpa only [cubicPolynomial, eval₂_add, eval₂_X_pow, eval₂_X, eval₂_one, theta] using
    AdjoinRoot.eval₂_root cubicPolynomial

private theorem two_zero : (2 : BinaryCubic) = 0 := by
  simpa only [map_ofNat, map_zero] using congrArg (algebraMap (ZMod 2) BinaryCubic)
    (show (2 : ZMod 2) = 0 by decide)

private theorem add_self_zero (x : BinaryCubic) : x + x = 0 := by
  rw [← two_mul, two_zero, zero_mul]

theorem theta_ne_zero : theta ≠ 0 := by
  intro h
  exact (one_ne_zero : (1 : BinaryCubic) ≠ 0) (by simpa [h] using theta_cubic_relation)

theorem theta_ne_one : theta ≠ 1 := by
  intro h
  have hc := theta_cubic_relation
  rw [h, one_pow, add_self_zero (1 : BinaryCubic), zero_add] at hc
  exact one_ne_zero hc

theorem theta_cube : theta ^ 3 = theta + 1 := by
  calc
    theta ^ 3 = theta ^ 3 + ((theta + 1) + (theta + 1)) := by rw [add_self_zero, add_zero]
    _ = (theta ^ 3 + theta + 1) + (theta + 1) := by ac_rfl
    _ = theta + 1 := by rw [theta_cubic_relation, zero_add]

theorem theta_fourth : theta ^ 4 = theta ^ 2 + theta := by
  calc
    theta ^ 4 = theta ^ 3 * theta := pow_succ theta 3
    _ = theta ^ 2 + theta := by rw [theta_cube, add_mul, one_mul, pow_two]

/-- The nonzero residue class `theta`, considered as a unit. -/
def thetaUnit : BinaryCubicˣ := Units.mk0 theta theta_ne_zero

@[simp]
theorem thetaUnit_coe : (thetaUnit : BinaryCubic) = theta := rfl

theorem binary_units_card : Nat.card BinaryCubicˣ = 7 := by
  rw [Nat.card_units, binary_cubic_card]

theorem thetaUnit_order : orderOf thetaUnit = 7 := by
  have hd := orderOf_dvd_natCard thetaUnit
  rw [binary_units_card] at hd
  rcases (Nat.dvd_prime (show Nat.Prime 7 by decide)).mp hd with h | h
  · have hunit : thetaUnit = 1 := orderOf_eq_one_iff.mp h
    exact (theta_ne_one (congrArg (fun u : BinaryCubicˣ => (u : BinaryCubic)) hunit)).elim
  · exact h

theorem thetaUnit_generates : ∀ u : BinaryCubicˣ, u ∈ Subgroup.zpowers thetaUnit := by
  have hTop : Subgroup.zpowers thetaUnit = ⊤ :=
    Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, thetaUnit_order, binary_units_card])
  intro u
  rw [hTop]
  exact Subgroup.mem_top u

private theorem theta_seventh : theta ^ 7 = 1 := by
  have h := pow_orderOf_eq_one thetaUnit
  rw [thetaUnit_order] at h
  simpa only [Units.val_pow_eq_pow_val, thetaUnit_coe, Units.val_one] using
    congrArg (fun u : BinaryCubicˣ => (u : BinaryCubic)) h

private theorem theta_eighth : theta ^ 8 = theta := by
  calc
    theta ^ 8 = theta ^ 7 * theta := pow_succ theta 7
    _ = theta := by rw [theta_seventh, one_mul]

private theorem theta_power_sum_zero : theta + theta ^ 2 + theta ^ 4 = 0 := by
  rw [theta_fourth]
  calc
    theta + theta ^ 2 + (theta ^ 2 + theta) =
        (theta + theta) + (theta ^ 2 + theta ^ 2) := by ac_rfl
    _ = 0 := by rw [add_self_zero, add_self_zero, zero_add]

theorem theta_trace_zero : Algebra.trace (ZMod 2) BinaryCubic theta = 0 := by
  apply (trace_eq_zero_iff_power_sum (ZMod 2) BinaryCubic binary_cubic_degree theta).mpr
  simpa only [Nat.card_zmod] using theta_power_sum_zero

theorem theta_squared_trace_zero : Algebra.trace (ZMod 2) BinaryCubic (theta ^ 2) = 0 := by
  apply (trace_eq_zero_iff_power_sum (ZMod 2) BinaryCubic binary_cubic_degree _).mpr
  rw [Nat.card_zmod, ← pow_mul, ← pow_mul]
  change theta ^ 2 + theta ^ 4 + theta ^ 8 = 0
  rw [theta_eighth]
  calc
    theta ^ 2 + theta ^ 4 + theta = theta + theta ^ 2 + theta ^ 4 := by ac_rfl
    _ = 0 := theta_power_sum_zero

theorem theta_fourth_trace_zero : Algebra.trace (ZMod 2) BinaryCubic (theta ^ 4) = 0 := by
  apply (trace_eq_zero_iff_power_sum (ZMod 2) BinaryCubic binary_cubic_degree _).mpr
  rw [Nat.card_zmod, ← pow_mul, ← pow_mul]
  change theta ^ 4 + theta ^ 8 + theta ^ 16 = 0
  have h16 : theta ^ 16 = theta ^ 2 := by
    rw [show theta ^ 16 = (theta ^ 8) ^ 2 from pow_mul theta 8 2, theta_eighth]
  rw [theta_eighth, h16]
  calc
    theta ^ 4 + theta + theta ^ 2 = theta + theta ^ 2 + theta ^ 4 := by ac_rfl
    _ = 0 := theta_power_sum_zero

private theorem theta_powers_injective : Set.InjOn (fun i : ℕ => theta ^ i) (Set.Iio 7) := by
  intro i hi j hj hp
  have hInj := pow_injOn_Iio_orderOf (x := thetaUnit)
  rw [thetaUnit_order] at hInj
  apply hInj hi hj
  apply Units.ext
  simpa only [Units.val_pow_eq_pow_val, thetaUnit_coe] using hp

/-- The three displayed powers exhaust the nonzero vectors of the trace kernel. -/
theorem binary_trace_zero_iff (x : BinaryCubic) :
    Algebra.trace (ZMod 2) BinaryCubic x = 0 ↔ x = 0 ∨ x = theta ∨ x = theta ^ 2 ∨ x = theta ^ 4 := by
  classical
  let candidates : Finset BinaryCubic := {0, theta, theta ^ 2, theta ^ 4}
  let zeroSet : Set BinaryCubic := {z | Algebra.trace (ZMod 2) BinaryCubic z = 0}
  have finiteZero : zeroSet.Finite := Set.toFinite zeroSet
  have contained : candidates ⊆ finiteZero.toFinset := by
    intro z hz
    simp only [candidates, Finset.mem_insert, Finset.mem_singleton] at hz
    rw [Set.Finite.mem_toFinset]
    rcases hz with rfl | rfl | rfl | rfl
    · exact map_zero _
    · exact theta_trace_zero
    · exact theta_squared_trace_zero
    · exact theta_fourth_trace_zero
  have zeroCount : finiteZero.toFinset.card = 4 := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    change Nat.card ↥(Algebra.trace (ZMod 2) BinaryCubic).ker = 4
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2),
      trace_kernel_finrank (ZMod 2) BinaryCubic binary_cubic_degree, Nat.card_zmod]
    decide
  have neqPowers {i j : ℕ} (hi : i < 7) (hj : j < 7) (hij : i ≠ j) : theta ^ i ≠ theta ^ j :=
    fun h => hij (theta_powers_injective hi hj h)
  have h12 : theta ≠ theta ^ 2 := by
    simpa only [pow_one] using (neqPowers (i := 1) (j := 2) (by decide) (by decide) (by decide))
  have h14 : theta ≠ theta ^ 4 := by
    simpa only [pow_one] using (neqPowers (i := 1) (j := 4) (by decide) (by decide) (by decide))
  have h24 : theta ^ 2 ≠ theta ^ 4 := neqPowers (by decide) (by decide) (by decide)
  have h0 : 0 ∉ ({theta, theta ^ 2, theta ^ 4} : Finset BinaryCubic) := by
    simp [Ne.symm theta_ne_zero, Ne.symm (pow_ne_zero 2 theta_ne_zero),
      Ne.symm (pow_ne_zero 4 theta_ne_zero)]
  have h1 : theta ∉ ({theta ^ 2, theta ^ 4} : Finset BinaryCubic) := by simp [h12, h14]
  have h2 : theta ^ 2 ∉ ({theta ^ 4} : Finset BinaryCubic) := by simp [h24]
  have candidatesCount : candidates.card = 4 := by
    dsimp only [candidates]
    rw [Finset.card_insert_of_notMem h0, Finset.card_insert_of_notMem h1,
      Finset.card_insert_of_notMem h2, Finset.card_singleton]
  have exactSet : candidates = finiteZero.toFinset :=
    Finset.eq_of_subset_of_card_le contained (by rw [candidatesCount, zeroCount])
  have hmem : x ∈ finiteZero.toFinset ↔ x ∈ candidates := by rw [exactSet]
  simpa only [Set.Finite.mem_toFinset, Set.mem_setOf_eq, zeroSet, candidates, Finset.mem_insert,
    Finset.mem_singleton] using hmem

private theorem binary_label_count :
    Nat.card (ZMod 2) ^ 2 + Nat.card (ZMod 2) + 1 = 7 := by
  rw [Nat.card_zmod]
  decide

/-- The labels of the actual general Singer construction in the binary cubic model,
written in `ZMod 7`. -/
def binary_trace_labels : Finset (ZMod 7) :=
  (singer_difference_set (ZMod 2) BinaryCubic binary_cubic_degree thetaUnit thetaUnit_generates).map
    (ZMod.ringEquivCongr binary_label_count).toEquiv.toEmbedding

theorem mem_binary_trace_labels_natCast (i : ℕ) :
    (i : ZMod 7) ∈ binary_trace_labels ↔ Algebra.trace (ZMod 2) BinaryCubic (theta ^ i) = 0 := by
  have hCast :
      (ZMod.ringEquivCongr binary_label_count).toEquiv.toEmbedding
        ((i : ℤ) : ZMod (Nat.card (ZMod 2) ^ 2 + Nat.card (ZMod 2) + 1)) = (i : ZMod 7) := by
    simpa only [Int.cast_natCast] using ZMod.ringEquivCongr_intCast binary_label_count (i : ℤ)
  rw [binary_trace_labels, ← hCast, Finset.mem_map']
  have h := mem_singer_difference_set_intCast (ZMod 2) BinaryCubic binary_cubic_degree thetaUnit
    thetaUnit_generates (i : ℤ)
  simpa only [Int.cast_natCast, zpow_natCast, Units.val_pow_eq_pow_val, thetaUnit_coe] using h

theorem binary_trace_labels_card : binary_trace_labels.card = 3 := by
  have h := (singer_is_difference_set (ZMod 2) BinaryCubic binary_cubic_degree thetaUnit
    thetaUnit_generates).1
  simpa only [binary_trace_labels, Finset.card_map, Nat.card_zmod] using h

/-- The exact trace-zero label set of the binary cubic extension. -/
theorem binary_trace_labels_eq : binary_trace_labels = ({1, 2, 4} : Finset (ZMod 7)) := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact (mem_binary_trace_labels_natCast 1).mpr (by simpa only [pow_one] using theta_trace_zero)
    · exact (mem_binary_trace_labels_natCast 2).mpr theta_squared_trace_zero
    · exact (mem_binary_trace_labels_natCast 4).mpr theta_fourth_trace_zero
  · have h : ({1, 2, 4} : Finset (ZMod 7)).card = 3 := by decide
    rw [binary_trace_labels_card, h]

theorem binary_trace_labels_translate :
    binary_trace_labels = (1 : ZMod 7) +ᵥ ({0, 1, 3} : Finset (ZMod 7)) := by
  rw [binary_trace_labels_eq]
  decide

end

end MathLibrary.Combinatorics.Singer.BinaryExample
