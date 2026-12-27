import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Positive infinitesimals in a rational ultrapower

Strict comparison in the quotient is strict comparison on an ultrafilter
large set. The reciprocal and squared reciprocal give explicit representatives.
-/

set_option autoImplicit false

open Filter

namespace MathLibrary.ModelTheory

/-- Germs of rational sequences at an ultrafilter, with pointwise rational operations. -/
abbrev RationalUltrapower (U : Ultrafilter ℕ) := Germ (U : Filter ℕ) ℚ

theorem rationalUltrapower_lt_iff {U : Ultrafilter ℕ} (f g : ℕ → ℚ) :
    (↑f : RationalUltrapower U) < ↑g ↔ ∀ᶠ i in U, f i < g i := by
  rw [lt_iff_le_not_ge, Germ.coe_le, Germ.coe_le]
  change ((∀ᶠ i in U, f i ≤ g i) ∧ ¬ (∀ᶠ i in U, g i ≤ f i)) ↔ _
  rw [← Ultrafilter.eventually_not, ← eventually_and]
  exact eventually_congr (Eventually.of_forall fun _ => lt_iff_le_not_ge.symm)

theorem nat_ultrafilter_contains_tail {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ cofinite)
    (n : ℕ) : ∀ᶠ i : ℕ in U, n ≤ i := by
  apply hU
  rw [Nat.cofinite_eq_atTop]
  exact eventually_ge_atTop n

/-- The first reciprocal representative. -/
def reciprocalSequence (i : ℕ) : ℚ := 1 / ((i : ℚ) + 1)

/-- The representative that is smaller than every fixed positive integer fraction of the first. -/
def squaredReciprocalSequence (i : ℕ) : ℚ := 1 / ((i : ℚ) + 1)^2

/-- Math Workspace anchor: h-3d743bd60840fba7 (A positive infinitesimal).
The reciprocal of the index plus one gives a positive infinitesimal. -/
theorem reciprocal_is_positive_infinitesimal {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ cofinite) :
    0 < (↑reciprocalSequence : RationalUltrapower U) ∧
      ∀ r : ℚ, 0 < r → (↑reciprocalSequence : RationalUltrapower U) < Germ.const r := by
  constructor
  · rw [← Germ.coe_zero, rationalUltrapower_lt_iff]
    exact Eventually.of_forall fun i => one_div_pos.mpr (Nat.cast_add_one_pos i)
  · intro r hr
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
    apply (rationalUltrapower_lt_iff reciprocalSequence (fun _ => r)).mpr
    filter_upwards [nat_ultrafilter_contains_tail hU n] with i hi
    have order : (n : ℚ) + 1 ≤ i + 1 := by exact_mod_cast Nat.succ_le_succ hi
    exact (one_div_le_one_div_of_le (Nat.cast_add_one_pos n) order).trans_lt hn

/-- Math Workspace anchor: h-3d743bd60840fba7 (All positive integer fractions).
The squared reciprocal is positive and smaller than every fixed positive integer fraction of the reciprocal. -/
theorem squared_reciprocal_smaller_than_every_fraction {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ cofinite) :
    0 < (↑squaredReciprocalSequence : RationalUltrapower U) ∧
      ∀ k : ℕ, 0 < k → (↑squaredReciprocalSequence : RationalUltrapower U) <
        (↑reciprocalSequence : RationalUltrapower U) / Germ.const (k : ℚ) := by
  constructor
  · rw [← Germ.coe_zero, rationalUltrapower_lt_iff]
    exact Eventually.of_forall fun i => one_div_pos.mpr (pow_pos (Nat.cast_add_one_pos i) _)
  · intro k hk
    change (↑squaredReciprocalSequence : RationalUltrapower U) <
      (↑reciprocalSequence : RationalUltrapower U) / (↑(fun _ : ℕ => (k : ℚ)) : RationalUltrapower U)
    rw [← Germ.coe_div, rationalUltrapower_lt_iff]
    filter_upwards [nat_ultrafilter_contains_tail hU k] with i hi
    have castK : 0 < (k : ℚ) := Nat.cast_pos.mpr hk
    have iPos : 0 < (i : ℚ) + 1 := Nat.cast_add_one_pos i
    have kLess : (k : ℚ) < (i : ℚ) + 1 := by exact_mod_cast Nat.lt_succ_of_le hi
    have denominators : (k : ℚ)*((i : ℚ)+1) < ((i : ℚ)+1)^2 := by
      simpa only [pow_two] using mul_lt_mul_of_pos_right kLess iPos
    change 1 / ((i : ℚ)+1)^2 < (1 / ((i : ℚ)+1)) / (k : ℚ)
    calc
      _ < 1 / ((k : ℚ)*((i : ℚ)+1)) := one_div_lt_one_div_of_lt (mul_pos castK iPos) denominators
      _ = _ := by field_simp [ne_of_gt castK, ne_of_gt iPos]

/-- Math Workspace anchor: h-3d743bd60840fba7 (Excluding every diagonal rational).
The squared reciprocal is distinct from every constant class. -/
theorem squared_reciprocal_nondiagonal {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ cofinite) (r : ℚ) :
    (↑squaredReciprocalSequence : RationalUltrapower U) ≠ Germ.const r := by
  intro equal
  have pos := (squared_reciprocal_smaller_than_every_fraction hU).1
  rw [equal] at pos
  have rPos : 0 < r := by
    rw [← Germ.coe_zero] at pos
    exact eventually_const.mp ((rationalUltrapower_lt_iff (fun _ => 0) (fun _ => r)).mp pos)
  have z_lt_eps := (squared_reciprocal_smaller_than_every_fraction hU).2 1 (by decide)
  have z_lt_eps' : (↑squaredReciprocalSequence : RationalUltrapower U) <
      (↑reciprocalSequence : RationalUltrapower U) := by
    change _ < (↑reciprocalSequence : RationalUltrapower U) / 1 at z_lt_eps
    simpa only [div_one] using z_lt_eps
  have eps_lt_r := (reciprocal_is_positive_infinitesimal hU).2 r rPos
  exact (ne_of_lt (z_lt_eps'.trans eps_lt_r)) equal

end MathLibrary.ModelTheory
