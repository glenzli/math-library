import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FieldSimp

/-!
# A rational sequence whose value depends on the chosen ultrafilter

The two parity classes determine whether the sequence vanishes. On the odd
class it has a coordinatewise inverse and cannot be a diagonal rational.
-/

set_option autoImplicit false

open Filter

namespace MathLibrary.ModelTheory

private def alternatingRational (i : ℕ) : ℚ :=
  if Even i then 0 else (i : ℚ) + 1

private def alternatingInverse (i : ℕ) : ℚ :=
  if Even i then 0 else ((i : ℚ) + 1)⁻¹

/-- Math Workspace anchor: h-9d9cf6e183dd1ed1 (The even case).
The class of the alternating sequence is zero exactly when the even indices are large. -/
theorem alternating_rational_zero_iff_even_large (U : Ultrafilter ℕ) :
    (↑alternatingRational : Germ (U : Filter ℕ) ℚ) = 0 ↔ ∀ᶠ i : ℕ in U, Even i := by
  rw [← Germ.coe_zero, Germ.coe_eq]
  apply eventually_congr
  apply Eventually.of_forall
  intro i
  have positive : (0 : ℚ) < (i : ℚ) + 1 :=
    add_pos_of_nonneg_of_pos (Nat.cast_nonneg i) zero_lt_one
  simp [alternatingRational, ne_of_gt positive]

/-- Math Workspace anchor: h-9d9cf6e183dd1ed1 (The odd case).
On the odd indices the reciprocal is an inverse. That class equals no constant rational. -/
theorem alternating_rational_inverse_and_nondiagonal {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ cofinite) (oddLarge : ∀ᶠ i : ℕ in U, Odd i) :
    (↑alternatingRational : Germ (U : Filter ℕ) ℚ) ≠ 0 ∧
      (↑alternatingRational : Germ (U : Filter ℕ) ℚ) * ↑alternatingInverse = 1 ∧
      (∀ q : ℚ, (↑alternatingRational : Germ (U : Filter ℕ) ℚ) ≠ Germ.const q) := by
  refine ⟨?_, ?_, ?_⟩
  · intro zero
    have evenLarge := (alternating_rational_zero_iff_even_large U).mp zero
    apply (eventually_const (f := (U : Filter ℕ)) (p := False)).mp
    filter_upwards [evenLarge, oddLarge] with i even odd
    exact (Nat.not_even_iff_odd.mpr odd) even
  · rw [← Germ.coe_mul, ← Germ.coe_one, Germ.coe_eq]
    filter_upwards [oddLarge] with i odd
    have notEven := Nat.not_even_iff_odd.mpr odd
    have positive : (0 : ℚ) < (i : ℚ) + 1 :=
      add_pos_of_nonneg_of_pos (Nat.cast_nonneg i) zero_lt_one
    simp [alternatingRational, alternatingInverse, notEven, ne_of_gt positive]
  · intro q equal
    have agrees : ∀ᶠ i in U, alternatingRational i = q := Germ.coe_eq.mp equal
    let matching : Set ℕ := {i | (i : ℚ) + 1 = q}
    have matchingLarge : matching ∈ (U : Filter ℕ) := by
      filter_upwards [oddLarge, agrees] with i odd same
      simpa [matching, alternatingRational, Nat.not_even_iff_odd.mpr odd] using same
    have matchingFinite : matching.Finite :=
      Set.Subsingleton.finite fun a ha b hb => by
        change (a : ℚ) + 1 = q at ha
        change (b : ℚ) + 1 = q at hb
        exact_mod_cast add_right_cancel (ha.trans hb.symm)
    exact Filter.compl_notMem matchingLarge (hU matchingFinite.compl_mem_cofinite)

end MathLibrary.ModelTheory
