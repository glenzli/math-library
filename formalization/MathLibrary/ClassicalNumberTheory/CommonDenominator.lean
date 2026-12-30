import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Basic

namespace MathLibrary.ClassicalNumberTheory

/-- The actual least common multiple of the positive integers through n.
Math Workspace anchor: h-d8d218c8eeabec10 -/
def commonDenominator : ℕ → ℕ
  | 0 => 1
  | n+1 => Nat.lcm (commonDenominator n) (n+1)

/-- Exact divisibility characterization of the actual common denominator.
Math Workspace anchor: h-d8d218c8eeabec10 -/
theorem commonDenominator_dvd_iff (n m : ℕ) :
    commonDenominator n ∣ m ↔ ∀ k : ℕ, 0 < k → k ≤ n → k ∣ m := by
  induction n with
  | zero =>
    simp only [commonDenominator,one_dvd,true_iff]
    intro k hk hkn
    omega
  | succ n ih =>
    constructor
    · intro h k hk hkn
      have hn : commonDenominator n ∣ m :=
        (Nat.dvd_lcm_left _ _).trans h
      have hlast : n+1 ∣ m := (Nat.dvd_lcm_right _ _).trans h
      rcases lt_or_eq_of_le hkn with hlt | heq
      · exact ih.mp hn k hk (by omega)
      · rwa [heq]
    · intro h
      apply Nat.lcm_dvd
      · exact ih.mpr (fun k hk hkn => h k hk (by omega))
      · exact h (n+1) (by omega) (by omega)

/-- Actual D_2,D_3,D_5 and the precise divisibility failure for the
shorter half: the product for that half misses the prime three.
Math Workspace anchor: h-d8d218c8eeabec10 -/
theorem commonDenominator_five_exercise :
    commonDenominator 2 = 2 ∧ commonDenominator 3 = 6 ∧
    commonDenominator 5 = 60 ∧
    Nat.choose 5 2 = 10 ∧
    commonDenominator 3 * Nat.choose 5 2 = 60 ∧
    commonDenominator 5 ∣ commonDenominator 3 * Nat.choose 5 2 ∧
    commonDenominator 2 * Nat.choose 5 2 = 20 ∧
    ¬ commonDenominator 5 ∣ commonDenominator 2 * Nat.choose 5 2 ∧
    Nat.Prime 3 ∧ 3 ∣ commonDenominator 3 ∧
    ¬ 3 ∣ commonDenominator 2 * Nat.choose 5 2 ∧ 3 ≤ (5+1)/2 := by
  decide

end MathLibrary.ClassicalNumberTheory
