import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ENNReal.Real
import Mathlib.Data.Nat.Factorial.Basic

namespace MathLibrary.Analysis.WhitneyFiniteOrder

open Set
open scoped BigOperators ENNReal

/-- The Taylor expression for the derivative of order `j` of the jet based at `p`. -/
noncomputable def jetTaylor (m j : ℕ) (f : ℕ → ℝ → ℝ) (p x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1 - j), (f (j + k) p / (k.factorial : ℝ)) * (x - p) ^ k

/-- The normalized Whitney remainder between two points of a real jet. -/
noncomputable def jetRemainderRatio (m j : ℕ) (f : ℕ → ℝ → ℝ) (p q : ℝ) : ℝ :=
  |f j q - jetTaylor m j f p q| / |q - p| ^ (m - j)

/-- The supremum over all permitted points and derivative orders. The empty
supremum is zero, and an unbounded set of normalized remainders has value infinity. -/
noncomputable def jetRemainderModulus (m : ℕ) (E : Set ℝ) (f : ℕ → ℝ → ℝ) (r : ℝ) : ℝ≥0∞ :=
  sSup {v : ℝ≥0∞ | ∃ p ∈ E, ∃ q ∈ E, ∃ j ≤ m,
    0 < |q - p| ∧ |q - p| ≤ r ∧ v = ENNReal.ofReal (jetRemainderRatio m j f p q)}

theorem jetTaylor_self {m j : ℕ} (hj : j ≤ m) (f : ℕ → ℝ → ℝ) (p : ℝ) :
    jetTaylor m j f p p = f j p := by
  rw [jetTaylor, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    simp [zero_pow hk]
  · intro h
    exact False.elim (h (Finset.mem_range.mpr (Nat.sub_pos_of_lt (Nat.lt_succ_of_le hj))))

theorem jetRemainderRatio_nonneg (m j : ℕ) (f : ℕ → ℝ → ℝ) (p q : ℝ) :
    0 ≤ jetRemainderRatio m j f p q :=
  div_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg _) _)

theorem ofReal_jetRemainderRatio_le_modulus {m j : ℕ} {E : Set ℝ} {f : ℕ → ℝ → ℝ}
    {p q r : ℝ} (hp : p ∈ E) (hq : q ∈ E) (hj : j ≤ m)
    (hDistance : 0 < |q - p|) (hRadius : |q - p| ≤ r) :
    ENNReal.ofReal (jetRemainderRatio m j f p q) ≤ jetRemainderModulus m E f r :=
  le_sSup ⟨p, hp, q, hq, j, hj, hDistance, hRadius, rfl⟩

theorem jetRemainderModulus_le_iff {m : ℕ} {E : Set ℝ} {f : ℕ → ℝ → ℝ} {r : ℝ}
    {b : ℝ≥0∞} :
    jetRemainderModulus m E f r ≤ b ↔
      ∀ p ∈ E, ∀ q ∈ E, ∀ j ≤ m, 0 < |q - p| → |q - p| ≤ r →
        ENNReal.ofReal (jetRemainderRatio m j f p q) ≤ b := by
  constructor
  · intro h p hp q hq j hj hDistance hRadius
    exact (ofReal_jetRemainderRatio_le_modulus hp hq hj hDistance hRadius).trans h
  · intro h
    apply sSup_le
    rintro _ ⟨p, hp, q, hq, j, hj, hDistance, hRadius, rfl⟩
    exact h p hp q hq j hj hDistance hRadius

theorem jetRemainderModulus_mono (m : ℕ) (E : Set ℝ) (f : ℕ → ℝ → ℝ) :
    Monotone (jetRemainderModulus m E f) := by
  intro r t hrt
  apply jetRemainderModulus_le_iff.mpr
  intro p hp q hq j hj hDistance hRadius
  exact ofReal_jetRemainderRatio_le_modulus hp hq hj hDistance (hRadius.trans hrt)

theorem jetRemainderModulus_eq_zero_of_nonpos (m : ℕ) (E : Set ℝ) (f : ℕ → ℝ → ℝ)
    {r : ℝ} (hr : r ≤ 0) : jetRemainderModulus m E f r = 0 := by
  apply le_antisymm _ bot_le
  apply jetRemainderModulus_le_iff.mpr
  intro p _ q _ j _ hDistance hRadius
  exact False.elim ((not_lt_of_ge (hRadius.trans hr)) hDistance)

end MathLibrary.Analysis.WhitneyFiniteOrder
