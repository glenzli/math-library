import MathLibrary.MathematicalControl.DiscreteReachability
import MathLibrary.MathematicalControl.FiniteHorizonRiccati
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Infinite-horizon quadratic cost

The infinite input sequence determines each finite state prefix. The quadratic cost takes
values in the extended nonnegative reals, including divergence to infinity.
-/

namespace MathLibrary.MathematicalControl

open Matrix
open scoped BigOperators Matrix ENNReal

noncomputable section

variable {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)

/-- The state at time k driven by one infinite input sequence.
Math Workspace anchor: h-0d1b1bf1595686ed. -/
def infiniteStateAt (initial : Fin n → ℝ) (inputs : ℕ → Fin m → ℝ) (k : ℕ) : Fin n → ℝ :=
  stateAt A B initial k (fun j => inputs j.val)

/-- The infinite path has the same one-step state update as each finite prefix.
Math Workspace anchor: h-0d1b1bf1595686ed. -/
theorem infiniteStateAt_succ (initial : Fin n → ℝ) (inputs : ℕ → Fin m → ℝ) (k : ℕ) :
    infiniteStateAt A B initial inputs (k + 1) = discreteStep A B (infiniteStateAt A B initial inputs k) (inputs k) := rfl

/-- The infinite-horizon cost, allowing an infinite sum of nonnegative stage costs.
Math Workspace anchor: h-0d1b1bf1595686ed. -/
def infiniteQuadraticCost (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (initial : Fin n → ℝ) (inputs : ℕ → Fin m → ℝ) : ℝ≥0∞ :=
  ∑' k : ℕ, ENNReal.ofReal
    (controlQuadratic Q (infiniteStateAt A B initial inputs k) + controlQuadratic R (inputs k))

/-- The extended cost is the supremum of the ordinary finite prefix costs.
Math Workspace anchor: h-0d1b1bf1595686ed. -/
theorem infiniteQuadraticCost_eq_iSup (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (initial : Fin n → ℝ) (inputs : ℕ → Fin m → ℝ) :
    infiniteQuadraticCost A B Q R initial inputs =
      ⨆ N : ℕ, ENNReal.ofReal (∑ k ∈ Finset.range N,
        (controlQuadratic Q (infiniteStateAt A B initial inputs k) + controlQuadratic R (inputs k))) := by
  rw [infiniteQuadraticCost, ENNReal.tsum_eq_iSup_nat]
  congr 1
  funext N
  rw [ENNReal.ofReal_sum_of_nonneg]
  intro k _
  exact add_nonneg
    (by simpa only [controlQuadratic, star_trivial] using hQ.dotProduct_mulVec_nonneg (infiniteStateAt A B initial inputs k))
    (by simpa only [controlQuadratic, star_trivial] using hR.dotProduct_mulVec_nonneg (inputs k))

/-- The input sequence obtained by applying one fixed linear feedback.
Math Workspace anchor: h-0d1b1bf1595686ed. -/
def infiniteFeedbackInputs (L : Matrix (Fin m) (Fin n) ℝ) (initial : Fin n → ℝ) (k : ℕ) : Fin m → ℝ :=
  -(L *ᵥ ((A - B * L) ^ k *ᵥ initial))

/-- The actual feedback trajectory is given by powers of the closed-loop matrix.
Math Workspace anchor: h-0d1b1bf1595686ed. -/
theorem infiniteStateAt_feedback (L : Matrix (Fin m) (Fin n) ℝ) (initial : Fin n → ℝ) (k : ℕ) :
    infiniteStateAt A B initial (infiniteFeedbackInputs A B L initial) k = (A - B * L) ^ k *ᵥ initial := by
  induction k with
  | zero => simp [infiniteStateAt, stateAt]
  | succ k ih =>
    rw [infiniteStateAt_succ, ih, infiniteFeedbackInputs, discreteStep, Matrix.mulVec_neg,
      ← sub_eq_add_neg, Matrix.mulVec_mulVec _ B L, ← Matrix.sub_mulVec, Matrix.mulVec_mulVec, ← pow_succ']

end

end MathLibrary.MathematicalControl
