import MathLibrary.MathematicalControl.ContinuousLyapunovStability

/-!
# Error dynamics of a Luenberger observer

The plant and observer use the same input at every time. Subtracting their derivatives
eliminates that input and yields the homogeneous error generator.
-/

namespace MathLibrary.MathematicalControl

open Matrix NormedSpace WithLp
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {n m p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (L : Matrix (Fin n) (Fin p) ℝ)

/-- The full-order observer vector field with known input and measured output.
Math Workspace anchor: h-1aaf5de0f70b1a5f. -/
def luenbergerObserverRhs (estimate : Fin n → ℝ) (input : Fin m → ℝ) (output : Fin p → ℝ) : Fin n → ℝ :=
  A *ᵥ estimate + B *ᵥ input + L *ᵥ (output - C *ᵥ estimate)

/-- The difference of the plant and observer vector fields has generator A − LC.
Math Workspace anchor: h-1aaf5de0f70b1a5f. -/
theorem luenbergerObserver_error_rhs (state estimate : Fin n → ℝ) (input : Fin m → ℝ) :
    (A *ᵥ state + B *ᵥ input) - luenbergerObserverRhs A B C L estimate input (C *ᵥ state) =
      (A - L * C) *ᵥ (state - estimate) := by
  simp only [luenbergerObserverRhs, Matrix.sub_mulVec, Matrix.mulVec_sub, ← Matrix.mulVec_mulVec]
  abel

/-- Subtracting differentiable trajectories yields the autonomous error differential equation.
Math Workspace anchor: h-1aaf5de0f70b1a5f. -/
theorem luenbergerObserver_error_hasDerivAt (state estimate : ℝ → EuclideanSpace ℝ (Fin n)) (input : Fin m → ℝ)
    (t : ℝ)
    (hx : HasDerivAt state (WithLp.toLp 2 (A *ᵥ WithLp.ofLp (state t) + B *ᵥ input)) t)
    (hh : HasDerivAt estimate (WithLp.toLp 2 (luenbergerObserverRhs A B C L (WithLp.ofLp (estimate t)) input
      (C *ᵥ WithLp.ofLp (state t)))) t) :
    HasDerivAt (fun s => state s - estimate s) ((A - L * C).toEuclideanLin (state t - estimate t)) t := by
  have h := hx.sub hh
  rw [← WithLp.toLp_sub, luenbergerObserver_error_rhs] at h
  simpa only [Matrix.toLpLin_apply, WithLp.ofLp_sub] using h

/-- The homogeneous observer error has uniform exponential decay exactly for Hurwitz error matrix.
Math Workspace anchor: h-1aaf5de0f70b1a5f. -/
theorem luenbergerObserver_error_decay_iff (hn : 0 < n) :
    IsHurwitz (A - L * C) ↔ ∃ M ≥ 1, ∃ α > 0, ∀ t : ℝ, 0 ≤ t →
      ‖exp (t • (A - L * C))‖ ≤ M * Real.exp (-α * t) :=
  isHurwitz_iff_uniform_exponential_decay (A - L * C) hn

end

end MathLibrary.MathematicalControl
