import MathLibrary.MathematicalControl.FiniteHorizonRiccatiExercises

/-!
# Monotonicity of constant-weight Riccati values

The zero-terminal Riccati iterates are the finite-horizon value matrices and increase
in quadratic-form order as the horizon is extended.
-/

namespace MathLibrary.MathematicalControl

open Matrix

noncomputable section

variable {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)

/-- Iteration of the Riccati map with constant weights and zero terminal matrix.
Math Workspace anchor: h-b01603afe7f0fa4f. -/
def stationaryRiccatiIterate : ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => 0
  | N + 1 => riccatiStep A B Q R (stationaryRiccatiIterate N)

/-- The stationary iteration calculates the actual value matrix of the finite-horizon problem.
Math Workspace anchor: h-b01603afe7f0fa4f. -/
theorem stationaryRiccatiIterate_eq_finite (N k : ℕ) : stationaryRiccatiIterate A B Q R N =
    riccatiValueMatrix A B (fun _ => Q) (fun _ => R) 0 N k := by
  induction N generalizing k with
  | zero => rfl
  | succ N ih =>
    change riccatiStep A B Q R (stationaryRiccatiIterate A B Q R N) =
      riccatiStep A B Q R (riccatiValueMatrix A B (fun _ => Q) (fun _ => R) 0 N (k + 1))
    rw [ih (k + 1)]

/-- Every stationary finite-horizon iterate is positive semidefinite.
Math Workspace anchor: h-b01603afe7f0fa4f. -/
theorem stationaryRiccatiIterate_posSemidef (N : ℕ) (hQ : Q.PosSemidef) (hR : R.PosDef) :
    (stationaryRiccatiIterate A B Q R N).PosSemidef := by
  rw [stationaryRiccatiIterate_eq_finite A B Q R N 0]
  exact riccatiValueMatrix_posSemidef A B (fun _ => Q) (fun _ => R) 0 N 0
    Matrix.PosSemidef.zero (fun _ _ _ => hQ) (fun _ _ _ => hR)

/-- Increasing the horizon by one step increases the value matrix in quadratic-form order.
Math Workspace anchor: h-b01603afe7f0fa4f. -/
theorem stationaryRiccatiIterate_succ_sub_posSemidef (N : ℕ) (hQ : Q.PosSemidef) (hR : R.PosDef) :
    (stationaryRiccatiIterate A B Q R (N + 1) - stationaryRiccatiIterate A B Q R N).PosSemidef := by
  induction N with
  | zero =>
    simpa only [stationaryRiccatiIterate, sub_zero] using
      riccatiStep_posSemidef A B hQ hR Matrix.PosSemidef.zero
  | succ N ih =>
    have hp := stationaryRiccatiIterate_posSemidef A B Q R N hQ hR
    exact riccatiValueMatrix_terminal_mono A B (fun _ => Q) (fun _ => R) 1 0 hp ih
      (fun _ _ _ => hQ) (fun _ _ _ => hR)

/-- All ordered pairs of horizons give ordered value matrices.
Math Workspace anchor: h-b01603afe7f0fa4f. -/
theorem stationaryRiccatiIterate_sub_posSemidef (hQ : Q.PosSemidef) (hR : R.PosDef)
    {N M : ℕ} (hNM : N ≤ M) :
    (stationaryRiccatiIterate A B Q R M - stationaryRiccatiIterate A B Q R N).PosSemidef := by
  induction M, hNM using Nat.le_induction with
  | base => simpa only [sub_self] using (Matrix.PosSemidef.zero (n := Fin n) (R := ℝ))
  | succ M _ ih =>
    have hs := stationaryRiccatiIterate_succ_sub_posSemidef A B Q R M hQ hR
    have he : stationaryRiccatiIterate A B Q R (M + 1) - stationaryRiccatiIterate A B Q R N =
        (stationaryRiccatiIterate A B Q R (M + 1) - stationaryRiccatiIterate A B Q R M) +
        (stationaryRiccatiIterate A B Q R M - stationaryRiccatiIterate A B Q R N) := by abel
    rw [he]
    exact hs.add ih

end

end MathLibrary.MathematicalControl
