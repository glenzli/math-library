import MathLibrary.MathematicalControl.ObserverCompositeLyapunov
import MathLibrary.MathematicalControl.ScalarObserverFeedback

/-!
# The scalar composite observer energy exercise
-/

namespace MathLibrary.MathematicalControl

open Matrix WithLp
open scoped Matrix.Norms.L2Operator

noncomputable section

private abbrev ScalarLyapunovMatrix := Matrix (Fin 1) (Fin 1) ℝ

/-- The Lyapunov solution for the state block of the scalar exercise.
Math Workspace anchor: h-3f5316611464b4fe. -/
def scalarObserverCompositePc : ScalarLyapunovMatrix := !![1 / 4]

/-- The Lyapunov solution for the error block of the scalar exercise.
Math Workspace anchor: h-3f5316611464b4fe. -/
def scalarObserverCompositePo : ScalarLyapunovMatrix := !![1 / 6]

private theorem scalar_observer_lyapunov_equation (a : ℝ) (P : ScalarLyapunovMatrix) :
    ( !![a]ᵀ * P + P * !![a] = -1) ↔ 2 * a * P 0 0 = -1 := by
  constructor
  · intro h
    have he := congrArg (fun N : ScalarLyapunovMatrix => N 0 0) h
    norm_num [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply] at he
    linarith
  · intro h
    ext i j
    fin_cases i
    fin_cases j
    norm_num [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply]
    linarith

/-- The scalar state and error Lyapunov equations have exactly the two solutions in the answer.
Math Workspace anchor: h-3f5316611464b4fe. -/
theorem scalar_observer_composite_lyapunov_values (Pc Po : ScalarLyapunovMatrix) :
    ( !![-2]ᵀ * Pc + Pc * !![-2] = -1 ∧ !![-3]ᵀ * Po + Po * !![-3] = -1) ↔
      Pc = scalarObserverCompositePc ∧ Po = scalarObserverCompositePo := by
  rw [scalar_observer_lyapunov_equation, scalar_observer_lyapunov_equation]
  constructor
  · rintro ⟨hc, ho⟩
    have hv : Pc 0 0 = 1 / 4 := by linarith
    have hw : Po 0 0 = 1 / 6 := by linarith
    constructor
    · ext i j
      fin_cases i
      fin_cases j
      norm_num [scalarObserverCompositePc, hv]
    · ext i j
      fin_cases i
      fin_cases j
      norm_num [scalarObserverCompositePo, hw]
  · rintro ⟨rfl, rfl⟩
    norm_num [scalarObserverCompositePc, scalarObserverCompositePo]

/-- The actual scalar feedback coupling gives the threshold 9/8, so gamma equal to two is admissible.
Math Workspace anchor: h-3f5316611464b4fe. -/
theorem scalar_observer_composite_gamma :
    2 * ‖scalarObserverCompositePc * ((1 : ScalarLyapunovMatrix) * !![3])‖ ^ 2 = 9 / 8 ∧
      (9 / 8 : ℝ) < 2 := by
  have h : scalarObserverCompositePc * ((1 : ScalarLyapunovMatrix) * !![3]) =
      (3 / 4 : ℝ) • (1 : ScalarLyapunovMatrix) := by
    ext i j
    fin_cases i
    fin_cases j
    norm_num [scalarObserverCompositePc, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_one]
  rw [h]
  norm_num [norm_smul, Real.norm_eq_abs]

/-- Substitution in the composite certificate gives the scalar energy in the paired answer.
Math Workspace anchor: h-3f5316611464b4fe. -/
theorem scalar_observer_composite_energy_formula (x e : ℝ) :
    observerCompositeEnergy scalarObserverCompositePc scalarObserverCompositePo 2
      (WithLp.toLp 2 ![x]) (WithLp.toLp 2 ![e]) = x ^ 2 / 4 + e ^ 2 / 3 := by
  rw [observer_composite_energy_coordinates]
  norm_num [scalarObserverCompositePc, scalarObserverCompositePo, Matrix.mulVec, dotProduct, Fin.sum_univ_one]
  ring

/-- Along the actual scalar closed-loop equations, the displayed energy has the paired dissipation bound.
Math Workspace anchor: h-3f5316611464b4fe. -/
theorem scalar_observer_composite_dissipation (x e : ℝ → ℝ) (t : ℝ)
    (h : HasDerivAt (fun s => ![x s, e s]) (scalarObserverExerciseMatrix *ᵥ ![x t, e t]) t) :
    deriv (fun s => x s ^ 2 / 4 + e s ^ 2 / 3) t ≤ -x t ^ 2 / 2 - 7 * e t ^ 2 / 8 := by
  rw [scalar_observer_exercise_rhs] at h
  have hx : HasDerivAt x (-2 * x t + 3 * e t) t := by simpa using (hasDerivAt_pi.mp h) 0
  have he : HasDerivAt e (-3 * e t) t := by simpa using (hasDerivAt_pi.mp h) 1
  have hd := ((hx.pow 2).div_const 4).add ((he.pow 2).div_const 3)
  change HasDerivAt (fun s => x s ^ 2 / 4 + e s ^ 2 / 3) _ t at hd
  rw [hd.deriv]
  nlinarith [sq_nonneg (x t - (3 / 2 : ℝ) * e t)]

end

end MathLibrary.MathematicalControl
