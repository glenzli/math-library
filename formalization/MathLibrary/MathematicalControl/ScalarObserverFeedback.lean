import MathLibrary.MathematicalControl.ObserverFeedbackSeparation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The scalar observer feedback exercise with two distinct decay rates
-/

namespace MathLibrary.MathematicalControl

open Matrix Set

noncomputable section

/-- The actual state and error generator at the specified scalar plant and gains.
Math Workspace anchor: h-05165df1f8737994. -/
def scalarObserverExerciseMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (observerFeedbackErrorMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 !![3] !![4])

/-- Substituting the gains gives the triangular generator in the paired answer.
Math Workspace anchor: h-05165df1f8737994. -/
theorem scalar_observer_exercise_matrix : scalarObserverExerciseMatrix = !![-2, 3; 0, -3] := by
  have h0 : (finSumFinEquiv (m := 1) (n := 1)).symm (0 : Fin 2) = Sum.inl 0 := rfl
  have h1 : (finSumFinEquiv (m := 1) (n := 1)).symm (1 : Fin 2) = Sum.inr 0 := rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [scalarObserverExerciseMatrix, observerFeedbackErrorMatrix, Matrix.reindex_apply,
      h0, h1, Matrix.one_apply, Matrix.mul_apply, Matrix.sub_apply, Fin.sum_univ_one]

/-- The two complex eigenvalues of the exercise generator are precisely −2 and −3.
Math Workspace anchor: h-05165df1f8737994. -/
theorem scalar_observer_exercise_spectrum (z : ℂ) :
    z ∈ spectrum ℂ (complexLift scalarObserverExerciseMatrix) ↔ z = -2 ∨ z = -3 := by
  have h : complexLift scalarObserverExerciseMatrix = !![-2, 3; 0, -3] := by
    rw [scalar_observer_exercise_matrix]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [complexLift]
  rw [h, spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Classical.not_not,
    Matrix.det_fin_two]
  let T : Matrix (Fin 2) (Fin 2) ℂ := algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) z - !![-2, 3; 0, -3]
  have hd : T 0 0 * T 1 1 - T 0 1 * T 1 0 = (z + 2) * (z + 3) := by
    simp [T, Algebra.algebraMap_eq_smul_one]
  change T 0 0 * T 1 1 - T 0 1 * T 1 0 = 0 ↔ z = -2 ∨ z = -3
  rw [hd, mul_eq_zero]
  constructor
  · rintro (hz | hz)
    · exact Or.inl (eq_neg_of_add_eq_zero_left hz)
    · exact Or.inr (eq_neg_of_add_eq_zero_left hz)
  · rintro (rfl | rfl) <;> norm_num

/-- The actual generator acts by the two scalar differential equations used in the solution.
Math Workspace anchor: h-05165df1f8737994. -/
theorem scalar_observer_exercise_rhs (x e : ℝ) :
    scalarObserverExerciseMatrix *ᵥ ![x, e] = ![-2 * x + 3 * e, -3 * e] := by
  rw [scalar_observer_exercise_matrix]
  funext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The state trajectory displayed in the paired answer.
Math Workspace anchor: h-05165df1f8737994. -/
def scalarObserverExerciseState (x₀ e₀ t : ℝ) : ℝ :=
  Real.exp (-2 * t) * (x₀ + 3 * (1 - Real.exp (-t)) * e₀)

/-- The error trajectory displayed in the paired answer.
Math Workspace anchor: h-05165df1f8737994. -/
def scalarObserverExerciseError (e₀ t : ℝ) : ℝ := e₀ * Real.exp (-3 * t)

/-- The stated formulas attain the two prescribed initial values.
Math Workspace anchor: h-05165df1f8737994. -/
theorem scalar_observer_exercise_initial (x₀ e₀ : ℝ) :
    scalarObserverExerciseState x₀ e₀ 0 = x₀ ∧ scalarObserverExerciseError e₀ 0 = e₀ := by
  simp [scalarObserverExerciseState, scalarObserverExerciseError]

/-- The stated formulas solve both coupled differential equations at every real time.
Math Workspace anchor: h-05165df1f8737994. -/
theorem scalar_observer_exercise_derivatives (x₀ e₀ t : ℝ) :
    HasDerivAt (scalarObserverExerciseState x₀ e₀)
      (-2 * scalarObserverExerciseState x₀ e₀ t + 3 * scalarObserverExerciseError e₀ t) t ∧
    HasDerivAt (scalarObserverExerciseError e₀) (-3 * scalarObserverExerciseError e₀ t) t := by
  have h₂ := ((hasDerivAt_id t).const_mul (-2 : ℝ)).exp
  have h₃ := ((hasDerivAt_id t).const_mul (-3 : ℝ)).exp
  have h₁ := (hasDerivAt_id t).neg.exp
  have hinner := (hasDerivAt_const t x₀).add
    ((((hasDerivAt_const t (1 : ℝ)).sub h₁).const_mul 3).mul_const e₀)
  have hfactor : Real.exp (-(t * 3)) = Real.exp (-(t * 2)) * Real.exp (-t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  constructor
  · convert h₂.mul hinner using 1
    all_goals simp [scalarObserverExerciseState, scalarObserverExerciseError]
    ring_nf
    rw [hfactor]
    ring
  · convert h₃.const_mul e₀ using 1
    simp [scalarObserverExerciseError]
    ring

private theorem scalar_difference_unique (a : ℝ) (f g : ℝ → ℝ) (h₀ : f 0 = g 0)
    (h : ∀ s ≥ 0, HasDerivWithinAt (fun r => f r - g r) (a * (f s - g s)) (Ici 0) s)
    (t : ℝ) (ht : 0 ≤ t) :
    f t = g t := by
  let w (s : ℝ) := Real.exp (-a * s) * (f s - g s)
  have hw (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt w 0 (Ici 0) s := by
    convert (((hasDerivAt_id s).const_mul (-a)).exp.hasDerivWithinAt.mul (h s hs)) using 1
    simp
    ring
  have hc : ContinuousOn w (Icc (0 : ℝ) t) :=
    fun r hr => (hw r hr.1).continuousWithinAt.mono (fun _ hs => hs.1)
  have he := constant_of_has_deriv_right_zero hc
    (fun r hr => (hw r hr.1).mono (fun _ hs => hr.1.trans hs)) t ⟨ht, le_rfl⟩
  have hz : w 0 = 0 := by simp [w, h₀]
  have hz' : Real.exp (-a * t) * (f t - g t) = 0 := he.trans hz
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz').resolve_left (Real.exp_ne_zero _))

/-- Every pair of trajectories satisfying the actual scalar equations has the displayed closed form.
Math Workspace anchor: h-05165df1f8737994. -/
theorem scalar_observer_exercise_trajectory (x e : ℝ → ℝ)
    (hx : ∀ t ≥ 0, HasDerivWithinAt x (-2 * x t + 3 * e t) (Ici 0) t)
    (he : ∀ t ≥ 0, HasDerivWithinAt e (-3 * e t) (Ici 0) t) (t : ℝ) (ht : 0 ≤ t) :
    x t = scalarObserverExerciseState (x 0) (e 0) t ∧ e t = scalarObserverExerciseError (e 0) t := by
  let e' := scalarObserverExerciseError (e 0)
  have he' : ∀ s ≥ 0, e s = e' s := by
    refine scalar_difference_unique (-3) e e' (scalar_observer_exercise_initial (x 0) (e 0)).2.symm ?_
    intro s hs
    convert (he s hs).sub (scalar_observer_exercise_derivatives (x 0) (e 0) s).2.hasDerivWithinAt using 1
    change -3 * (e s - e' s) = -3 * e s - -3 * e' s
    ring
  let x' := scalarObserverExerciseState (x 0) (e 0)
  refine ⟨?_, he' t ht⟩
  refine scalar_difference_unique (-2) x x' (scalar_observer_exercise_initial (x 0) (e 0)).1.symm ?_ t ht
  intro s hs
  convert (hx s hs).sub (scalar_observer_exercise_derivatives (x 0) (e 0) s).1.hasDerivWithinAt using 1
  change -2 * (x s - x' s) = -2 * x s + 3 * e s - (-2 * x' s + 3 * e' s)
  rw [he' s hs]
  ring

end

end MathLibrary.MathematicalControl
