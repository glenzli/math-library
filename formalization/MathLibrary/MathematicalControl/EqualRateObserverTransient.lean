import MathLibrary.MathematicalControl.LyapunovExamples
import MathLibrary.MathematicalControl.ObserverFeedbackSeparation
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The repeated-rate scalar observer transient

The feedback and observer both have rate one. Coupling produces a linear time factor
in the state, and the exact exponential bound at any smaller positive rate is attained.
-/

namespace MathLibrary.MathematicalControl

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- The state and error generator for the scalar example with both gains equal to two.
Math Workspace anchor: h-5a2a0e400432bfeb. -/
def equalRateObserverMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (observerFeedbackErrorMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 !![2] !![2])

/-- The specified closed loop has diagonal entries −1 and upper coupling two.
Math Workspace anchor: h-5a2a0e400432bfeb. -/
theorem equal_rate_observer_matrix : equalRateObserverMatrix = shearLyapunovGenerator 2 := by
  have h0 : (finSumFinEquiv (m := 1) (n := 1)).symm (0 : Fin 2) = Sum.inl 0 := rfl
  have h1 : (finSumFinEquiv (m := 1) (n := 1)).symm (1 : Fin 2) = Sum.inr 0 := rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [equalRateObserverMatrix, observerFeedbackErrorMatrix, shearLyapunovGenerator,
      Matrix.reindex_apply, h0, h1, Matrix.one_apply, Matrix.mul_apply, Matrix.sub_apply, Fin.sum_univ_one]

/-- The actual homogeneous flow gives both source formulas for arbitrary initial state and error.
Math Workspace anchor: h-5a2a0e400432bfeb. -/
theorem equal_rate_observer_flow (x₀ e₀ t : ℝ) :
    exp (t • equalRateObserverMatrix) *ᵥ ![x₀, e₀] =
      ![Real.exp (-t) * (x₀ + 2 * t * e₀), e₀ * Real.exp (-t)] := by
  rw [equal_rate_observer_matrix, shearLyapunov_transition, Matrix.smul_mulVec]
  funext i
  fin_cases i <;> simp [mul_comm]

/-- The physical state of the actual homogeneous flow from the exercise initial condition.
Math Workspace anchor: h-ae80e52213b04c8c. -/
def equalRateObserverExerciseState (t : ℝ) : ℝ :=
  (exp (t • equalRateObserverMatrix) *ᵥ ![0, 1]) 0

/-- Unit initial error and zero initial state give exactly the linear time factor.
Math Workspace anchor: h-ae80e52213b04c8c. -/
theorem equal_rate_observer_exercise_formula (t : ℝ) :
    equalRateObserverExerciseState t = 2 * t * Real.exp (-t) := by
  rw [equalRateObserverExerciseState, equal_rate_observer_flow]
  simp [mul_comm]

/-- No constant prefactor gives a bound with the common diagonal decay rate one.
Math Workspace anchor: h-ae80e52213b04c8c. -/
theorem equal_rate_observer_no_critical_bound :
    ¬ ∃ M : ℝ, ∀ (t : ℝ), 0 ≤ t → |equalRateObserverExerciseState t| ≤ M * Real.exp (-t) := by
  rintro ⟨M, hM⟩
  let t := max M 0 + 1
  have ht : 0 ≤ t := by
    dsimp [t]
    linarith [le_max_right M (0 : ℝ)]
  have h := hM t ht
  rw [equal_rate_observer_exercise_formula, abs_of_nonneg (by positivity)] at h
  have hc := le_of_mul_le_mul_right h (Real.exp_pos (-t))
  dsimp [t] at hc
  linarith [le_max_left M (0 : ℝ), le_max_right M (0 : ℝ)]

private theorem equal_rate_exercise_reweight (β t : ℝ) (ht : 0 ≤ t) :
    |equalRateObserverExerciseState t| = (2 * t * Real.exp (-((1 - β) * t))) * Real.exp (-β * t) := by
  rw [equal_rate_observer_exercise_formula, abs_of_nonneg (by positivity), mul_assoc (2 * t),
    ← Real.exp_add, show -((1 - β) * t) + -β * t = -t by ring]

private theorem equal_rate_scale (a : ℝ) (ha : a ≠ 0) (t : ℝ) :
    2 * t * Real.exp (-(a * t)) = (2 / a) * ((a * t) * Real.exp (-(a * t))) := by
  field_simp [ha]

private theorem equal_rate_prefactor (a : ℝ) :
    2 / a * Real.exp (-1) = 2 / (Real.exp 1 * a) := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_div, mul_comm a (Real.exp 1)]

/-- The paired solution's explicit prefactor gives the stated bound at each smaller positive rate.
Math Workspace anchor: h-ae80e52213b04c8c. -/
theorem equal_rate_observer_subcritical_bound (β : ℝ) (hβ : 0 < β ∧ β < 1) (t : ℝ) (ht : 0 ≤ t) :
    |equalRateObserverExerciseState t| ≤ (2 / (Real.exp 1 * (1 - β))) * Real.exp (-β * t) := by
  have ha := sub_pos.mpr hβ.2
  rw [equal_rate_exercise_reweight β t ht, equal_rate_scale (1 - β) ha.ne' t,
    ← equal_rate_prefactor (1 - β)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.mul_exp_neg_le_exp_neg_one _) (by positivity)) (Real.exp_pos _).le

/-- The bound is attained at the source's maximizing time, so its prefactor is sharp.
Math Workspace anchor: h-ae80e52213b04c8c. -/
theorem equal_rate_observer_subcritical_attainment (β : ℝ) (hβ : 0 < β ∧ β < 1) :
    let t := 1 / (1 - β)
    0 ≤ t ∧ |equalRateObserverExerciseState t| = (2 / (Real.exp 1 * (1 - β))) * Real.exp (-β * t) := by
  let t := 1 / (1 - β)
  have ha := sub_pos.mpr hβ.2
  have ht : 0 ≤ t := by
    dsimp [t]
    positivity
  have hat : (1 - β) * t = 1 := mul_div_cancel₀ 1 ha.ne'
  refine ⟨ht, ?_⟩
  change |equalRateObserverExerciseState t| = (2 / (Real.exp 1 * (1 - β))) * Real.exp (-β * t)
  rw [equal_rate_exercise_reweight β t ht, equal_rate_scale (1 - β) ha.ne' t, hat, one_mul,
    equal_rate_prefactor]

end

end MathLibrary.MathematicalControl
