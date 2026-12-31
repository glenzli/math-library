import MathLibrary.MathematicalControl.FiniteObservability
import MathLibrary.MathematicalControl.LuenbergerObserverError
import Mathlib.Tactic.FinCases

/-!
# Two-state observer examples

The two measurements certify observability in the coupled example. The diagonal
plant illustrates the exact restriction imposed by an unobserved state.
-/

namespace MathLibrary.MathematicalControl

open Matrix
open scoped Matrix

noncomputable section

private def coupledObserverA : Matrix (Fin 2) (Fin 2) ℝ := !![-2, 1; 1, -2]
private def firstCoordinateC : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
private def coupledObserverGain : Matrix (Fin 2) (Fin 1) ℝ := !![3; 3]

/-- The first two readings distinguish every initial state of the coupled plant.
Math Workspace anchor: h-2ea208f080eaa502. -/
theorem coupledObserver_observable : observable coupledObserverA firstCoordinateC := by
  rw [observable_iff_kernel_at_dimension]
  refine bot_unique fun x hx => ?_
  have h := (mem_observationKernel_iff coupledObserverA firstCoordinateC x 2).mp hx
  have h0 := congrFun (h 0) (0 : Fin 1)
  have h1 := congrFun (h 1) (0 : Fin 1)
  rw [outputAt_eq_power] at h0 h1
  norm_num [coupledObserverA, firstCoordinateC, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.one_apply] at h0 h1
  change x = 0
  funext i
  fin_cases i
  · exact h0
  · change x 1 = 0
    linarith

/-- The stated gain places exactly the two complex eigenvalues at −3 and −4.
Math Workspace anchor: h-2ea208f080eaa502. -/
theorem coupledObserver_error_spectrum (z : ℂ) :
    z ∈ spectrum ℂ (complexLift (coupledObserverA - coupledObserverGain * firstCoordinateC)) ↔
      z = -3 ∨ z = -4 := by
  have hm : complexLift (coupledObserverA - coupledObserverGain * firstCoordinateC) = !![-5, 1; -2, -2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [complexLift, coupledObserverA, coupledObserverGain, firstCoordinateC, Matrix.mul_apply]
  rw [hm, spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Classical.not_not, Matrix.det_fin_two]
  let T : Matrix (Fin 2) (Fin 2) ℂ := algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) z - !![-5, 1; -2, -2]
  have hd : T 0 0 * T 1 1 - T 0 1 * T 1 0 = (z + 3) * (z + 4) := by
    simp [T, Algebra.algebraMap_eq_smul_one]
    ring
  change T 0 0 * T 1 1 - T 0 1 * T 1 0 = 0 ↔ z = -3 ∨ z = -4
  rw [hd, mul_eq_zero]
  constructor
  · rintro (h | h)
    · exact Or.inl (eq_neg_of_add_eq_zero_left h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  · rintro (rfl | rfl) <;> norm_num

private def diagonalObserverA (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, a]

private theorem lowerObserver_spectrum (a d c : ℝ) (z : ℂ) :
    z ∈ spectrum ℂ (!![(a : ℂ), 0; (c : ℂ), (d : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ) ↔
      z = (a : ℂ) ∨ z = (d : ℂ) := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Classical.not_not, Matrix.det_fin_two]
  simp [Algebra.algebraMap_eq_smul_one, mul_eq_zero, sub_eq_zero]

/-- The observed diagonal multiplier can be shifted, while the hidden multiplier is unchanged.
Math Workspace anchor: h-3325eb480bad4cec. -/
theorem diagonalObserver_hurwitz_iff (a l₀ l₁ : ℝ) :
    IsHurwitz (diagonalObserverA a - (!![l₀; l₁] : Matrix (Fin 2) (Fin 1) ℝ) * firstCoordinateC) ↔
      1 < l₀ ∧ a < 0 := by
  have hmat : complexLift (diagonalObserverA a - (!![l₀; l₁] : Matrix (Fin 2) (Fin 1) ℝ) * firstCoordinateC) =
      !![((1 - l₀ : ℝ) : ℂ), 0; ((-l₁ : ℝ) : ℂ), (a : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [complexLift, diagonalObserverA, firstCoordinateC, Matrix.mul_apply]
  unfold IsHurwitz
  rw [hmat]
  simp only [lowerObserver_spectrum]
  constructor
  · intro h
    have hl := h ((1 - l₀ : ℝ) : ℂ) (Or.inl rfl)
    have ha := h (a : ℂ) (Or.inr rfl)
    simp only [Complex.ofReal_re] at hl ha
    exact ⟨by linarith, ha⟩
  · rintro ⟨hl, ha⟩ _ (rfl | rfl)
    · simpa only [Complex.ofReal_re] using (show 1 - l₀ < 0 by linarith)
    · simpa only [Complex.ofReal_re] using ha

/-- Exactly the gains with first entry greater than one stabilize the −3 hidden mode.
Math Workspace anchor: h-3325eb480bad4cec. -/
theorem diagonalObserver_all_gains (l₀ l₁ : ℝ) :
    IsHurwitz (diagonalObserverA (-3) - (!![l₀; l₁] : Matrix (Fin 2) (Fin 1) ℝ) * firstCoordinateC) ↔ 1 < l₀ := by
  rw [diagonalObserver_hurwitz_iff]
  norm_num

/-- A hidden zero eigenvalue excludes exponential decay for all these gains.
Math Workspace anchor: h-3325eb480bad4cec. -/
theorem diagonalObserver_hidden_zero (l₀ l₁ : ℝ) :
    ¬ IsHurwitz (diagonalObserverA 0 - (!![l₀; l₁] : Matrix (Fin 2) (Fin 1) ℝ) * firstCoordinateC) := by
  rw [diagonalObserver_hurwitz_iff]
  simp

/-- No number of successive readings contains the second initial coordinate.
Math Workspace anchor: h-77a53dca24227891. -/
theorem diagonalObserver_hidden_readings (a : ℝ) (x : Fin 2 → ℝ) (k : ℕ) :
    outputAt (diagonalObserverA a) firstCoordinateC x k = ![x 0] := by
  rw [outputAt_eq_power]
  unfold diagonalObserverA
  rw [Matrix.diagonal_pow]
  funext i
  fin_cases i
  simp [firstCoordinateC, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.diagonal]

/-- The worked diagonal example is unobservable, but the specified observer is stable.
Math Workspace anchor: h-77a53dca24227891. -/
theorem diagonalObserver_worked_example :
    ¬ observable (diagonalObserverA (-3)) firstCoordinateC ∧
    diagonalObserverA (-3) - (!![2; 0] : Matrix (Fin 2) (Fin 1) ℝ) * firstCoordinateC =
      Matrix.diagonal ![-1, -3] ∧
    IsHurwitz (diagonalObserverA (-3) - (!![2; 0] : Matrix (Fin 2) (Fin 1) ℝ) * firstCoordinateC) ∧
    (∀ a > 0, ∀ l₀ l₁, ¬ IsHurwitz
      (diagonalObserverA a - (!![l₀; l₁] : Matrix (Fin 2) (Fin 1) ℝ) * firstCoordinateC)) := by
  refine ⟨?_, ?_, (diagonalObserver_all_gains 2 0).2 (by norm_num), ?_⟩
  · rw [observable_iff_kernel_at_dimension]
    intro h
    let e : Fin 2 → ℝ := ![0, 1]
    have he : e ∈ observationKernel (diagonalObserverA (-3)) firstCoordinateC 2 :=
      (mem_observationKernel_iff (diagonalObserverA (-3)) firstCoordinateC e 2).2 (fun k => by
        rw [diagonalObserver_hidden_readings]
        funext i
        fin_cases i
        rfl)
    rw [h, Submodule.mem_bot] at he
    have hh := congrFun he 1
    norm_num [e] at hh
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [diagonalObserverA, firstCoordinateC, Matrix.mul_apply]
  · intro a ha l₀ l₁ hh
    exact ha.not_gt ((diagonalObserver_hurwitz_iff a l₀ l₁).1 hh).2

end

end MathLibrary.MathematicalControl
