import MathLibrary.MathematicalControl.FiniteHorizonRiccati
import MathLibrary.MathematicalControl.OneStepQuadraticControl
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Finite-horizon quadratic control exercises

Terminal-weight monotonicity, the two-round example with bounded inputs, and the
scalar comparison of Riccati feedback, the costate, and the trajectory excess.
-/

namespace MathLibrary.MathematicalControl

open Matrix
open scoped Matrix

noncomputable section

section TerminalWeight

variable {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
  (Q : ℕ → Matrix (Fin n) (Fin n) ℝ) (R : ℕ → Matrix (Fin m) (Fin m) ℝ)
  {first second : Matrix (Fin n) (Fin n) ℝ}

/-- Increasing only the terminal weight increases the cost of each prescribed input list.
Math Workspace anchor: h-a1550d986c074d39. -/
theorem finiteQuadraticCost_terminal_le (h : (second - first).PosSemidef)
    (inputs : List (Fin m → ℝ)) (k : ℕ) (x : Fin n → ℝ) :
    finiteQuadraticCost A B Q R first inputs k x ≤ finiteQuadraticCost A B Q R second inputs k x := by
  induction inputs generalizing k x with
  | nil =>
    have hx := h.dotProduct_mulVec_nonneg x
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at hx
    exact sub_nonneg.mp hx
  | cons u inputs ih =>
    exact add_le_add (le_refl _) (ih (k + 1) (A *ᵥ x + B *ᵥ u))

/-- The Riccati value matrices preserve the quadratic-form order of terminal weights.
Math Workspace anchor: h-a1550d986c074d39. -/
theorem riccatiValueMatrix_terminal_mono (N k : ℕ) (hf : first.PosSemidef)
    (h : (second - first).PosSemidef)
    (hQ : ∀ j, k ≤ j → j < k + N → (Q j).PosSemidef)
    (hR : ∀ j, k ≤ j → j < k + N → (R j).PosDef) :
    (riccatiValueMatrix A B Q R second N k - riccatiValueMatrix A B Q R first N k).PosSemidef := by
  have hs : second.PosSemidef := sub_add_cancel second first ▸ h.add hf
  have hp₁ := riccatiValueMatrix_posSemidef A B Q R first N k hf hQ hR
  have hp₂ := riccatiValueMatrix_posSemidef A B Q R second N k hs hQ hR
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hp₂.1.sub hp₁.1, ?_⟩
  intro x
  let inputs := riccatiOptimalSequence A B Q R second N k x
  have hlen : inputs.length = N := riccatiOptimalSequence_length A B Q R second N k x
  have hlower := (finiteQuadraticCost_optimal A B Q R first N k x hf hQ hR inputs hlen).1
  have heq := (finiteQuadraticCost_optimal A B Q R second N k x hs hQ hR inputs hlen).2.mpr rfl
  have hcompare := hlower.trans ((finiteQuadraticCost_terminal_le A B Q R h inputs k x).trans_eq heq)
  simpa only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, controlQuadratic] using sub_nonneg.mpr hcompare

private def comparisonA : Matrix (Fin 1) (Fin 1) ℝ := !![1]
private def comparisonB : Matrix (Fin 1) (Fin 1) ℝ := !![-1]
private def comparisonR : Matrix (Fin 1) (Fin 1) ℝ := !![1]
private def comparisonTerminal : Matrix (Fin 1) (Fin 1) ℝ := !![1]

/-- The source example increases the terminal weight from zero to one while decreasing the gain.
Math Workspace anchor: h-a1550d986c074d39. -/
theorem riccatiFeedback_terminal_counterexample :
    comparisonTerminal.PosSemidef ∧
    riccatiFeedback comparisonA comparisonB comparisonR 0 = 0 ∧
    riccatiFeedback comparisonA comparisonB comparisonR comparisonTerminal = !![-1 / 2] ∧
    riccatiFeedback comparisonA comparisonB comparisonR comparisonTerminal 0 0 <
      riccatiFeedback comparisonA comparisonB comparisonR 0 0 0 := by
  have ht : comparisonTerminal = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    norm_num [comparisonTerminal, Matrix.one_apply]
  have hp : comparisonTerminal.PosSemidef := ht ▸ Matrix.PosSemidef.one
  have h₀ : riccatiFeedback comparisonA comparisonB comparisonR 0 = 0 := by simp [riccatiFeedback]
  let S := riccatiInputWeight comparisonB comparisonR comparisonTerminal
  have hS : S = !![2] := by
    ext i j
    fin_cases i
    fin_cases j
    norm_num [S, riccatiInputWeight, comparisonB, comparisonR, comparisonTerminal, Matrix.mul_apply]
  have hdet : IsUnit S.det := by
    rw [hS, Matrix.det_fin_one, isUnit_iff_ne_zero]
    norm_num
  have hk : S * !![-1 / 2] = comparisonBᵀ * comparisonTerminal * comparisonA := by
    rw [hS]
    ext i j
    fin_cases i
    fin_cases j
    norm_num [comparisonA, comparisonB, comparisonTerminal, Matrix.mul_apply]
  have h₁ : riccatiFeedback comparisonA comparisonB comparisonR comparisonTerminal = !![-1 / 2] := by
    change S⁻¹ * (comparisonBᵀ * comparisonTerminal * comparisonA) = !![-1 / 2]
    rw [← hk, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  refine ⟨hp, h₀, h₁, ?_⟩
  rw [h₀, h₁]
  norm_num

end TerminalWeight

private def scalarUnitInputWeight (p : ℝ) : ℝ := 1 + p
private def scalarUnitGain (p : ℝ) : ℝ := p / scalarUnitInputWeight p

section FreeTerminal

private def freeTerminalLastValue : ℝ := scalarOneStepValueCoefficient 1 1 1 1 0
private def freeTerminalFirstValue : ℝ := scalarOneStepValueCoefficient 1 1 1 1 freeTerminalLastValue
private def freeTerminalFirstInput : ℝ := scalarOneStepInput 1 1 1 freeTerminalLastValue 2
private def freeTerminalSecondState : ℝ := 2 + freeTerminalFirstInput
private def freeTerminalLastInput : ℝ := scalarOneStepInput 1 1 1 0 freeTerminalSecondState

/-- The example with zero terminal weight has the two stated feedback gains and states.
Math Workspace anchor: h-32653f41d03b1497. -/
theorem freeTerminalTwoRound_feedback :
    scalarUnitGain 0 = 0 ∧ freeTerminalLastValue = 1 ∧
    scalarUnitGain freeTerminalLastValue = 1 / 2 ∧ freeTerminalFirstValue = 3 / 2 ∧
    freeTerminalFirstInput = -1 ∧ freeTerminalLastInput = 0 ∧
    freeTerminalSecondState = 1 ∧ freeTerminalSecondState + freeTerminalLastInput = 1 := by
  norm_num [scalarUnitGain, scalarUnitInputWeight, freeTerminalLastValue, freeTerminalFirstValue, freeTerminalFirstInput,
    freeTerminalSecondState, freeTerminalLastInput, scalarOneStepInput, scalarOneStepValueCoefficient]

/-- The original cost of the two-round example with initial state two and zero terminal weight.
Math Workspace anchor: h-32653f41d03b1497. -/
def freeTerminalTwoRoundCost (u₀ u₁ : ℝ) : ℝ := 2 ^ 2 + u₀ ^ 2 + (2 + u₀) ^ 2 + u₁ ^ 2

/-- The original cost has the unique minimum six at the two feedback inputs.
Math Workspace anchor: h-32653f41d03b1497. -/
theorem freeTerminalTwoRound_optimal (u₀ u₁ : ℝ) :
    6 ≤ freeTerminalTwoRoundCost u₀ u₁ ∧
      (freeTerminalTwoRoundCost u₀ u₁ = 6 ↔ u₀ = freeTerminalFirstInput ∧ u₁ = freeTerminalLastInput) := by
  have h : freeTerminalTwoRoundCost u₀ u₁ = 6 + 2 * (u₀ + 1) ^ 2 + u₁ ^ 2 := by
    unfold freeTerminalTwoRoundCost
    ring
  obtain ⟨_, _, _, _, hfirst, hlast, _, _⟩ := freeTerminalTwoRound_feedback
  rw [h, hfirst, hlast]
  have hu₀ := sq_nonneg (u₀ + 1)
  have hu₁ := sq_nonneg u₁
  refine ⟨by linarith, ?_⟩
  constructor
  · intro heq
    have h₀ : (u₀ + 1) ^ 2 = 0 := by linarith
    have h₁ : u₁ ^ 2 = 0 := by linarith
    exact ⟨by linarith [sq_eq_zero_iff.mp h₀], sq_eq_zero_iff.mp h₁⟩
  · rintro ⟨rfl, rfl⟩
    norm_num

end FreeTerminal

section BoundedControls

/-- The original two-round cost after substituting the terminal state.
Math Workspace anchor: h-f394cea8ec8a0ed8. -/
def boundedTwoStepCost (u₀ u₁ : ℝ) : ℝ := u₀ ^ 2 + u₁ ^ 2 + (3 + u₀ + u₁) ^ 2

/-- The unrestricted quadratic has a unique minimum of three, attained at (-1,-1).
Math Workspace anchor: h-f394cea8ec8a0ed8. -/
theorem boundedTwoStep_unconstrained (u₀ u₁ : ℝ) :
    3 ≤ boundedTwoStepCost u₀ u₁ ∧ (boundedTwoStepCost u₀ u₁ = 3 ↔ u₀ = -1 ∧ u₁ = -1) := by
  have hcost : boundedTwoStepCost u₀ u₁ =
      3 + (u₀ + 1) ^ 2 + (u₁ + 1) ^ 2 + (u₀ + u₁ + 2) ^ 2 := by
    unfold boundedTwoStepCost
    ring
  rw [hcost]
  refine ⟨by nlinarith [sq_nonneg (u₀ + 1), sq_nonneg (u₁ + 1), sq_nonneg (u₀ + u₁ + 2)], ?_⟩
  constructor
  · intro h
    have h0 : (u₀ + 1) ^ 2 = 0 := by
      nlinarith [sq_nonneg (u₀ + 1), sq_nonneg (u₁ + 1), sq_nonneg (u₀ + u₁ + 2)]
    have h1 : (u₁ + 1) ^ 2 = 0 := by
      nlinarith [sq_nonneg (u₀ + 1), sq_nonneg (u₁ + 1), sq_nonneg (u₀ + u₁ + 2)]
    exact ⟨by linarith [sq_eq_zero_iff.mp h0], by linarith [sq_eq_zero_iff.mp h1]⟩
  · rintro ⟨rfl, rfl⟩
    norm_num

/-- The exact excess identity at the constrained candidate, including the active multiplier.
Math Workspace anchor: h-f394cea8ec8a0ed8. -/
theorem boundedTwoStep_constrained_completion (u₀ u₁ : ℝ) :
    boundedTwoStepCost u₀ u₁ = 27 / 8 + (u₀ + 5 / 4) ^ 2 + (u₁ + 1 / 2) ^ 2 +
      (u₀ + 5 / 4 + (u₁ + 1 / 2)) ^ 2 + (3 / 2) * (u₁ + 1 / 2) := by
  unfold boundedTwoStepCost
  ring

/-- On the given input box, the minimum is 27/8 and equality determines both inputs.
Math Workspace anchor: h-f394cea8ec8a0ed8. -/
theorem boundedTwoStep_constrained (u₀ u₁ : ℝ) (_h₀ : |u₀| ≤ 2) (h₁ : |u₁| ≤ 1 / 2) :
    27 / 8 ≤ boundedTwoStepCost u₀ u₁ ∧
      (boundedTwoStepCost u₀ u₁ = 27 / 8 ↔ u₀ = -5 / 4 ∧ u₁ = -1 / 2) := by
  have hu : 0 ≤ u₁ + 1 / 2 := by linarith [(abs_le.mp h₁).1]
  have hlinear : 0 ≤ (3 / 2 : ℝ) * (u₁ + 1 / 2) := mul_nonneg (by norm_num) hu
  have hzero := sq_nonneg (u₀ + 5 / 4)
  have hone := sq_nonneg (u₁ + 1 / 2)
  have hsum := sq_nonneg (u₀ + 5 / 4 + (u₁ + 1 / 2))
  rw [boundedTwoStep_constrained_completion]
  refine ⟨by linarith, ?_⟩
  constructor
  · intro h
    have h0 : (u₀ + 5 / 4) ^ 2 = 0 := by linarith
    have h1 : (u₁ + 1 / 2) ^ 2 = 0 := by linarith
    exact ⟨by linarith [sq_eq_zero_iff.mp h0], by linarith [sq_eq_zero_iff.mp h1]⟩
  · rintro ⟨rfl, rfl⟩
    norm_num

/-- The constrained minimizer is feasible and gives the terminal state and gradient in the answer.
Math Workspace anchor: h-f394cea8ec8a0ed8. -/
theorem boundedTwoStep_constrained_witness :
    |(-5 / 4 : ℝ)| ≤ 2 ∧ |(-1 / 2 : ℝ)| ≤ 1 / 2 ∧
    (3 : ℝ) + (-5 / 4) + (-1 / 2) = 5 / 4 ∧
    2 * ((-5 / 4 : ℝ) + 5 / 4) = 0 ∧ 2 * ((-1 / 2 : ℝ) + 5 / 4) = 3 / 2 ∧
    boundedTwoStepCost (-5 / 4) (-1 / 2) = 27 / 8 := by
  norm_num [boundedTwoStepCost, abs_of_nonpos]

/-- Componentwise clipping of the unrestricted optimizer gives the strictly larger cost 7/2.
Math Workspace anchor: h-f394cea8ec8a0ed8. -/
theorem boundedTwoStep_clipping_suboptimal :
    min 2 (max (-2) (-1) : ℝ) = -1 ∧
    min (1 / 2) (max (-1 / 2) (-1) : ℝ) = -1 / 2 ∧
    boundedTwoStepCost (-1) (-1 / 2) = 7 / 2 ∧
    boundedTwoStepCost (-5 / 4) (-1 / 2) < boundedTwoStepCost (-1) (-1 / 2) := by
  norm_num [boundedTwoStepCost, max_def, min_def]

end BoundedControls

section TwoRoundScalar

private def twoRoundLastValue : ℝ := scalarOneStepValueCoefficient 1 1 1 1 1
private def twoRoundFirstValue : ℝ := scalarOneStepValueCoefficient 1 1 1 1 twoRoundLastValue
private def twoRoundFirstInput : ℝ := scalarOneStepInput 1 1 1 twoRoundLastValue 1
private def twoRoundSecondState : ℝ := 1 + twoRoundFirstInput
private def twoRoundLastInput : ℝ := scalarOneStepInput 1 1 1 1 twoRoundSecondState
private def twoRoundLastState : ℝ := twoRoundSecondState + twoRoundLastInput
private def twoRoundLastCostate : ℝ := 1 * twoRoundLastState
private def twoRoundSecondCostate : ℝ := twoRoundSecondState + twoRoundLastCostate
private def twoRoundFirstCostate : ℝ := 1 + twoRoundSecondCostate

/-- The backward scalar Riccati weights and feedback have the exact values in the answer.
Math Workspace anchor: h-5d528a1b40f910b3. -/
theorem twoRoundScalar_feedback :
    scalarUnitInputWeight 1 = 2 ∧ scalarUnitGain 1 = 1 / 2 ∧ twoRoundLastValue = 3 / 2 ∧
    scalarUnitInputWeight twoRoundLastValue = 5 / 2 ∧ scalarUnitGain twoRoundLastValue = 3 / 5 ∧
    twoRoundFirstValue = 8 / 5 ∧ twoRoundFirstInput = -3 / 5 ∧ twoRoundLastInput = -1 / 5 ∧
    twoRoundSecondState = 2 / 5 ∧ twoRoundLastState = 1 / 5 := by
  norm_num [scalarUnitInputWeight, scalarUnitGain, twoRoundLastValue, twoRoundFirstValue,
    twoRoundFirstInput, twoRoundLastInput, twoRoundSecondState, twoRoundLastState,
    scalarOneStepValueCoefficient, scalarOneStepInput]

/-- The backward variables agree with the value matrices and make both input derivatives zero.
Math Workspace anchor: h-5d528a1b40f910b3. -/
theorem twoRoundScalar_costates :
    twoRoundLastCostate = 1 / 5 ∧ twoRoundSecondCostate = 3 / 5 ∧ twoRoundFirstCostate = 8 / 5 ∧
    twoRoundLastCostate = 1 * twoRoundLastState ∧
    twoRoundSecondCostate = twoRoundLastValue * twoRoundSecondState ∧
    twoRoundFirstCostate = twoRoundFirstValue * 1 ∧
    twoRoundFirstInput + twoRoundSecondCostate = 0 ∧ twoRoundLastInput + twoRoundLastCostate = 0 := by
  norm_num [twoRoundLastCostate, twoRoundSecondCostate, twoRoundFirstCostate,
    twoRoundLastValue, twoRoundFirstValue, twoRoundFirstInput, twoRoundLastInput,
    twoRoundSecondState, twoRoundLastState, scalarOneStepValueCoefficient, scalarOneStepInput]

/-- The original two-round cost with unit weights and initial state one.
Math Workspace anchor: h-5d528a1b40f910b3. -/
def twoRoundScalarCost (u₀ u₁ : ℝ) : ℝ :=
  1 ^ 2 + u₀ ^ 2 + (1 + u₀) ^ 2 + u₁ ^ 2 + (1 + u₀ + u₁) ^ 2

/-- The exact excess uses the second state of the supplied path.
Math Workspace anchor: h-5d528a1b40f910b3. -/
theorem twoRoundScalar_excess (u₀ u₁ : ℝ) :
    twoRoundScalarCost u₀ u₁ = twoRoundFirstValue +
      (scalarUnitInputWeight twoRoundLastValue * (u₀ + scalarUnitGain twoRoundLastValue * 1) ^ 2 +
        scalarUnitInputWeight 1 * (u₁ + scalarUnitGain 1 * (1 + u₀)) ^ 2) := by
  norm_num [twoRoundScalarCost, twoRoundFirstValue, scalarUnitInputWeight, scalarUnitGain,
    twoRoundLastValue, scalarOneStepValueCoefficient]
  ring

/-- The feedback inputs are the only inputs attaining the minimum value.
Math Workspace anchor: h-5d528a1b40f910b3. -/
theorem twoRoundScalar_optimal (u₀ u₁ : ℝ) :
    twoRoundFirstValue ≤ twoRoundScalarCost u₀ u₁ ∧
      (twoRoundScalarCost u₀ u₁ = twoRoundFirstValue ↔ u₀ = twoRoundFirstInput ∧ u₁ = twoRoundLastInput) := by
  have hexcess : twoRoundScalarCost u₀ u₁ =
      8 / 5 + ((5 / 2) * (u₀ + 3 / 5) ^ 2 + 2 * (u₁ + (1 / 2) * (1 + u₀)) ^ 2) := by
    have h := twoRoundScalar_excess u₀ u₁
    norm_num [twoRoundFirstValue, scalarUnitInputWeight, scalarUnitGain, twoRoundLastValue,
      scalarOneStepValueCoefficient] at h ⊢
    exact h
  have hvalue : twoRoundFirstValue = 8 / 5 := by
    norm_num [twoRoundFirstValue, twoRoundLastValue, scalarOneStepValueCoefficient]
  have hu₀ : twoRoundFirstInput = -3 / 5 := by
    norm_num [twoRoundFirstInput, twoRoundLastValue, scalarOneStepInput, scalarOneStepValueCoefficient]
  have hu₁ : twoRoundLastInput = -1 / 5 := by
    norm_num [twoRoundLastInput, twoRoundSecondState, hu₀, scalarOneStepInput]
  rw [hexcess, hvalue, hu₀, hu₁]
  have hs₀ := sq_nonneg (u₀ + 3 / 5)
  have hs₁ := sq_nonneg (u₁ + (1 / 2) * (1 + u₀))
  refine ⟨by linarith, ?_⟩
  constructor
  · intro h
    have h₀ : (u₀ + 3 / 5) ^ 2 = 0 := by linarith
    have h₁ : (u₁ + (1 / 2) * (1 + u₀)) ^ 2 = 0 := by linarith
    have he₀ : u₀ = -3 / 5 := by linarith [sq_eq_zero_iff.mp h₀]
    exact ⟨he₀, by linarith [sq_eq_zero_iff.mp h₁]⟩
  · rintro ⟨rfl, rfl⟩
    norm_num

/-- The Riccati controls achieve the numerical value, and the all-zero controls cost 7/5 more.
Math Workspace anchor: h-5d528a1b40f910b3. -/
theorem twoRoundScalar_zero_comparison :
    twoRoundScalarCost twoRoundFirstInput twoRoundLastInput = 8 / 5 ∧
    twoRoundScalarCost 0 0 = 3 ∧ twoRoundScalarCost 0 0 - twoRoundFirstValue = 7 / 5 ∧
    (scalarUnitInputWeight twoRoundLastValue * scalarUnitGain twoRoundLastValue ^ 2 = 9 / 10 ∧
     scalarUnitInputWeight 1 * scalarUnitGain 1 ^ 2 = 1 / 2) ∧
    scalarUnitInputWeight twoRoundLastValue * scalarUnitGain twoRoundLastValue ^ 2 +
      scalarUnitInputWeight 1 * scalarUnitGain 1 ^ 2 = 7 / 5 := by
  norm_num [twoRoundScalarCost, twoRoundFirstValue, scalarUnitInputWeight, scalarUnitGain,
    twoRoundLastValue, twoRoundFirstInput, twoRoundLastInput, twoRoundSecondState,
    scalarOneStepInput, scalarOneStepValueCoefficient]

end TwoRoundScalar

end

end MathLibrary.MathematicalControl
