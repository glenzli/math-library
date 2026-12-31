import MathLibrary.AsymptoticModelReduction.FiniteDiffusion
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith

/-! # A deterministic absorbing-chain counterexample to uniform averaging -/

namespace MathLibrary.AsymptoticModelReduction

open Finset Set
open scoped BigOperators

noncomputable section

/-- Both distinct states are absorbing, so there are no jumps in either direction. -/
def absorbingRates : Bool → Bool → ℝ := fun _ _ => 0

theorem absorbing_rates_after_scaling (ε : ℝ) (i j : Bool) : absorbingRates i j / ε = 0 := by
  simp [absorbingRates]

theorem absorbing_rates_separate_states :
    ¬ Relation.ReflTransGen (fun i j => 0 < absorbingRates i j) false true := by
  have hclosed {j : Bool} (h : Relation.ReflTransGen (fun i j => 0 < absorbingRates i j) false j) :
      j = false := by
    induction h with
    | refl => rfl
    | tail _ hstep _ => simp [absorbingRates] at hstep
  exact fun h => by cases hclosed h

/-- The stationary mass of state `true` is `p`. -/
def absorbingWeights (p : ℝ) (i : Bool) : ℝ := if i then p else 1 - p

/-- The state `false` gives zero drive, and state `true` gives unit drive. -/
def absorbingDrive (i : Bool) : ℝ := if i then 1 else 0

theorem absorbing_weights_stationary {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    (∀ i, 0 ≤ absorbingWeights p i) ∧ (∑ i, absorbingWeights p i) = 1 ∧
    ∀ j, ∑ i, absorbingWeights p i * absorbingRates i j = 0 := by
  refine ⟨?_, ?_, by simp [absorbingRates]⟩
  · intro i
    cases i
    · simpa [absorbingWeights] using sub_nonneg.mpr hp.2
    · simpa [absorbingWeights] using hp.1
  · simp [absorbingWeights]

theorem absorbing_mean (p : ℝ) : stationaryMean (absorbingWeights p) absorbingDrive = p := by
  simp [stationaryMean, absorbingWeights, absorbingDrive]

/-- The chain started in either state has a deterministic constant velocity. -/
def absorbingPath (x₀ : ℝ) (i : Bool) (t : ℝ) : ℝ := x₀ + t * absorbingDrive i

/-- The averaged trajectory uses the selected stationary probability vector. -/
def absorbingMeanPath (x₀ p t : ℝ) : ℝ :=
  x₀ + t * stationaryMean (absorbingWeights p) absorbingDrive

theorem absorbing_path_increment (x₀ p s t : ℝ) (i : Bool) :
    absorbingPath x₀ i t - absorbingPath x₀ i s = (t - s) * absorbingDrive i ∧
    absorbingMeanPath x₀ p t - absorbingMeanPath x₀ p s = (t - s) * p := by
  constructor
  · unfold absorbingPath
    ring
  · unfold absorbingMeanPath
    rw [absorbing_mean]
    ring

/-- The expectation uses the singleton probability space, with mass one on the
deterministic path. The time supremum includes the endpoint of the window. -/
def absorbingMeanSquare (x₀ p T : ℝ) (i : Bool) : ℝ :=
  ∑ _ : Unit, sSup ((fun t => (absorbingPath x₀ i t - absorbingMeanPath x₀ p t) ^ 2) '' Icc 0 T)

theorem absorbing_mean_square (x₀ p : ℝ) {T : ℝ} (hT : 0 ≤ T) (i : Bool) :
    absorbingMeanSquare x₀ p T i = ((absorbingDrive i - p) * T) ^ 2 := by
  let e (t : ℝ) := (absorbingPath x₀ i t - absorbingMeanPath x₀ p t) ^ 2
  let bound := ((absorbingDrive i - p) * T) ^ 2
  have he (t : ℝ) : e t = ((absorbingDrive i - p) * t) ^ 2 := by
    unfold e absorbingPath absorbingMeanPath
    rw [absorbing_mean]
    congr 1
    ring
  have hbound : ∀ z ∈ e '' Icc 0 T, z ≤ bound := by
    rintro _ ⟨t, ht, rfl⟩
    rw [he, show bound = ((absorbingDrive i - p) * T) ^ 2 from rfl, mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ ht.1 hT).mpr ht.2) (sq_nonneg _)
  have ht : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have hTmem : bound ∈ e '' Icc 0 T := ⟨T, ht, he T⟩
  have hsup : sSup (e '' Icc 0 T) = bound :=
    le_antisymm (csSup_le ⟨bound, hTmem⟩ hbound) (le_csSup ⟨bound, hbound⟩ hTmem)
  simpa [absorbingMeanSquare, e, bound] using hsup

/-- A selected stationary law matches a given absorbing state only when it puts
all its mass on that state's constant drive. -/
theorem absorbing_mean_square_zero_iff (x₀ p : ℝ) {T : ℝ} (hT : 0 < T) (i : Bool) :
    absorbingMeanSquare x₀ p T i = 0 ↔ absorbingDrive i = p := by
  rw [absorbing_mean_square x₀ p hT.le i]
  simp [hT.ne', sub_eq_zero]

/-- Math Workspace anchor: h-923d77b0bd957f33

For the equal-weight stationary law, the absorbing state with zero drive
stays a distance `T / 2` from the averaged trajectory at the endpoint. -/
theorem absorbing_half_example (x₀ : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    absorbingPath x₀ false T = x₀ ∧ absorbingMeanPath x₀ (1 / 2) T = x₀ + T / 2 ∧
    absorbingMeanSquare x₀ (1 / 2) T false = (T / 2) ^ 2 := by
  rw [absorbing_mean_square x₀ _ hT]
  simp [absorbingPath, absorbingMeanPath, absorbingDrive, absorbing_mean]
  constructor <;> ring

/-- Math Workspace anchor: h-6729d266a4284708

Every choice of stationary law misses some starting state. A constant
nonzero error cannot satisfy the uniform mean-square bound in the book. -/
theorem absorbing_averaging_failure (x₀ p : ℝ) {T : ℝ} (hT : 0 < T) :
    ∃ i, ¬ ∃ C : ℝ, ∀ ε ∈ Ioc (0 : ℝ) 1, absorbingMeanSquare x₀ p T i ≤ C * ε := by
  have hmiss : ∃ i, absorbingDrive i ≠ p := by
    by_cases hp : p = 0
    · exact ⟨true, by simp [absorbingDrive, hp]⟩
    · exact ⟨false, by simpa [absorbingDrive, ne_comm] using hp⟩
  obtain ⟨i, hi⟩ := hmiss
  let D := ((absorbingDrive i - p) * T) ^ 2
  have hD : 0 < D := sq_pos_of_ne_zero (mul_ne_zero (sub_ne_zero.mpr hi) hT.ne')
  refine ⟨i, ?_⟩
  rintro ⟨C, hC⟩
  let ε := min 1 (D / (|C| + 1))
  have hden : 0 < |C| + 1 := add_pos_of_nonneg_of_pos (abs_nonneg C) zero_lt_one
  have hε : 0 < ε := lt_min zero_lt_one (div_pos hD hden)
  have hε₁ : ε ≤ 1 := min_le_left _ _
  have hεD : ε ≤ D / (|C| + 1) := min_le_right _ _
  have hneed : D ≤ C * ε := by
    simpa [absorbing_mean_square x₀ p hT.le i, D] using hC ε ⟨hε, hε₁⟩
  have hsmall : C * ε < D := calc
    _ ≤ |C| * ε := mul_le_mul_of_nonneg_right (le_abs_self C) hε.le
    _ ≤ |C| * (D / (|C| + 1)) := mul_le_mul_of_nonneg_left hεD (abs_nonneg C)
    _ < D := by
      rw [← mul_div_assoc]
      apply (div_lt_iff₀ hden).mpr
      linarith only [hD]
  exact hsmall.not_ge hneed

end
end MathLibrary.AsymptoticModelReduction
