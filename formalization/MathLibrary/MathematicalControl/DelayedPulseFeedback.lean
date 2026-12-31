import MathLibrary.MathematicalControl.CausalSmallGain
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# A pulse through two delayed feedback components

The alternating output times separate the delayed pulses. The series converges
absolutely in the supremum norm, while the first output has peak two.
-/

namespace MathLibrary.MathematicalControl

open Function
open scoped NNReal

noncomputable section

private def delayedSample (u : BoundedSequence ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => u k

private theorem delayed_sample_norm_le (u : BoundedSequence ℝ) (k : ℕ) : ‖delayedSample u k‖ ≤ ‖u‖ := by
  cases k with
  | zero => simp [delayedSample]
  | succ k => exact u.norm_coe_le_norm k

private def delaySignal (u : BoundedSequence ℝ) : BoundedSequence ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (delayedSample u) ‖u‖ (delayed_sample_norm_le u)

/-- The zero-initialized one-step delay is a linear isometry in the supremum norm.
Math Workspace anchor: h-85bad4e78918e0bb. -/
def oneStepDelay : BoundedSequence ℝ →ₗᵢ[ℝ] BoundedSequence ℝ where
  toLinearMap :=
    { toFun := delaySignal
      map_add' := by
        intro u v
        ext k
        cases k with
        | zero => change 0 = (0 : ℝ) + 0; simp
        | succ k => rfl
      map_smul' := by
        intro c u
        ext k
        cases k with
        | zero => change 0 = c * (0 : ℝ); simp
        | succ k => rfl }
  norm_map' u := by
    change ‖delaySignal u‖ = ‖u‖
    apply le_antisymm
    · exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (norm_nonneg u) (delayed_sample_norm_le u)
    · exact BoundedContinuousFunction.norm_le_of_nonempty.mpr fun k =>
        (delaySignal u).norm_coe_le_norm (k + 1)

/-- Delaying a signal inserts zero at time zero.
Math Workspace anchor: h-85bad4e78918e0bb. -/
theorem one_step_delay_zero (u : BoundedSequence ℝ) : oneStepDelay u 0 = 0 := rfl

/-- After time zero, the delayed sample is the preceding input sample.
Math Workspace anchor: h-85bad4e78918e0bb. -/
theorem one_step_delay_succ (u : BoundedSequence ℝ) (k : ℕ) : oneStepDelay u (k + 1) = u k := rfl

/-- Multiplying a delayed signal by a nonnegative scalar gives the corresponding gain bound.
Math Workspace anchor: h-85bad4e78918e0bb. -/
theorem scaled_one_step_delay_gain (c : ℝ≥0) :
    LipschitzWith c (fun u : BoundedSequence ℝ => (c : ℝ) • oneStepDelay u) := by
  apply (bounded_sequence_incremental_gain_iff _ _).2
  intro u v
  rw [← smul_sub, ← map_sub, norm_smul, oneStepDelay.norm_map, Real.norm_eq_abs, abs_of_nonneg c.coe_nonneg]

/-- The external input is one at time zero and zero at every later time.
Math Workspace anchor: h-85bad4e78918e0bb. -/
def delayedFeedbackUnitPulse : BoundedSequence ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun k => if k = 0 then 1 else 0) 1 (by
    intro k
    by_cases hk : k = 0 <;> simp [hk])

/-- The prescribed impulse vanishes away from time zero.
Math Workspace anchor: h-85bad4e78918e0bb. -/
theorem delayed_feedback_pulse_apply (k : ℕ) : delayedFeedbackUnitPulse k = if k = 0 then 1 else 0 := rfl

/-- The prescribed impulse has unit supremum norm.
Math Workspace anchor: h-85bad4e78918e0bb. -/
theorem delayed_feedback_pulse_norm : ‖delayedFeedbackUnitPulse‖ = 1 := by
  apply le_antisymm
  · apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
    intro k
    rw [delayed_feedback_pulse_apply]
    split <;> simp
  · simpa [delayed_feedback_pulse_apply] using delayedFeedbackUnitPulse.norm_coe_le_norm 0

private theorem delay_iterate_pulse (n k : ℕ) :
    ((oneStepDelay : BoundedSequence ℝ → BoundedSequence ℝ)^[n]) delayedFeedbackUnitPulse k =
      if k = n then 1 else 0 := by
  induction n generalizing k with
  | zero => exact delayed_feedback_pulse_apply k
  | succ n ih =>
    rw [iterate_succ_apply']
    cases k with
    | zero => simp [one_step_delay_zero]
    | succ k => simp [one_step_delay_succ, ih]

private theorem delay_iterate_norm (n : ℕ) (u : BoundedSequence ℝ) :
    ‖((oneStepDelay : BoundedSequence ℝ → BoundedSequence ℝ)^[n]) u‖ = ‖u‖ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', oneStepDelay.norm_map, ih]

/-- The impulse contributed by round j of the feedback loop.
Math Workspace anchor: h-85bad4e78918e0bb. -/
def delayedFeedbackPulseTerm (j : ℕ) : BoundedSequence ℝ :=
  ((2 : ℝ) * (2 / 5 : ℝ) ^ j) •
    ((oneStepDelay : BoundedSequence ℝ → BoundedSequence ℝ)^[2 * j + 1]) delayedFeedbackUnitPulse

/-- Each feedback term is supported at its own odd time.
Math Workspace anchor: h-85bad4e78918e0bb. -/
theorem delayed_feedback_pulse_term_apply (j k : ℕ) :
    delayedFeedbackPulseTerm j k = if k = 2 * j + 1 then 2 * (2 / 5 : ℝ) ^ j else 0 := by
  simp only [delayedFeedbackPulseTerm, BoundedContinuousFunction.smul_apply, delay_iterate_pulse,
    smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- The feedback series converges absolutely in the supremum norm.
Math Workspace anchor: h-85bad4e78918e0bb. -/
theorem delayed_feedback_pulse_series_absolutely_summable : Summable (fun j => ‖delayedFeedbackPulseTerm j‖) := by
  have hterm (j : ℕ) : ‖delayedFeedbackPulseTerm j‖ = 2 * (2 / 5 : ℝ) ^ j := by
    rw [delayedFeedbackPulseTerm, norm_smul, delay_iterate_norm, delayed_feedback_pulse_norm, mul_one,
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  simp_rw [hterm]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num) : Summable (fun j => (2 / 5 : ℝ) ^ j)).mul_left 2

/-- The first output is the supremum-norm sum of the successive delayed impulses.
Math Workspace anchor: h-85bad4e78918e0bb. -/
def delayedFeedbackFirst : BoundedSequence ℝ := ∑' j, delayedFeedbackPulseTerm j

/-- The second output is one fifth of the delayed first output.
Math Workspace anchor: h-85bad4e78918e0bb. -/
def delayedFeedbackSecond : BoundedSequence ℝ := (1 / 5 : ℝ) • oneStepDelay delayedFeedbackFirst

/-- The geometric series of delayed impulses sums to the first output.
Math Workspace anchor: h-85bad4e78918e0bb. -/
theorem delayed_feedback_first_series : HasSum delayedFeedbackPulseTerm delayedFeedbackFirst :=
  delayed_feedback_pulse_series_absolutely_summable.of_norm.hasSum

private theorem delayed_feedback_first_apply_tsum (k : ℕ) :
    delayedFeedbackFirst k = ∑' j, delayedFeedbackPulseTerm j k := by
  unfold delayedFeedbackFirst
  simpa only [BoundedContinuousFunction.evalCLM_apply] using
    (BoundedContinuousFunction.evalCLM (β := ℝ) ℝ k).map_tsum
      delayed_feedback_pulse_series_absolutely_summable.of_norm

/-- At odd times the first output is the single impulse returned at that time.
Math Workspace anchor: h-85bad4e78918e0bb. -/
theorem delayed_feedback_first_odd (j : ℕ) : delayedFeedbackFirst (2 * j + 1) = 2 * (2 / 5 : ℝ) ^ j := by
  rw [delayed_feedback_first_apply_tsum, tsum_eq_single j]
  · simp [delayed_feedback_pulse_term_apply]
  · intro i hi
    rw [delayed_feedback_pulse_term_apply, if_neg (by omega)]

/-- The first output vanishes at every even time.
Math Workspace anchor: h-85bad4e78918e0bb. -/
theorem delayed_feedback_first_even (j : ℕ) : delayedFeedbackFirst (2 * j) = 0 := by
  rw [delayed_feedback_first_apply_tsum]
  calc
    _ = ∑' _ : ℕ, (0 : ℝ) := tsum_congr fun i => by
      rw [delayed_feedback_pulse_term_apply, if_neg (by omega)]
    _ = _ := tsum_zero

/-- The second output is supported on the positive even times.
Math Workspace anchor: h-85bad4e78918e0bb. -/
theorem delayed_feedback_second_samples (j : ℕ) : delayedFeedbackSecond 0 = 0 ∧
    delayedFeedbackSecond (2 * j + 1) = 0 ∧ delayedFeedbackSecond (2 * j + 2) = (2 / 5 : ℝ) ^ (j + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [delayedFeedbackSecond, BoundedContinuousFunction.smul_apply, one_step_delay_zero]
  · simp [delayedFeedbackSecond, BoundedContinuousFunction.smul_apply, one_step_delay_succ,
      delayed_feedback_first_even]
  · rw [delayedFeedbackSecond, BoundedContinuousFunction.smul_apply, one_step_delay_succ,
      delayed_feedback_first_odd, smul_eq_mul, pow_succ]
    ring

private theorem time_even_or_odd (k : ℕ) : ∃ j, k = 2 * j ∨ k = 2 * j + 1 := by
  refine ⟨k / 2, ?_⟩
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · left; omega
  · right; omega

private theorem delayed_feedback_first_step (k : ℕ) :
    delayedFeedbackFirst (k + 2) = (2 / 5 : ℝ) * delayedFeedbackFirst k := by
  rcases time_even_or_odd k with ⟨j, rfl | rfl⟩
  · rw [show 2 * j + 2 = 2 * (j + 1) by omega, delayed_feedback_first_even,
      delayed_feedback_first_even, mul_zero]
  · rw [show 2 * j + 1 + 2 = 2 * (j + 1) + 1 by omega, delayed_feedback_first_odd,
      delayed_feedback_first_odd, pow_succ]
    ring

/-- The stated outputs solve the actual feedback equations with the unit pulse.
Math Workspace anchor: h-85bad4e78918e0bb. -/
theorem delayed_feedback_solution :
    IsBoundedFeedbackSolution (fun u => (2 : ℝ) • oneStepDelay u)
      (fun u => (1 / 5 : ℝ) • oneStepDelay u) delayedFeedbackUnitPulse 0
      (delayedFeedbackFirst, delayedFeedbackSecond) := by
  constructor
  · change delayedFeedbackFirst = (2 : ℝ) • oneStepDelay (delayedFeedbackUnitPulse + delayedFeedbackSecond)
    ext k
    rcases k with _ | _ | k
    · rw [show delayedFeedbackFirst 0 = 0 by simpa using delayed_feedback_first_even 0]
      simp [one_step_delay_zero]
    · have hfirst : delayedFeedbackFirst 1 = 2 := by simpa using delayed_feedback_first_odd 0
      rw [hfirst, BoundedContinuousFunction.smul_apply, one_step_delay_succ, BoundedContinuousFunction.add_apply,
        delayed_feedback_pulse_apply, (delayed_feedback_second_samples 0).1]
      norm_num [smul_eq_mul]
    · rw [delayed_feedback_first_step, BoundedContinuousFunction.smul_apply, one_step_delay_succ,
        BoundedContinuousFunction.add_apply, delayed_feedback_pulse_apply, if_neg (Nat.succ_ne_zero k),
        delayedFeedbackSecond, BoundedContinuousFunction.smul_apply, one_step_delay_succ, zero_add, smul_eq_mul,
        smul_eq_mul]
      ring
  · change delayedFeedbackSecond = (1 / 5 : ℝ) • oneStepDelay (0 + delayedFeedbackFirst)
    rw [zero_add, delayedFeedbackSecond]

/-- Eliminating the second output gives the forced recurrence with a two-step delay.
Math Workspace anchor: h-85bad4e78918e0bb. -/
theorem delayed_feedback_first_reduced_equation :
    delayedFeedbackFirst = (2 : ℝ) • oneStepDelay delayedFeedbackUnitPulse +
      (2 / 5 : ℝ) • oneStepDelay (oneStepDelay delayedFeedbackFirst) := by
  calc
    _ = (2 : ℝ) • oneStepDelay (delayedFeedbackUnitPulse + delayedFeedbackSecond) := delayed_feedback_solution.1
    _ = _ := by
      rw [delayedFeedbackSecond, map_add, LinearIsometry.map_smul, smul_add, smul_smul]
      norm_num

/-- The pulse responses are the unique bounded solutions of the actual two-component loop.
Math Workspace anchor: h-85bad4e78918e0bb. -/
theorem delayed_feedback_solution_unique {y : BoundedSequence ℝ × BoundedSequence ℝ}
    (hy : IsBoundedFeedbackSolution (fun u => (2 : ℝ) • oneStepDelay u)
      (fun u => (1 / 5 : ℝ) • oneStepDelay u) delayedFeedbackUnitPulse 0 y) :
    y = (delayedFeedbackFirst, delayedFeedbackSecond) := by
  have h₁ : LipschitzWith (2 : ℝ≥0) (fun u => (2 : ℝ) • oneStepDelay u) := by
    simpa using scaled_one_step_delay_gain 2
  have h₂ : LipschitzWith (1 / 5 : ℝ≥0) (fun u => (1 / 5 : ℝ) • oneStepDelay u) := by
    simpa using scaled_one_step_delay_gain (1 / 5)
  obtain ⟨z, _, hz⟩ := small_gain_feedback_existsUnique _ _ h₁ h₂ (by norm_num) delayedFeedbackUnitPulse 0
  exact (hz y hy).trans (hz _ delayed_feedback_solution).symm

/-- The largest first output sample occurs at time one and gives supremum norm two.
Math Workspace anchor: h-85bad4e78918e0bb. -/
theorem delayed_feedback_first_norm : ‖delayedFeedbackFirst‖ = 2 := by
  apply le_antisymm
  · apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
    intro k
    rcases time_even_or_odd k with ⟨j, rfl | rfl⟩
    · simp [delayed_feedback_first_even]
    · rw [delayed_feedback_first_odd, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (pow_le_one₀ (by norm_num : 0 ≤ (2 / 5 : ℝ)) (by norm_num : (2 / 5 : ℝ) ≤ 1)) (by positivity : 0 ≤ (2 : ℝ))
  · have hfirst : delayedFeedbackFirst 1 = 2 := by simpa using delayed_feedback_first_odd 0
    simpa [hfirst] using delayedFeedbackFirst.norm_coe_le_norm 1

/-- For the unit input, the general small-gain bound is 10/3 and the actual norm is strictly smaller.
Math Workspace anchor: h-85bad4e78918e0bb. -/
theorem delayed_feedback_first_comparison :
    ((2 : ℝ) * ‖delayedFeedbackUnitPulse‖ + 2 * (1 / 5) * ‖(0 : BoundedSequence ℝ)‖) / (1 - 2 * (1 / 5)) = 10 / 3 ∧
      ‖delayedFeedbackFirst‖ < 10 / 3 := by
  norm_num [delayed_feedback_pulse_norm, delayed_feedback_first_norm]

end

end MathLibrary.MathematicalControl
