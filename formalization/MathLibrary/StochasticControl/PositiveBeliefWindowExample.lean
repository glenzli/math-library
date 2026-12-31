import MathLibrary.StochasticControl.PositiveBeliefWindow

/-! The exact first qualifying window length in Exercise 13.4. -/

namespace MathLibrary.StochasticControl.PartialObservation

open StochasticProcesses (tvDistance)

noncomputable section

/-- Math Workspace anchor: h-be524cf1c1051152

The two-state transition is exactly the specified four- and six-tenths matrix. -/
def fiveStepTransition (x : Bool) : Distribution Bool :=
  if x then Distribution.bernoulli (3 / 5) (by norm_num) (by norm_num)
  else Distribution.bernoulli (2 / 5) (by norm_num) (by norm_num)

/-- Math Workspace anchor: h-be524cf1c1051152

Every entry of the original matrix lies between four and six tenths. -/
theorem fiveStepTransition_weight_bounds (x y : Bool) :
    2 / 5 ≤ (fiveStepTransition x).weight y ∧ (fiveStepTransition x).weight y ≤ 3 / 5 := by
  cases x <;> cases y <;> norm_num [fiveStepTransition, Distribution.bernoulli]

/-- Math Workspace anchor: h-be524cf1c1051152

Both extreme transition masses are attained in the original matrix. -/
theorem fiveStepTransition_extrema :
    (fiveStepTransition false).weight true = 2 / 5 ∧
      (fiveStepTransition false).weight false = 3 / 5 := by
  norm_num [fiveStepTransition, Distribution.bernoulli]

/-- Math Workspace anchor: h-be524cf1c1051152

The numerical bound is the actual source theorem instantiated with the original transition extrema. -/
def fiveStepWindowBound (k : ℕ) : ℝ :=
  2 * Real.log ((3 / 5 : ℝ) / (2 / 5)) * (1 - (2 / 5 : ℝ) / (3 / 5)) ^ (k - 1)

private theorem fiveStepWindowBound_calc (k : ℕ) :
    fiveStepWindowBound k = 2 * Real.log (3 / 2) * (1 / 3) ^ (k - 1) := by
  unfold fiveStepWindowBound
  norm_num

/-- Math Workspace anchor: h-be524cf1c1051152

Among positive window lengths the analytical bound is at most two hundredths exactly from five steps onward. -/
theorem fiveStepWindowBound_threshold {k : ℕ} (hk : 0 < k) :
    fiveStepWindowBound k ≤ 1 / 50 ↔ 5 ≤ k := by
  have hl := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
  have hl' : (1 / 3 : ℝ) ≤ Real.log (3 / 2) := by norm_num at hl ⊢; linarith
  have hu : Real.log (3 / 2) ≤ 1 / 2 := (Real.log_le_sub_one_of_pos (by norm_num)).trans_eq (by norm_num)
  rw [fiveStepWindowBound_calc]
  constructor
  · intro h
    by_contra! hn
    interval_cases k <;> norm_num at h <;> linarith only [hl', h]
  · intro hn
    have hpow : (1 / 3 : ℝ) ^ (k - 1) ≤ (1 / 3 : ℝ) ^ 4 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hel : 0 ≤ 2 * Real.log (3 / 2) := mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
    refine (mul_le_mul_of_nonneg_left hpow hel).trans ?_
    norm_num
    linarith only [hu]

/-- Math Workspace anchor: h-be524cf1c1051152

The exact four- and five-step bounds fall on opposite sides of the threshold. -/
theorem fiveStepWindowBound_four_and_five :
    (1 / 50 : ℝ) < fiveStepWindowBound 4 ∧ fiveStepWindowBound 5 ≤ 1 / 50 := by
  constructor
  · apply lt_of_not_ge
    intro h
    exact (by norm_num : ¬ 5 ≤ 4) ((fiveStepWindowBound_threshold (k := 4) (by norm_num)).mp h)
  · exact (fiveStepWindowBound_threshold (k := 5) (by norm_num)).mpr le_rfl

/-- Math Workspace anchor: h-be524cf1c1051152

The original positive-likelihood filter achieves the two-hundredths guarantee for every common window of length at least five. -/
theorem fiveStepWindow_controls_actual_error {O : Type*} [Fintype O]
    (G : PUnit → Bool → Distribution O) (fallback p q : Distribution Bool) (record : List (PUnit × O))
    (hG : ∀ o x, 0 < (G PUnit.unit x).weight o) (hk : 5 ≤ record.length) :
    let K := productObservationKernel (fun _ : PUnit => fiveStepTransition) G
    tvDistance (replayBeliefFilter K fallback record p).weight
      (replayBeliefFilter K fallback record q).weight ≤ 1 / 50 := by
  have hobs (a : PUnit) (o : O) (x : Bool) : 0 < (G a x).weight o := by cases a; exact hG o x
  have h := common_record_window_error (fun _ : PUnit => fiveStepTransition) G fallback p q record
    (by omega) (by norm_num : (0 : ℝ) < 2 / 5) (by norm_num : (0 : ℝ) < 3 / 5)
    (fun _ x y => fiveStepTransition_weight_bounds x y) hobs
  exact (h.2.2.1.trans h.2.2.2).trans ((fiveStepWindowBound_threshold (by omega)).mpr hk)

end

end MathLibrary.StochasticControl.PartialObservation
