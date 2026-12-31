import MathLibrary.StochasticControl.ExponentialRiskEntropy

/-! The transition-law entropy tilt in Exercise 11.3. -/

open scoped BigOperators

namespace MathLibrary.StochasticControl.ExponentialRisk

noncomputable section

private def referenceLaw : Distribution Bool :=
  Distribution.bernoulli (1 / 4) (by norm_num) (by norm_num)

private def referenceCost (x : Bool) : ℝ := if x then 2 else 0

private theorem theta_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private theorem exp_two_log_two : Real.exp (Real.log 2 * 2) = 4 := by
  rw [show Real.log 2 * 2 = (2 : ℕ) * Real.log 2 by ring, Real.exp_nat_mul, Real.exp_log]
  all_goals norm_num

private theorem tilted_moment : exponentialMoment referenceLaw (Real.log 2) referenceCost = 7 / 4 := by
  rw [exponentialMoment, referenceLaw, Distribution.mean_bernoulli]
  norm_num [referenceCost, exp_two_log_two]

/-- Math Workspace anchor: h-f7c2283e94364f5b

The two coordinates of the original tilted distribution are three sevenths and four sevenths. -/
theorem transition_tilt_exercise_weights :
    let q := transitionTilt referenceLaw (Real.log 2) referenceCost
    q.val.weight false = 3 / 7 ∧ q.val.weight true = 4 / 7 := by
  dsimp only
  rw [transitionTilt_weight referenceLaw theta_pos referenceCost false,
    transitionTilt_weight referenceLaw theta_pos referenceCost true, tilted_moment]
  norm_num [referenceLaw, Distribution.bernoulli, referenceCost, exp_two_log_two]

/-- Math Workspace anchor: h-f7c2283e94364f5b

The mean, two KL terms, and entropy objective match the explicit maximum. -/
theorem transition_tilt_exercise_value :
    let q := transitionTilt referenceLaw (Real.log 2) referenceCost
    q.val.mean referenceCost = 8 / 7 ∧
      transitionEntropy referenceLaw q = 3 / 7 * Real.log (4 / 7) + 4 / 7 * Real.log (16 / 7) ∧
      certaintyEquivalent referenceLaw (Real.log 2) referenceCost = Real.log (7 / 4) / Real.log 2 ∧
      (8 / 7 : ℝ) - (Real.log 2)⁻¹ *
        (3 / 7 * Real.log (4 / 7) + 4 / 7 * Real.log (16 / 7)) = Real.log (7 / 4) / Real.log 2 := by
  let q := transitionTilt referenceLaw (Real.log 2) referenceCost
  have hm : q.val.mean referenceCost = 8 / 7 := by
    rw [Distribution.mean, Fintype.sum_bool, transition_tilt_exercise_weights.1, transition_tilt_exercise_weights.2]
    norm_num [referenceCost]
  have hkl : transitionEntropy referenceLaw q = 3 / 7 * Real.log (4 / 7) + 4 / 7 * Real.log (16 / 7) := by
    rw [transitionEntropy_eq_sum, Fintype.sum_bool, transition_tilt_exercise_weights.1,
      transition_tilt_exercise_weights.2]
    norm_num [referenceLaw, Distribution.bernoulli]
    ring
  have hv : certaintyEquivalent referenceLaw (Real.log 2) referenceCost = Real.log (7 / 4) / Real.log 2 := by
    rw [certaintyEquivalent, tilted_moment]
  have he := ((transition_entropy_variational referenceLaw theta_pos referenceCost).2 q).2 rfl
  rw [transitionObjective, hm, hkl, hv] at he
  exact ⟨hm, hkl, hv, he⟩

/-- Math Workspace anchor: h-f7c2283e94364f5b

The computed KL reduces to the closed form in the answer. -/
theorem transition_tilt_exercise_KL_closed_form :
    transitionEntropy referenceLaw (transitionTilt referenceLaw (Real.log 2) referenceCost) =
      -Real.log (7 / 4) + (8 / 7) * Real.log 2 := by
  have he := transition_tilt_exercise_value.2.2.2
  rw [← transition_tilt_exercise_value.2.1] at he
  field_simp [theta_pos.ne'] at he
  linarith only [he]

end

end MathLibrary.StochasticControl.ExponentialRisk
