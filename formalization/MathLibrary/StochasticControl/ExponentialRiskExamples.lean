import MathLibrary.StochasticControl.ExponentialCertaintyEquivalent

/-! The exact risk reversals at risk parameter log two in Chapter 11. -/

namespace MathLibrary.StochasticControl.ExponentialRisk

noncomputable section

private def sureLaw : Distribution Bool := Distribution.dirac false

private def sureCost : Bool → ℝ := fun _ => 3

private def twoPointCost (z : ℝ) : Bool → ℝ := fun b => if b then z else 0

private theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private theorem exp_log_two_mul (k : ℕ) : Real.exp (Real.log 2 * (k : ℝ)) = (2 : ℝ) ^ k := by
  rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

private theorem sure_moment : exponentialMoment sureLaw (Real.log 2) sureCost = 8 := by
  simp only [exponentialMoment, sureLaw, sureCost, Distribution.mean_dirac]
  exact (exp_log_two_mul 3).trans (by norm_num)

private theorem lottery_mean (q : ℝ) (h₀ : 0 ≤ q) (h₁ : q ≤ 1) (k : ℝ) :
    (Distribution.bernoulli q h₀ h₁).mean (twoPointCost k) = q * k := by
  simp [Distribution.mean_bernoulli, twoPointCost]

private theorem lottery_moment (q : ℝ) (h₀ : 0 ≤ q) (h₁ : q ≤ 1) (k : ℕ) :
    exponentialMoment (Distribution.bernoulli q h₀ h₁) (Real.log 2) (twoPointCost k) =
      (1 - q) + q * (2 : ℝ) ^ k := by
  simp [exponentialMoment, Distribution.mean_bernoulli, twoPointCost, exp_log_two_mul]

/-- Math Workspace anchor: h-5f731d84ddd413bb

The original costs of three and the quarter-chance of eight have reversed rankings. -/
theorem cost_eight_risk_reversal :
    let p := Distribution.bernoulli (1 / 4) (by norm_num) (by norm_num)
    p.mean (twoPointCost 8) = 2 ∧ sureLaw.mean sureCost = 3 ∧
      exponentialMoment p (Real.log 2) (twoPointCost 8) = 64 + 3 / 4 ∧
      certaintyEquivalent sureLaw (Real.log 2) sureCost = 3 ∧
      3 < certaintyEquivalent p (Real.log 2) (twoPointCost 8) := by
  dsimp only
  refine ⟨(lottery_mean _ _ _ _).trans (by norm_num), Distribution.mean_dirac _ _,
    (lottery_moment _ _ _ 8).trans (by norm_num), certaintyEquivalent_const sureLaw log_two_pos 3, ?_⟩
  rw [← certaintyEquivalent_const sureLaw log_two_pos 3]
  apply certaintyEquivalent_lt_of_moment_lt log_two_pos
  change exponentialMoment sureLaw (Real.log 2) sureCost < _
  rw [sure_moment]
  exact lt_of_lt_of_eq (show (8 : ℝ) < 64 + 3 / 4 by norm_num)
    ((lottery_moment _ _ _ 8).trans (by norm_num)).symm

/-- Math Workspace anchor: h-97037f451d1e028f

The fair zero-or-five cost is cheaper by mean and dearer by the exponential criterion. -/
theorem cost_five_risk_reversal :
    let p := Distribution.bernoulli (1 / 2) (by norm_num) (by norm_num)
    p.mean (twoPointCost 5) = 5 / 2 ∧ sureLaw.mean sureCost = 3 ∧
      exponentialMoment sureLaw (Real.log 2) sureCost = 8 ∧
      exponentialMoment p (Real.log 2) (twoPointCost 5) = 33 / 2 ∧
      certaintyEquivalent sureLaw (Real.log 2) sureCost <
        certaintyEquivalent p (Real.log 2) (twoPointCost 5) := by
  dsimp only
  refine ⟨(lottery_mean _ _ _ _).trans (by norm_num), Distribution.mean_dirac _ _, sure_moment,
    (lottery_moment _ _ _ 5).trans (by norm_num), ?_⟩
  apply certaintyEquivalent_lt_of_moment_lt log_two_pos
  rw [sure_moment]
  exact lt_of_lt_of_eq (show (8 : ℝ) < 33 / 2 by norm_num)
    ((lottery_moment _ _ _ 5).trans (by norm_num)).symm

end

end MathLibrary.StochasticControl.ExponentialRisk
