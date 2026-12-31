import MathLibrary.StochasticControl.ExponentialRiskBellman
import MathLibrary.StochasticControl.ExponentialRiskEntropyExamples

/-! The two-round decision and its different expected-cost and exponential-risk minimizers. -/

namespace MathLibrary.StochasticControl.ExponentialRisk

noncomputable section

/-- Math Workspace anchor: h-28f3fc745d7cdce1

The first stage has the specified lottery and deterministic prevention transitions. -/
def preventionStage : Stage.{0, 0} Bool where
  Action _ := Bool
  actionFintype _ := inferInstance
  actionNonempty _ := inferInstance
  transition _ b :=
    if b then Distribution.dirac false else Distribution.bernoulli (1 / 4) (by norm_num) (by norm_num)
  cost _ b := if b then 3 / 5 else 0

/-- Math Workspace anchor: h-28f3fc745d7cdce1

The next state incurs its stated deterministic cost without a choice. -/
def damageStage : Stage.{0, 0} Bool where
  Action _ := PUnit
  actionFintype _ := inferInstance
  actionNonempty _ := inferInstance
  transition x _ := Distribution.dirac x
  cost x _ := if x then 2 else 0

private def damageCost (x : Bool) : ℝ := if x then 2 else 0

private def θ : ℝ := Real.log 2

local notation "g₀" => (fun _ : Bool => (0 : ℝ))

private theorem theta_pos : 0 < θ := Real.log_pos (by norm_num)

private theorem expected_damage (x : Bool) : value g₀ [damageStage] x = damageCost x := by
  obtain ⟨a, ha⟩ := damageStage.exists_minimizer (value g₀ []) x
  have he : damageStage.action_value (value g₀ []) x a = damageCost x := by
    simp [Stage.action_value, damageStage, damageCost, value, Distribution.mean_const]
  exact ha.symm.trans he

private theorem exponential_damage (x : Bool) : riskValue θ g₀ [damageStage] x = damageCost x := by
  obtain ⟨a, ha⟩ := (riskValue_Bellman theta_pos g₀ damageStage [] x).1
  change damageStage.cost x a + certaintyEquivalent (damageStage.transition x a) θ (riskValue θ g₀ []) =
    riskValue θ g₀ [damageStage] x at ha
  have ht : riskValue θ g₀ [] = g₀ := funext (riskValue_terminal theta_pos g₀)
  rw [ht, certaintyEquivalent_const _ theta_pos, add_zero] at ha
  exact ha.symm

def expectedCandidate (b : Bool) : ℝ :=
  preventionStage.action_value (value g₀ [damageStage]) false b

def riskCandidate (b : Bool) : ℝ :=
  preventionStage.cost false b +
    certaintyEquivalent (preventionStage.transition false b) θ (riskValue θ g₀ [damageStage])

/-- Math Workspace anchor: h-28f3fc745d7cdce1

The two expected-cost candidates are one half and three fifths. -/
theorem prevention_expected_candidates :
    expectedCandidate false = 1 / 2 ∧ expectedCandidate true = 3 / 5 := by
  have he : value g₀ [damageStage] = damageCost := funext expected_damage
  unfold expectedCandidate Stage.action_value
  rw [he]
  change 0 + (Distribution.bernoulli (1 / 4) (by norm_num) (by norm_num)).mean damageCost = 1 / 2 ∧
    3 / 5 + (Distribution.dirac false).mean damageCost = 3 / 5
  norm_num [damageCost, Distribution.mean_bernoulli, Distribution.mean_dirac]

/-- Math Workspace anchor: h-28f3fc745d7cdce1

The two exponential-risk candidates have the values in the solution. -/
theorem prevention_exponential_candidates :
    riskCandidate false = Real.log (7 / 4) / Real.log 2 ∧ riskCandidate true = 3 / 5 := by
  have he : riskValue θ g₀ [damageStage] = damageCost := funext exponential_damage
  unfold riskCandidate
  rw [he]
  constructor
  · change 0 + certaintyEquivalent (Distribution.bernoulli (1 / 4) (by norm_num) (by norm_num))
      θ damageCost = _
    rw [zero_add]
    exact transition_tilt_exercise_value.2.2.1
  · change (3 / 5 : ℝ) + certaintyEquivalent (Distribution.dirac false) θ damageCost = 3 / 5
    change (3 / 5 : ℝ) + Real.log ((Distribution.dirac false).mean
      (fun x => Real.exp (θ * damageCost x))) / θ = 3 / 5
    rw [Distribution.mean_dirac]
    simp [damageCost]

private theorem exponential_prevention_strict : (3 / 5 : ℝ) < Real.log (7 / 4) / Real.log 2 := by
  have hpow : (2 : ℝ) ^ 3 < (7 / 4 : ℝ) ^ 5 := by norm_num
  have hlog := Real.log_lt_log (by positivity : 0 < (2 : ℝ) ^ 3) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  norm_num at hlog
  apply (lt_div_iff₀ theta_pos).2
  change (3 / 5 : ℝ) * Real.log 2 < Real.log (7 / 4)
  linarith only [hlog]

/-- Math Workspace anchor: h-28f3fc745d7cdce1

Expected-cost backward induction uniquely chooses no prevention. -/
theorem prevention_expected_choice :
    ∀ a : Bool,
      expectedCandidate a = value g₀ [preventionStage, damageStage] false ↔ a = false := by
  have hlt : expectedCandidate false < expectedCandidate true := by
    rw [prevention_expected_candidates.1, prevention_expected_candidates.2]
    norm_num
  have heq : value g₀ [preventionStage, damageStage] false = expectedCandidate false := by
    obtain ⟨a, ha⟩ := preventionStage.exists_minimizer (value g₀ [damageStage]) false
    change expectedCandidate a = value g₀ [preventionStage, damageStage] false at ha
    cases a
    · exact ha.symm
    · have hb : value g₀ [preventionStage, damageStage] false ≤ expectedCandidate false :=
        preventionStage.bellman_le _ false false
      exact False.elim ((not_le.mpr hlt) (ha.le.trans hb))
  intro a
  rw [heq]
  cases a
  · simp
  · exact iff_false_intro (ne_of_gt hlt) |>.trans (by simp)

/-- Math Workspace anchor: h-28f3fc745d7cdce1

At log-two risk the actual Bellman minimizer uniquely chooses prevention. -/
theorem prevention_exponential_choice :
    ∀ a : Bool,
      riskCandidate a = riskValue θ g₀ [preventionStage, damageStage] false ↔ a = true := by
  have hlt : riskCandidate true < riskCandidate false := by
    rw [prevention_exponential_candidates.1, prevention_exponential_candidates.2]
    exact exponential_prevention_strict
  have hmin : IsLeast (Set.range riskCandidate) (riskValue θ g₀ [preventionStage, damageStage] false) :=
    riskValue_Bellman theta_pos g₀ preventionStage [damageStage] false
  obtain ⟨a, ha⟩ := hmin.1
  have heq : riskValue θ g₀ [preventionStage, damageStage] false = riskCandidate true := by
    cases a
    · exact False.elim ((not_le.mpr hlt) (ha.le.trans (hmin.2 ⟨true, rfl⟩)))
    · exact ha.symm
  intro a
  rw [heq]
  cases a
  · exact iff_false_intro (ne_of_gt hlt) |>.trans (by simp)
  · simp

end

end MathLibrary.StochasticControl.ExponentialRisk
