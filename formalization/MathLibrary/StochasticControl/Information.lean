import MathLibrary.StochasticControl.FiniteHorizon

/-! The timing of information and the state augmentation for a remembered observation. -/

open scoped BigOperators

namespace MathLibrary.StochasticControl.Information

noncomputable section

def bit (b : Bool) : ℝ := if b then 1 else 0

def mismatch (a z : Bool) : Bool := Bool.xor a z

def fair : Distribution Bool := Distribution.bernoulli (1 / 2) (by norm_num) (by norm_num)

@[simp] private theorem fair_weight (b : Bool) : fair.weight b = 1 / 2 := by
  cases b <;> norm_num [fair, Distribution.bernoulli]

@[simp] private theorem fair_mean (f : Bool → ℝ) :
    fair.mean f = (1 / 2) * f false + (1 / 2) * f true := by
  rw [fair, Distribution.mean_bernoulli]
  norm_num

private theorem bit_nonneg (b : Bool) : 0 ≤ bit b := by cases b <;> norm_num [bit]

/-- Both states admit both actions, with a zero running charge and a uniform next state. -/
def hidden_stage : Stage Bool where
  Action _ := Bool
  actionFintype _ := inferInstance
  actionNonempty _ := inferInstance
  transition _ _ := fair
  cost _ _ := 0

@[simp] private theorem hidden_row (x a : Bool) : hidden_stage.transition x a = fair := rfl

/-- Math Workspace anchor: h-334d2af084d21339

When the fair bit is drawn independently after the action, each row is the law of `a xor Z`. -/
theorem hidden_transition_law (x a y : Bool) :
    (hidden_stage.transition x a).weight y =
      fair.mean (fun z => bit (decide (mismatch a z = y))) := by
  cases a <;> cases y <;> norm_num [mismatch, bit]

/-- Math Workspace anchor: h-334d2af084d21339

Any randomized action before the draw has the same expected terminal cost. -/
theorem hidden_cost (p : PolicyTree [hidden_stage] false) : p.expected_cost bit = 1 / 2 := by
  rw [PolicyTree.expected_cost_cons]
  change p.1.mean (fun _ : Bool => 0 + fair.mean bit) = _
  norm_num [bit]
  exact p.1.mean_const _

theorem hidden_minimum :
    IsLeast (Set.range fun p : PolicyTree [hidden_stage] false => p.expected_cost bit) (1 / 2) := by
  refine ⟨⟨⟨Distribution.dirac false, fun _ _ => PUnit.unit⟩, hidden_cost _⟩, ?_⟩
  rintro _ ⟨p, rfl⟩
  exact (hidden_cost p).ge

/-- Revelation allows an arbitrary action distribution conditioned on the observed bit. -/
def revealed_cost (rule : Bool → Distribution Bool) : ℝ :=
  fair.mean fun z => (rule z).mean fun a => bit (mismatch a z)

theorem revealed_cost_nonneg (rule : Bool → Distribution Bool) : 0 ≤ revealed_cost rule :=
  fair.mean_nonneg fun z => (rule z).mean_nonneg fun a => bit_nonneg (mismatch a z)

def matching_rule (z : Bool) : Distribution Bool := Distribution.dirac z

theorem revealed_matching_cost : revealed_cost matching_rule = 0 := by
  norm_num [revealed_cost, matching_rule, mismatch, bit]

/-- Math Workspace anchor: h-334d2af084d21339

Choosing the announced bit attains zero among all randomized rules with that information. -/
theorem revealed_minimum : IsLeast (Set.range revealed_cost) 0 := by
  refine ⟨⟨matching_rule, revealed_matching_cost⟩, ?_⟩
  rintro _ ⟨rule, rfl⟩
  exact revealed_cost_nonneg rule

def revealed_joint_mass (rule : Bool → Distribution Bool) (a y : Bool) : ℝ :=
  fair.mean fun z => (rule z).weight a * bit (decide (mismatch a z = y))

/-- Math Workspace anchor: h-334d2af084d21339

Under the matching rule, the action `false` has positive mass and its conditional mismatch
probability is zero. This same entry in the original transition row is one half. -/
theorem revealed_transition_change :
    (∑ y : Bool, revealed_joint_mass matching_rule false y) = 1 / 2 ∧
    revealed_joint_mass matching_rule false true /
      (∑ y : Bool, revealed_joint_mass matching_rule false y) = 0 ∧
    (hidden_stage.transition false false).weight true = 1 / 2 := by
  classical
  norm_num [Fintype.sum_bool, revealed_joint_mass, matching_rule, Distribution.dirac,
    mismatch, bit]

/-! The remembered state consists of the current observation and the initial bit. -/

abbrev RememberedState := Bool × Bool

/-- Math Workspace anchor: h-d6fd6c6da379ab38

At the first stage the sole action resets the observed coordinate and preserves the memory. -/
def reset_stage : Stage.{0, 0} RememberedState where
  Action _ := PUnit
  actionFintype _ := inferInstance
  actionNonempty _ := inferInstance
  transition x _ := Distribution.dirac (false, x.2)
  cost _ _ := 0

/-- Math Workspace anchor: h-d6fd6c6da379ab38

At the second stage the observed coordinate reports disagreement with the remembered bit. -/
def remembered_stage : Stage RememberedState where
  Action _ := Bool
  actionFintype _ := inferInstance
  actionNonempty _ := inferInstance
  transition x a := Distribution.dirac (mismatch a x.2, x.2)
  cost _ _ := 0

@[simp] private theorem remembered_row (x : RememberedState) (a : Bool) :
    remembered_stage.transition x a = Distribution.dirac (mismatch a x.2, x.2) := rfl

def remembered_terminal (x : RememberedState) : ℝ := bit x.1

abbrev RememberedPolicy := (z : Bool) → PolicyTree [reset_stage, remembered_stage] (z, z)

/-- The action distribution on the history reached from the initial bit `z`. -/
def after_reset (p : RememberedPolicy) (z : Bool) : Distribution Bool :=
  ((p z).2 PUnit.unit (false, z)).1

def remembered_cost (p : RememberedPolicy) : ℝ :=
  fair.mean fun z => (p z).expected_cost remembered_terminal

private theorem mean_punit (p : Distribution PUnit) (f : PUnit → ℝ) :
    p.mean f = f PUnit.unit := by
  have h := p.sum_eq_one
  rw [Fintype.sum_unique] at h
  rw [Distribution.mean, Fintype.sum_unique, h, one_mul]

theorem remembered_cost_eq_revealed_cost (p : RememberedPolicy) :
    remembered_cost p = revealed_cost (after_reset p) := by
  unfold remembered_cost revealed_cost
  congr 1
  funext z
  rw [PolicyTree.expected_cost_cons]
  change (p z).1.mean (fun a : PUnit => 0 + (Distribution.dirac (false, z)).mean
    (fun y => ((p z).2 a y).expected_cost remembered_terminal)) = _
  refine (mean_punit (show Distribution PUnit from (p z).1) _).trans ?_
  rw [Distribution.mean_dirac, zero_add, PolicyTree.expected_cost_cons]
  change (after_reset p z).mean (fun a => 0 +
    (Distribution.dirac (mismatch a z, z)).mean
      (fun y => (((p z).2 PUnit.unit (false, z)).2 a y).expected_cost remembered_terminal)) = _
  simp [remembered_terminal]

/-- Realize any choice conditioned on the remembered coordinate in the two-stage model. -/
def realize (rule : Bool → Distribution Bool) : RememberedPolicy :=
  fun _ => ⟨Distribution.dirac PUnit.unit, fun _ y => ⟨rule y.2, fun _ _ => PUnit.unit⟩⟩

@[simp] theorem after_reset_realize (rule : Bool → Distribution Bool) (z : Bool) :
    after_reset (realize rule) z = rule z := rfl

/-- Math Workspace anchor: h-d6fd6c6da379ab38

The optimal cost with memory is attained by matching the initially observed bit. -/
theorem remembered_minimum : IsLeast (Set.range remembered_cost) 0 := by
  refine ⟨⟨realize matching_rule, ?_⟩, ?_⟩
  · rw [remembered_cost_eq_revealed_cost]
    exact revealed_matching_cost
  · rintro _ ⟨p, rfl⟩
    rw [remembered_cost_eq_revealed_cost]
    exact revealed_cost_nonneg _

def recorded_mass (z : Bool) : ℝ :=
  fair.weight z * (reset_stage.transition (z, z) PUnit.unit).weight (false, z)

def recorded_failure_mass (z : Bool) : ℝ :=
  recorded_mass z * (remembered_stage.transition (false, z) false).weight (true, z)

theorem recorded_mass_eq (z : Bool) : recorded_mass z = 1 / 2 := by
  classical
  simp [recorded_mass, reset_stage, Distribution.dirac]

theorem recorded_conditional_failure (z : Bool) :
    recorded_failure_mass z / recorded_mass z = bit z := by
  classical
  cases z <;> norm_num [recorded_failure_mass, recorded_mass_eq,
    Distribution.dirac, mismatch, bit]

/-- Math Workspace anchor: h-d6fd6c6da379ab38

After the reset and the action `false`, two positive histories with observation `false` give
different conditional failure probabilities. No single observed-state transition row suffices. -/
theorem observed_state_insufficient :
    ¬ ∃ row : Distribution Bool, ∀ z : Bool,
      recorded_failure_mass z / recorded_mass z = row.weight true := by
  rintro ⟨row, h⟩
  have h₀ := h false
  have h₁ := h true
  rw [recorded_conditional_failure false] at h₀
  rw [recorded_conditional_failure true] at h₁
  norm_num [bit] at h₀ h₁
  linarith

/-- Both reachable histories have the same current observation, so they must use one law. -/
def ObservationOnly (p : RememberedPolicy) : Prop :=
  ∃ μ : Distribution Bool, ∀ z, after_reset p z = μ

theorem costs_by_initial_bit (μ : Distribution Bool) :
    μ.mean (fun a => bit (mismatch a false)) = μ.weight true ∧
    μ.mean (fun a => bit (mismatch a true)) = 1 - μ.weight true := by
  have h := μ.sum_eq_one
  rw [Fintype.sum_bool] at h
  constructor <;> norm_num [Distribution.mean, Fintype.sum_bool, mismatch, bit]
  linarith

theorem observation_only_cost (p : RememberedPolicy) (hp : ObservationOnly p) :
    remembered_cost p = 1 / 2 := by
  obtain ⟨μ, hμ⟩ := hp
  rw [remembered_cost_eq_revealed_cost]
  unfold revealed_cost
  simp only [hμ, fair_mean, (costs_by_initial_bit μ).1, (costs_by_initial_bit μ).2]
  ring

/-- Math Workspace anchor: h-d6fd6c6da379ab38

For every probability of action `true`, there is an observation-only policy of cost one half. -/
theorem observation_only_realizes (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    ∃ p : RememberedPolicy, ObservationOnly p ∧ (∀ z, (after_reset p z).weight true = q) ∧
      remembered_cost p = 1 / 2 := by
  let μ := Distribution.bernoulli q hq hq'
  let p := realize fun _ => μ
  have hp : ObservationOnly p := ⟨μ, fun _ => rfl⟩
  exact ⟨p, hp, fun _ => rfl, observation_only_cost p hp⟩

/-- Math Workspace anchor: h-d6fd6c6da379ab38

The minimum under the restriction to the current observation is one half. -/
theorem observation_only_minimum :
    IsLeast (Set.range fun p : {p : RememberedPolicy // ObservationOnly p} =>
      remembered_cost p.1) (1 / 2) := by
  let p₀ := realize fun _ => fair
  have hp₀ : ObservationOnly p₀ := ⟨fair, fun _ => rfl⟩
  refine ⟨⟨⟨p₀, hp₀⟩, observation_only_cost p₀ hp₀⟩, ?_⟩
  rintro _ ⟨p, rfl⟩
  exact (observation_only_cost p.1 p.2).ge

end

end MathLibrary.StochasticControl.Information
