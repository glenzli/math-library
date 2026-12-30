import MathLibrary.StochasticControl.DiscountedPolicies

/-! Translating continuation values and adding a uniform charge to running costs. -/

namespace MathLibrary.StochasticControl.Discounted

universe u v

noncomputable section

variable {State : Type u} [Fintype State]

/-- Add a common charge at each stage while keeping the action and transition data. -/
def add_charge (m : Stage.{u, v} State) (b : ℝ) : Stage.{u, v} State :=
  { m with cost := fun x a => m.cost x a + b }

theorem action_translate (m : Stage.{u, v} State) (β : ℝ) (w : State → ℝ) (r : ℝ)
    (x : State) (a : m.Action x) :
    action_value m β (fun y => w y + r) x a = action_value m β w x a + β * r := by
  rw [action_value_eq, action_value_eq, mean_add_const]
  ring

theorem action_add_charge (m : Stage.{u, v} State) (b β : ℝ) (w : State → ℝ)
    (x : State) (a : m.Action x) :
    action_value (add_charge m b) β w x a = action_value m β w x a + b := by
  rw [action_value_eq, action_value_eq]
  change m.cost x a + b + β * (m.transition x a).mean w = _
  ring

private theorem minimum_shift {A : Type*} {f g : A → ℝ} {u v r : ℝ}
    (hf : ∀ a, u ≤ f a) (hg : ∀ a, v ≤ g a)
    (hmeetf : ∃ a, f a = u) (hmeetg : ∃ a, g a = v) (h : ∀ a, f a = g a + r) : u = v + r := by
  obtain ⟨a, ha⟩ := hmeetf
  obtain ⟨b, hb⟩ := hmeetg
  exact le_antisymm (by linarith only [hf b, h b, hb]) (by linarith only [hg a, h a, ha])

/-- Math Workspace anchor: h-8994c0e034343dae

A translation of the continuation values adds the discounted translation to the Bellman value. -/
theorem bellman_translate (m : Stage.{u, v} State) (β : ℝ) (w : State → ℝ) (r : ℝ) :
    bellman m β (fun y => w y + r) = fun x => bellman m β w x + β * r := by
  funext x
  exact minimum_shift (bellman_le m β _ x) (bellman_le m β w x)
    (exists_minimizing_action m β _ x) (exists_minimizing_action m β w x)
    (action_translate m β w r x)

theorem bellman_add_charge (m : Stage.{u, v} State) (b β : ℝ) (w : State → ℝ) :
    bellman (add_charge m b) β w = fun x => bellman m β w x + b := by
  funext x
  exact minimum_shift (bellman_le (add_charge m b) β w x) (bellman_le m β w x)
    (exists_minimizing_action (add_charge m b) β w x) (exists_minimizing_action m β w x)
    (action_add_charge m b β w x)

theorem charge_balance {β : ℝ} (hβ' : β < 1) (b : ℝ) :
    b + β * (b / (1 - β)) = b / (1 - β) := by
  have h := div_mul_cancel₀ b (sub_pos.mpr hβ').ne'
  nlinarith only [h]

/-- Math Workspace anchor: h-8994c0e034343dae

A uniform running charge translates the fixed point by its discounted present value. -/
theorem fixed_point_add_charge (m : Stage.{u, v} State) (b : ℝ) {β : ℝ} (hβ' : β < 1)
    {w : State → ℝ} (hw : bellman m β w = w) :
    bellman (add_charge m b) β (fun y => w y + b / (1 - β)) = fun y => w y + b / (1 - β) := by
  rw [bellman_add_charge, bellman_translate, hw]
  funext x
  have h := charge_balance hβ' b
  dsimp only
  linarith only [h]

/-- Math Workspace anchor: h-8994c0e034343dae

The same actions minimize before and after the charge and a uniform continuation shift. -/
theorem minimizing_actions_preserved (m : Stage.{u, v} State) (b β r : ℝ) (w : State → ℝ)
    (x : State) (a : m.Action x) :
    action_value (add_charge m b) β (fun y => w y + r) x a =
        bellman (add_charge m b) β (fun y => w y + r) x ↔
      action_value m β w x a = bellman m β w x := by
  rw [action_add_charge, bellman_add_charge]
  change _ = bellman m β (fun y => w y + r) x + b ↔ _
  rw [action_translate, bellman_translate]
  simp

variable {m : Stage.{u, v} State} {x : State}

def charge_history (b : ℝ) : {t : ℕ} → {y : State} →
    History m x t y → History (add_charge m b) x t y
  | _, _, .start => .start
  | _, _, .step h a z => (charge_history b h).step a z

def uncharge_history (b : ℝ) : {t : ℕ} → {y : State} →
    History (add_charge m b) x t y → History m x t y
  | _, _, .start => .start
  | _, _, .step h a z => (uncharge_history b h).step a z

@[simp] theorem uncharge_charge_history (b : ℝ) {t : ℕ} {y : State} (h : History m x t y) :
    uncharge_history b (charge_history b h) = h := by
  induction h with
  | start => rfl
  | step h a z ih => simp only [charge_history, uncharge_history, ih]

@[simp] theorem charge_uncharge_history (b : ℝ) {t : ℕ} {y : State}
    (h : History (add_charge m b) x t y) : charge_history b (uncharge_history b h) = h := by
  induction h with
  | start => rfl
  | step h a z ih => simp only [charge_history, uncharge_history, ih]

/-- The same action laws on corresponding histories before and after adding the charge. -/
def charge_strategy (b : ℝ) : Strategy m x ≃ Strategy (add_charge m b) x where
  toFun π := fun {_ _} h => π (uncharge_history b h)
  invFun π := fun {_ _} h => π (charge_history b h)
  left_inv π := by funext t y h; simp
  right_inv π := by funext t y h; simp

@[simp] theorem charge_strategy_apply (b : ℝ) (π : Strategy m x) {t : ℕ} {y : State}
    (h : History m x t y) : charge_strategy b π (charge_history b h) = π h :=
  congrArg π (uncharge_charge_history b h)

private theorem charged_prefix_terminal (b : ℝ) {β r : ℝ} (hr : b + β * r = r)
    (π : Strategy m x) (N : ℕ) {t : ℕ} {y : State} (h : History m x t y) :
    prefix_value β (charge_strategy b π) (fun _ => r) N (charge_history b h) =
      prefix_value β π (fun _ => 0) N h + r := by
  induction N generalizing t y with
  | zero => simp [prefix_value]
  | succ N ih =>
      change ((charge_strategy b π) (charge_history b h)).mean (fun a => m.cost y a + b + β *
        (m.transition y a).mean (fun z =>
          prefix_value β (charge_strategy b π) (fun _ => r) N (charge_history b (h.step a z)))) = _
      rw [prefix_value, charge_strategy_apply, ← mean_add_const]
      congr 1
      funext a
      simp_rw [ih]
      rw [mean_add_const]
      nlinarith only [hr]

theorem truncated_cost_add_charge (b : ℝ) {β : ℝ} (hβ' : β < 1) (π : Strategy m x) (N : ℕ) :
    let r := b / (1 - β)
    truncated_cost β (charge_strategy b π) N = truncated_cost β π N + (r - β ^ N * r) := by
  let r := b / (1 - β)
  have h₁ := charged_prefix_terminal b (charge_balance hβ' b) π N History.start
  have h₂ := prefix_add_const β (charge_strategy b π) (fun _ => 0) r N History.start
  simp only [zero_add] at h₂
  have h₃ : truncated_cost β (charge_strategy b π) N + β ^ N * r = truncated_cost β π N + r :=
    h₂.symm.trans h₁
  change truncated_cost β (charge_strategy b π) N = truncated_cost β π N + (r - β ^ N * r)
  linarith only [h₃]

variable [Nonempty State]

/-- Math Workspace anchor: h-8994c0e034343dae

Every history-dependent policy incurs the same additional discounted cost. -/
theorem infinite_cost_add_charge (b : ℝ) {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) (π : Strategy m x) :
    infinite_cost β (charge_strategy b π) = infinite_cost β π + b / (1 - β) := by
  let r := b / (1 - β)
  let B := tail_radius m β + tail_radius (add_charge m b) β + |r|
  have hR (s : Stage.{u, v} State) : 0 ≤ tail_radius s β :=
    div_nonneg (max_cost_nonneg s) (sub_pos.mpr hβ').le
  have hB : 0 ≤ B := add_nonneg (add_nonneg (hR m) (hR (add_charge m b))) (abs_nonneg _)
  have hbound (N : ℕ) :
      |infinite_cost β (charge_strategy b π) - (infinite_cost β π + r)| ≤ β ^ N * B := by
    have h₁ := abs_le.mp (infinite_cost_tail hβ hβ' π N)
    have h₂ := abs_le.mp (infinite_cost_tail hβ hβ' (charge_strategy b π) N)
    rw [truncated_cost_add_charge b hβ' π N] at h₂
    change -_ ≤ infinite_cost β (charge_strategy b π) -
      (truncated_cost β π N + (r - β ^ N * r)) ∧ _ at h₂
    have h₃ := mul_le_mul_of_nonneg_left (neg_abs_le r) (pow_nonneg hβ N)
    have h₄ := mul_le_mul_of_nonneg_left (le_abs_self r) (pow_nonneg hβ N)
    apply abs_le.mpr
    dsimp only [B]
    simp only [mul_add, mul_neg] at h₃ ⊢
    constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, h₃, h₄]
  change infinite_cost β (charge_strategy b π) = infinite_cost β π + r
  apply le_antisymm (le_of_geometric_error hβ hβ' hB ?_) (le_of_geometric_error hβ hβ' hB ?_)
  · intro N
    linarith only [(abs_le.mp (hbound N)).2]
  · intro N
    linarith only [(abs_le.mp (hbound N)).1]

/-- Math Workspace anchor: h-8994c0e034343dae

The complete sets of optimal history-dependent policies correspond under the charge. -/
theorem optimal_strategies_preserved (b : ℝ) {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1)
    (π : Strategy m x) :
    (∀ σ : Strategy (add_charge m b) x,
      infinite_cost β (charge_strategy b π) ≤ infinite_cost β σ) ↔
    (∀ σ : Strategy m x, infinite_cost β π ≤ infinite_cost β σ) := by
  constructor
  · intro h σ
    have hh := h (charge_strategy b σ)
    rw [infinite_cost_add_charge b hβ hβ' π, infinite_cost_add_charge b hβ hβ' σ] at hh
    linarith only [hh]
  · intro h σ
    obtain ⟨τ, hτ⟩ := (charge_strategy (m := m) (x := x) b).surjective σ
    rw [← hτ]
    rw [infinite_cost_add_charge b hβ hβ' π, infinite_cost_add_charge b hβ hβ' τ]
    exact add_le_add_left (h τ) _

end

end MathLibrary.StochasticControl.Discounted
