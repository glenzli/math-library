import MathLibrary.StochasticControl.DiscountedPolicies

/-! Exact one-state examples of a sharp residual bound and the undiscounted boundary. -/

namespace MathLibrary.StochasticControl.Discounted

universe u

noncomputable section

private def one_state_stage {A : Type u} [Fintype A] [Nonempty A] (c : A → ℝ) : Stage PUnit where
  Action _ := A
  actionFintype _ := inferInstance
  actionNonempty _ := inferInstance
  transition _ _ := Distribution.dirac PUnit.unit
  cost _ := c

private theorem one_state_action_value {A : Type u} [Fintype A] [Nonempty A] (c : A → ℝ)
    (β : ℝ) (w : PUnit → ℝ) (a : A) :
    action_value (one_state_stage c) β w PUnit.unit a = c a + β * w PUnit.unit := by
  rw [action_value_eq]
  change c a + β * (Distribution.dirac PUnit.unit).mean w = _
  rw [Distribution.mean_dirac]

/-- The two actions have real costs `-1` and `2` and both return to the only state. -/
def residual_stage : Stage PUnit := one_state_stage (fun a : Bool => if a then 2 else -1)

/-- Math Workspace anchor: h-b2ea7610384017ad

The negative-cost action attains the minimum for every continuation value. -/
theorem residual_bellman (w : PUnit → ℝ) :
    bellman residual_stage (3 / 4) w PUnit.unit = -1 + (3 / 4) * w PUnit.unit := by
  have h (a : Bool) := one_state_action_value (fun b : Bool => if b then 2 else -1) (3 / 4) w a
  refine le_antisymm ?_ ?_
  · have hb := bellman_le residual_stage (3 / 4) w PUnit.unit false
    change bellman residual_stage (3 / 4) w PUnit.unit ≤ _
    exact hb.trans_eq (by simpa only [Bool.false_eq_true, ↓reduceIte] using h false)
  · obtain ⟨a, ha⟩ := exists_minimizing_action residual_stage (3 / 4) w PUnit.unit
    change Bool at a
    rw [← ha]
    change _ ≤ action_value (one_state_stage (fun b : Bool => if b then 2 else -1))
      (3 / 4) w PUnit.unit a
    rw [h a]
    cases a <;> simp
    linarith

theorem residual_fixed_point :
    bellman residual_stage (3 / 4) (fun _ => -4) = fun _ => -4 := by
  funext x
  cases x
  norm_num [residual_bellman]

/-- Math Workspace anchor: h-b2ea7610384017ad

The fixed point `-4` is also the least expected infinite cost among all strategies. -/
theorem residual_optimal_value :
    IsLeast (Set.range fun π : Strategy residual_stage PUnit.unit => infinite_cost (3 / 4) π) (-4) :=
  (stationary_optimality residual_stage (by norm_num) (by norm_num) residual_fixed_point).2.1 PUnit.unit

private theorem singleton_norm (w : PUnit → ℝ) : sup_norm w = |w PUnit.unit| := by
  refine le_antisymm (sup_norm_le ?_) (abs_le_sup_norm w PUnit.unit)
  intro x
  cases x
  exact le_rfl

/-- Math Workspace anchor: h-b2ea7610384017ad

From zero, the first two values are `-1` and `-7/4`. The residual `9/16` yields the
certificate `9/4`, which equals the actual sup error. -/
theorem residual_certificate_exact :
    let T := bellman residual_stage (3 / 4)
    let w₁ := T 0
    let w₂ := T w₁
    w₁ PUnit.unit = -1 ∧ w₂ PUnit.unit = -7 / 4 ∧
      sup_norm (T w₂ - w₂) = 9 / 16 ∧
      sup_norm (T w₂ - w₂) / (1 - 3 / 4) = 9 / 4 ∧
      sup_norm (w₂ - (fun _ => -4)) = 9 / 4 := by
  have h₁ : bellman residual_stage (3 / 4) 0 PUnit.unit = -1 := by
    norm_num [residual_bellman]
  have h₂ : bellman residual_stage (3 / 4) (bellman residual_stage (3 / 4) 0) PUnit.unit = -7 / 4 := by
    rw [residual_bellman, h₁]
    norm_num
  let w₂ := bellman residual_stage (3 / 4) (bellman residual_stage (3 / 4) 0)
  have hres : sup_norm (bellman residual_stage (3 / 4) w₂ - w₂) = 9 / 16 := by
    rw [singleton_norm]
    change |bellman residual_stage (3 / 4) w₂ PUnit.unit - w₂ PUnit.unit| = _
    rw [residual_bellman, show w₂ PUnit.unit = -7 / 4 from h₂]
    norm_num
  refine ⟨h₁, h₂, hres, ?_, ?_⟩
  · change sup_norm (bellman residual_stage (3 / 4) w₂ - w₂) / (1 - 3 / 4) = _
    rw [hres]
    norm_num
  · rw [singleton_norm]
    change |w₂ PUnit.unit - (-4)| = _
    rw [show w₂ PUnit.unit = -7 / 4 from h₂]
    norm_num

/-- The one-state, one-action model with constant running cost `c`. -/
def constant_stage (c : ℝ) : Stage.{0, 0} PUnit := one_state_stage (fun _ : PUnit => c)

theorem constant_bellman_at_one (c : ℝ) (w : PUnit → ℝ) (x : PUnit) :
    bellman (constant_stage c) 1 w x = c + w x := by
  cases x
  obtain ⟨a, ha⟩ := exists_minimizing_action (constant_stage c) 1 w PUnit.unit
  rw [← ha]
  have hv := one_state_action_value (fun _ : PUnit => c) 1 w a
  simpa only [one_mul] using hv

private theorem constant_prefix (c : ℝ) (π : Strategy (constant_stage c) PUnit.unit)
    (N : ℕ) {t : ℕ} {y : PUnit} (h : History (constant_stage c) PUnit.unit t y) :
    prefix_value 1 π (fun _ => 0) N h = (N : ℝ) * c := by
  induction N generalizing t y with
  | zero => simp [prefix_value]
  | succ N ih =>
      change (π h).mean (fun a => c + 1 * (Distribution.dirac PUnit.unit).mean
        (fun z => prefix_value 1 π (fun _ => 0) N (h.step a z))) = _
      simp only [ih, Distribution.mean_const, one_mul, Nat.cast_succ]
      ring

theorem constant_truncated_cost (c : ℝ) (π : Strategy (constant_stage c) PUnit.unit) (N : ℕ) :
    truncated_cost 1 π N = (N : ℝ) * c := constant_prefix c π N History.start

/-- Math Workspace anchor: h-139098726dc93d8b

At discount one and unit cost, the prefixes equal their length and diverge to positive infinity.
The equation `v + 1 = v` has no real solution. -/
theorem undiscounted_unit_cost :
    (∀ (π : Strategy (constant_stage 1) PUnit.unit) N, truncated_cost 1 π N = (N : ℝ)) ∧
    (∀ (π : Strategy (constant_stage 1) PUnit.unit) (b : ℝ),
      ∃ N : ℕ, ∀ n ≥ N, b < truncated_cost 1 π n) ∧
    ¬ ∃ w : PUnit → ℝ, bellman (constant_stage 1) 1 w = w := by
  have hcost (π : Strategy (constant_stage 1) PUnit.unit) (N : ℕ) :
      truncated_cost 1 π N = (N : ℝ) := by rw [constant_truncated_cost, mul_one]
  refine ⟨hcost, ?_, ?_⟩
  · intro π b
    obtain ⟨N, hN⟩ := exists_nat_gt b
    refine ⟨N, fun n hn => ?_⟩
    rw [hcost]
    exact hN.trans_le (by exact_mod_cast hn)
  · rintro ⟨w, hw⟩
    have hx := congrFun hw PUnit.unit
    rw [constant_bellman_at_one] at hx
    linarith

/-- Math Workspace anchor: h-139098726dc93d8b

At discount one and zero cost, every prefix equals zero and every function is a fixed point. -/
theorem undiscounted_zero_cost :
    (∀ (π : Strategy (constant_stage 0) PUnit.unit) N, truncated_cost 1 π N = 0) ∧
    ∀ w : PUnit → ℝ, bellman (constant_stage 0) 1 w = w := by
  refine ⟨fun π N => by rw [constant_truncated_cost, mul_zero], fun w => ?_⟩
  funext x
  rw [constant_bellman_at_one, zero_add]

end

end MathLibrary.StochasticControl.Discounted
