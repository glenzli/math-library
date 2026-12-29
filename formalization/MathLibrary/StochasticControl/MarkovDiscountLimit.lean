import MathLibrary.StochasticControl.PoissonEquation

/-! Discounted expectations and the Abel limit for a fixed finite Markov kernel. -/

open scoped BigOperators

namespace MathLibrary.StochasticControl.AverageCost

open Discounted

universe u

noncomputable section

variable {S : Type u} [Fintype S] [Nonempty S]

/-- Regard an uncontrolled chain as a control model with a unique action. -/
def chain_stage (P : Kernel S) (c : S → ℝ) : Stage.{u, 0} S where
  Action _ := PUnit
  actionFintype _ := inferInstance
  actionNonempty _ := inferInstance
  transition x _ := P x
  cost x _ := c x

def chain_strategy (P : Kernel S) (c : S → ℝ) (x : S) : Strategy (chain_stage P c) x :=
  Strategy.stationary fun _ => PUnit.unit

/-- The fixed-rule discounted cost under the actual finite-history probability law. -/
def discounted_cost (P : Kernel S) (c : S → ℝ) (β : ℝ) (x : S) : ℝ :=
  infinite_cost β (chain_strategy P c x)

omit [Nonempty S] in
theorem discounted_prefix_sum (P : Kernel S) (c : S → ℝ) (β : ℝ) (N : ℕ) (x : S) :
    truncated_cost β (chain_strategy P c x) N =
      ∑ t ∈ Finset.range N, β ^ t * (P.power t).expect c x := by
  have h (n : ℕ) {t : ℕ} {y : S} (path : History (chain_stage P c) x t y) :
      prefix_value β (chain_strategy P c x) (fun _ => 0) n path =
        ∑ i ∈ Finset.range n, β ^ i * (P.power i).expect c y := by
    induction n generalizing t y with
    | zero => simp [prefix_value]
    | succ n ih =>
        change (Distribution.dirac PUnit.unit).mean (fun a => c y + β *
          (P y).mean (fun z => prefix_value β (chain_strategy P c x) (fun _ => 0) n
            (path.step a z))) = _
        rw [Distribution.mean_dirac, Finset.sum_range_succ', P.power_zero_expect, pow_zero, one_mul]
        simp_rw [ih, mean_finite_sum, Finset.mul_sum]
        rw [add_comm _ (c y)]
        apply congrArg (c y + ·)
        apply Finset.sum_congr rfl
        intro i _
        rw [mean_scale, P.power_succ_expect, pow_succ]
        change β * (β ^ i * P.expect ((P.power i).expect c) y) = _
        ring
  exact h N History.start

theorem discounted_series_converges (P : Kernel S) (c : S → ℝ) {β : ℝ}
    (hβ : 0 ≤ β) (hβ' : β < 1) (x : S) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N,
      |discounted_cost P c β x - ∑ t ∈ Finset.range n, β ^ t * (P.power t).expect c x| < ε := by
  simpa only [discounted_cost, discounted_prefix_sum] using
    truncated_cost_converges hβ hβ' (chain_strategy P c x) hε

theorem discounted_cost_equation (P : Kernel S) (c : S → ℝ) {β : ℝ}
    (hβ : 0 ≤ β) (hβ' : β < 1) (x : S) :
    c x + β * P.expect (discounted_cost P c β) x = discounted_cost P c β x := by
  have h := stationary_cost_fixed (chain_stage P c) hβ hβ' (fun _ => PUnit.unit)
  have hx := congrFun h x
  change action_value (chain_stage P c) β (discounted_cost P c β) x PUnit.unit = _ at hx
  rw [action_value_eq] at hx
  exact hx

theorem eq_discounted_cost_of_equation (P : Kernel S) (c : S → ℝ) {β : ℝ}
    (hβ : 0 ≤ β) (hβ' : β < 1) {w : S → ℝ} (hw : ∀ x, c x + β * P.expect w x = w x) :
    w = discounted_cost P c β := by
  have hfix : stationary_operator (chain_stage P c) β (fun _ => PUnit.unit) w = w := by
    funext x
    rw [stationary_operator, action_value_eq]
    exact hw x
  funext x
  exact (stationary_fixed_cost (x := x) hβ hβ' hfix).symm

private theorem expect_abs_bound (P : Kernel S) (f : S → ℝ) (x : S) :
    |P.expect f x| ≤ sup_norm f := by
  apply abs_le.mpr
  exact ⟨by simpa only [Kernel.expect, Distribution.mean_const] using
      mean_mono (P x) (f := fun _ => -sup_norm f) (g := f) (fun y => (abs_le.mp (abs_le_sup_norm f y)).1),
    by simpa only [Kernel.expect, Distribution.mean_const] using
      mean_mono (P x) (f := f) (g := fun _ => sup_norm f) (fun y => (abs_le.mp (abs_le_sup_norm f y)).2)⟩

theorem discounted_cost_bound (P : Kernel S) (c : S → ℝ) {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) :
    sup_norm (discounted_cost P c β) ≤ sup_norm c / (1 - β) := by
  let w := discounted_cost P c β
  have hb : sup_norm w ≤ sup_norm c + β * sup_norm w := by
    apply sup_norm_le
    intro x
    have hx : c x + β * P.expect w x = w x := discounted_cost_equation P c hβ hβ' x
    rw [← hx]
    refine (abs_add_le _ _).trans (add_le_add (abs_le_sup_norm c x) ?_)
    rw [abs_mul, abs_of_nonneg hβ]
    exact mul_le_mul_of_nonneg_left (expect_abs_bound P w x) hβ
  apply (le_div_iff₀ (sub_pos.mpr hβ')).2
  nlinarith only [hb]

theorem stationary_discount_mean {P : Kernel S} {ρ : Distribution S} (hρ : P.Stationary ρ)
    (c : S → ℝ) {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) :
    ρ.mean (discounted_cost P c β) = ρ.mean c / (1 - β) := by
  let v := discounted_cost P c β
  have h : (fun x => c x + β * P.expect v x) = v := funext (discounted_cost_equation P c hβ hβ')
  have hm := congrArg ρ.mean h
  rw [mean_add, mean_scale, hρ] at hm
  apply (eq_div_iff (sub_pos.mpr hβ').ne').2
  nlinarith only [hm]

/-- Substituting a Poisson solution into the discounted equation gives an exact bias formula. -/
theorem discounted_poisson_identity {P : Kernel S} {c h : S → ℝ} {g : ℝ}
    (hh : Poisson P c g h) {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) (x : S) :
    discounted_cost P c β x = g / (1 - β) + h x - (1 - β) * P.expect (discounted_cost P h β) x := by
  let r := g / (1 - β)
  let v := discounted_cost P h β
  let w : S → ℝ := fun y => r + h y - (1 - β) * P.expect v y
  have hPeq : P.expect h + (fun y => β * P.expect (P.expect v) y) = P.expect v := by
    have hv : h + (fun y => β * P.expect v y) = v := funext (discounted_cost_equation P h hβ hβ')
    simpa only [P.expect_add, P.expect_scale] using congrArg P.expect hv
  have hr : r * (1 - β) = g := div_mul_cancel₀ _ (sub_pos.mpr hβ').ne'
  have hPw : P.expect w = (fun _ => r) + P.expect h - (fun y => (1 - β) * P.expect (P.expect v) y) := by
    change P.expect (((fun _ => r) + h) - (fun y => (1 - β) * P.expect v y)) = _
    rw [P.expect_sub, P.expect_add, P.expect_const, P.expect_scale]
  have heq (y : S) : c y + β * P.expect w y = w y := by
    have he := congrFun hPeq y
    change P.expect h y + β * P.expect (P.expect v) y = P.expect v y at he
    have hmul := congrArg (fun z : ℝ => (1 - β) * z) he
    rw [hPw]
    change c y + β * (r + P.expect h y - (1 - β) * P.expect (P.expect v) y) =
      r + h y - (1 - β) * P.expect v y
    nlinarith only [hr, hh y, hmul]
  exact congrFun (eq_discounted_cost_of_equation P c hβ hβ' heq).symm x

private theorem discounted_zero_gain_bound {P : Kernel S} {h u : S → ℝ} (hu : Poisson P h 0 u)
    {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) : sup_norm (discounted_cost P h β) ≤ 2 * sup_norm u := by
  have hδ := sub_pos.mpr hβ'
  have hcost := (le_div_iff₀ hδ).mp (discounted_cost_bound P u hβ hβ')
  apply sup_norm_le
  intro x
  rw [discounted_poisson_identity hu hβ hβ', zero_div, zero_add]
  calc
    _ ≤ |u x| + |(1 - β) * P.expect (discounted_cost P u β) x| := by
      simpa only [sub_zero, zero_sub, abs_neg] using
        abs_sub_le (u x) 0 ((1 - β) * P.expect (discounted_cost P u β) x)
    _ ≤ sup_norm u + (1 - β) * sup_norm (discounted_cost P u β) := by
      rw [abs_mul, abs_of_nonneg hδ.le]
      exact add_le_add (abs_le_sup_norm u x) (mul_le_mul_of_nonneg_left (expect_abs_bound _ _ _) hδ.le)
    _ ≤ _ := by nlinarith only [hcost]

/-- Math Workspace anchor: h-53e7a304a316162b

A second Poisson solution bounds the bias error uniformly by `2 * (1 - β) * sup_norm u`. -/
theorem abel_error_bound {P : Kernel S} {c h u : S → ℝ} {g : ℝ}
    (hh : Poisson P c g h) (hu : Poisson P h 0 u) {β : ℝ}
    (hβ : 0 ≤ β) (hβ' : β < 1) (x : S) :
    |discounted_cost P c β x - g / (1 - β) - h x| ≤ (1 - β) * (2 * sup_norm u) := by
  have he := discounted_poisson_identity hh hβ hβ' x
  rw [he, show g / (1 - β) + h x - (1 - β) * P.expect (discounted_cost P h β) x -
      g / (1 - β) - h x = -((1 - β) * P.expect (discounted_cost P h β) x) by ring,
    abs_neg, abs_mul, abs_of_nonneg (sub_pos.mpr hβ').le]
  exact mul_le_mul_of_nonneg_left
    ((expect_abs_bound P (discounted_cost P h β) x).trans (discounted_zero_gain_bound hu hβ hβ'))
    (sub_pos.mpr hβ').le

/-- Math Workspace anchor: h-53e7a304a316162b

The centered discounted value, the rescaled value, and every relative coordinate converge
uniformly as the discount approaches one. Two Poisson solves give a first-order bound. -/
theorem fixed_rule_discount_limit {P : Kernel S} (hI : P.Irreducible)
    {ρ : Distribution S} (hρ : P.Stationary ρ) {c h : S → ℝ}
    (hh : Poisson P c (ρ.mean c) h) (hzero : ρ.mean h = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ β : ℝ, 0 ≤ β → β < 1 → 1 - β < δ →
      (∀ x, |discounted_cost P c β x - ρ.mean c / (1 - β) - h x| < ε) ∧
      (∀ x, |(1 - β) * discounted_cost P c β x - ρ.mean c| < ε) ∧
      ∀ x z, |discounted_cost P c β x - discounted_cost P c β z - (h x - h z)| < ε := by
  obtain ⟨u, ⟨hu, _⟩, _⟩ := poisson_centered hI hρ h
  rw [hzero] at hu
  let A := 2 * sup_norm u
  let B := sup_norm h + 2 * A + 1
  have hA : 0 ≤ A := mul_nonneg (by norm_num) (sup_norm_nonneg _)
  have hB : 0 < B := by unfold B; linarith only [hA, sup_norm_nonneg h]
  refine ⟨ε / B, div_pos hε hB, fun β hβ hβ' hδ => ?_⟩
  have hδ₀ := (sub_pos.mpr hβ').le
  have hlimit := (lt_div_iff₀ hB).mp hδ
  let r := ρ.mean c / (1 - β)
  let v := discounted_cost P c β
  have herr (x : S) : |v x - r - h x| ≤ (1 - β) * A := abel_error_bound hh hu hβ hβ' x
  refine ⟨fun x => (herr x).trans_lt ?_, fun x => ?_, fun x z => ?_⟩
  · exact (mul_le_mul_of_nonneg_left (by unfold B; linarith only [hA, sup_norm_nonneg h]) hδ₀).trans_lt hlimit
  · have hr : r * (1 - β) = ρ.mean c := div_mul_cancel₀ _ (sub_pos.mpr hβ').ne'
    have hrewrite : (1 - β) * v x - ρ.mean c = (1 - β) * (v x - r) := by nlinarith only [hr]
    change |(1 - β) * v x - ρ.mean c| < ε
    rw [hrewrite, abs_mul, abs_of_nonneg hδ₀]
    have hx : |v x - r| ≤ sup_norm h + A := by
      have ht := abs_add_le (v x - r - h x) (h x)
      rw [sub_add_cancel] at ht
      have hb := (mul_le_mul_of_nonneg_right (show 1 - β ≤ 1 by linarith only [hβ]) hA)
      linarith only [ht, herr x, abs_le_sup_norm h x, hb]
    exact (mul_le_mul_of_nonneg_left (hx.trans (by unfold B; linarith only [hA])) hδ₀).trans_lt hlimit
  · change |v x - v z - (h x - h z)| < ε
    rw [show v x - v z - (h x - h z) = (v x - r - h x) - (v z - r - h z) by ring]
    have htri : |(v x - r - h x) - (v z - r - h z)| ≤ |v x - r - h x| + |v z - r - h z| := by
      simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (v x - r - h x) 0 (v z - r - h z)
    have hdist := htri.trans (add_le_add (herr x) (herr z))
    refine hdist.trans_lt ?_
    have hsum : (1 - β) * A + (1 - β) * A ≤ (1 - β) * B := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by unfold B; linarith only [sup_norm_nonneg h]) hδ₀
    exact hsum.trans_lt hlimit

end

end MathLibrary.StochasticControl.AverageCost
