import MathLibrary.StochasticControl.MarkovDiscountLimit
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! The three-state periodic cycle and the three-state absorbing split. -/

open scoped BigOperators

namespace MathLibrary.StochasticControl.AverageCost.PeriodicCycle

noncomputable section

abbrev State := Fin 3

def phase (n : ℕ) : State := ⟨n % 3, Nat.mod_lt _ (by decide)⟩

def step (x : State) : State := phase (x.val + 1)

private theorem phase_zero : phase 0 = (0 : State) := rfl

private theorem phase_of_state (x : State) : phase x.val = x :=
  Fin.ext (Nat.mod_eq_of_lt x.isLt)

private theorem step_phase (n : ℕ) : step (phase n) = phase (n + 1) := by
  apply Fin.ext
  change (n % 3 + 1) % 3 = (n + 1) % 3
  omega

@[simp] private theorem step_zero : step 0 = 1 := rfl
@[simp] private theorem step_one : step 1 = 2 := rfl
@[simp] private theorem step_two : step 2 = 0 := rfl

/-- The deterministic transition (0	o1	o2	o0). -/
def cycle : Kernel State := fun x => Distribution.dirac (step x)

def cycle_cost (x : State) : ℝ := 2 * x.val

def cycle_bias (x : State) : ℝ := if x = 0 then 0 else 2

def uniform : Distribution State where
  weight _ := 1 / 3
  nonneg _ := by norm_num
  sum_eq_one := by rw [Fin.sum_univ_three]; norm_num

private theorem cycle_expect (f : State → ℝ) (x : State) : cycle.expect f x = f (step x) :=
  Distribution.mean_dirac (step x) f

theorem power_at_phase (f : State → ℝ) (n k : ℕ) :
    (cycle.power n).expect f (phase k) = f (phase (k + n)) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
      rw [Kernel.power_succ_expect, cycle_expect, step_phase, ih]
      rw [show k + 1 + n = k + (n + 1) by omega]

theorem cycle_irreducible : cycle.Irreducible := by
  classical
  intro x y
  let n := (y.val + 3 - x.val) % 3
  refine ⟨n, ?_⟩
  rw [← mean_atom (cycle.power n x) y]
  change 0 < (cycle.power n).expect (atom y) x
  have he := power_at_phase (atom y) n x.val
  rw [phase_of_state] at he
  have hphase : phase (x.val + n) = y := by
    apply Fin.ext
    change (x.val + (y.val + 3 - x.val) % 3) % 3 = y.val
    have hx := x.isLt
    have hy := y.isLt
    omega
  rw [he, hphase]
  norm_num [atom]

theorem cycle_stationary : cycle.Stationary uniform := by
  intro f
  change (∑ x : State, (1 / 3) * cycle.expect f x) = ∑ x : State, (1 / 3) * f x
  simp only [Fin.sum_univ_three, cycle_expect, step_zero, step_one, step_two]
  ring

theorem cycle_gain : uniform.mean cycle_cost = 2 := by
  change (∑ x : State, (1 / 3) * (2 * (x.val : ℝ))) = 2
  norm_num [Fin.sum_univ_three]

theorem cycle_poisson : Poisson cycle cycle_cost 2 cycle_bias := by
  intro x
  rw [cycle_expect]
  fin_cases x <;> norm_num [cycle_cost, cycle_bias, step, phase]

theorem cycle_reference : cycle_bias 0 = 0 := rfl

private theorem power_from_zero (f : State → ℝ) (n : ℕ) :
    (cycle.power n).expect f 0 = f (phase n) := by
  simpa only [phase_zero, zero_add] using power_at_phase f n 0

private theorem bias_at_phase (n : ℕ) : cycle_bias (phase n) = if n % 3 = 0 then 0 else 2 := by
  have h : phase n = 0 ↔ n % 3 = 0 := by
    constructor
    · intro hv
      exact congrArg Fin.val hv
    · intro hv
      apply Fin.ext
      exact hv
  simp only [cycle_bias, h]

/-- Math Workspace anchor: h-40fd8ff77cf07184

The three residue classes give the stated undiscounted expected ledger remainders. -/
theorem cycle_remainder (N : ℕ) : cycle.ledger cycle_cost N 0 - (N : ℝ) * 2 =
    if N % 3 = 0 then 0 else -2 := by
  rw [poisson_ledger cycle_poisson, power_from_zero, bias_at_phase, cycle_reference]
  by_cases h : N % 3 = 0 <;> simp [h]

theorem cycle_remainder_no_limit : ¬ ∃ l : ℝ, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
    |cycle.ledger cycle_cost n 0 - (n : ℝ) * 2 - l| < ε := by
  rintro ⟨l, hl⟩
  obtain ⟨N, hN⟩ := hl (1 / 2) (by norm_num)
  have h₀ := hN (3 * N) (by omega)
  have h₁ := hN (3 * N + 1) (by omega)
  rw [cycle_remainder, if_pos (by omega)] at h₀
  rw [cycle_remainder, if_neg (by omega)] at h₁
  linarith only [(abs_lt.mp h₀).2, (abs_lt.mp h₁).1]

/-- The finite discounted sum at the end of `n` complete turns around the cycle. -/
def blocks (β : ℝ) (n : ℕ) : ℝ := ∑ t ∈ Finset.range (3 * n), β ^ t * cycle_cost (phase t)

theorem blocks_succ (β : ℝ) (n : ℕ) :
    blocks β (n + 1) = blocks β n + β ^ (3 * n) * (2 * β + 4 * β ^ 2) := by
  have ht : 3 * (n + 1) = (3 * n + 2) + 1 := by omega
  unfold blocks
  rw [ht, Finset.sum_range_succ]
  change (∑ t ∈ Finset.range ((3 * n + 1) + 1), β ^ t * cycle_cost (phase t)) + _ = _
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have h₀ : phase (3 * n) = (0 : State) := by
    apply Fin.ext
    change (3 * n) % 3 = 0
    omega
  have h₁ : phase (3 * n + 1) = (1 : State) := by
    apply Fin.ext
    change (3 * n + 1) % 3 = 1
    omega
  have h₂ : phase (3 * n + 2) = (2 : State) := by
    apply Fin.ext
    change (3 * n + 2) % 3 = 2
    omega
  rw [h₀, h₁, h₂]
  norm_num [cycle_cost, pow_add]
  ring

def closed_discount (β : ℝ) : ℝ := (2 * β + 4 * β ^ 2) / (1 - β ^ 3)

theorem grouped_discount_sum {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) (n : ℕ) :
    blocks β n = closed_discount β * (1 - β ^ (3 * n)) := by
  have hd : 0 < 1 - β ^ 3 := sub_pos.mpr (pow_lt_one₀ hβ hβ' (by decide))
  have hq : closed_discount β * (1 - β ^ 3) = 2 * β + 4 * β ^ 2 := div_mul_cancel₀ _ hd.ne'
  induction n with
  | zero => simp [blocks]
  | succ n ih =>
      rw [blocks_succ, ih, show 3 * (n + 1) = 3 * n + 3 by omega, pow_add]
      have h := congrArg (fun r : ℝ => β ^ (3 * n) * r) hq
      nlinarith only [h]

theorem truncated_at_blocks (β : ℝ) (n : ℕ) :
    Discounted.truncated_cost β (chain_strategy cycle cycle_cost 0) (3 * n) = blocks β n := by
  rw [discounted_prefix_sum]
  simp only [blocks, power_from_zero]

/-- Math Workspace anchor: h-40fd8ff77cf07184

Grouping the discounted costs into actual three-stage blocks gives the claimed series sum. -/
theorem cycle_discount_cost {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) :
    discounted_cost cycle cycle_cost β 0 = closed_discount β := by
  let r := Discounted.tail_radius (chain_stage cycle cycle_cost) β
  let B := r + |closed_discount β|
  have hr : 0 ≤ r := div_nonneg (Discounted.max_cost_nonneg _) (sub_pos.mpr hβ').le
  have hB : 0 ≤ B := add_nonneg hr (abs_nonneg _)
  have hc (n : ℕ) : |discounted_cost cycle cycle_cost β 0 - closed_discount β| ≤ (β ^ 3) ^ n * B := by
    have htail := Discounted.infinite_cost_tail hβ hβ' (chain_strategy cycle cycle_cost 0) (3 * n)
    rw [truncated_at_blocks] at htail
    have hblock : |blocks β n - closed_discount β| ≤ β ^ (3 * n) * |closed_discount β| := by
      rw [grouped_discount_sum hβ hβ', show closed_discount β * (1 - β ^ (3 * n)) - closed_discount β =
        -(β ^ (3 * n) * closed_discount β) by ring, abs_neg, abs_mul, abs_of_nonneg (pow_nonneg hβ _)]
    calc
      _ ≤ |discounted_cost cycle cycle_cost β 0 - blocks β n| + |blocks β n - closed_discount β| :=
        abs_sub_le _ _ _
      _ ≤ β ^ (3 * n) * r + β ^ (3 * n) * |closed_discount β| := add_le_add htail hblock
      _ = _ := by rw [← mul_add, pow_mul]
  have hcube := pow_lt_one₀ hβ hβ' (show (3 : ℕ) ≠ 0 by decide)
  apply le_antisymm (Discounted.le_of_geometric_error (pow_nonneg hβ 3) hcube hB ?_)
    (Discounted.le_of_geometric_error (pow_nonneg hβ 3) hcube hB ?_)
  · intro n
    linarith only [(abs_le.mp (hc n)).2]
  · intro n
    linarith only [(abs_le.mp (hc n)).1]

theorem cycle_scaled_formula {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) :
    (1 - β) * discounted_cost cycle cycle_cost β 0 = (2 * β + 4 * β ^ 2) / (1 + β + β ^ 2) := by
  rw [cycle_discount_cost hβ hβ', closed_discount]
  have hδ : 0 < 1 - β := sub_pos.mpr hβ'
  have hd : 0 < 1 + β + β ^ 2 := by nlinarith only [hβ, sq_nonneg β]
  rw [show 1 - β ^ 3 = (1 - β) * (1 + β + β ^ 2) by ring]
  field_simp [hδ.ne', hd.ne']

/-- Math Workspace anchor: h-40fd8ff77cf07184

The normalized grouped series has limit 2. -/
theorem cycle_scaled_limit {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ β : ℝ, 0 ≤ β → β < 1 → 1 - β < δ →
      |(1 - β) * discounted_cost cycle cycle_cost β 0 - 2| < ε := by
  refine ⟨ε / 4, by positivity, fun β hβ hβ' hδ => ?_⟩
  rw [cycle_scaled_formula hβ hβ']
  have hd : 0 < 1 + β + β ^ 2 := by nlinarith only [hβ, sq_nonneg β]
  have hβsq : β ^ 2 ≤ 1 := pow_le_one₀ hβ hβ'.le
  rw [show (2 * β + 4 * β ^ 2) / (1 + β + β ^ 2) - 2 =
      -(2 * (1 - β ^ 2) / (1 + β + β ^ 2)) by field_simp [hd.ne']; ring, abs_neg,
    abs_of_nonneg (div_nonneg (by linarith only [hβsq]) hd.le)]
  have hnum : 2 * (1 - β ^ 2) ≤ 4 * (1 - β) := by nlinarith only [sq_nonneg (1 - β)]
  refine (div_le_self (by linarith only [hβsq]) (by nlinarith only [hβ, sq_nonneg β])).trans_lt ?_
  exact hnum.trans_lt (by linarith only [hδ])

end

end MathLibrary.StochasticControl.AverageCost.PeriodicCycle

namespace MathLibrary.StochasticControl.AverageCost.AbsorbingSplit

noncomputable section

/-- `none` is the initial state S. The two `some` states are A and B. -/
abbrev State := Option Bool

def split : Distribution Bool := Distribution.bernoulli (2 / 3) (by norm_num) (by norm_num)

theorem split_mean (f : Bool → ℝ) : split.mean f = (1 / 3) * f false + (2 / 3) * f true := by
  rw [split, Distribution.mean_bernoulli]
  norm_num

def chain : Kernel State
  | none => mix split fun b => Distribution.dirac (some b)
  | some b => Distribution.dirac (some b)

def cost : State → ℝ
  | none => 5
  | some false => 0
  | some true => 3

def state_gain : State → ℝ
  | none => 2
  | some false => 0
  | some true => 3

@[simp] theorem expect_absorber (f : State → ℝ) (b : Bool) :
    chain.expect f (some b) = f (some b) := Distribution.mean_dirac _ _

theorem expect_start (f : State → ℝ) :
    chain.expect f none = (1 / 3) * f (some false) + (2 / 3) * f (some true) := by
  change (mix split fun b => Distribution.dirac (some b)).mean f = _
  rw [mean_mix]
  simp only [Distribution.mean_dirac, split_mean]

theorem absorbing_expected_ledger (n : ℕ) (b : Bool) :
    chain.ledger cost n (some b) = (n : ℝ) * cost (some b) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Kernel.ledger_succ, Pi.add_apply, expect_absorber, ih, Nat.cast_succ]
      ring

theorem start_expected_ledger (n : ℕ) : chain.ledger cost (n + 1) none = 5 + (n : ℝ) * 2 := by
  rw [Kernel.ledger_succ, Pi.add_apply, expect_start, absorbing_expected_ledger,
    absorbing_expected_ledger]
  change 5 + ((1 / 3) * ((n : ℝ) * 0) + (2 / 3) * ((n : ℝ) * 3)) = _
  ring

private theorem average_error {g : ℝ} (hg : |5 - g| ≤ 5) (n : ℕ) :
    |(5 + (n : ℝ) * g) / (n + 1 : ℝ) - g| ≤ 5 / (n + 1 : ℝ) := by
  have hd : 0 < (n : ℝ) + 1 := by positivity
  have h : (5 + (n : ℝ) * g) / (n + 1 : ℝ) - g = (5 - g) / (n + 1 : ℝ) := by
    field_simp [hd.ne']
    ring
  rw [h, abs_div, abs_of_nonneg hd.le]
  exact div_le_div_of_nonneg_right hg hd.le

private theorem error_eventually_small {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, 5 / (n + 1 : ℝ) < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (5 / ε)
  refine ⟨N, fun n hn => ?_⟩
  have hcast : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hbound : 5 / ε < (n : ℝ) + 1 := by linarith only [hN, hcast]
  have hmul := (div_lt_iff₀ hε).mp hbound
  exact (div_lt_iff₀ (by positivity)).mpr (by linarith only [hmul])

theorem expected_average_error (n : ℕ) (x : State) :
    |chain.ledger cost (n + 1) x / (n + 1 : ℝ) - state_gain x| ≤ 5 / (n + 1 : ℝ) := by
  cases x with
  | none =>
      rw [start_expected_ledger]
      exact average_error (g := 2) (by norm_num) n
  | some b =>
      rw [absorbing_expected_ledger, Nat.cast_succ]
      have h : ((n : ℝ) + 1) * cost (some b) / (n + 1 : ℝ) = cost (some b) :=
        mul_div_cancel_left₀ _ (by positivity)
      have heq : cost (some b) = state_gain (some b) := by cases b <;> rfl
      rw [h, heq, sub_self, abs_zero]
      positivity

/-- Math Workspace anchor: h-7329e3c4e3f59c65

The expected gains from the three states are 2, 0, and 3. -/
theorem expected_average_limit {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x,
      |chain.ledger cost (n + 1) x / (n + 1 : ℝ) - state_gain x| < ε := by
  obtain ⟨N, hN⟩ := error_eventually_small hε
  exact ⟨N, fun n hn x => (expected_average_error n x).trans_lt (hN n hn)⟩

/-- On the two-atom probability space, each outcome fixes the absorbing state after time zero. -/
def sample_state (b : Bool) : ℕ → State
  | 0 => none
  | _ + 1 => some b

theorem sample_initial (b : Bool) : sample_state b 0 = none := rfl

theorem sample_first_step_law (y : State) :
    (chain none).weight y = split.mean (fun b => atom y (sample_state b 1)) := by
  rw [← mean_atom (chain none) y]
  change (mix split fun b => Distribution.dirac (some b)).mean (atom y) = _
  simp only [mean_mix, Distribution.mean_dirac, sample_state]

theorem sample_absorbing_steps (b : Bool) (n : ℕ) :
    chain (sample_state b (n + 1)) = Distribution.dirac (sample_state b (n + 2)) := rfl

def sample_average (b : Bool) (n : ℕ) : ℝ :=
  (∑ t ∈ Finset.range n, cost (sample_state b t)) / n

def path_limit (b : Bool) : ℝ := cost (some b)

theorem sample_average_formula (b : Bool) (n : ℕ) :
    sample_average b (n + 1) = (5 + (n : ℝ) * path_limit b) / (n + 1 : ℝ) := by
  rw [sample_average, Finset.sum_range_succ', Nat.cast_succ]
  simp only [sample_state, Finset.sum_const, Finset.card_range, nsmul_eq_mul, path_limit, cost]
  ring

theorem sample_average_expectation (n : ℕ) :
    split.mean (fun b => sample_average b (n + 1)) =
      chain.ledger cost (n + 1) none / (n + 1 : ℝ) := by
  rw [split_mean, sample_average_formula, sample_average_formula, start_expected_ledger]
  simp only [path_limit, cost]
  ring

/-- Math Workspace anchor: h-7329e3c4e3f59c65

Every path in the sample space has the limiting cost of its reached absorbing state. -/
theorem sample_average_limit {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ b, |sample_average b (n + 1) - path_limit b| < ε := by
  obtain ⟨N, hN⟩ := error_eventually_small hε
  refine ⟨N, fun n hn b => ?_⟩
  have hg : |5 - path_limit b| ≤ 5 := by cases b <;> norm_num [path_limit, cost]
  rw [sample_average_formula]
  exact (average_error hg n).trans_lt (hN n hn)

open Classical in
/-- Math Workspace anchor: h-7329e3c4e3f59c65

The pushforward of the actual path law assigns the two stated point masses. -/
theorem limit_law (y : ℝ) : split.mean (fun b => atom y (path_limit b)) =
    (if y = 0 then 1 / 3 else 0) + (if y = 3 then 2 / 3 else 0) := by
  rw [split_mean]
  simp only [atom, path_limit, cost, eq_comm (a := (0 : ℝ)), eq_comm (a := (3 : ℝ))]
  split <;> split <;> norm_num

/-- Math Workspace anchor: h-7329e3c4e3f59c65

Evaluating the Poisson equation at both absorbers rules out a common scalar gain. -/
theorem no_common_poisson_gain : ¬ ∃ (g : ℝ) (h : State → ℝ), Poisson chain cost g h := by
  rintro ⟨g, h, hh⟩
  have ha := hh (some false)
  have hb := hh (some true)
  simp only [cost, expect_absorber] at ha hb
  linarith only [ha, hb]

end

end MathLibrary.StochasticControl.AverageCost.AbsorbingSplit
