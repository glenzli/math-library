import MathLibrary.StochasticControl.PoissonEquation

/-! Exact finite-chain ledgers and changes of running cost by a coboundary. -/

open scoped BigOperators

namespace MathLibrary.StochasticControl.AverageCost

universe u

noncomputable section

def swap_kernel : Kernel Bool := fun x => Distribution.dirac (!x)

def swap_cost (x : Bool) : ℝ := if x then 3 else 0

def swap_bias (x : Bool) : ℝ := if x then 3 / 2 else 0

def uniform_bool : Distribution Bool := Distribution.bernoulli (1 / 2) (by norm_num) (by norm_num)

theorem uniform_bool_weights : uniform_bool.weight false = 1 / 2 ∧ uniform_bool.weight true = 1 / 2 := by
  norm_num [uniform_bool, Distribution.bernoulli]

private theorem swap_expect (f : Bool → ℝ) (x : Bool) : swap_kernel.expect f x = f (!x) :=
  Distribution.mean_dirac (!x) f

theorem swap_stationary : swap_kernel.Stationary uniform_bool := by
  intro f
  rw [show swap_kernel.expect f = fun x => f (!x) from funext (swap_expect f), uniform_bool,
    Distribution.mean_bernoulli, Distribution.mean_bernoulli]
  simp only [Bool.not_false, Bool.not_true]
  ring

theorem swap_gain : uniform_bool.mean swap_cost = 3 / 2 := by
  rw [uniform_bool, Distribution.mean_bernoulli]
  norm_num [swap_cost]

theorem swap_poisson : Poisson swap_kernel swap_cost (3 / 2) swap_bias := by
  intro x
  rw [swap_expect]
  cases x <;> norm_num [swap_cost, swap_bias]

theorem swap_power_expect (f : Bool → ℝ) (N : ℕ) (x : Bool) :
    (swap_kernel.power N).expect f x = f (if N % 2 = 0 then x else !x) := by
  induction N generalizing x with
  | zero => simp
  | succ N ih =>
      rw [Kernel.power_succ_expect, swap_expect, ih]
      by_cases h : N % 2 = 0
      · have hn : (N + 1) % 2 ≠ 0 := by omega
        simp [h, hn]
      · have hn : (N + 1) % 2 = 0 := by omega
        simp [h, hn]

theorem swap_irreducible : swap_kernel.Irreducible := by
  classical
  intro x y
  cases x <;> cases y
  · exact ⟨0, by norm_num [Kernel.power, Distribution.dirac]⟩
  · refine ⟨1, ?_⟩
    rw [← mean_atom (swap_kernel.power 1 false) true]
    change 0 < (swap_kernel.power 1).expect (atom true) false
    norm_num [swap_power_expect, atom]
  · refine ⟨1, ?_⟩
    rw [← mean_atom (swap_kernel.power 1 true) false]
    change 0 < (swap_kernel.power 1).expect (atom false) true
    norm_num [swap_power_expect, atom]
  · exact ⟨0, by norm_num [Kernel.power, Distribution.dirac]⟩

/-- Math Workspace anchor: h-358cf685bad14943

The finite surplus is zero at even horizons and minus three halves at odd horizons. -/
theorem swap_surplus (N : ℕ) :
    swap_kernel.ledger swap_cost N false - (N : ℝ) * (3 / 2) =
      if N % 2 = 0 then 0 else -(3 / 2) := by
  rw [poisson_ledger swap_poisson, swap_power_expect]
  by_cases h : N % 2 = 0 <;> simp [h, swap_bias]

/-- Math Workspace anchor: h-358cf685bad14943

The alternating surplus has no limit, although its contribution to the average vanishes. -/
theorem swap_surplus_no_limit :
    (¬ ∃ l : ℝ, ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      |swap_kernel.ledger swap_cost n false - (n : ℝ) * (3 / 2) - l| < ε) ∧
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, |swap_kernel.ledger swap_cost n false / n - 3 / 2| < ε := by
  constructor
  · rintro ⟨l, hl⟩
    obtain ⟨N, hN⟩ := hl (1 / 2) (by norm_num)
    have hEven := hN (2 * N) (by omega)
    have hOdd := hN (2 * N + 1) (by omega)
    rw [swap_surplus, if_pos (by omega)] at hEven
    rw [swap_surplus, if_neg (by omega)] at hOdd
    linarith only [(abs_lt.mp hEven).2, (abs_lt.mp hOdd).1]
  · intro ε hε
    obtain ⟨N, hN⟩ := expected_average_converges swap_poisson hε
    exact ⟨N, fun n hn => hN n hn false⟩

/-! A nonuniform two-state example from the exercises. -/

def two_state : Kernel Bool := fun x =>
  if x then Distribution.bernoulli (1 / 2) (by norm_num) (by norm_num)
  else Distribution.bernoulli (1 / 4) (by norm_num) (by norm_num)

def two_state_law : Distribution Bool := Distribution.bernoulli (1 / 3) (by norm_num) (by norm_num)

def two_state_cost (x : Bool) : ℝ := if x then 7 else 1

def two_state_bias (x : Bool) : ℝ := if x then 8 else 0

theorem two_state_law_weights :
    two_state_law.weight false = 2 / 3 ∧ two_state_law.weight true = 1 / 3 := by
  norm_num [two_state_law, Distribution.bernoulli]

private theorem two_state_expect_false (f : Bool → ℝ) :
    two_state.expect f false = (3 / 4) * f false + (1 / 4) * f true := by
  change (Distribution.bernoulli (1 / 4) (by norm_num) (by norm_num)).mean f = _
  rw [Distribution.mean_bernoulli]
  norm_num

private theorem two_state_expect_true (f : Bool → ℝ) :
    two_state.expect f true = (1 / 2) * f false + (1 / 2) * f true := by
  change (Distribution.bernoulli (1 / 2) (by norm_num) (by norm_num)).mean f = _
  rw [Distribution.mean_bernoulli]
  norm_num

theorem two_state_irreducible : two_state.Irreducible := by
  classical
  intro x y
  refine ⟨1, ?_⟩
  rw [← mean_atom (two_state.power 1 x) y]
  change 0 < (two_state.power 1).expect (atom y) x
  rw [show (1 : ℕ) = 0 + 1 from rfl, Kernel.power_succ_expect, Kernel.power_zero_expect]
  cases x <;> cases y <;> norm_num [two_state_expect_false, two_state_expect_true, atom]

/-- Math Workspace anchor: h-4821f7afeb63622b

The stationary masses match the two-state flow balance, and the mean running cost is three. -/
theorem two_state_stationary : two_state.Stationary two_state_law := by
  intro f
  rw [two_state_law, Distribution.mean_bernoulli, Distribution.mean_bernoulli,
    two_state_expect_false, two_state_expect_true]
  ring

theorem two_state_gain : two_state_law.mean two_state_cost = 3 := by
  rw [two_state_law, Distribution.mean_bernoulli]
  norm_num [two_state_cost]

theorem two_state_poisson : Poisson two_state two_state_cost 3 two_state_bias := by
  intro x
  cases x
  · rw [two_state_expect_false]
    norm_num [two_state_cost, two_state_bias]
  · rw [two_state_expect_true]
    norm_num [two_state_cost, two_state_bias]

theorem two_state_reference : two_state_bias false = 0 := rfl

private theorem two_steps_from_zero (f : Bool → ℝ) :
    (two_state.power 2).expect f false = (11 / 16) * f false + (5 / 16) * f true := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, Kernel.power_succ_expect,
    show (1 : ℕ) = 0 + 1 from rfl, Kernel.power_succ_expect, Kernel.power_zero_expect,
    two_state_expect_false, two_state_expect_false, two_state_expect_true]
  ring

theorem two_steps_mass : (two_state.power 2 false).weight true = 5 / 16 := by
  classical
  rw [← mean_atom (two_state.power 2 false) true]
  change (two_state.power 2).expect (atom true) false = _
  norm_num [two_steps_from_zero, atom]

/-- Math Workspace anchor: h-4821f7afeb63622b

The two-step surplus follows from the actual Poisson endpoint at the exercise's initial state. -/
theorem two_state_surplus : two_state.ledger two_state_cost 2 false - 2 * 3 = -(5 / 2) := by
  rw [poisson_ledger two_state_poisson, two_steps_from_zero]
  norm_num [two_state_bias]

theorem two_state_ledger_direct : two_state.ledger two_state_cost 2 false = 7 / 2 := by
  have h : (two_state.power 1).expect two_state_cost = two_state.expect two_state_cost := by
    simpa only [Kernel.power_zero_expect] using Kernel.power_succ_expect two_state 0 two_state_cost
  unfold Kernel.ledger
  rw [show Finset.range 2 = {0, 1} by decide, Finset.sum_pair (by decide),
    Kernel.power_zero_expect, h, two_state_expect_false]
  norm_num [two_state_cost]

/-! Affine changes and a potential difference in the running costs. -/

variable {S : Type u} [Fintype S]

def potential_cost (P : Kernel S) (u : S → ℝ) : S → ℝ := u - P.expect u

def affine_potential_cost (P : Kernel S) (a b : ℝ) (c u : S → ℝ) : S → ℝ :=
  (fun x => a * c x + b) + potential_cost P u

/-- Math Workspace anchor: h-71f09628d5999387

A potential difference has zero stationary mean. -/
theorem perturbed_gain {P : Kernel S} {ρ : Distribution S} (hρ : P.Stationary ρ)
    (a b : ℝ) (c u : S → ℝ) :
    ρ.mean (affine_potential_cost P a b c u) = a * ρ.mean c + b := by
  change ρ.mean (fun x => (a * c x + b) + (u x - P.expect u x)) = _
  rw [mean_add, Discounted.mean_add_const, mean_scale, ρ.mean_sub, hρ, sub_self, add_zero]

/-- Math Workspace anchor: h-71f09628d5999387

The perturbed Poisson solution is `a • h + u` before normalization. -/
theorem perturbed_poisson {P : Kernel S} {c h : S → ℝ} {g : ℝ} (hh : Poisson P c g h)
    (a b : ℝ) (u : S → ℝ) :
    Poisson P (affine_potential_cost P a b c u) (a * g + b) ((fun x => a * h x) + u) := by
  intro x
  change a * h x + u x - P.expect ((fun y => a * h y) + u) x = _
  rw [P.expect_add, P.expect_scale]
  change a * h x + u x - (a * P.expect h x + P.expect u x) =
    (a * c x + b + (u x - P.expect u x)) - (a * g + b)
  nlinarith only [congrArg (fun z : ℝ => a * z) (hh x)]

theorem perturbed_poisson_reference {P : Kernel S} {c h : S → ℝ} {g : ℝ} (hh : Poisson P c g h)
    (a b : ℝ) (u : S → ℝ) (z : S) :
    let w := fun x => a * h x + u x - (a * h z + u z)
    Poisson P (affine_potential_cost P a b c u) (a * g + b) w ∧ w z = 0 := by
  exact ⟨poisson_add_const (perturbed_poisson hh a b u) (-(a * h z + u z)), sub_self _⟩

theorem potential_ledger_delta (P : Kernel S) (c u : S → ℝ) (N : ℕ) (x : S) :
    P.ledger (c + potential_cost P u) N x - P.ledger c N x = u x - (P.power N).expect u x := by
  rw [P.ledger_add]
  change P.ledger c N x + P.ledger (potential_cost P u) N x - P.ledger c N x = _
  rw [add_sub_cancel_left, poisson_ledger (show Poisson P (potential_cost P u) 0 u from
    fun _ => (sub_zero _).symm)]
  ring

theorem potential_can_change_ledger :
    swap_kernel.ledger (swap_cost + potential_cost swap_kernel (atom true)) 1 false -
      swap_kernel.ledger swap_cost 1 false = -1 := by
  classical
  rw [potential_ledger_delta, swap_power_expect]
  norm_num [atom]

/-- Math Workspace anchor: h-71f09628d5999387

Changing a cost by a potential difference contributes at most its span to a finite ledger,
and contributes zero to the limiting average. -/
theorem potential_average_vanishes [Nonempty S] (P : Kernel S) (c u : S → ℝ) :
    (∀ N x, |P.ledger (c + potential_cost P u) N x - P.ledger c N x| ≤ span u) ∧
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ x,
      |(P.ledger (c + potential_cost P u) N x - P.ledger c N x) / N| < ε := by
  constructor
  · intro N x
    rw [potential_ledger_delta]
    exact endpoint_span_bound P u N x
  · intro ε hε
    have hP : Poisson P (potential_cost P u) 0 u := fun _ => (sub_zero _).symm
    obtain ⟨N₀, hN₀⟩ := expected_average_converges hP hε
    refine ⟨N₀, fun N hN x => ?_⟩
    rw [P.ledger_add]
    change |(P.ledger c N x + P.ledger (potential_cost P u) N x - P.ledger c N x) / N| < ε
    rw [add_sub_cancel_left]
    simpa only [sub_zero] using hN₀ N hN x

end

end MathLibrary.StochasticControl.AverageCost
