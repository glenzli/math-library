import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Finite-horizon control with state-dependent actions and history-dependent policies. -/

open scoped BigOperators

namespace MathLibrary.StochasticControl

universe u v

noncomputable section

/-- A probability distribution on a finite type, represented by its real point masses. -/
structure Distribution (α : Type u) [Fintype α] where
  weight : α → ℝ
  nonneg : ∀ x, 0 ≤ weight x
  sum_eq_one : ∑ x, weight x = 1

namespace Distribution

variable {α : Type u} [Fintype α]

def mean (p : Distribution α) (f : α → ℝ) : ℝ := ∑ x, p.weight x * f x

@[simp] theorem mean_const (p : Distribution α) (c : ℝ) :
    p.mean (fun _ => c) = c := by
  rw [mean, ← Finset.sum_mul, p.sum_eq_one, one_mul]

theorem mean_const_add (p : Distribution α) (c : ℝ) (f : α → ℝ) :
    p.mean (fun x => c + f x) = c + p.mean f := by
  simp only [mean, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, p.sum_eq_one, one_mul]

theorem mean_sub (p : Distribution α) (f g : α → ℝ) :
    p.mean (fun x => f x - g x) = p.mean f - p.mean g := by
  simp only [mean, mul_sub, Finset.sum_sub_distrib]

theorem mean_nonneg (p : Distribution α) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ p.mean f := Finset.sum_nonneg fun x _ => mul_nonneg (p.nonneg x) (hf x)

theorem mean_eq_zero_iff (p : Distribution α) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    p.mean f = 0 ↔ ∀ x, 0 < p.weight x → f x = 0 := by
  rw [mean, Finset.sum_eq_zero_iff_of_nonneg fun x _ => mul_nonneg (p.nonneg x) (hf x)]
  simp only [Finset.mem_univ, true_implies, mul_eq_zero]
  constructor
  · intro h x hx
    exact (h x).resolve_left hx.ne'
  · intro h x
    rcases (p.nonneg x).eq_or_lt with hx | hx
    · exact Or.inl hx.symm
    · exact Or.inr (h x hx)

open Classical in
/-- The point mass corresponding to a deterministic choice. -/
def dirac (a : α) : Distribution α where
  weight x := if x = a then 1 else 0
  nonneg x := by split <;> norm_num
  sum_eq_one := by simp

@[simp] theorem mean_dirac (a : α) (f : α → ℝ) : (dirac a).mean f = f a := by
  classical
  simp [mean, dirac, ite_mul]

/-- A binary law with mass `q` at `true`. -/
def bernoulli (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1) : Distribution Bool where
  weight x := if x then q else 1 - q
  nonneg x := by cases x <;> simp [hq, sub_nonneg.mpr hq']
  sum_eq_one := by
    rw [Fintype.sum_bool]
    change q + (1 - q) = 1
    ring

theorem mean_bernoulli (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1) (f : Bool → ℝ) :
    (bernoulli q hq hq').mean f = (1 - q) * f false + q * f true := by
  rw [mean, Fintype.sum_bool]
  exact add_comm _ _

end Distribution

variable {State : Type u} [Fintype State]

/-- Math Workspace anchor: h-2bd4a9a55837a3d8

One decision stage. A list of stages gives the horizon, and a terminal cost completes the model. -/
structure Stage (State : Type u) [Fintype State] where
  Action : State → Type v
  actionFintype (x : State) : Fintype (Action x)
  actionNonempty (x : State) : Nonempty (Action x)
  transition (x : State) : Action x → Distribution State
  cost (x : State) : Action x → ℝ

attribute [instance] Stage.actionFintype Stage.actionNonempty

namespace Stage

/-- Immediate cost plus the expected continuation value of a specified action. -/
def action_value (m : Stage.{u, v} State) (continuation : State → ℝ) (x : State)
    (a : m.Action x) : ℝ := m.cost x a + (m.transition x a).mean continuation

open Classical in
/-- The minimum of the finitely many feasible action values. -/
def bellman (m : Stage.{u, v} State) (continuation : State → ℝ) (x : State) : ℝ :=
  (Finset.univ.image (m.action_value continuation x)).min' (by
    exact Finset.univ_nonempty.image _)

theorem bellman_le (m : Stage.{u, v} State) (continuation : State → ℝ) (x : State)
    (a : m.Action x) : m.bellman continuation x ≤ m.action_value continuation x a := by
  classical
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))

theorem exists_minimizer (m : Stage.{u, v} State) (continuation : State → ℝ) (x : State) :
    ∃ a : m.Action x, m.action_value continuation x a = m.bellman continuation x := by
  classical
  exact Finset.mem_image.mp (Finset.min'_mem _ _) |>.imp fun _ h => h.2

end Stage

/-- Math Workspace anchor: h-fb3f47ea335b70a3

A complete feasible record from a specified starting state. Each step records the action first. -/
def Trajectory : List (Stage.{u, v} State) → State → Type (max u v)
  | [], _ => PUnit
  | m :: ms, x => Σ _ : m.Action x, Σ y : State, Trajectory ms y

namespace Trajectory

/-- Sum over all complete records, including those with zero probability. -/
def sum : (ms : List (Stage.{u, v} State)) → (x : State) → (Trajectory ms x → ℝ) → ℝ
  | [], _, f => f PUnit.unit
  | m :: ms, x, f => ∑ a : m.Action x, ∑ y, sum ms y (fun h => f ⟨a, y, h⟩)

theorem mul_sum (ms : List (Stage.{u, v} State)) (x : State) (c : ℝ)
    (f : Trajectory ms x → ℝ) :
    c * sum ms x f = sum ms x (fun h => c * f h) := by
  induction ms generalizing x with
  | nil => rfl
  | cons m ms ih => simp only [sum, Finset.mul_sum, ih]

/-- Ordinary total cost along a complete record. -/
def total_cost (g : State → ℝ) :
    (ms : List (Stage.{u, v} State)) → (x : State) → Trajectory ms x → ℝ
  | [], x, _ => g x
  | m :: ms, x, h => m.cost x h.1 + total_cost g ms h.2.1 h.2.2

end Trajectory

/-- Math Workspace anchor: h-fb3f47ea335b70a3

A randomized policy tree. Each feasible action and next state has its own subtree, so
each feasible history receives an action distribution, including histories of zero mass. -/
def PolicyTree : List (Stage.{u, v} State) → State → Type (max u v)
  | [], _ => PUnit
  | m :: ms, x => Distribution (m.Action x) × ((a : m.Action x) → (y : State) → PolicyTree ms y)

namespace PolicyTree

variable {ms : List (Stage.{u, v} State)} {x : State}

/-- Product of the alternating action and transition probabilities along a complete record. -/
def weight : {ms : List (Stage.{u, v} State)} → {x : State} →
    PolicyTree ms x → Trajectory ms x → ℝ
  | [], _, _, _ => 1
  | m :: _, x, p, h =>
      p.1.weight h.1 * (m.transition x h.1).weight h.2.1 * weight (p.2 h.1 h.2.1) h.2.2

theorem weight_nonneg (p : PolicyTree ms x) (h : Trajectory ms x) : 0 ≤ p.weight h := by
  induction ms generalizing x with
  | nil => exact zero_le_one
  | cons m ms ih =>
      exact mul_nonneg (mul_nonneg (p.1.nonneg _) ((m.transition x _).nonneg _)) (ih _ _)

/-- Expectation by successive averages over the action and the next state. -/
def expect : {ms : List (Stage.{u, v} State)} → {x : State} →
    PolicyTree ms x → (Trajectory ms x → ℝ) → ℝ
  | [], _, _, f => f PUnit.unit
  | m :: _, x, p, f =>
      p.1.mean fun a => (m.transition x a).mean fun y => expect (p.2 a y) (fun h => f ⟨a, y, h⟩)

theorem expect_eq_weighted_sum (p : PolicyTree ms x) (f : Trajectory ms x → ℝ) :
    p.expect f = Trajectory.sum ms x (fun h => p.weight h * f h) := by
  induction ms generalizing x with
  | nil => simp [expect, Trajectory.sum, weight]
  | cons m ms ih =>
      simp only [expect, weight, Trajectory.sum, Distribution.mean]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      rw [ih, ← mul_assoc, Trajectory.mul_sum]
      simp only [mul_assoc]

@[simp] theorem expect_const (p : PolicyTree ms x) (c : ℝ) : p.expect (fun _ => c) = c := by
  induction ms generalizing x with
  | nil => rfl
  | cons m ms ih => simp only [expect, ih, Distribution.mean_const]

theorem weight_sum (p : PolicyTree ms x) : Trajectory.sum ms x p.weight = 1 := by
  simpa only [mul_one, expect_const] using (p.expect_eq_weighted_sum (fun _ => 1)).symm

theorem action_marginal {m : Stage.{u, v} State} (p : PolicyTree (m :: ms) x) (a : m.Action x) :
    (∑ y, Trajectory.sum ms y (fun tail => p.weight ⟨a, y, tail⟩)) = p.1.weight a := by
  simp only [weight, ← Trajectory.mul_sum, weight_sum, mul_one, ← Finset.mul_sum,
    (m.transition x a).sum_eq_one]

theorem expect_const_add (p : PolicyTree ms x) (c : ℝ) (f : Trajectory ms x → ℝ) :
    p.expect (fun h => c + f h) = c + p.expect f := by
  induction ms generalizing x with
  | nil => rfl
  | cons m ms ih => simp only [expect, ih, Distribution.mean_const_add]

/-- Math Workspace anchor: h-2bd4a9a55837a3d8

After a positive-mass prefix and action, summing the weights of all continuations beginning
with `y` and dividing by the mass of the prefix and action recovers the transition row. -/
theorem transition_given_action {m : Stage.{u, v} State} (p : PolicyTree (m :: ms) x)
    (a : m.Action x) (y : State) (prefixMass : ℝ) (h : 0 < prefixMass * p.1.weight a) :
    (prefixMass * Trajectory.sum ms y (fun tail => p.weight ⟨a, y, tail⟩)) /
      (prefixMass * p.1.weight a) = (m.transition x a).weight y := by
  simp only [weight, ← Trajectory.mul_sum, weight_sum, mul_one]
  rw [← mul_assoc, mul_div_cancel_left₀ _ h.ne']

/-- Math Workspace anchor: h-fb3f47ea335b70a3

The expected sum of running and terminal costs under the policy. -/
def expected_cost (p : PolicyTree ms x) (g : State → ℝ) : ℝ :=
  p.expect (Trajectory.total_cost g ms x)

@[simp] theorem expected_cost_nil (p : PolicyTree [] x) (g : State → ℝ) :
    p.expected_cost g = g x := rfl

theorem expected_cost_cons {m : Stage.{u, v} State} (p : PolicyTree (m :: ms) x)
    (g : State → ℝ) :
    p.expected_cost g = p.1.mean (fun a => m.cost x a +
      (m.transition x a).mean fun y => (p.2 a y).expected_cost g) := by
  simp only [expected_cost, expect, Trajectory.total_cost, expect_const_add,
    Distribution.mean_const_add]

end PolicyTree

/-- Math Workspace anchor: h-c203262eb4d678d4

The Bellman value at the beginning of the given suffix of stages. -/
def value (g : State → ℝ) : List (Stage.{u, v} State) → State → ℝ
  | [] => g
  | m :: ms => m.bellman (value g ms)

/-- Math Workspace anchor: h-fb3f47ea335b70a3

A randomized Markov policy assigns distributions by stage and state. Its tree forgets the
earlier record whenever two branches reach the same stage and state. -/
def RandomizedMarkovPolicy : List (Stage.{u, v} State) → Type (max u v)
  | [] => PUnit
  | m :: ms => ((x : State) → Distribution (m.Action x)) × RandomizedMarkovPolicy ms

def RandomizedMarkovPolicy.to_tree :
    {ms : List (Stage.{u, v} State)} → RandomizedMarkovPolicy ms → (x : State) → PolicyTree ms x
  | [], _, _ => PUnit.unit
  | _ :: _, p, x => ⟨p.1 x, fun _ y => to_tree p.2 y⟩

/-- A deterministic Markov action table, one action per stage and state. -/
def MarkovPolicy : List (Stage.{u, v} State) → Type (max u v)
  | [] => PUnit
  | m :: ms => ((x : State) → m.Action x) × MarkovPolicy ms

namespace MarkovPolicy

variable {ms : List (Stage.{u, v} State)}

def to_tree : {ms : List (Stage.{u, v} State)} → MarkovPolicy ms → (x : State) → PolicyTree ms x
  | [], _, _ => PUnit.unit
  | _ :: _, p, x => ⟨Distribution.dirac (p.1 x), fun _ y => to_tree p.2 y⟩

def IsGreedy (g : State → ℝ) : {ms : List (Stage.{u, v} State)} → MarkovPolicy ms → Prop
  | [], _ => True
  | m :: ms, p => (∀ x, m.action_value (value g ms) x (p.1 x) = value g (m :: ms) x) ∧
      IsGreedy g p.2

/-- The same action table, restricted to a later starting stage. -/
def drop : (n : ℕ) → {ms : List (Stage.{u, v} State)} → MarkovPolicy ms →
    MarkovPolicy (ms.drop n)
  | 0, _, p => p
  | _ + 1, [], _ => PUnit.unit
  | n + 1, _ :: _, p => drop n p.2

theorem IsGreedy.drop {g : State → ℝ} {p : MarkovPolicy ms} (h : p.IsGreedy g) (n : ℕ) :
    (p.drop n).IsGreedy g := by
  induction n generalizing ms with
  | zero => exact h
  | succ n ih =>
      cases ms with
      | nil => trivial
      | cons m ms => exact ih h.2

theorem exists_greedy (g : State → ℝ) (ms : List (Stage.{u, v} State)) :
    ∃ p : MarkovPolicy ms, p.IsGreedy g := by
  induction ms with
  | nil => exact ⟨PUnit.unit, trivial⟩
  | cons m ms ih =>
      obtain ⟨p, hp⟩ := ih
      exact ⟨⟨fun x => (m.exists_minimizer (value g ms) x).choose, p⟩,
        fun x => (m.exists_minimizer (value g ms) x).choose_spec, hp⟩

theorem IsGreedy.expected_cost_eq {g : State → ℝ} {p : MarkovPolicy ms} (h : p.IsGreedy g)
    (x : State) : (p.to_tree x).expected_cost g = value g ms x := by
  induction ms generalizing x with
  | nil => rfl
  | cons m ms ih =>
      rw [PolicyTree.expected_cost_cons]
      change (Distribution.dirac (p.1 x)).mean (fun a => m.cost x a +
        (m.transition x a).mean fun y => (p.2.to_tree y).expected_cost g) = value g (m :: ms) x
      simp only [Distribution.mean_dirac, ih h.2]
      exact h.1 x

end MarkovPolicy

/-- Math Workspace anchor: h-e6b457869059f3e4

The one-stage Bellman gap of a feasible action. -/
def gap (g : State → ℝ) (m : Stage.{u, v} State) (ms : List (Stage.{u, v} State))
    (x : State) (a : m.Action x) : ℝ := m.action_value (value g ms) x a - value g (m :: ms) x

theorem gap_nonneg (g : State → ℝ) (m : Stage.{u, v} State) (ms : List (Stage.{u, v} State))
    (x : State) (a : m.Action x) : 0 ≤ gap g m ms x a :=
  sub_nonneg.mpr (m.bellman_le (value g ms) x a)

/-- The sum of one-stage Bellman gaps along a feasible record. -/
def Trajectory.total_gap (g : State → ℝ) :
    (ms : List (Stage.{u, v} State)) → (x : State) → Trajectory ms x → ℝ
  | [], _, _ => 0
  | m :: ms, x, h => gap g m ms x h.1 + total_gap g ms h.2.1 h.2.2

namespace PolicyTree

variable {ms : List (Stage.{u, v} State)} {x : State}

def expected_gap (p : PolicyTree ms x) (g : State → ℝ) : ℝ :=
  p.expect (Trajectory.total_gap g ms x)

theorem expected_gap_cons {m : Stage.{u, v} State} (p : PolicyTree (m :: ms) x) (g : State → ℝ) :
    p.expected_gap g = p.1.mean (fun a => gap g m ms x a +
      (m.transition x a).mean fun y => (p.2 a y).expected_gap g) := by
  simp only [expected_gap, expect, Trajectory.total_gap, expect_const_add,
    Distribution.mean_const_add]

/-- Math Workspace anchor: h-e6b457869059f3e4

The suboptimality of a history-dependent policy is the expected accumulated Bellman gap. -/
theorem expected_gap_eq (p : PolicyTree ms x) (g : State → ℝ) :
    p.expected_gap g = p.expected_cost g - value g ms x := by
  induction ms generalizing x with
  | nil => simp [expected_gap, expect, Trajectory.total_gap, value]
  | cons m ms ih =>
      rw [expected_gap_cons, expected_cost_cons]
      simp_rw [ih, Distribution.mean_sub]
      rw [← p.1.mean_const (value g (m :: ms) x), ← Distribution.mean_sub]
      congr 1
      funext a
      unfold gap Stage.action_value
      ring

theorem expected_gap_nonneg (p : PolicyTree ms x) (g : State → ℝ) : 0 ≤ p.expected_gap g := by
  induction ms generalizing x with
  | nil => exact le_rfl
  | cons m ms ih =>
      rw [expected_gap_cons]
      exact p.1.mean_nonneg fun a => add_nonneg (gap_nonneg g m ms x a)
        ((m.transition x a).mean_nonneg fun y => ih (p.2 a y))

/-- Every positive-mass action at every reachable prefix minimizes the Bellman expression.
The recursive calls follow precisely the positive factors of the probability of a prefix. -/
def GreedyOnReachable (g : State → ℝ) :
    {ms : List (Stage.{u, v} State)} → {x : State} → PolicyTree ms x → Prop
  | [], _, _ => True
  | m :: ms, x, p =>
      ∀ a, 0 < p.1.weight a → m.action_value (value g ms) x a = value g (m :: ms) x ∧
        ∀ y, 0 < (m.transition x a).weight y → GreedyOnReachable g (p.2 a y)

theorem expected_gap_eq_zero_iff (p : PolicyTree ms x) (g : State → ℝ) :
    p.expected_gap g = 0 ↔ p.GreedyOnReachable g := by
  induction ms generalizing x with
  | nil => exact iff_of_true rfl trivial
  | cons m ms ih =>
      have hFuture (a : m.Action x) :
          0 ≤ (m.transition x a).mean (fun y => (p.2 a y).expected_gap g) :=
        (m.transition x a).mean_nonneg fun y => (p.2 a y).expected_gap_nonneg g
      rw [expected_gap_cons, p.1.mean_eq_zero_iff (fun a =>
        add_nonneg (gap_nonneg g m ms x a) (hFuture a))]
      change _ ↔ ∀ a, 0 < p.1.weight a →
        m.action_value (value g ms) x a = value g (m :: ms) x ∧
          ∀ y, 0 < (m.transition x a).weight y → (p.2 a y).GreedyOnReachable g
      constructor
      · intro h a ha
        have hz := h a ha
        have hNow : gap g m ms x a = 0 := by
          linarith [hFuture a, gap_nonneg g m ms x a]
        have hRest : (m.transition x a).mean (fun y => (p.2 a y).expected_gap g) = 0 := by
          rw [hNow, zero_add] at hz
          exact hz
        refine ⟨sub_eq_zero.mp hNow, fun y hy => (ih (p.2 a y)).mp ?_⟩
        exact ((m.transition x a).mean_eq_zero_iff (fun z =>
          (p.2 a z).expected_gap_nonneg g)).mp hRest y hy
      · intro h a ha
        obtain ⟨hNow, hRest⟩ := h a ha
        rw [gap, hNow, sub_self, zero_add]
        exact ((m.transition x a).mean_eq_zero_iff (fun y =>
          (p.2 a y).expected_gap_nonneg g)).mpr fun y hy => (ih (p.2 a y)).mpr (hRest y hy)

/-- Math Workspace anchor: h-e6b457869059f3e4

A policy attains the Bellman value exactly when it uses minimizing actions on its support. -/
theorem optimal_iff_greedy_on_reachable (p : PolicyTree ms x) (g : State → ℝ) :
    p.expected_cost g = value g ms x ↔ p.GreedyOnReachable g := by
  rw [← sub_eq_zero, ← p.expected_gap_eq g, p.expected_gap_eq_zero_iff g]

end PolicyTree

/-- Math Workspace anchor: h-c203262eb4d678d4

For every starting stage and state, the Bellman value is the least cost among all randomized
history-dependent policies. Any minimizing Markov table attains it from all those starts. -/
theorem finite_horizon_bellman (g : State → ℝ) (ms : List (Stage.{u, v} State)) :
    (∀ n (x : State), IsLeast
      (Set.range fun p : PolicyTree (ms.drop n) x => p.expected_cost g) (value g (ms.drop n) x)) ∧
    (∃ p : MarkovPolicy ms, p.IsGreedy g) ∧
    ∀ (p : MarkovPolicy ms), p.IsGreedy g → ∀ n (x : State),
      ((p.drop n).to_tree x).expected_cost g = value g (ms.drop n) x := by
  obtain ⟨p, hp⟩ := MarkovPolicy.exists_greedy g ms
  refine ⟨?_, ⟨p, hp⟩, fun q hq n x => (hq.drop n).expected_cost_eq x⟩
  intro n x
  refine ⟨⟨(p.drop n).to_tree x, (hp.drop n).expected_cost_eq x⟩, ?_⟩
  rintro _ ⟨q, rfl⟩
  exact sub_nonneg.mp (q.expected_gap_eq g ▸ q.expected_gap_nonneg g)

end

end MathLibrary.StochasticControl
