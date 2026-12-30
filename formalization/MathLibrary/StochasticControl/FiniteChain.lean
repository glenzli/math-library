import MathLibrary.StochasticControl.DiscountedPolicies

/-! Finite stochastic kernels and the expected ledger of a fixed stationary rule. -/

open scoped BigOperators

namespace MathLibrary.StochasticControl.AverageCost

universe u v

noncomputable section

variable {S : Type u} [Fintype S]

theorem mean_add (p : Distribution S) (f g : S → ℝ) :
    p.mean (fun x => f x + g x) = p.mean f + p.mean g := by
  simp only [Distribution.mean, mul_add, Finset.sum_add_distrib]

theorem mean_scale (p : Distribution S) (b : ℝ) (f : S → ℝ) :
    p.mean (fun x => b * f x) = b * p.mean f := by
  simp only [Distribution.mean, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem mean_finite_sum {ι : Type*} (p : Distribution S) (s : Finset ι) (f : ι → S → ℝ) :
    p.mean (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, p.mean (f i) := by
  simp only [Distribution.mean, Finset.mul_sum]
  exact Finset.sum_comm

/-- Mixture of a finite family of probability rows under a finite probability law. -/
def mix {T : Type v} [Fintype T] (μ : Distribution T) (rows : T → Distribution S) : Distribution S where
  weight y := μ.mean fun x => (rows x).weight y
  nonneg y := μ.mean_nonneg fun x => (rows x).nonneg y
  sum_eq_one := by
    simp only [Distribution.mean]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, Distribution.sum_eq_one, mul_one]

theorem mean_mix {T : Type v} [Fintype T] (μ : Distribution T) (rows : T → Distribution S)
    (f : S → ℝ) : (mix μ rows).mean f = μ.mean (fun x => (rows x).mean f) := by
  simp only [mix, Distribution.mean, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  exact Finset.sum_congr rfl fun y _ => by ring

open Classical in
def atom (y : S) (x : S) : ℝ := if x = y then 1 else 0

@[simp] theorem mean_atom (ρ : Distribution S) (y : S) : ρ.mean (atom y) = ρ.weight y := by
  classical
  simp [Distribution.mean, atom, mul_ite]

theorem distribution_eq_of_weights {p q : Distribution S} (h : ∀ x, p.weight x = q.weight x) :
    p = q := by
  have hw := funext h
  cases p
  cases q
  cases hw
  rfl

/-- A stochastic kernel on a finite state space, with one probability row per state. -/
abbrev Kernel (S : Type u) [Fintype S] := S → Distribution S

namespace Kernel

def expect (P : Kernel S) (f : S → ℝ) : S → ℝ := fun x => (P x).mean f

theorem expect_const (P : Kernel S) (r : ℝ) : P.expect (fun _ => r) = fun _ => r :=
  funext fun x => (P x).mean_const r

theorem expect_add (P : Kernel S) (f g : S → ℝ) :
    P.expect (f + g) = P.expect f + P.expect g := funext fun x => mean_add (P x) f g

theorem expect_sub (P : Kernel S) (f g : S → ℝ) :
    P.expect (f - g) = P.expect f - P.expect g := funext fun x => (P x).mean_sub f g

theorem expect_scale (P : Kernel S) (b : ℝ) (f : S → ℝ) :
    P.expect (fun x => b * f x) = fun x => b * P.expect f x := funext fun x => mean_scale (P x) b f

theorem expect_mono (P : Kernel S) {f g : S → ℝ} (h : f ≤ g) : P.expect f ≤ P.expect g :=
  fun x => Discounted.mean_mono (P x) h

/-- The law after `n` steps from each initial state. -/
def power (P : Kernel S) : ℕ → Kernel S
  | 0 => Distribution.dirac
  | n + 1 => fun x => mix (P x) (power P n)

@[simp] theorem power_zero_expect (P : Kernel S) (f : S → ℝ) : (P.power 0).expect f = f :=
  funext fun x => Distribution.mean_dirac x f

theorem power_succ_expect (P : Kernel S) (n : ℕ) (f : S → ℝ) :
    (P.power (n + 1)).expect f = P.expect ((P.power n).expect f) :=
  funext fun x => mean_mix (P x) (P.power n) f

theorem power_expect_iterate (P : Kernel S) (n : ℕ) (f : S → ℝ) :
    (P.power n).expect f = P.expect^[n] f := by
  induction n with
  | zero => exact power_zero_expect P f
  | succ n ih => rw [power_succ_expect, Function.iterate_succ_apply', ih]

def Irreducible (P : Kernel S) : Prop := ∀ x y, ∃ n : ℕ, 0 < (P.power n x).weight y

/-- A stationary probability law leaves every state expectation invariant. -/
def Stationary (P : Kernel S) (ρ : Distribution S) : Prop :=
  ∀ f : S → ℝ, ρ.mean (P.expect f) = ρ.mean f

theorem stationary_iff_weights (P : Kernel S) (ρ : Distribution S) :
    P.Stationary ρ ↔ ∀ y, ρ.mean (fun x => (P x).weight y) = ρ.weight y := by
  constructor
  · intro h y
    have he : P.expect (atom y) = fun x => (P x).weight y := funext fun x => mean_atom (P x) y
    simpa only [he, mean_atom] using h (atom y)
  · intro h f
    exact (mean_mix ρ P f).symm.trans
      (congrArg (fun law : Distribution S => law.mean f) (distribution_eq_of_weights h))

theorem stationary_power {P : Kernel S} {ρ : Distribution S} (hρ : P.Stationary ρ) (n : ℕ) :
    (P.power n).Stationary ρ := by
  intro f
  induction n with
  | zero => rw [power_zero_expect]
  | succ n ih => rw [power_succ_expect, hρ, ih]

/-- Math Workspace anchor: h-b5d1554d8a8e1e5b

An irreducible kernel has only constant fixed vectors. A positive `n`-step weight
propagates a maximal value directly across the corresponding (n)-step transition. -/
theorem harmonic_constant [Nonempty S] {P : Kernel S} (hI : P.Irreducible)
    {f : S → ℝ} (hf : P.expect f = f) : ∃ r : ℝ, f = fun _ => r := by
  obtain ⟨z, _, hz⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have hpower (n : ℕ) : (P.power n).expect f = f := by
    induction n with
    | zero => exact power_zero_expect P f
    | succ n ih => rw [power_succ_expect, ih, hf]
  refine ⟨f z, funext fun y => ?_⟩
  obtain ⟨n, hy⟩ := hI z y
  let ρ := P.power n z
  have hg : ρ.mean (fun a => f z - f a) = 0 := by
    rw [ρ.mean_sub, ρ.mean_const]
    change f z - (P.power n).expect f z = 0
    rw [hpower, sub_self]
  exact (sub_eq_zero.mp ((ρ.mean_eq_zero_iff (fun a => sub_nonneg.mpr
    (hz a (Finset.mem_univ a)))).mp hg y hy)).symm

theorem stationary_positive {P : Kernel S} (hI : P.Irreducible) {ρ : Distribution S}
    (hρ : P.Stationary ρ) (y : S) : 0 < ρ.weight y := by
  have hex : ∃ x, 0 < ρ.weight x := by
    by_contra! h
    have hz (x : S) : ρ.weight x = 0 := le_antisymm (h x) (ρ.nonneg x)
    have hone := ρ.sum_eq_one
    simp only [hz, Finset.sum_const_zero] at hone
    norm_num at hone
  obtain ⟨x, hx⟩ := hex
  obtain ⟨n, hn⟩ := hI x y
  have hrow := (stationary_iff_weights (P.power n) ρ).mp (stationary_power hρ n) y
  calc
    0 < ρ.weight x * (P.power n x).weight y := mul_pos hx hn
    _ ≤ ρ.mean (fun z => (P.power n z).weight y) := by
      exact Finset.single_le_sum (fun z _ => mul_nonneg (ρ.nonneg z) ((P.power n z).nonneg y))
        (Finset.mem_univ x)
    _ = ρ.weight y := hrow

/-- Expected running costs through round `N - 1`, expressed via actual transition powers. -/
def ledger (P : Kernel S) (c : S → ℝ) (N : ℕ) (x : S) : ℝ :=
  ∑ t ∈ Finset.range N, (P.power t).expect c x

@[simp] theorem ledger_zero (P : Kernel S) (c : S → ℝ) : P.ledger c 0 = 0 := by
  funext x
  simp [ledger]

theorem ledger_succ (P : Kernel S) (c : S → ℝ) (N : ℕ) :
    P.ledger c (N + 1) = c + P.expect (P.ledger c N) := by
  funext x
  change (∑ t ∈ Finset.range (N + 1), (P.power t).expect c x) = c x +
    (P x).mean (fun y => ∑ t ∈ Finset.range N, (P.power t).expect c y)
  rw [Finset.sum_range_succ', mean_finite_sum, power_zero_expect]
  rw [add_comm _ (c x)]
  exact congrArg (c x + ·) (Finset.sum_congr rfl fun i _ => congrFun (power_succ_expect P i c) x)

theorem ledger_add (P : Kernel S) (c d : S → ℝ) (N : ℕ) :
    P.ledger (c + d) N = P.ledger c N + P.ledger d N := by
  funext x
  simp only [ledger, expect_add, Pi.add_apply, Finset.sum_add_distrib]

theorem ledger_scale (P : Kernel S) (r : ℝ) (c : S → ℝ) (N : ℕ) :
    P.ledger (fun x => r * c x) N = fun x => r * P.ledger c N x := by
  funext x
  simp only [ledger, expect_scale, Finset.mul_sum]

/-- The chain obtained by averaging actual action-dependent rows against a stationary rule. -/
def induced (m : Stage.{u, v} S) (μ : (x : S) → Distribution (m.Action x)) : Kernel S :=
  fun x => mix (μ x) (m.transition x)

def induced_cost (m : Stage.{u, v} S) (μ : (x : S) → Distribution (m.Action x)) : S → ℝ :=
  fun x => (μ x).mean (m.cost x)

def induced_strategy {m : Stage.{u, v} S} {x : S} (μ : (y : S) → Distribution (m.Action y)) :
    Discounted.Strategy m x := fun {_ y} _ => μ y

/-- Math Workspace anchor: h-17869cfa419255dd

The ledger of the induced chain is the expectation of the actual finite action-cost sum. -/
theorem induced_ledger (m : Stage.{u, v} S) (μ : (x : S) → Distribution (m.Action x)) (N : ℕ) (x : S) :
    (induced m μ).ledger (induced_cost m μ) N x =
      Discounted.truncated_cost 1 (induced_strategy (x := x) μ) N := by
  have h (n : ℕ) {t : ℕ} {y : S} (r : Discounted.History m x t y) :
      (induced m μ).ledger (induced_cost m μ) n y =
        Discounted.prefix_value 1 (induced_strategy μ) (fun _ => 0) n r := by
    induction n generalizing t y with
    | zero => simp [Discounted.prefix_value]
    | succ n ih =>
        rw [ledger_succ, Discounted.prefix_value]
        change (μ y).mean (m.cost y) + (mix (μ y) (m.transition y)).mean
          ((induced m μ).ledger (induced_cost m μ) n) = (μ y).mean (fun a => m.cost y a +
            1 * (m.transition y a).mean (fun z =>
              Discounted.prefix_value 1 (induced_strategy μ) (fun _ => 0) n (r.step a z)))
        simp only [mean_mix, ← ih, one_mul, mean_add]
  exact h N Discounted.History.start

end Kernel

end

end MathLibrary.StochasticControl.AverageCost
