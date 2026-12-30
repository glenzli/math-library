import MathLibrary.StochasticControl.FiniteChain
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Finite relative entropy, the Gibbs variational identity, and the soft Bellman update. -/

open scoped BigOperators
open MathLibrary.StochasticControl.AverageCost (distribution_eq_of_weights)

namespace MathLibrary.StochasticControl.Discounted.EntropyRegularized

universe u v

noncomputable section

section FiniteLaw

variable {A : Type u} [Fintype A]

/-- A finite reference law that gives positive weight to every available choice. -/
structure PositiveLaw (A : Type u) [Fintype A] extends Distribution A where
  pos (a : A) : 0 < weight a

/-- Math Workspace anchor: h-e0ff91b5c75cf2af

Finite relative entropy against a full-support reference law. Zero masses contribute zero. -/
def relativeEntropy (p : Distribution A) (q : PositiveLaw A) : ℝ :=
  ∑ a, p.weight a * Real.log (p.weight a / q.weight a)

theorem relativeEntropy_term_zero (p : Distribution A) (q : PositiveLaw A)
    {a : A} (h : p.weight a = 0) : p.weight a * Real.log (p.weight a / q.weight a) = 0 := by
  rw [h, zero_mul]

private theorem entropy_term_strict {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) (hne : p ≠ q) :
    0 < p * Real.log (p / q) - (p - q) := by
  rcases hp.eq_or_lt with he | hp
  · subst p
    simpa using hq
  have hratio : q / p ≠ 1 := by
    intro h
    exact hne (by simpa using ((div_eq_iff hp.ne').mp h).symm)
  have hlog := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (div_pos hq hp) hratio) hp
  have hscale : p * (q / p - 1) = q - p := by
    field_simp
  have hflip : Real.log (q / p) = -Real.log (p / q) := by
    rw [Real.log_div hq.ne' hp.ne', Real.log_div hp.ne' hq.ne']
    ring
  rw [hscale, hflip] at hlog
  linarith only [hlog]

private theorem entropy_term_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    0 ≤ p * Real.log (p / q) - (p - q) := by
  by_cases he : p = q
  · subst p
    simp [div_self hq.ne']
  · exact (entropy_term_strict hp hq he).le

private theorem entropy_eq_sum_corrections (p : Distribution A) (q : PositiveLaw A) :
    relativeEntropy p q = ∑ a, (p.weight a * Real.log (p.weight a / q.weight a) -
      (p.weight a - q.weight a)) := by
  simp only [relativeEntropy, Finset.sum_sub_distrib, p.sum_eq_one, q.sum_eq_one, sub_self, sub_zero]

theorem relativeEntropy_nonneg (p : Distribution A) (q : PositiveLaw A) :
    0 ≤ relativeEntropy p q := by
  rw [entropy_eq_sum_corrections]
  exact Finset.sum_nonneg fun a _ => entropy_term_nonneg (p.nonneg a) (q.pos a)

theorem relativeEntropy_self (q : PositiveLaw A) : relativeEntropy q.toDistribution q = 0 := by
  unfold relativeEntropy
  exact Finset.sum_eq_zero fun a _ => by simp [div_self (q.pos a).ne']

theorem relativeEntropy_eq_zero_iff (p : Distribution A) (q : PositiveLaw A) :
    relativeEntropy p q = 0 ↔ p = q.toDistribution := by
  classical
  constructor
  · intro h
    apply distribution_eq_of_weights
    intro a
    by_contra he
    rw [entropy_eq_sum_corrections] at h
    have hs := (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
      entropy_term_nonneg (p.nonneg b) (q.pos b)).1 h a (Finset.mem_univ a)
    exact (entropy_term_strict (p.nonneg a) (q.pos a) he).ne' hs
  · rintro rfl
    exact relativeEntropy_self q

def partition (q : PositiveLaw A) (τ : ℝ) (cost : A → ℝ) : ℝ :=
  ∑ a, q.weight a * Real.exp (-cost a / τ)

theorem partition_pos [Nonempty A] (q : PositiveLaw A) (τ : ℝ) (cost : A → ℝ) :
    0 < partition q τ cost :=
  Finset.sum_pos (fun a _ => mul_pos (q.pos a) (Real.exp_pos _)) Finset.univ_nonempty

/-- The normalized reference weights after the exponential cost tilt. -/
def gibbs [Nonempty A] (q : PositiveLaw A) (τ : ℝ) (cost : A → ℝ) : PositiveLaw A where
  weight a := q.weight a * Real.exp (-cost a / τ) / partition q τ cost
  nonneg a := div_nonneg (mul_nonneg (q.nonneg a) (Real.exp_pos _).le) (partition_pos q τ cost).le
  sum_eq_one := by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    exact mul_inv_cancel₀ (partition_pos q τ cost).ne'
  pos a := div_pos (mul_pos (q.pos a) (Real.exp_pos _)) (partition_pos q τ cost)

theorem gibbs_weight [Nonempty A] (q : PositiveLaw A) (τ : ℝ) (cost : A → ℝ) (a : A) :
    (gibbs q τ cost).weight a = q.weight a * Real.exp (-cost a / τ) / partition q τ cost := rfl

theorem log_gibbs_weight [Nonempty A] (q : PositiveLaw A) (τ : ℝ) (cost : A → ℝ) (a : A) :
    Real.log ((gibbs q τ cost).weight a) =
      Real.log (q.weight a) - cost a / τ - Real.log (partition q τ cost) := by
  rw [gibbs_weight, Real.log_div (mul_pos (q.pos a) (Real.exp_pos _)).ne'
    (partition_pos q τ cost).ne', Real.log_mul (q.pos a).ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

def softValue (q : PositiveLaw A) (τ : ℝ) (cost : A → ℝ) : ℝ := -τ * Real.log (partition q τ cost)

def regularizedMean (p : Distribution A) (q : PositiveLaw A) (τ : ℝ) (cost : A → ℝ) : ℝ :=
  p.mean cost + τ * relativeEntropy p q

/-- Math Workspace anchor: h-adc6cafe2b82f844

The regularized mean differs from the soft value by the divergence from the Gibbs law. -/
theorem regularizedMean_eq_softValue_add [Nonempty A] (p : Distribution A) (q : PositiveLaw A)
    {τ : ℝ} (hτ : 0 < τ) (cost : A → ℝ) :
    regularizedMean p q τ cost = softValue q τ cost + τ * relativeEntropy p (gibbs q τ cost) := by
  calc
    regularizedMean p q τ cost =
        ∑ a, (p.weight a * cost a + τ * (p.weight a * Real.log (p.weight a / q.weight a))) := by
      simp only [regularizedMean, Distribution.mean, relativeEntropy, Finset.sum_add_distrib,
        Finset.mul_sum]
    _ = ∑ a, (p.weight a * softValue q τ cost +
        τ * (p.weight a * Real.log (p.weight a / (gibbs q τ cost).weight a))) := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases hp : p.weight a = 0
      · simp [hp]
      · rw [Real.log_div hp (q.pos a).ne', Real.log_div hp ((gibbs q τ cost).pos a).ne',
          log_gibbs_weight, softValue]
        field_simp
        ring
    _ = softValue q τ cost + τ * relativeEntropy p (gibbs q τ cost) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, p.sum_eq_one, one_mul]
      rfl

theorem regularizedMean_eq_minimum_iff [Nonempty A] (p : Distribution A) (q : PositiveLaw A)
    {τ : ℝ} (hτ : 0 < τ) (cost : A → ℝ) :
    regularizedMean p q τ cost = softValue q τ cost ↔ p = (gibbs q τ cost).toDistribution := by
  rw [regularizedMean_eq_softValue_add p q hτ cost]
  simp [hτ.ne', relativeEntropy_eq_zero_iff]

theorem softValue_isLeast [Nonempty A] (q : PositiveLaw A) {τ : ℝ} (hτ : 0 < τ) (cost : A → ℝ) :
    IsLeast (Set.range fun p : Distribution A => regularizedMean p q τ cost) (softValue q τ cost) := by
  refine ⟨⟨(gibbs q τ cost).toDistribution,
    (regularizedMean_eq_minimum_iff _ q hτ cost).2 rfl⟩, ?_⟩
  rintro _ ⟨p, rfl⟩
  change softValue q τ cost ≤ regularizedMean p q τ cost
  rw [regularizedMean_eq_softValue_add p q hτ cost]
  exact le_add_of_nonneg_right (mul_nonneg hτ.le (relativeEntropy_nonneg _ _))

end FiniteLaw

section Bellman

variable {S : Type u} [Fintype S] (m : Stage.{u, v} S)

abbrev Baseline := (x : S) → PositiveLaw (m.Action x)

/-- Math Workspace anchor: h-c5acceee4f827c21

The soft Bellman update uses the actual discounted action continuation costs. -/
def softBellman (q : Baseline m) (β τ : ℝ) (value : S → ℝ) : S → ℝ :=
  fun x => softValue (q x) τ (action_value m β value x)

def softRule (q : Baseline m) (β τ : ℝ) (value : S → ℝ) (x : S) :
    Distribution (m.Action x) :=
  (gibbs (q x) τ (action_value m β value x)).toDistribution

theorem softBellman_eq_log_partition (q : Baseline m) (β τ : ℝ) (value : S → ℝ) (x : S) :
    softBellman m q β τ value x = -τ * Real.log (∑ a : m.Action x, (q x).weight a *
      Real.exp (-(m.cost x a + β * (m.transition x a).mean value) / τ)) := by
  simp only [softBellman, softValue, partition, action_value_eq]

theorem softBellman_isLeast (q : Baseline m) (β : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (value : S → ℝ) (x : S) :
    IsLeast (Set.range fun p : Distribution (m.Action x) =>
      regularizedMean p (q x) τ (action_value m β value x)) (softBellman m q β τ value x) :=
  softValue_isLeast (q x) hτ (action_value m β value x)

theorem softBellman_eq_of_rule_iff (q : Baseline m) (β : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (value : S → ℝ) (x : S) (p : Distribution (m.Action x)) :
    regularizedMean p (q x) τ (action_value m β value x) = softBellman m q β τ value x ↔
      p = softRule m q β τ value x :=
  regularizedMean_eq_minimum_iff p (q x) hτ (action_value m β value x)

end Bellman

end

end MathLibrary.StochasticControl.Discounted.EntropyRegularized
