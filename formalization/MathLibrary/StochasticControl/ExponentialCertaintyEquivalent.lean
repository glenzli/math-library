import MathLibrary.StochasticControl.FiniteChain
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Finite exponential certainty equivalents and their elementary bounds. -/

open scoped BigOperators

namespace MathLibrary.StochasticControl.ExponentialRisk

open AverageCost

noncomputable section

variable {S : Type*} [Fintype S]

/-- The exponential moment of a finite real cost under its given law. -/
def exponentialMoment (p : Distribution S) (θ : ℝ) (f : S → ℝ) : ℝ :=
  p.mean (fun x => Real.exp (θ * f x))

/-- Math Workspace anchor: h-09dab30d39f321b8

The finite cost's exponential certainty equivalent. -/
def certaintyEquivalent (p : Distribution S) (θ : ℝ) (f : S → ℝ) : ℝ :=
  Real.log (exponentialMoment p θ f) / θ

private theorem exists_positive_weight (p : Distribution S) : ∃ x, 0 < p.weight x := by
  by_contra! h
  have hz (x : S) : p.weight x = 0 := le_antisymm (h x) (p.nonneg x)
  have hs := p.sum_eq_one
  simp [hz] at hs

theorem mean_pos_of_pos (p : Distribution S) {f : S → ℝ} (hf : ∀ x, 0 < f x) : 0 < p.mean f := by
  have hn := p.mean_nonneg (fun x => (hf x).le)
  rcases eq_or_lt_of_le hn with hz | hp
  · obtain ⟨x, hx⟩ := exists_positive_weight p
    exact False.elim ((hf x).ne' ((p.mean_eq_zero_iff (fun y => (hf y).le)).mp hz.symm x hx))
  · exact hp

/-- Math Workspace anchor: h-09dab30d39f321b8

The exponential moment of the finite probability law is strictly positive. -/
theorem exponentialMoment_pos (p : Distribution S) (θ : ℝ) (f : S → ℝ) :
    0 < exponentialMoment p θ f := mean_pos_of_pos p (fun _ => Real.exp_pos _)

/-- Math Workspace anchor: h-09dab30d39f321b8

Constant costs have the same certainty equivalent. -/
theorem certaintyEquivalent_const (p : Distribution S) {θ : ℝ} (hθ : 0 < θ) (c : ℝ) :
    certaintyEquivalent p θ (fun _ => c) = c := by
  rw [certaintyEquivalent, exponentialMoment, p.mean_const, Real.log_exp]
  exact mul_div_cancel_left₀ c hθ.ne'

theorem exponentialMoment_shift (p : Distribution S) (θ b : ℝ) (f : S → ℝ) :
    exponentialMoment p θ (fun x => f x + b) = Real.exp (θ * b) * exponentialMoment p θ f := by
  unfold exponentialMoment
  have h (x : S) : Real.exp (θ * (f x + b)) = Real.exp (θ * b) * Real.exp (θ * f x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [h, mean_scale]

/-- Math Workspace anchor: h-09dab30d39f321b8

A deterministic increase adds exactly the same amount. -/
theorem certaintyEquivalent_shift (p : Distribution S) {θ : ℝ} (hθ : 0 < θ) (b : ℝ) (f : S → ℝ) :
    certaintyEquivalent p θ (fun x => f x + b) = certaintyEquivalent p θ f + b := by
  rw [certaintyEquivalent, exponentialMoment_shift, Real.log_mul (Real.exp_ne_zero _)
    (exponentialMoment_pos p θ f).ne', Real.log_exp, add_div, mul_div_cancel_left₀ _ hθ.ne']
  exact add_comm _ _

theorem certaintyEquivalent_lt_of_moment_lt {p q : Distribution S} {θ : ℝ} (hθ : 0 < θ)
    {f g : S → ℝ} (h : exponentialMoment p θ f < exponentialMoment q θ g) :
    certaintyEquivalent p θ f < certaintyEquivalent q θ g :=
  div_lt_div_of_pos_right (Real.log_lt_log (exponentialMoment_pos p θ f) h) hθ

private theorem centered_affine_mean (p : Distribution S) (θ : ℝ) (f : S → ℝ) :
    p.mean (fun x => 1 + θ * (f x - p.mean f)) = 1 := by
  rw [mean_add, mean_scale, p.mean_sub, p.mean_const, p.mean_const, sub_self, mul_zero, add_zero]

/-- Math Workspace anchor: h-09dab30d39f321b8

Expectation is a lower bound for positive risk parameters. -/
theorem mean_le_certaintyEquivalent (p : Distribution S) {θ : ℝ} (hθ : 0 < θ) (f : S → ℝ) :
    p.mean f ≤ certaintyEquivalent p θ f := by
  let g : S → ℝ := fun x => f x + (-p.mean f)
  have h : 1 ≤ exponentialMoment p θ g := by
    rw [← centered_affine_mean p θ f]
    exact Discounted.mean_mono p (fun x => by
      change 1 + θ * (f x - p.mean f) ≤ Real.exp (θ * (f x - p.mean f))
      rw [add_comm 1]
      exact Real.add_one_le_exp (θ * (f x - p.mean f)))
  have hp : 0 ≤ certaintyEquivalent p θ g := div_nonneg (Real.log_nonneg h) hθ.le
  rw [certaintyEquivalent_shift p hθ] at hp
  linarith only [hp]

/-- Math Workspace anchor: h-09dab30d39f321b8

The expectation bound is strict for two distinct positive-probability costs. -/
theorem mean_lt_certaintyEquivalent (p : Distribution S) {θ : ℝ} (hθ : 0 < θ) (f : S → ℝ)
    (h : ∃ x y, 0 < p.weight x ∧ 0 < p.weight y ∧ f x ≠ f y) :
    p.mean f < certaintyEquivalent p θ f := by
  let g : S → ℝ := fun x => f x + (-p.mean f)
  let q : S → ℝ := fun x => Real.exp (θ * g x) - (1 + θ * g x)
  have hq (x : S) : 0 ≤ q x := sub_nonneg.mpr (by simpa only [add_comm] using Real.add_one_le_exp (θ * g x))
  obtain ⟨x, y, hx, hy, hxy⟩ := h
  have hn : ∃ z, 0 < p.weight z ∧ g z ≠ 0 := by
    by_cases h₀ : g x = 0
    · refine ⟨y, hy, fun he => hxy ?_⟩
      dsimp only [g] at h₀ he
      linarith only [h₀, he]
    · exact ⟨x, hx, h₀⟩
  obtain ⟨z, hz, hgz⟩ := hn
  have hqz : 0 < q z := sub_pos.mpr (by
    simpa only [add_comm] using Real.add_one_lt_exp (mul_ne_zero hθ.ne' hgz))
  have hstrict : 0 < p.mean q := by
    have he : 0 ≤ p.mean q := p.mean_nonneg hq
    rcases eq_or_lt_of_le he with he | he
    · exact False.elim (hqz.ne' ((p.mean_eq_zero_iff hq).mp he.symm z hz))
    · exact he
  have hm : p.mean q = exponentialMoment p θ g - 1 := by
    dsimp only [q]
    rw [p.mean_sub]
    exact congrArg (exponentialMoment p θ g - ·) (centered_affine_mean p θ f)
  have hlog : 0 < certaintyEquivalent p θ g := by
    apply div_pos _ hθ
    apply Real.log_pos
    linarith only [hm, hstrict]
  rw [certaintyEquivalent_shift p hθ] at hlog
  linarith only [hlog]

/-- Any bound on the positive-probability outcomes bounds the certainty equivalent. -/
theorem certaintyEquivalent_le_support_bound (p : Distribution S) {θ : ℝ} (hθ : 0 < θ) (f : S → ℝ)
    {m : ℝ} (hm : ∀ x, 0 < p.weight x → f x ≤ m) : certaintyEquivalent p θ f ≤ m := by
  have hexp : exponentialMoment p θ f ≤ Real.exp (θ * m) := by
    unfold exponentialMoment Distribution.mean
    calc
      _ ≤ ∑ x, p.weight x * Real.exp (θ * m) := by
        apply Finset.sum_le_sum
        intro x _
        by_cases hx : 0 < p.weight x
        · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (hm x hx) hθ.le)) hx.le
        · have hz : p.weight x = 0 := le_antisymm (le_of_not_gt hx) (p.nonneg x)
          rw [hz, zero_mul, zero_mul]
      _ = _ := by rw [← Finset.sum_mul, p.sum_eq_one, one_mul]
  apply (div_le_iff₀ hθ).2
  rw [mul_comm m θ, ← Real.log_exp (θ * m)]
  exact Real.log_le_log (exponentialMoment_pos p θ f) hexp

/-- Maximization in the support excludes states with zero probability. -/
def supportMaximum (p : Distribution S) (f : S → ℝ) : ℝ := by
  classical
  have hn : (Finset.univ.filter (fun x => 0 < p.weight x)).Nonempty := by
    obtain ⟨x, hx⟩ := exists_positive_weight p
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
  exact (Finset.univ.filter (fun x => 0 < p.weight x)).sup' hn f

/-- Math Workspace anchor: h-09dab30d39f321b8

The maximum over positive-probability outcomes is an upper bound. -/
theorem certaintyEquivalent_le_supportMaximum (p : Distribution S) {θ : ℝ} (hθ : 0 < θ) (f : S → ℝ) :
    certaintyEquivalent p θ f ≤ supportMaximum p f := by
  classical
  apply certaintyEquivalent_le_support_bound p hθ f
  intro x hx
  exact Finset.le_sup' f (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)

end

end MathLibrary.StochasticControl.ExponentialRisk
