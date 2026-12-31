import MathLibrary.MathematicalControl.ScalarPassiveForcedEnergy
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Weighted exchange and a growing positive-feedback trajectory
-/

namespace MathLibrary.MathematicalControl

open Matrix

noncomputable section

/-- For opposite signs, the weighted internal power has coefficient −c₁σ+c₂τ.
Math Workspace anchor: h-0b0d321e4c319b9a. -/
theorem weighted_passive_signed_power {m : ℕ} (σ τ c₁ c₂ : ℝ) (d₁ d₂ y₁ y₂ : Fin m → ℝ) :
    c₁ * ((d₁ - σ • y₂) ⬝ᵥ y₁) + c₂ * ((d₂ + τ • y₁) ⬝ᵥ y₂) =
      c₁ * (d₁ ⬝ᵥ y₁) + c₂ * (d₂ ⬝ᵥ y₂) + (-c₁ * σ + c₂ * τ) * (y₁ ⬝ᵥ y₂) := by
  rw [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, dotProduct_comm y₂ y₁]
  simp only [smul_eq_mul]
  ring

/-- The stated positive weights cancel all signed internal power, with arbitrary inputs and outputs.
Math Workspace anchor: h-0b0d321e4c319b9a. -/
theorem weighted_passive_signed_cancellation {m : ℕ} (σ τ : ℝ) (hσ : 0 < σ) (hτ : 0 < τ) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ d₁ d₂ y₁ y₂ : Fin m → ℝ,
      c₁ * ((d₁ - σ • y₂) ⬝ᵥ y₁) + c₂ * ((d₂ + τ • y₁) ⬝ᵥ y₂) =
        c₁ * (d₁ ⬝ᵥ y₁) + c₂ * (d₂ ⬝ᵥ y₂) := by
  refine ⟨τ, hτ, σ, hσ, fun d₁ d₂ y₁ y₂ => ?_⟩
  rw [weighted_passive_signed_power]
  ring

/-- With two positive signs, the weighted internal power has coefficient c₁σ+c₂τ.
Math Workspace anchor: h-0b0d321e4c319b9a. -/
theorem weighted_passive_positive_power {m : ℕ} (σ τ c₁ c₂ : ℝ) (d₁ d₂ y₁ y₂ : Fin m → ℝ) :
    c₁ * ((d₁ + σ • y₂) ⬝ᵥ y₁) + c₂ * ((d₂ + τ • y₁) ⬝ᵥ y₂) =
      c₁ * (d₁ ⬝ᵥ y₁) + c₂ * (d₂ ⬝ᵥ y₂) + (c₁ * σ + c₂ * τ) * (y₁ ⬝ᵥ y₂) := by
  rw [add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, dotProduct_comm y₂ y₁]
  simp only [smul_eq_mul]
  ring

/-- Positive weights and positive connections give strictly positive internal power for some equal outputs.
Math Workspace anchor: h-0b0d321e4c319b9a. -/
theorem weighted_passive_positive_exchange {m : ℕ} (hm : 0 < m) (σ τ c₁ c₂ : ℝ)
    (hσ : 0 < σ) (hτ : 0 < τ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∃ y : Fin m → ℝ, 0 < c₁ * ((σ • y) ⬝ᵥ y) + c₂ * ((τ • y) ⬝ᵥ y) := by
  let j : Fin m := ⟨0, hm⟩
  let y : Fin m → ℝ := Pi.single j 1
  have hy : y ⬝ᵥ y = 1 := by
    unfold y
    rw [dotProduct_single_one, Pi.single_eq_same]
  refine ⟨y, ?_⟩
  simp only [smul_dotProduct, hy, smul_eq_mul, mul_one]
  exact add_pos (mul_pos hc₁ hσ) (mul_pos hc₂ hτ)

/-- In particular, no positive weights cancel the positive internal connections for every output pair.
Math Workspace anchor: h-0b0d321e4c319b9a. -/
theorem weighted_passive_positive_no_cancellation {m : ℕ} (hm : 0 < m) (σ τ c₁ c₂ : ℝ)
    (hσ : 0 < σ) (hτ : 0 < τ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ¬ ∀ d₁ d₂ y₁ y₂ : Fin m → ℝ,
      c₁ * ((d₁ + σ • y₂) ⬝ᵥ y₁) + c₂ * ((d₂ + τ • y₁) ⬝ᵥ y₂) =
        c₁ * (d₁ ⬝ᵥ y₁) + c₂ * (d₂ ⬝ᵥ y₂) := by
  intro h
  obtain ⟨y, hy⟩ := weighted_passive_positive_exchange hm σ τ c₁ c₂ hσ hτ hc₁ hc₂
  exact hy.ne' (by simpa using h 0 0 y y)

/-- An isolated component from the growth example strictly dissipates at its visible output.
Math Workspace anchor: h-0b0d321e4c319b9a. -/
theorem positive_passive_example_component_storage (x u : ℝ → ℝ) (t : ℝ)
    (hx : HasDerivAt x (-(1 / 2 : ℝ) * x t + u t) t) :
    HasDerivAt (fun s => x s ^ 2 / 2) (u t * x t - (1 / 2 : ℝ) * x t ^ 2) t :=
  scalar_passive_component_storage_hasDerivAt (1 / 2) x u t hx

/-- The synchronous trajectory of the positive-feedback example from the common initial value a.
Math Workspace anchor: h-0b0d321e4c319b9a. -/
def positivePassiveTrajectory (a t : ℝ) : ℝ := a * Real.exp (t / 2)

/-- The common trajectory solves both closed-loop equations and starts at the prescribed value.
Math Workspace anchor: h-0b0d321e4c319b9a. -/
theorem positive_passive_trajectory_solves (a t : ℝ) : positivePassiveTrajectory a 0 = a ∧
    HasDerivAt (positivePassiveTrajectory a)
      (-(1 / 2 : ℝ) * positivePassiveTrajectory a t + positivePassiveTrajectory a t) t := by
  refine ⟨by simp [positivePassiveTrajectory], ?_⟩
  convert (((hasDerivAt_id t).div_const (2 : ℝ)).exp.const_mul a) using 1
  simp only [id_eq, positivePassiveTrajectory]
  ring

private theorem scalar_linear_rate_formula (r : ℝ) (x : ℝ → ℝ)
    (hx : ∀ t, HasDerivAt x (r * x t) t) (t : ℝ) : x t = x 0 * Real.exp (r * t) := by
  let F (s : ℝ) := Real.exp (-(r * s)) * x s
  have hF (s : ℝ) : HasDerivAt F 0 s := by
    convert ((((hasDerivAt_id s).const_mul r).neg).exp.mul (hx s)) using 1
    simp only [id_eq, mul_one]
    ring
  have hconst := is_const_of_deriv_eq_zero (fun s => (hF s).differentiableAt) (fun s => (hF s).deriv) t 0
  calc
    x t = (Real.exp (r * t) * Real.exp (-(r * t))) * x t := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ = F t * Real.exp (r * t) := by dsimp [F]; ring
    _ = _ := by rw [hconst]; simp [F]

/-- Any solution with equal initial coordinates follows the growing synchronous trajectory.
Math Workspace anchor: h-0b0d321e4c319b9a. -/
theorem positive_passive_trajectory_unique_synchronous (x₁ x₂ : ℝ → ℝ) (a : ℝ)
    (hinit₁ : x₁ 0 = a) (hinit₂ : x₂ 0 = a)
    (h₁ : ∀ t, HasDerivAt x₁ (-(1 / 2 : ℝ) * x₁ t + x₂ t) t)
    (h₂ : ∀ t, HasDerivAt x₂ (-(1 / 2 : ℝ) * x₂ t + x₁ t) t) (t : ℝ) :
    x₁ t = positivePassiveTrajectory a t ∧ x₂ t = positivePassiveTrajectory a t := by
  let e (s : ℝ) := x₁ s - x₂ s
  have he (s : ℝ) : HasDerivAt e (-(3 / 2 : ℝ) * e s) s := by
    convert (h₁ s).sub (h₂ s) using 1
    dsimp [e]
    ring
  have hsync (s : ℝ) : x₁ s = x₂ s := by
    have hs := scalar_linear_rate_formula (-(3 / 2 : ℝ)) e he s
    dsimp [e] at hs
    rw [hinit₁, hinit₂, sub_self, zero_mul] at hs
    exact sub_eq_zero.mp hs
  have hrate (s : ℝ) : HasDerivAt x₁ ((1 / 2 : ℝ) * x₁ s) s := by
    have hs := h₁ s
    rw [← hsync s] at hs
    convert hs using 1
    ring
  have hout : x₁ t = positivePassiveTrajectory a t := by
    simpa [hinit₁, positivePassiveTrajectory, mul_comm] using scalar_linear_rate_formula (1 / 2) x₁ hrate t
  exact ⟨hout, (hsync t).symm.trans hout⟩

/-- Along the synchronous solution the total storage equals a² exp(t) and strictly grows for a ≠ 0.
Math Workspace anchor: h-0b0d321e4c319b9a. -/
theorem positive_passive_trajectory_storage (a t : ℝ) :
    scalarPassivePairEnergy (positivePassiveTrajectory a t) (positivePassiveTrajectory a t) = a ^ 2 * Real.exp t := by
  have h : (Real.exp (t / 2)) ^ 2 = Real.exp t := by rw [pow_two, ← Real.exp_add, add_halves]
  simp only [scalarPassivePairEnergy, positivePassiveTrajectory, mul_pow, h]
  ring

/-- Every nonzero synchronous initial condition produces a strictly increasing total storage.
Math Workspace anchor: h-0b0d321e4c319b9a. -/
theorem positive_passive_trajectory_storage_strictMono {a : ℝ} (ha : a ≠ 0) :
    StrictMono (fun t => scalarPassivePairEnergy (positivePassiveTrajectory a t) (positivePassiveTrajectory a t)) := by
  intro s t hst
  simp only [positive_passive_trajectory_storage]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hst) (sq_pos_of_ne_zero ha)

end

end MathLibrary.MathematicalControl
