import MathLibrary.StochasticControl.ContinuousTimeUniformization

/-! The error certificate for the original discounted finite generator equation. -/

namespace MathLibrary.StochasticControl.ContinuousTime.RateControl

noncomputable section

universe u v
variable {S : Type u} [Fintype S] (m : RateControl.{u, v} S)

/-- Math Workspace anchor: h-f795e1cf18bca4b9

The residual is the original generator minimum minus discount times the trial value. -/
def generatorResidual (ρ : ℝ) (w : S → ℝ) (i : S) : ℝ :=
  m.generatorMinimum w i - ρ * w i

/-- Math Workspace anchor: h-f795e1cf18bca4b9

The common time-scale factor converts the discrete residual to the original rate residual. -/
theorem generatorResidual_uniformized {ρ Λ : ℝ} (hρ : 0 < ρ) (hΛ : 0 < Λ)
    (bound : ∀ i a, m.exitRate i a ≤ Λ) (w : S → ℝ) (i : S) :
    m.generatorResidual ρ w i = (ρ + Λ) *
      (Discounted.bellman (m.uniformizedStage ρ hΛ bound) (uniformizedDiscount ρ Λ) w i - w i) := by
  rw [generatorResidual, ← m.uniformized_bellman_identity hρ hΛ bound]
  ring

variable [Nonempty S]

/-- Math Workspace anchor: h-f795e1cf18bca4b9

The sup error of the trial value is at most the source residual norm divided by the real discount rate. -/
theorem generatorResidual_error_bound {ρ Λ : ℝ} (hρ : 0 < ρ) (hΛ : 0 < Λ)
    (bound : ∀ i a, m.exitRate i a ≤ Λ) {v : S → ℝ}
    (hv : ∀ i, ρ * v i = m.generatorMinimum v i) (w : S → ℝ) :
    Discounted.sup_norm (w - v) ≤ Discounted.sup_norm (m.generatorResidual ρ w) / ρ := by
  let M := m.uniformizedStage ρ hΛ bound
  let β := uniformizedDiscount ρ Λ
  let T := Discounted.bellman M β
  have hs := add_pos hρ hΛ
  obtain ⟨hβ, hβ₁⟩ := uniformizedDiscount_bounds hρ hΛ
  have hr : Discounted.sup_norm (T w - w) ≤ Discounted.sup_norm (m.generatorResidual ρ w) / (ρ + Λ) := by
    apply Discounted.sup_norm_le
    intro i
    change |T w i - w i| ≤ _
    apply (le_div_iff₀ hs).mpr
    calc
      _ = |(ρ + Λ) * (T w i - w i)| := by rw [abs_mul, abs_of_pos hs, mul_comm]
      _ = |m.generatorResidual ρ w i| := by rw [m.generatorResidual_uniformized hρ hΛ bound]
      _ ≤ _ := Discounted.abs_le_sup_norm _ _
  have hdenom : 1 - β = ρ / (ρ + Λ) := by
    change 1 - Λ / (ρ + Λ) = _
    field_simp [hs.ne']
    ring
  calc
    _ ≤ Discounted.sup_norm (T w - w) / (1 - β) :=
      Discounted.residual_bound M hβ hβ₁ ((m.uniformized_fixed_point_iff hρ hΛ bound v).mpr hv) w
    _ ≤ (Discounted.sup_norm (m.generatorResidual ρ w) / (ρ + Λ)) / (1 - β) :=
      div_le_div_of_nonneg_right hr (sub_nonneg.mpr hβ₁.le)
    _ = _ := by rw [hdenom, div_div_div_cancel_right₀ hs.ne']

end

end MathLibrary.StochasticControl.ContinuousTime.RateControl
