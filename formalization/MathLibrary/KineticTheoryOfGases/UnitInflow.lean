import MathLibrary.KineticTheoryOfGases.InflowSteady

namespace MathLibrary.KineticTheoryOfGases.UnitInflow

open Set
open InflowExtrapolation (diffusionCoefficient extrapolationLength flux)
open InflowSteady

/-- Math Workspace anchor: h-bd2a316e22b3ce3e
The exact steady populations, rightward flux and uniform density error on the unit interval. -/
theorem exercise_11_1 {ε : ℝ} (hε : 0 < ε) :
    let fPlus := fun x : ℝ => 1 - x / (1 + 2 * ε)
    let fMinus := fun x : ℝ => (1 - x) / (1 + 2 * ε)
    IsSteadyInflow 1 1 1 ε 1 0 fPlus fMinus ∧ fPlus 0 = 1 ∧ fMinus 1 = 0 ∧
      (∀ x ∈ Icc 0 1, 0 ≤ fPlus x ∧ 0 ≤ fMinus x) ∧
      (∀ x ∈ Icc 0 1, (1 / ε) * (fPlus x - fMinus x) = 2 / (1 + 2 * ε)) ∧
      sSup ((fun x => |fPlus x + fMinus x - dirichletDensity 1 1 0 x|) '' Icc 0 1) =
        2 * ε / (1 + 2 * ε) := by
  intro fPlus fMinus
  have hden : 0 < 1 + 2 * ε := add_pos one_pos (mul_pos (by norm_num) hε)
  have hℓ : extrapolationLength 1 1 ε = ε := by simp [extrapolationLength]
  have hD : diffusionCoefficient 1 1 = 1 := by simp [diffusionCoefficient]
  have hm : InflowExtrapolation.slope 1 1 1 ε 1 0 = -2 / (1 + 2 * ε) := by
    rw [InflowExtrapolation.slope, hℓ]
    norm_num
  have hplus : EqOn fPlus (plusProfile 1 1 1 ε 1 0) (Icc 0 1) := by
    intro x _
    change 1 - x / (1 + 2 * ε) = 1 + (InflowExtrapolation.slope 1 1 1 ε 1 0 / 2) * x
    rw [hm]
    ring
  have hminus : EqOn fMinus (minusProfile 1 1 1 ε 1 0) (Icc 0 1) := by
    intro x _
    change (1 - x) / (1 + 2 * ε) =
      1 + (InflowExtrapolation.slope 1 1 1 ε 1 0 / 2) * (x + 2 * extrapolationLength 1 1 ε)
    rw [hm, hℓ]
    field_simp [hden.ne']
    ring
  have hsteady := (isSteadyInflow_iff one_pos one_pos one_pos hε).mpr ⟨hplus, hminus⟩
  refine ⟨hsteady, hsteady.left_inflow, hsteady.right_inflow, ?_, ?_, ?_⟩
  · intro x hx
    exact steady_populations_nonneg one_pos one_pos one_pos hε zero_le_one le_rfl hsteady hx
  · intro x hx
    have hflux : (1 / ε) * (fPlus x - fMinus x) = flux 1 1 1 ε 1 0 :=
      (steady_density_and_flux one_pos one_pos one_pos hε hsteady).2 hx
    rw [hflux, flux, hD, hm]
    ring
  · simpa only [hℓ, zero_sub, abs_neg, abs_one, mul_one] using
      steady_density_uniform_error one_pos one_pos one_pos hε hsteady

end MathLibrary.KineticTheoryOfGases.UnitInflow
