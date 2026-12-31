import MathLibrary.StochasticControl.ContinuousTimeAverageBias
import MathLibrary.StochasticControl.ContinuousTimeClockDiscount
import Mathlib.Algebra.BigOperators.Fin

/-! Disjoint absorbing rows with different running costs in Exercise 16.5. -/

open scoped BigOperators Topology
open MeasureTheory Filter Set

namespace MathLibrary.StochasticControl.ContinuousTime.AbsorbingExample

open AverageCost

noncomputable section

/-- Math Workspace anchor: h-ee95781b25b4156b

Both source states are absorbing with rates zero and one for the running cost. -/
def absorbingRates : RateControl.{0, 0} (Fin 2) where
  Action := fun _ => PUnit
  actionFintype := fun _ => inferInstance
  actionNonempty := fun _ => inferInstance
  rate := fun _ _ _ => 0
  rate_nonneg := fun _ _ _ _ => le_rfl
  cost := fun i _ => if i = 0 then 0 else 1

private theorem rate_zero (i j : Fin 2) (a : absorbingRates.Action i) : absorbingRates.rate i a j = 0 := rfl

private theorem exit_zero (i : Fin 2) (a : absorbingRates.Action i) : absorbingRates.exitRate i a = 0 := by
  classical
  rw [absorbingRates.exitRate_eq_sum]
  simp only [rate_zero, ite_self, Finset.sum_const_zero]

private theorem clock_pos : (0 : ℝ) < 1 := by norm_num

private theorem clock_bound (i : Fin 2) (a : absorbingRates.Action i) : absorbingRates.exitRate i a ≤ 1 := by
  rw [exit_zero]
  norm_num

/-- Math Workspace anchor: h-ee95781b25b4156b

Uniformization gives the exact identity rows of the original process. -/
theorem absorbing_uniformized_row (i : Fin 2) (a : absorbingRates.Action i) :
    absorbingRates.uniformizedRow clock_pos i a (clock_bound i a) = Distribution.dirac i := by
  classical
  apply distribution_eq_of_weights
  intro j
  by_cases hj : j = i
  · subst j
    rw [absorbingRates.uniformizedRow_self, exit_zero]
    simp [Distribution.dirac]
  · rw [absorbingRates.uniformizedRow_off _ _ _ _ _ hj, rate_zero]
    simp [Distribution.dirac, hj]

private theorem generator_min_absorbing (w : Fin 2 → ℝ) (i : Fin 2) :
    absorbingRates.generatorMinimum w i = absorbingRates.cost i PUnit.unit := by
  have hzero (a : absorbingRates.Action i) : absorbingRates.generatorAction w i a = 0 := by
    rw [← absorbingRates.uniformized_generator clock_pos i a (clock_bound i a), absorbing_uniformized_row,
      Distribution.mean_dirac, sub_self, mul_zero]
  let f (a : absorbingRates.Action i) := absorbingRates.cost i a + absorbingRates.generatorAction w i a
  have he : f PUnit.unit = absorbingRates.cost i PUnit.unit := by simp [f, hzero]
  change Finset.univ.inf' Finset.univ_nonempty f = _
  rw [← he]
  refine le_antisymm (Finset.inf'_le f (Finset.mem_univ PUnit.unit)) (Finset.le_inf' _ _ fun a _ => ?_)
  cases a
  exact le_rfl

/-- Math Workspace anchor: h-ee95781b25b4156b

The original generator equations cannot have a common gain. -/
theorem absorbing_has_no_common_gain : ¬∃ (g : ℝ) (h : Fin 2 → ℝ),
    ∀ i, g = absorbingRates.generatorMinimum h i := by
  rintro ⟨g, h, hh⟩
  have h₀ : g = 0 := (hh 0).trans ((generator_min_absorbing h 0).trans rfl)
  have h₁ : g = 1 := (hh 1).trans ((generator_min_absorbing h 1).trans rfl)
  linarith only [h₀, h₁]

/-- Math Workspace anchor: h-ee95781b25b4156b

The column minima sum to zero and no positive common probability can be extracted. -/
theorem absorbing_has_no_common_minorization :
    absorbingRates.uniformizedCommonMass clock_pos clock_bound = 0 ∧
      ¬∃ (ν : Distribution (Fin 2)) (ε : ℝ),
        CommonMinorization (absorbingRates.uniformizedStage 0 clock_pos clock_bound) ν ε := by
  have hc := absorbingRates.uniformizedCommonMass_maximal clock_pos clock_bound
  have h₀ := absorbingRates.uniformizedColumnMinimum_le clock_pos clock_bound 1 PUnit.unit 0
  have h₁ := absorbingRates.uniformizedColumnMinimum_le clock_pos clock_bound 0 PUnit.unit 1
  rw [absorbing_uniformized_row] at h₀ h₁
  have e₀ : (Distribution.dirac (1 : Fin 2)).weight 0 = 0 := by norm_num [Distribution.dirac]
  have e₁ : (Distribution.dirac (0 : Fin 2)).weight 1 = 0 := by norm_num [Distribution.dirac]
  have hb : absorbingRates.uniformizedCommonMass clock_pos clock_bound = 0 := by
    apply le_antisymm _ hc.1
    rw [RateControl.uniformizedCommonMass, Fin.sum_univ_two]
    exact add_nonpos (h₀.trans_eq e₀) (h₁.trans_eq e₁)
  refine ⟨hb, ?_⟩
  rintro ⟨ν, ε, hν⟩
  exact (not_lt_of_ge ((hc.2.2.1 ν ε hν).trans_eq hb)) hν.pos

/-- Math Workspace anchor: h-ee95781b25b4156b

The state path of an absorbing start is constant in real time. -/
def absorbingPath (i : Fin 2) (_ : ℝ) : Fin 2 := i

/-- Math Workspace anchor: h-ee95781b25b4156b

The actual expected time averages are the two different original cost rates. -/
theorem absorbing_expected_time_average {Ω : Type*} [MeasurableSpace Ω]
    (law : Measure Ω) [IsProbabilityMeasure law] (T : ℝ) (hT : 0 < T) (i : Fin 2) :
    ((∫ _ : Ω, (∫ t in (0 : ℝ)..T, absorbingRates.cost (absorbingPath i t) PUnit.unit) ∂law) / T) =
      (if i = 0 then 0 else 1) := by
  change _ = absorbingRates.cost i PUnit.unit
  simp only [absorbingPath, intervalIntegral.integral_const, sub_zero, integral_const, probReal_univ, smul_eq_mul,
    one_mul]
  exact mul_div_cancel_left₀ _ hT.ne'

/-- Math Workspace anchor: h-ee95781b25b4156b

The original state-wise discounted solutions are the running rates divided by discount. -/
theorem absorbing_discounted_solution {ρ : ℝ} (hρ : 0 < ρ) (i : Fin 2) :
    ρ * (absorbingRates.cost i PUnit.unit / ρ) =
      absorbingRates.generatorMinimum (fun j => absorbingRates.cost j PUnit.unit / ρ) i := by
  rw [mul_div_cancel₀ _ hρ.ne', generator_min_absorbing]

/-- Math Workspace anchor: h-ee95781b25b4156b

The pointwise rescaled discount limits are exactly zero and one. -/
theorem absorbing_pointwise_discount_limits (v : ℝ → Fin 2 → ℝ)
    (hv : ∀ ρ > 0, ∀ i, ρ * v ρ i = absorbingRates.generatorMinimum (v ρ) i) :
    Tendsto (fun ρ => ρ * v ρ 0) (𝓝[Ioi 0] (0 : ℝ)) (𝓝 0) ∧
      Tendsto (fun ρ => ρ * v ρ 1) (𝓝[Ioi 0] (0 : ℝ)) (𝓝 1) := by
  have ht : ∀ᶠ ρ : ℝ in 𝓝[Ioi 0] (0 : ℝ), 0 < ρ := self_mem_nhdsWithin
  refine ⟨?_, ?_⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards [ht] with ρ hρ
    exact ((hv ρ hρ 0).trans ((generator_min_absorbing (v ρ) 0).trans rfl)).symm
  · apply tendsto_const_nhds.congr'
    filter_upwards [ht] with ρ hρ
    exact ((hv ρ hρ 1).trans ((generator_min_absorbing (v ρ) 1).trans rfl)).symm

end

end MathLibrary.StochasticControl.ContinuousTime.AbsorbingExample
