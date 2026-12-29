import MathLibrary.NumericalAnalysis.Quadrature.SparseGrid.Rates.Main

/-! # The two slow axes in Exercise 18.2 -/

open Finset

namespace MathLibrary.NumericalAnalysis.Quadrature.SparseGrid

noncomputable section

/-- The three smoothness rates in Exercise 18.2. -/
def twoTwoFive : Fin 3 → ℝ := ![2, 2, 5]

private theorem twoTwoFive_pos (i : Fin 3) : 0 < twoTwoFive i := by
  fin_cases i <;> norm_num [twoTwoFive]

private theorem twoTwoFive_minimum : minimumRate twoTwoFive = 2 := by
  apply le_antisymm
  · have bound := minimumRate_le twoTwoFive 0
    norm_num [twoTwoFive] at bound
    exact bound
  · obtain ⟨i, hi⟩ := minimumRate_attains twoTwoFive
    rw [← hi]
    fin_cases i <;> norm_num [twoTwoFive]

private theorem twoTwoFive_last : twoTwoFive (2 : Fin 3) = 5 := rfl

private theorem twoTwoFive_count : slowCount 2 twoTwoFive = 2 := by
  have count := Finset.sum_boole (R := ℕ) (fun j => twoTwoFive j = 2) univ
  rw [Fin.sum_univ_three, twoTwoFive_last] at count
  norm_num [twoTwoFive] at count
  exact count.symm

/-- Math Workspace anchor: h-2e0a1774d0270263
The weights, minimum, decay exponent, and multiplicity are exactly the ones in the paired solution. -/
theorem twoTwoFive_parameters :
    smoothnessWeight twoTwoFive = ![3, 3, 6] ∧
    minimumRate twoTwoFive = 2 ∧ 1 + minimumRate twoTwoFive = 3 ∧
    minimumRate twoTwoFive / (1 + minimumRate twoTwoFive) = 2 / 3 ∧
    slowCount (minimumRate twoTwoFive) twoTwoFive = 2 := by
  rw [twoTwoFive_minimum, twoTwoFive_count]
  refine ⟨?_, by norm_num, by norm_num, by norm_num, rfl⟩
  funext i
  fin_cases i <;> norm_num [smoothnessWeight, twoTwoFive]

/-- Math Workspace anchor: h-243dd4fe1343f550
The actual three-dimensional weighted rule has the indicated work and error exponents. -/
theorem twoTwoFive_cutoff_rates :
    ∃ C : ℝ, 0 < C ∧
      (∀ L : ℝ, 0 ≤ L →
        ((weightedCandidates (smoothnessWeight twoTwoFive) L).card : ℝ) ≤
          C * (2 : ℝ) ^ (L / 3) * (1 + L)) ∧
      (∀ A : ℝ, 0 < A → ∀ f : (Fin 3 → ℝ) → ℝ, ContinuousOn f (unitCube 3) →
        AnisotropicEnvelope twoTwoFive A f → ∀ L : ℝ, 0 ≤ L →
          |cubeIntegral f - weightedRule twoTwoFive L f| ≤
            C * A * (2 : ℝ) ^ (-(2 / 3 : ℝ) * L) * (1 + L)) := by
  have theorem18 := anisotropic_smolyak_rates twoTwoFive twoTwoFive_pos
  dsimp only at theorem18
  simpa [twoTwoFive_minimum, twoTwoFive_count, show (1 : ℝ) + 2 = 3 by norm_num] using theorem18

/-- Math Workspace anchor: h-243dd4fe1343f550
A truthful node budget produces the exact N⁻²(1+log N)³ rate. -/
theorem twoTwoFive_budget_rate :
    ∃ D : ℝ, 0 < D ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ L : ℝ,
      0 ≤ L ∧ (weightedCandidates (smoothnessWeight twoTwoFive) L).card ≤ N ∧
      ∀ A : ℝ, 0 < A → ∀ f : (Fin 3 → ℝ) → ℝ, ContinuousOn f (unitCube 3) →
        AnisotropicEnvelope twoTwoFive A f →
        |cubeIntegral f - weightedRule twoTwoFive L f| ≤
          D * A * (N : ℝ) ^ (-2 : ℝ) * (1 + Real.log (N : ℝ)) ^ (3 : ℝ) := by
  have theorem18 := anisotropic_smolyak_budget twoTwoFive twoTwoFive_pos
  dsimp only at theorem18
  simpa [twoTwoFive_minimum, twoTwoFive_count, show (1 : ℝ) + 2 = 3 by norm_num] using theorem18

/-- Math Workspace anchor: h-243dd4fe1343f550
The third axis has positive gap one and supplies the finite geometric factor two. -/
theorem twoTwoFive_fast_axis :
    rateGap (minimumRate twoTwoFive) (twoTwoFive 2) = 1 ∧
    twoTwoFive 2 - (minimumRate twoTwoFive / (1 + minimumRate twoTwoFive)) *
        smoothnessWeight twoTwoFive 2 = 1 ∧
    (∑' n : ℕ, decay (rateGap (minimumRate twoTwoFive) (twoTwoFive 2)) n) = 2 := by
  have gap : rateGap (minimumRate twoTwoFive) (twoTwoFive 2) = 1 := by
    rw [twoTwoFive_minimum, twoTwoFive_last]
    norm_num [rateGap]
  refine ⟨gap, ?_, ?_⟩
  · rw [twoTwoFive_minimum, smoothnessWeight, twoTwoFive_last]
    norm_num
  · rw [gap, decay_tsum (by norm_num), geometricConstant, Real.rpow_neg_one]
    norm_num

end
end MathLibrary.NumericalAnalysis.Quadrature.SparseGrid
