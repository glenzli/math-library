import MathLibrary.MathematicalGeophysicalModels.TwoLayerNumericalBetaBand
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace MathLibrary.MathematicalGeophysicalModels

/-- The numerical beta-plane example on a periodic wavenumber lattice. -/
def twoLayerBetaExampleOnPeriodicBox (mean Lx Ly : ℝ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∃ (n : ℤ) (c : ℂ),
    twoLayerGrowingMode 1 2 (5 / 4) mean ((m : ℝ) * (2 * Real.pi / Lx))
      ((n : ℝ) * (2 * Real.pi / Ly)) c

/-- The two periodic boxes have different growth outcomes, even though both have the same
opposite background vorticity-gradient signs and the continuous plane permits growth.

Math Workspace anchor: h-cb833acb7d5daf65
Math Workspace anchor: h-f18c2944c2eba974
-/
theorem twoLayer_beta_periodic_box_contrast (mean Ly : ℝ) (_hLy : 0 < Ly) :
    twoLayerBetaExampleOnPeriodicBox mean (2 * Real.pi) Ly ∧
    ¬ twoLayerBetaExampleOnPeriodicBox mean Real.pi Ly ∧
    0 < (2 : ℝ) + 2 * 1 * (5 / 4) ∧ (2 : ℝ) - 2 * 1 * (5 / 4) < 0 ∧
    ∃ (k ℓ : ℝ) (c : ℂ), 0 < k ∧ twoLayerGrowingMode 1 2 (5 / 4) mean k ℓ c := by
  have hπ := Real.pi_pos.ne'
  have hfund₁ : 2 * Real.pi / (2 * Real.pi) = 1 := div_self (mul_ne_zero two_ne_zero hπ)
  have hfund₂ : 2 * Real.pi / Real.pi = 2 := mul_div_cancel_right₀ _ hπ
  refine ⟨?_, ?_, by norm_num, by norm_num, ?_⟩
  · have hmode := (twoLayer_numeric_beta_growth_band mean 1 0 (by norm_num)).2.2.2.1
    obtain ⟨c, hc⟩ := hmode (by norm_num)
    refine ⟨1, by decide, 0, c, ?_⟩
    simpa [hfund₁] using hc
  · rintro ⟨m, hm, n, c, hc⟩
    rw [hfund₂] at hc
    let k : ℝ := (m : ℝ) * 2
    let ℓ : ℝ := (n : ℝ) * (2 * Real.pi / Ly)
    have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast Nat.succ_le_of_lt hm
    have hmin : 2 ≤ k := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hm₁ (by norm_num : 0 ≤ (2 : ℝ))
    have hk : 0 < k := (by norm_num : (0 : ℝ) < 2).trans_le hmin
    have hmode := (twoLayer_numeric_beta_growth_band mean k ℓ hk).2.2.1.mp ⟨c, hc⟩
    have hsUpper : Real.sqrt (16 / 5 : ℝ) < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hsLower : (2 : ℝ) ^ 2 ≤ k ^ 2 := (sq_le_sq₀ (by norm_num) hk.le).mpr hmin
    have hlt := hmode.2.trans hsUpper
    linarith [sq_nonneg ℓ]
  · exact (twoLayer_beta_continuous_growth_iff 1 2 (5 / 4) mean (by norm_num)).mpr (by norm_num)

end MathLibrary.MathematicalGeophysicalModels
