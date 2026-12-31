import MathLibrary.MathematicalGeophysicalModels.TwoLayerGrowthBand

namespace MathLibrary.MathematicalGeophysicalModels

/-- The fastest growing mode at a fixed positive along-flow wavenumber has zero cross-flow
wavenumber. Allowing both wavenumbers recovers the global maximizing mode.

Math Workspace anchor: h-e2e58797b504f919
Math Workspace anchor: h-283810065fb3a20d
-/
theorem twoLayer_fixed_wavenumber_peak (F U mean k : ℝ)
    (hF : 0 < F) (hU : U ≠ 0) (hk : 0 < k) :
    ((∃ (ℓ : ℝ) (c : ℂ), twoLayerZeroBetaGrowingMode F U mean k ℓ c) ↔ k ^ 2 < 2 * F) ∧
    (k ^ 2 < 2 * F → ∃ c₀ : ℂ, twoLayerZeroBetaGrowingMode F U mean k 0 c₀ ∧
      ∀ (ℓ : ℝ) (c : ℂ), ℓ ≠ 0 → twoLayerZeroBetaGrowingMode F U mean k ℓ c →
        k * c.im < k * c₀.im) ∧
    let kMax : ℝ := Real.sqrt (2 * F * (Real.sqrt 2 - 1))
    ∃ cMax : ℂ, twoLayerZeroBetaGrowingMode F U mean kMax 0 cMax ∧
      ∀ (k' ℓ : ℝ) (c : ℂ), 0 < k' → twoLayerZeroBetaGrowingMode F U mean k' ℓ c →
        k' * c.im ≤ kMax * cMax.im := by
  have hk₂ : 0 < k ^ 2 := pow_pos hk 2
  have at_zero (h : k ^ 2 < 2 * F) : ∃ c, twoLayerZeroBetaGrowingMode F U mean k 0 c := by
    refine (twoLayer_zero_beta_growth_band F U mean k 0 hF hU hk).1.mpr ?_
    simpa using And.intro hk₂ h
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · rintro ⟨ℓ, c, hc⟩
      have h := (twoLayer_zero_beta_growth_band F U mean k ℓ hF hU hk).1.mp ⟨c, hc⟩
      exact (le_add_of_nonneg_right (sq_nonneg ℓ)).trans_lt h.2
    · intro h
      obtain ⟨c, hc⟩ := at_zero h
      exact ⟨0, c, hc⟩
  · intro h
    obtain ⟨c₀, hc₀⟩ := at_zero h
    refine ⟨c₀, hc₀, ?_⟩
    intro ℓ c hℓ hc
    have hband := twoLayer_zero_beta_growth_band F U mean k ℓ hF hU hk
    have ⟨hs, hslt⟩ := hband.1.mp ⟨c, hc⟩
    let s₀ : ℝ := k ^ 2
    let s : ℝ := k ^ 2 + ℓ ^ 2
    let b : ℝ := 2 * F
    have hb : 0 < b := mul_pos (by norm_num) hF
    have hss : s₀ < s := lt_add_of_pos_right _ (sq_pos_of_ne_zero hℓ)
    have hden : 0 < s + b := add_pos hs hb
    have hden₀ : 0 < s₀ + b := add_pos hk₂ hb
    have hratio : (b - s) / (s + b) < (b - s₀) / (s₀ + b) := by
      apply (div_lt_div_iff₀ hden hden₀).mpr
      nlinarith [mul_pos hb (sub_pos.mpr hss)]
    rw [hband.2 c hc, (twoLayer_zero_beta_growth_band F U mean k 0 hF hU hk).2 c₀ hc₀]
    simp only [twoLayerGrowthRate, zero_pow two_ne_zero, add_zero]
    change k * |U| * Real.sqrt ((b - s) / (s + b)) <
      k * |U| * Real.sqrt ((b - s₀) / (s₀ + b))
    exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (div_nonneg (sub_nonneg.mpr hslt.le) hden.le)
      hratio) (mul_pos hk (abs_pos.mpr hU))
  · dsimp only
    let kMax : ℝ := Real.sqrt (2 * F * (Real.sqrt 2 - 1))
    obtain ⟨hkMax, _, ⟨cMax, hcMax⟩, hMaxRate, hUpper⟩ := twoLayer_zero_beta_fastest F U mean hF hU
    refine ⟨cMax, hcMax, ?_⟩
    intro k' ℓ c hk' hc
    have hrate := (twoLayer_zero_beta_growth_band F U mean kMax 0 hF hU hkMax).2 cMax hcMax
    rw [hrate, hMaxRate]
    exact hUpper k' ℓ c hk' hc

end MathLibrary.MathematicalGeophysicalModels
