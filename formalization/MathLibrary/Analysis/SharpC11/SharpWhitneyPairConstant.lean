import MathLibrary.Analysis.SharpC11.EndpointSlopeOptimalConstant
import Mathlib.Data.ENNReal.Real

namespace MathLibrary.Analysis.WhitneyFiniteOrder

open Set MathLibrary.Analysis
open scoped NNReal ENNReal

/-- The actual two-point optimal derivative Lipschitz bound in the order `p < q`. -/
noncomputable def sharpJetPairConstant (f d : ℝ → ℝ) (p q : ℝ) : ℝ :=
  endpointOptimalSlopeConstant (q - p)
    (f q - f p - (q - p) * (d p + d q) / 2) (d q - d p)

/-- The least common bound of all two-point costs, with value zero for no pairs. -/
noncomputable def sharpJetOptimalConstant (E : Set ℝ) (f d : ℝ → ℝ) : ℝ≥0∞ :=
  sSup {c : ℝ≥0∞ | ∃ p ∈ E, ∃ q ∈ E, p < q ∧
    c = ENNReal.ofReal (sharpJetPairConstant f d p q)}

theorem sharpJetPairConstant_nonneg (f d : ℝ → ℝ) (p q : ℝ) :
    0 ≤ sharpJetPairConstant f d p q :=
  endpointOptimalSlopeConstant_nonneg ..

/-- A finite bound on the extended supremum is precisely a uniform two-point bound. -/
theorem sharpJetOptimalConstant_le_iff {E : Set ℝ} {f d : ℝ → ℝ} {M : ℝ≥0} :
    sharpJetOptimalConstant E f d ≤ (M : ℝ≥0∞) ↔
      ∀ p ∈ E, ∀ q ∈ E, p < q → sharpJetPairConstant f d p q ≤ (M : ℝ) := by
  have hM : (M : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  constructor
  · intro h p hp q hq hpq
    have hLower : ENNReal.ofReal (sharpJetPairConstant f d p q) ≤ sharpJetOptimalConstant E f d :=
      le_sSup ⟨p, hp, q, hq, hpq, rfl⟩
    simpa using (ENNReal.ofReal_le_iff_le_toReal hM).mp (hLower.trans h)
  · intro h
    refine sSup_le ?_
    rintro _ ⟨p, hp, q, hq, hpq, rfl⟩
    apply (ENNReal.ofReal_le_iff_le_toReal hM).mpr
    simpa using h p hp q hq hpq

/-- Singleton and empty data have no positive-length pair to constrain the bound. -/
theorem sharpJetOptimalConstant_eq_zero_of_subsingleton {E : Set ℝ} (hE : E.Subsingleton)
    (f d : ℝ → ℝ) : sharpJetOptimalConstant E f d = 0 := by
  have h : sharpJetOptimalConstant E f d ≤ ((0 : ℝ≥0) : ℝ≥0∞) := by
    apply sharpJetOptimalConstant_le_iff.mpr
    intro p hp q hq hpq
    exact (hpq.ne (hE hp hq)).elim
  exact le_antisymm (by simpa only [ENNReal.coe_zero] using h) bot_le

end MathLibrary.Analysis.WhitneyFiniteOrder
