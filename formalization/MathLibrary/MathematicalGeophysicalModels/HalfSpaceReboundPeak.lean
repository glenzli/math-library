import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

namespace MathLibrary.MathematicalGeophysicalModels

/-- The modal decay rate in the viscous half-space model, for nonzero wavenumbers. -/
noncomputable def halfSpaceReboundRate (η D K k : ℝ) : ℝ :=
  (D * k ^ 4 + K) / (2 * η * |k|)

/-- The time constant for the decay of a mode after unloading the plate. -/
noncomputable def halfSpaceReboundTime (η D K k : ℝ) : ℝ :=
  (halfSpaceReboundRate η D K k)⁻¹

/-- The positive fourth root of K / (3D) uniquely maximizes the rebound time.
At that wavenumber the bending contribution is one third of the gravitational contribution.

Math Workspace anchor: h-d88b4359d454c194
-/
theorem halfSpace_rebound_unique_slowest (η D K : ℝ) (hη : 0 < η) (hD : 0 < D) (hK : 0 < K) :
    let kStar := Real.sqrt (Real.sqrt (K / (3 * D)))
    0 < kStar ∧
      (∀ k : ℝ, 0 < k → k ≠ kStar → halfSpaceReboundTime η D K k < halfSpaceReboundTime η D K kStar) ∧
      halfSpaceReboundTime η D K kStar = 3 * η * kStar / (2 * K) ∧
      2 * Real.pi / |kStar| = 2 * Real.pi / kStar ∧
      D * kStar ^ 4 = K / 3 := by
  dsimp only
  let kStar := Real.sqrt (Real.sqrt (K / (3 * D)))
  change 0 < kStar ∧
    (∀ k : ℝ, 0 < k → k ≠ kStar → halfSpaceReboundTime η D K k < halfSpaceReboundTime η D K kStar) ∧
    halfSpaceReboundTime η D K kStar = 3 * η * kStar / (2 * K) ∧
    2 * Real.pi / |kStar| = 2 * Real.pi / kStar ∧ D * kStar ^ 4 = K / 3
  have hStar : 0 < kStar := by dsimp only [kStar]; positivity
  have hStar₂ : kStar ^ 2 = Real.sqrt (K / (3 * D)) :=
    Real.sq_sqrt (Real.sqrt_nonneg _)
  have hStar₄ : kStar ^ 4 = K / (3 * D) := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hStar₂, Real.sq_sqrt (by positivity)]
  have hrestore : D * kStar ^ 4 = K / 3 := by
    rw [hStar₄]
    field_simp [hD.ne']
  have hgravity : K = 3 * (D * kStar ^ 4) := by linarith only [hrestore]
  have htime (k : ℝ) (hk : 0 < k) : halfSpaceReboundTime η D K k = 2 * η * k / (D * k ^ 4 + K) := by
    rw [halfSpaceReboundTime, halfSpaceReboundRate, inv_div, abs_of_pos hk]
  refine ⟨hStar, ?_, ?_, by rw [abs_of_pos hStar], hrestore⟩
  · intro k hk hne
    have hfactor :
        kStar * (D * k ^ 4 + K) - k * (D * kStar ^ 4 + K) =
          D * kStar * (k - kStar) ^ 2 * (k ^ 2 + 2 * k * kStar + 3 * kStar ^ 2) := by
      linear_combination (kStar - k) * hgravity
    have hsquare : 0 < (k - kStar) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hfactorpos : 0 < k ^ 2 + 2 * k * kStar + 3 * kStar ^ 2 := by positivity
    have hprod : 0 < D * kStar * (k - kStar) ^ 2 * (k ^ 2 + 2 * k * kStar + 3 * kStar ^ 2) :=
      mul_pos (mul_pos (mul_pos hD hStar) hsquare) hfactorpos
    have hcross := sub_pos.mp (hfactor.symm ▸ hprod)
    rw [htime k hk, htime kStar hStar, div_lt_div_iff₀ (by positivity) (by positivity)]
    calc
      (2 * η * k) * (D * kStar ^ 4 + K) = (2 * η) * (k * (D * kStar ^ 4 + K)) := by ring
      _ < (2 * η) * (kStar * (D * k ^ 4 + K)) := mul_lt_mul_of_pos_left hcross (by positivity)
      _ = (2 * η * kStar) * (D * k ^ 4 + K) := by ring
  · rw [htime kStar hStar, hrestore]
    field_simp [hK.ne']
    ring

end MathLibrary.MathematicalGeophysicalModels
