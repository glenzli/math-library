import Mathlib.Topology.Instances.CantorSet
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace MathLibrary.Analysis

open MeasureTheory Set
open scoped ENNReal

/-- The standard ternary Cantor set is Lebesgue null by its two affine branches. -/
theorem volume_ternaryCantorSet : volume cantorSet = 0 := by
  have hFinite : volume cantorSet ≠ ⊤ :=
    ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono cantorSet_subset_unitInterval)
  have hL : (fun x : ℝ => x / 3) '' cantorSet = (fun x : ℝ => 3 * x) ⁻¹' cantorSet := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change 3 * (x / 3) ∈ cantorSet
      rwa [show 3 * (x / 3) = x by ring]
    · intro hy
      exact ⟨3 * y, hy, by ring⟩
  have hR : (fun x : ℝ => (2 + x) / 3) '' cantorSet =
      (fun x : ℝ => 3 * x) ⁻¹' ((fun x : ℝ => x + -2) ⁻¹' cantorSet) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change 3 * ((2 + x) / 3) + -2 ∈ cantorSet
      rwa [show 3 * ((2 + x) / 3) + -2 = x by ring]
    · intro hy
      exact ⟨3 * y + -2, hy, by ring⟩
  have hLμ : volume ((fun x : ℝ => x / 3) '' cantorSet) = ENNReal.ofReal (1 / 3 : ℝ) * volume cantorSet := by
    rw [hL, Real.volume_preimage_mul_left (by norm_num : (3 : ℝ) ≠ 0)]
    norm_num
  have hRμ : volume ((fun x : ℝ => (2 + x) / 3) '' cantorSet) = ENNReal.ofReal (1 / 3 : ℝ) * volume cantorSet := by
    rw [hR, Real.volume_preimage_mul_left (by norm_num : (3 : ℝ) ≠ 0), measure_preimage_add_right]
    norm_num
  have hEstimate := measure_union_le (μ := (volume : Measure ℝ))
    ((fun x : ℝ => x / 3) '' cantorSet) ((fun x : ℝ => (2 + x) / 3) '' cantorSet)
  rw [← cantorSet_eq_union_halves, hLμ, hRμ] at hEstimate
  have hMulFinite : ENNReal.ofReal (1 / 3 : ℝ) * volume cantorSet ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFinite
  have hReal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hMulFinite, hMulFinite⟩) hEstimate
  rw [ENNReal.toReal_add hMulFinite hMulFinite] at hReal
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 3)] at hReal
  have hZero : (volume cantorSet).toReal = 0 := le_antisymm (by linarith) ENNReal.toReal_nonneg
  exact ((ENNReal.toReal_eq_zero_iff (volume cantorSet)).mp hZero).resolve_right hFinite

end MathLibrary.Analysis
