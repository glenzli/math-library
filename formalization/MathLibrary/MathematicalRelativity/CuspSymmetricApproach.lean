import MathLibrary.MathematicalRelativity.CuspFermatReduction
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The symmetric approach to the cusp itself. -/

open Filter Set
open scoped Topology

namespace MathLibrary.MathematicalRelativity

/-- cusp symmetric stationary images.
Math Workspace anchor: h-9c50e9a7e4978a62 -/
theorem cusp_symmetric_stationary_images (h : ℝ) (x : ℝ × ℝ) :
    fderiv ℝ (cuspFermat (-h ^ 2) 0) x = 0 ↔
      x = cuspImage (-h ^ 2) (-h) ∨ x = cuspImage (-h ^ 2) 0 ∨ x = cuspImage (-h ^ 2) h := by
  rw [cusp_fermat_stationary_iff]
  have hf : cuspCubic (-h ^ 2) 0 x.2 = x.2 * ((x.2 + h) * (x.2 - h)) := by
    unfold cuspCubic
    ring
  rw [hf, mul_eq_zero, mul_eq_zero, add_eq_zero_iff_eq_neg, sub_eq_zero]
  constructor
  · rintro ⟨hx, he | he | he⟩
    · exact Or.inr (Or.inl (hx.trans (congrArg _ he)))
    · exact Or.inl (hx.trans (congrArg _ he))
    · exact Or.inr (Or.inr (hx.trans (congrArg _ he)))
  · rintro (rfl | rfl | rfl)
    · exact ⟨rfl, Or.inr (Or.inl rfl)⟩
    · exact ⟨rfl, Or.inl rfl⟩
    · exact ⟨rfl, Or.inr (Or.inr rfl)⟩

/-- cusp symmetric arrival gaps.
Math Workspace anchor: h-9c50e9a7e4978a62 -/
theorem cusp_symmetric_arrival_gaps (h : ℝ) :
    cuspFermat (-h ^ 2) 0 (cuspImage (-h ^ 2) (-h)) -
        cuspFermat (-h ^ 2) 0 (cuspImage (-h ^ 2) 0) = -h ^ 4 / 4 ∧
    cuspFermat (-h ^ 2) 0 (cuspImage (-h ^ 2) h) -
        cuspFermat (-h ^ 2) 0 (cuspImage (-h ^ 2) 0) = -h ^ 4 / 4 := by
  simp only [cusp_fermat_at_image]
  unfold cuspFermatReduced
  constructor <;> ring

/-- cusp symmetric signed magnifications.
Math Workspace anchor: h-9c50e9a7e4978a62 -/
theorem cusp_symmetric_signed_magnifications (h : ℝ) :
    cuspSignedMagnification (-h ^ 2) (-h) = 1 / (2 * h ^ 2) ∧
      cuspSignedMagnification (-h ^ 2) 0 = -(1 / h ^ 2) ∧
      cuspSignedMagnification (-h ^ 2) h = 1 / (2 * h ^ 2) := by
  simp only [cusp_signed_magnification_eq _ 0, (cusp_cubic_hasDerivAt _ _ _).deriv,
    neg_sq, zero_pow two_ne_zero, mul_zero, add_zero, one_div, inv_neg]
  have hSum : -h ^ 2 + 3 * h ^ 2 = 2 * h ^ 2 := by ring
  simp [hSum]

/-- cusp fixed fold coefficient diverges.
Math Workspace anchor: h-9c50e9a7e4978a62 -/
theorem cusp_fixed_fold_coefficient_diverges :
    Tendsto (fun t : ℝ => 4 / (3 * Real.sqrt (3 * |t|))) (𝓝[≠] 0) atTop := by
  let D := fun t : ℝ => 3 * Real.sqrt (3 * |t|)
  have hC : ContinuousAt D 0 := by unfold D; fun_prop
  have h0 : D 0 = 0 := by norm_num [D]
  have hT : Tendsto D (𝓝[≠] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have h := hC.tendsto.mono_left (show 𝓝[≠] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
      simpa only [h0] using h
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change t ≠ 0 at ht
      exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (mul_pos (by norm_num) (abs_pos.mpr ht)))
  have h := (tendsto_inv_nhdsGT_zero.comp hT).const_mul_atTop (by norm_num : (0 : ℝ) < 4)
  simpa only [Function.comp_apply, D, div_eq_mul_inv] using h

end MathLibrary.MathematicalRelativity
