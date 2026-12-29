import MathLibrary.GeometricMeasureTheory.AtomicFlatUnitSegment.RealNormalCurrentMeasures

/-! # The scaled flat norm on actual real-line currents -/

open Filter MeasureTheory Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

/-- A real-line flat decomposition uses a compact finite-mass zero current
and an arbitrary compact normal one current. -/
structure RealLineFlatDecomposition (T : RealLineCurrent) where
  residual : RealLineCurrent
  filling : RealLineCurrent
  residual_finite : IsCompactFiniteRealLineCurrent residual
  filling_normal : IsCompactNormalRealLineCurrent filling
  eq_decomposition : T = residual + realLineCurrentBoundary filling

/-- The infimum ranges over all genuine normal real-line fillings. -/
noncomputable def realScaledFlatNorm (scale : ℝ) (T : RealLineCurrent) : ℝ≥0∞ :=
  ⨅ d : RealLineFlatDecomposition T,
    realLineCurrentMass d.residual + ENNReal.ofReal scale * realLineCurrentMass d.filling

theorem real_scaled_flat_norm_le_of_decomposition {scale : ℝ} {T : RealLineCurrent}
    (d : RealLineFlatDecomposition T) :
    realScaledFlatNorm scale T ≤
      realLineCurrentMass d.residual + ENNReal.ofReal scale * realLineCurrentMass d.filling :=
  iInf_le _ d

/-- The test lower bound applies to every admissible flat decomposition,
including fillings which are not built from line segments. -/
theorem ofReal_abs_real_current_apply_le_scaled_flat_norm {scale : ℝ} (hscale : 0 < scale)
    (T : RealLineCurrent) (φ : RealLineCurrentTest) (hφ : ∀ x, |φ x| ≤ 1)
    (hDeriv : ∀ x, |deriv (φ : ℝ → ℝ) x| ≤ scale) :
    ENNReal.ofReal |T φ| ≤ realScaledFlatNorm scale T := by
  let ψ : RealLineCurrentTest := scale⁻¹ • realLineTestDeriv φ
  have hΨ (x : ℝ) : |ψ x| ≤ 1 := by
    change |scale⁻¹ * realLineTestDeriv φ x| ≤ 1
    rw [abs_mul, realLineTestDeriv_apply,
      abs_of_nonneg (inv_nonneg.mpr hscale.le)]
    exact (mul_le_mul_of_nonneg_left (hDeriv x) (inv_nonneg.mpr hscale.le)).trans_eq
      (inv_mul_cancel₀ hscale.ne')
  refine le_iInf fun d => ?_
  have hBoundary : realLineCurrentBoundary d.filling φ = scale * d.filling ψ := by
    change d.filling (realLineTestDeriv φ) = scale * d.filling (scale⁻¹ • realLineTestDeriv φ)
    rw [map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hscale.ne', one_mul]
  have hAction : T φ = d.residual φ + scale * d.filling ψ := by
    calc
      _ = (d.residual + realLineCurrentBoundary d.filling) φ :=
        congrArg (fun C : RealLineCurrent => C φ) d.eq_decomposition
      _ = _ := by rw [ContinuousLinearMap.add_apply, hBoundary]
  calc
    _ ≤ ENNReal.ofReal (|d.residual φ| + scale * |d.filling ψ|) := by
      apply ENNReal.ofReal_le_ofReal
      rw [hAction]
      simpa only [abs_mul, abs_of_pos hscale] using abs_add_le (d.residual φ) (scale * d.filling ψ)
    _ = ENNReal.ofReal |d.residual φ| + ENNReal.ofReal scale * ENNReal.ofReal |d.filling ψ| := by
      rw [ENNReal.ofReal_add (abs_nonneg _) (mul_nonneg hscale.le (abs_nonneg _)),
        ENNReal.ofReal_mul hscale.le]
    _ ≤ _ := add_le_add (realLineCurrent_test_le_mass d.residual φ hφ)
      (mul_le_mul_right (realLineCurrent_test_le_mass d.filling ψ hΨ) _)

/-- Passing to the supremum of smooth tests yields a lower bound even when
the limiting test is not smooth or does not have compact support. -/
theorem ofReal_le_real_scaled_flat_norm_of_approximating_tests {scale v : ℝ}
    (hscale : 0 < scale) (T : RealLineCurrent)
    (hTests : ∀ ε > (0 : ℝ), ∃ φ : RealLineCurrentTest,
      (∀ x, |φ x| ≤ 1) ∧ (∀ x, |deriv (φ : ℝ → ℝ) x| ≤ scale) ∧ v - ε ≤ T φ) :
    ENNReal.ofReal v ≤ realScaledFlatNorm scale T := by
  refine le_iInf fun d => ?_
  let c := realLineCurrentMass d.residual + ENNReal.ofReal scale * realLineCurrentMass d.filling
  have hc : c ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨d.residual_finite.2,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top d.filling_normal.1.2⟩
  apply (ENNReal.ofReal_le_iff_le_toReal hc).2
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨φ, hφ, hDeriv, hGap⟩ := hTests ε hε
  have h := (ENNReal.ofReal_le_ofReal (hGap.trans (le_abs_self _))).trans
    ((ofReal_abs_real_current_apply_le_scaled_flat_norm hscale T φ hφ hDeriv).trans
      (real_scaled_flat_norm_le_of_decomposition d))
  have hApprox := (ENNReal.ofReal_le_iff_le_toReal hc).1 h
  linarith

end MathLibrary.GeometricMeasureTheory
