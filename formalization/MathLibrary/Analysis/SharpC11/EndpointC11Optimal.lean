import MathLibrary.Analysis.SharpC11.EndpointC11Interpolation
import MathLibrary.Analysis.SharpC11.EndpointSlopeOptimalConstant
import MathLibrary.Analysis.SharpC11.EndpointSlopeZeroExtension

namespace MathLibrary.Analysis

open Set
open scoped ContDiff ENat NNReal

/-- Closed-interval endpoint data admit a `C¹,¹` extension exactly at bounds
at least as large as the square-root expression for the optimal constant.

Math Workspace anchor: h-3cd4f20c249bbf05
-/
theorem endpoint_c11_iff_optimal_le {M : ℝ≥0} {ℓ a b u v : ℝ} (hℓ : 0 < ℓ) :
    (∃ F : ℝ → ℝ,
      ContDiffOn ℝ 1 F (Icc 0 ℓ) ∧ LipschitzOnWith M (derivWithin F (Icc 0 ℓ)) (Icc 0 ℓ) ∧
      F 0 = a ∧ F ℓ = b ∧ derivWithin F (Icc 0 ℓ) 0 = u ∧ derivWithin F (Icc 0 ℓ) ℓ = v) ↔
    endpointOptimalSlopeConstant ℓ (b - a - ℓ * (u + v) / 2) (v - u) ≤ (M : ℝ) := by
  by_cases hM : 0 < M
  · have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    exact (endpoint_c11_iff hℓ hM).trans (endpoint_slope_and_residual_bounds_iff_optimal_le hℓ hMR)
  · have hZero : M = 0 := le_antisymm (le_of_not_gt hM) (zero_le M)
    subst M
    constructor
    · rintro ⟨F, hSmooth, hLip, hF0, hFℓ, hD0, hDℓ⟩
      have hAffine := (exists_endpoint_c11_zero_iff_affine_data hℓ).mp
        ⟨F, hSmooth, hF0, hFℓ, hD0, hDℓ, hLip⟩
      exact ((endpointOptimalSlopeConstant_eq_zero_iff_affine_data hℓ).mpr hAffine).le
    · intro hOpt
      have hEq : endpointOptimalSlopeConstant ℓ (b - a - ℓ * (u + v) / 2) (v - u) = 0 :=
        le_antisymm hOpt (endpointOptimalSlopeConstant_nonneg ..)
      obtain ⟨F, hSmooth, hF0, hFℓ, hD0, hDℓ, hLip⟩ :=
        (exists_endpoint_c11_zero_iff_affine_data hℓ).mpr
          ((endpointOptimalSlopeConstant_eq_zero_iff_affine_data hℓ).mp hEq)
      exact ⟨F, hSmooth, hLip, hF0, hFℓ, hD0, hDℓ⟩

/-- The radical expression is the least feasible real Lipschitz bound, including
the case where the least bound is zero.

Math Workspace anchor: h-3cd4f20c249bbf05
-/
theorem isLeast_endpoint_c11_lipschitz_constant {ℓ a b u v : ℝ} (hℓ : 0 < ℓ) :
    IsLeast {K : ℝ | ∃ M : ℝ≥0, (M : ℝ) = K ∧ ∃ F : ℝ → ℝ,
      ContDiffOn ℝ 1 F (Icc 0 ℓ) ∧ LipschitzOnWith M (derivWithin F (Icc 0 ℓ)) (Icc 0 ℓ) ∧
      F 0 = a ∧ F ℓ = b ∧ derivWithin F (Icc 0 ℓ) 0 = u ∧ derivWithin F (Icc 0 ℓ) ℓ = v}
      (endpointOptimalSlopeConstant ℓ (b - a - ℓ * (u + v) / 2) (v - u)) := by
  let M : ℝ≥0 :=
    ⟨endpointOptimalSlopeConstant ℓ (b - a - ℓ * (u + v) / 2) (v - u),
      endpointOptimalSlopeConstant_nonneg ..⟩
  refine ⟨⟨M, rfl, (endpoint_c11_iff_optimal_le (M := M) hℓ).mpr le_rfl⟩, ?_⟩
  rintro _ ⟨K, rfl, hK⟩
  exact (endpoint_c11_iff_optimal_le hℓ).mp hK

/-- Any bound at least the optimal constant admits a global `C¹` interpolant
with that bound on its actual derivative.

Math Workspace anchor: h-3cd4f20c249bbf05
-/
theorem exists_endpoint_c11_global_of_optimal_le {M : ℝ≥0} {ℓ a b u v : ℝ} (hℓ : 0 < ℓ)
    (hOpt : endpointOptimalSlopeConstant ℓ (b - a - ℓ * (u + v) / 2) (v - u) ≤ (M : ℝ)) :
    ∃ F : ℝ → ℝ, ContDiff ℝ 1 F ∧ LipschitzWith M (deriv F) ∧
      F 0 = a ∧ F ℓ = b ∧ deriv F 0 = u ∧ deriv F ℓ = v := by
  by_cases hM : 0 < M
  · have hMR : 0 < (M : ℝ) := by exact_mod_cast hM
    obtain ⟨hSlope, hResidual⟩ :=
      (endpoint_slope_and_residual_bounds_iff_optimal_le hℓ hMR).mpr hOpt
    exact exists_endpoint_c11_of_bounds_global hM hSlope hResidual
  · have hZero : M = 0 := le_antisymm (le_of_not_gt hM) (zero_le M)
    subst M
    have hK : endpointOptimalSlopeConstant ℓ (b - a - ℓ * (u + v) / 2) (v - u) = 0 :=
      le_antisymm hOpt (endpointOptimalSlopeConstant_nonneg ..)
    have hAffine := (endpointOptimalSlopeConstant_eq_zero_iff_affine_data hℓ).mp hK
    obtain ⟨F, hSmooth, hF0, hFℓ, hD0, hDℓ, hLip⟩ := exists_affine_endpoint_extension hAffine
    exact ⟨F, hSmooth.of_le (WithTop.coe_le_coe.mpr le_top),
      hLip, hF0, hFℓ, hD0.deriv, hDℓ.deriv⟩

end MathLibrary.Analysis
