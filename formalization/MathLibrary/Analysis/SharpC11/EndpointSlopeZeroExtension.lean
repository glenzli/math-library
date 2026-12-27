import MathLibrary.Analysis.SharpC11.EndpointSlopeOptimalConstant
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Lipschitz

namespace MathLibrary.Analysis

open Set MeasureTheory intervalIntegral
open scoped ContDiff

/-- Affine endpoint data admit a smooth global extension with constant derivative. -/
theorem exists_affine_endpoint_extension {ℓ a b u v : ℝ}
    (hAffine : u = v ∧ b - a = ℓ * u) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ F 0 = a ∧ F ℓ = b ∧
      HasDerivAt F u 0 ∧ HasDerivAt F v ℓ ∧ LipschitzWith 0 (deriv F) := by
  let F (t : ℝ) := a + u * t
  have hSmooth : ContDiff ℝ ∞ F := contDiff_const.add (contDiff_const.mul contDiff_id)
  have hDerivative (t : ℝ) : HasDerivAt F u t := by
    simpa only [id_eq, mul_one] using (((hasDerivAt_id t).const_mul u).const_add a)
  refine ⟨F, hSmooth, by simp [F], ?_, hDerivative 0, ?_, ?_⟩
  · dsimp only [F]
    linarith only [hAffine.2]
  · rw [← hAffine.1]
    exact hDerivative ℓ
  · refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
    rw [(hDerivative x).deriv, (hDerivative y).deriv, dist_self, NNReal.coe_zero, zero_mul]

/-- A zero Lipschitz bound on the true derivative within the closed interval
forces the slope and height data of an affine function. -/
theorem endpoint_affine_data_of_lipschitzOnWith_zero {ℓ a b u v : ℝ} {F : ℝ → ℝ}
    (hℓ : 0 < ℓ) (hSmooth : ContDiffOn ℝ 1 F (Icc 0 ℓ)) (hValueLeft : F 0 = a)
    (hValueRight : F ℓ = b) (hSlopeLeft : derivWithin F (Icc 0 ℓ) 0 = u)
    (hSlopeRight : derivWithin F (Icc 0 ℓ) ℓ = v)
    (hLipschitz : LipschitzOnWith 0 (derivWithin F (Icc 0 ℓ)) (Icc 0 ℓ)) :
    u = v ∧ b - a = ℓ * u := by
  have hLeft : (0 : ℝ) ∈ Icc 0 ℓ := left_mem_Icc.mpr hℓ.le
  have hRight : ℓ ∈ Icc 0 ℓ := right_mem_Icc.mpr hℓ.le
  have hSlope (t : ℝ) (ht : t ∈ Icc 0 ℓ) : derivWithin F (Icc 0 ℓ) t = u := by
    have hDistance := hLipschitz.dist_le_mul t ht 0 hLeft
    rw [NNReal.coe_zero, zero_mul] at hDistance
    exact (dist_eq_zero.mp (le_antisymm hDistance dist_nonneg)).trans hSlopeLeft
  have hDiff := hSmooth.differentiableOn one_ne_zero
  have hInterior (t : ℝ) (ht : t ∈ Ioo 0 ℓ) : HasDerivAt F u t := by
    have hClosed : t ∈ Icc 0 ℓ := Ioo_subset_Icc_self ht
    rw [← hSlope t hClosed]
    exact (hDiff t hClosed).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hIntegral := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hℓ.le
    hSmooth.continuousOn hInterior intervalIntegrable_const
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, hValueRight, hValueLeft] at hIntegral
  exact ⟨(hSlope ℓ hRight).symm.trans hSlopeRight, hIntegral.symm⟩

/-- The zero-Lipschitz endpoint problem on the closed interval is feasible
exactly for affine endpoint data. -/
theorem exists_endpoint_c11_zero_iff_affine_data {ℓ a b u v : ℝ} (hℓ : 0 < ℓ) :
    (∃ F : ℝ → ℝ, ContDiffOn ℝ 1 F (Icc 0 ℓ) ∧ F 0 = a ∧ F ℓ = b ∧
      derivWithin F (Icc 0 ℓ) 0 = u ∧ derivWithin F (Icc 0 ℓ) ℓ = v ∧
      LipschitzOnWith 0 (derivWithin F (Icc 0 ℓ)) (Icc 0 ℓ)) ↔
    u = v ∧ b - a = ℓ * u := by
  constructor
  · rintro ⟨F, hSmooth, hValueLeft, hValueRight, hSlopeLeft, hSlopeRight, hLipschitz⟩
    exact endpoint_affine_data_of_lipschitzOnWith_zero hℓ hSmooth hValueLeft hValueRight
      hSlopeLeft hSlopeRight hLipschitz
  · intro hAffine
    obtain ⟨F, hSmooth, hValueLeft, hValueRight, hSlopeLeft, hSlopeRight, hLipschitz⟩ :=
      exists_affine_endpoint_extension hAffine
    have hOne : ContDiff ℝ 1 F := (contDiff_infty.mp hSmooth) 1
    have hWithin (t : ℝ) (ht : t ∈ Icc 0 ℓ) : derivWithin F (Icc 0 ℓ) t = deriv F t :=
      (hOne.differentiable one_ne_zero t).derivWithin (uniqueDiffOn_Icc hℓ t ht)
    refine ⟨F, hOne.contDiffOn, hValueLeft, hValueRight,
      (hWithin 0 (left_mem_Icc.mpr hℓ.le)).trans hSlopeLeft.deriv,
      (hWithin ℓ (right_mem_Icc.mpr hℓ.le)).trans hSlopeRight.deriv, ?_⟩
    refine LipschitzOnWith.of_dist_le_mul (fun x hx y hy => ?_)
    rw [hWithin x hx, hWithin y hy]
    exact hLipschitz.dist_le_mul x y

end MathLibrary.Analysis
