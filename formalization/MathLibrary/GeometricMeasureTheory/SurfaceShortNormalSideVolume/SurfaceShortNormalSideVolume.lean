import MathLibrary.GeometricMeasureTheory.SurfaceShortNormalSideVolume.ShortNormalSideOrientation
import MathLibrary.GeometricMeasureTheory.ShortNormalTubeVolume.ShortNormalTubeVolume

/-! # The signed tube volumes of an embedded surface in three dimensions -/

open MeasureTheory Set

namespace MathLibrary.GeometricMeasureTheory

/-- The actual symmetric coefficients of a shape operator on a
two-dimensional tangent space are `1`, the sum, and the product of its two
principal curvatures. -/
theorem short_normal_surface_shape_sigmas {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {S : V →ₗ[ℝ] V}
    (hS : S.IsSymmetric) (hm : Module.finrank ℝ V = 2) :
    let κ := hS.eigenvalues hm
    tubeCurvatureSigma S 0 = 1 ∧
      tubeCurvatureSigma S 1 = κ 0 + κ 1 ∧ tubeCurvatureSigma S 2 = κ 0 * κ 1 := by
  let κ := hS.eigenvalues hm
  have hUniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by
    ext i
    fin_cases i <;> decide
  have hVal : ({0, 1} : Finset (Fin 2)).val = (0 ::ₘ {1} : Multiset (Fin 2)) := by decide
  have hMap : Finset.univ.val.map κ = κ 0 ::ₘ {κ 1} := by
    rw [hUniv, hVal, Multiset.map_cons, Multiset.map_singleton]
  change tubeCurvatureSigma S 0 = 1 ∧
    tubeCurvatureSigma S 1 = κ 0 + κ 1 ∧ tubeCurvatureSigma S 2 = κ 0 * κ 1
  simp only [tube_curvature_sigma_eq_principal_curvatures hS hm]
  change (Finset.univ.val.map κ).esymm 0 = 1 ∧
    (Finset.univ.val.map κ).esymm 1 = κ 0 + κ 1 ∧ (Finset.univ.val.map κ).esymm 2 = κ 0 * κ 1
  rw [hMap, Multiset.esymm_pair_one, Multiset.esymm_pair_two]
  simp [Multiset.esymm]

local notation "Space" => EuclideanSpace ℝ (Fin 3)

/-- The two true one-sided tube volumes use the same normalized surface
area and integrated curvature fields. Reversing the unit normal exchanges
the two volumes and negates the sum of the curvatures.

Math Workspace anchor: h-647df39624d3bc33
-/
theorem exists_surface_short_normal_side_volume_formulas {M : Set Space} {ν : M → Space}
    (hM : IsCompact M) (charts : ∀ x : M, Nonempty (ShortNormalEmbeddedChart 2 M ν x))
    (hν : Continuous ν) (hunit : ∀ x, ‖ν x‖ = 1) :
    ∃ H K : M → ℝ, Continuous H ∧ Continuous K ∧
      (∀ (x : M) (c : ShortNormalEmbeddedChart 2 M ν x),
        let κ := (c.shape_symmetric hν hunit).eigenvalues (c.tangent_finrank hν hunit)
        let hneg : ∀ y, ‖(-ν) y‖ = 1 := fun y => by
          simpa only [Pi.neg_apply, norm_neg] using hunit y
        let κneg := (c.reverseNormal.shape_symmetric hν.neg hneg).eigenvalues
          (c.reverseNormal.tangent_finrank hν.neg hneg)
        H x = κ 0 + κ 1 ∧ K x = κ 0 * κ 1 ∧
          -H x = κneg 0 + κneg 1 ∧ K x = κneg 0 * κneg 1) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
        let μ : Measure M := normalizedHausdorffMeasure 2
        let area := μ.real univ
        let hIntegral := ∫ x, H x ∂μ
        let kIntegral := ∫ x, K x ∂μ
        (volume (shortNormalMap ν '' (univ ×ˢ Ioo 0 ε))).toReal =
          area * ε + ε ^ 2 / 2 * hIntegral + ε ^ 3 / 3 * kIntegral ∧
        (volume (shortNormalMap ν '' (univ ×ˢ Ioo (-ε) 0))).toReal =
          area * ε - ε ^ 2 / 2 * hIntegral + ε ^ 3 / 3 * kIntegral ∧
        (volume (shortNormalMap (-ν) '' (univ ×ˢ Ioo 0 ε))).toReal =
          area * ε - ε ^ 2 / 2 * hIntegral + ε ^ 3 / 3 * kIntegral ∧
        (volume (shortNormalMap (-ν) '' (univ ×ˢ Ioo (-ε) 0))).toReal =
          area * ε + ε ^ 2 / 2 * hIntegral + ε ^ 3 / 3 * kIntegral := by
  obtain ⟨A, hAcont, _, hCoefficients, δ, hδ, _, hVolumes⟩ :=
    exists_short_normal_tube_volume_formulas hM charts hν hunit
  let H (x : M) := (shortNormalCurvaturePolynomial (A x)).coeff 1
  let K (x : M) := (shortNormalCurvaturePolynomial (A x)).coeff 2
  let μ : Measure M := normalizedHausdorffMeasure 2
  have hZero (x : M) : (shortNormalCurvaturePolynomial (A x)).coeff 0 = 1 := by
    obtain ⟨c⟩ := charts x
    rw [hCoefficients x c 0 (by decide)]
    exact (short_normal_surface_shape_sigmas (c.shape_symmetric hν hunit)
      (c.tangent_finrank hν hunit)).1
  have hArea : shortNormalCurvatureIntegral A 0 = μ.real univ := by
    change (∫ x, (shortNormalCurvaturePolynomial (A x)).coeff 0 ∂μ) = μ.real univ
    simp only [hZero, integral_const, smul_eq_mul, mul_one]
  have hH : shortNormalCurvatureIntegral A 1 = ∫ x, H x ∂μ := rfl
  have hK : shortNormalCurvatureIntegral A 2 = ∫ x, K x ∂μ := rfl
  refine ⟨H, K, (continuous_shortNormalCurvaturePolynomial_coeff 3 1).comp hAcont,
    (continuous_shortNormalCurvaturePolynomial_coeff 3 2).comp hAcont, ?_, δ, hδ, ?_⟩
  · intro x c
    have hS := short_normal_surface_shape_sigmas (c.shape_symmetric hν hunit)
      (c.tangent_finrank hν hunit)
    let hneg (y : M) : ‖(-ν) y‖ = 1 := by
      simpa only [Pi.neg_apply, norm_neg] using hunit y
    have hSneg := short_normal_surface_shape_sigmas (c.reverseNormal.shape_symmetric hν.neg hneg)
      (c.reverseNormal.tangent_finrank hν.neg hneg)
    refine ⟨(hCoefficients x c 1 (by decide)).trans hS.2.1,
      (hCoefficients x c 2 (by decide)).trans hS.2.2, ?_, ?_⟩
    · simpa only [H, hCoefficients x c 1 (by decide), pow_one, neg_one_mul] using
        (c.reverseNormal_sigma hν hunit 1).symm.trans hSneg.2.1
    · have h := (c.reverseNormal_sigma hν hunit 2).symm.trans hSneg.2.2
      norm_num [K, hCoefficients x c 2 (by decide)] at h ⊢
      exact h
  · intro ε hε hεδ
    obtain ⟨_, hPos, hNeg⟩ := hVolumes ε hε hεδ
    have hPositive : (volume (shortNormalMap ν '' (univ ×ˢ Ioo 0 ε))).toReal =
        μ.real univ * ε + ε ^ 2 / 2 * (∫ x, H x ∂μ) + ε ^ 3 / 3 * (∫ x, K x ∂μ) := by
      rw [hPos]
      norm_num [Finset.sum_range_succ, hArea, hH, hK]
      ring
    have hNegative : (volume (shortNormalMap ν '' (univ ×ˢ Ioo (-ε) 0))).toReal =
        μ.real univ * ε - ε ^ 2 / 2 * (∫ x, H x ∂μ) + ε ^ 3 / 3 * (∫ x, K x ∂μ) := by
      rw [hNeg]
      norm_num [Finset.sum_range_succ, hArea, hH, hK]
      ring
    exact ⟨hPositive, hNegative,
      (congrArg (fun s : Set Space => (volume s).toReal)
        (short_normal_positive_image_neg_eq_negative_image ν ε)).trans hNegative,
      (congrArg (fun s : Set Space => (volume s).toReal)
        (short_normal_negative_image_neg_eq_positive_image ν ε)).trans hPositive⟩

end MathLibrary.GeometricMeasureTheory
