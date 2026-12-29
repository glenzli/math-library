import MathLibrary.GeometricMeasureTheory.ShortNormalTubeVolume.ShortNormalTubeKernel
import MathLibrary.GeometricMeasureTheory.ShortNormalTubeVolume.ShortNormalEmbeddedCurvatureCoefficients
import MathLibrary.GeometricMeasureTheory.ShortNormalTubeVolume.ShortNormalFiniteArea
import MathLibrary.GeometricMeasureTheory.ShortNormalTubeVolume.ShortNormalPolynomialMeasure
import MathLibrary.GeometricMeasureTheory.ShortNormalCoordinates.ShortNormalCoordinates
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # The curvature polynomial for the actual short normal tube -/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

local notation "V[" m "]" => EuclideanSpace ℝ (Fin m)

variable {m : ℕ} {M : Set V[m + 1]} {ν : M → V[m + 1]}

/-- The integral of the indicated curvature coefficient over the actual
hypersurface with its normalized Hausdorff area. -/
def shortNormalCurvatureIntegral
    (A : M → (V[m + 1] →L[ℝ] V[m + 1])) (j : ℕ) : ℝ :=
  ∫ x, (shortNormalCurvaturePolynomial (A x)).coeff j
    ∂(normalizedHausdorffMeasure m : Measure M)

private theorem univ_prod_symmetric_Ioo (M : Set V[m + 1]) (ε : ℝ) :
    (univ : Set M) ×ˢ Ioo (-ε) ε = {z : M × ℝ | |z.2| < ε} := by
  ext z
  simp [abs_lt]

/-- The exact polynomial volume of the actual metric tube of a compact
embedded C² hypersurface, together with the two oriented one-sided volumes.
Its coefficients agree with the elementary symmetric functions of the
genuine chart shape operator at every point.

Math Workspace anchor: h-79d2510927888b43
-/
theorem exists_short_normal_tube_volume_formulas (hM : IsCompact M)
    (charts : ∀ x : M, Nonempty (ShortNormalEmbeddedChart m M ν x))
    (hν : Continuous ν) (hunit : ∀ x, ‖ν x‖ = 1) :
    ∃ A : M → (V[m + 1] →L[ℝ] V[m + 1]), Continuous A ∧ ShortNormalRepresentsShape ν A ∧
      (∀ (x : M) (c : ShortNormalEmbeddedChart m M ν x) (j : ℕ), j ≤ m →
        (shortNormalCurvaturePolynomial (A x)).coeff j = tubeCurvatureSigma (c.shape hν hunit) j) ∧
      ∃ δ : ℝ, 0 < δ ∧
        (∀ (x : M) (c : ShortNormalEmbeddedChart m M ν x) (i : Fin m) (t : ℝ), |t| < δ →
          0 < 1 + t * (c.shape_symmetric hν hunit).eigenvalues (c.tangent_finrank hν hunit) i) ∧
        ∀ ε : ℝ, 0 < ε → ε < δ →
          (volume (shortNormalMetricTube M ε)).toReal =
            (∑ j ∈ (Finset.range (m + 1)).filter Even,
              (2 * ε ^ (j + 1) / ((j : ℝ) + 1)) * shortNormalCurvatureIntegral A j) ∧
          (volume (shortNormalMap ν '' (univ ×ˢ Ioo 0 ε))).toReal =
            (∑ j ∈ Finset.range (m + 1),
              (ε ^ (j + 1) / ((j : ℝ) + 1)) * shortNormalCurvatureIntegral A j) ∧
          (volume (shortNormalMap ν '' (univ ×ˢ Ioo (-ε) 0))).toReal =
            ∑ j ∈ Finset.range (m + 1),
              ((-1 : ℝ) ^ j * ε ^ (j + 1) / ((j : ℝ) + 1)) * shortNormalCurvatureIntegral A j := by
  obtain ⟨A, hAcont, hA⟩ := exists_short_normal_shape_field charts hν hunit
  obtain ⟨ρ, hρ, hκ⟩ := exists_short_normal_positive_principal_factors hM hν hunit hAcont hA
  obtain ⟨r, hr, hbij, -⟩ := exists_short_normal_coordinates hM charts hν hunit
  let δ := min r ρ
  have hδ : 0 < δ := lt_min hr hρ
  have hδr : δ ≤ r := min_le_left _ _
  have hδρ : δ ≤ ρ := min_le_right _ _
  have hco (x : M) (c : ShortNormalEmbeddedChart m M ν x) (j : ℕ) (hj : j ≤ m) :
      (shortNormalCurvaturePolynomial (A x)).coeff j =
        tubeCurvatureSigma (c.shape hν hunit) j := by
    obtain ⟨e, he⟩ := c.exists_augmentation hunit
    rw [hA x c e he]
    exact short_normal_chart_ambient_curvaturePolynomial_coeff c hν hunit e he hj
  have hk (x : M) (c : ShortNormalEmbeddedChart m M ν x) (i : Fin m) (t : ℝ) (ht : |t| < δ) :
      0 < 1 + t * (c.shape_symmetric hν hunit).eigenvalues (c.tangent_finrank hν hunit) i :=
    hκ x c i t (ht.trans_le hδρ)
  refine ⟨A, hAcont, hA, hco, δ, hδ, hk, ?_⟩
  let μ : Measure M := normalizedHausdorffMeasure m
  let a (x : M) (j : ℕ) := (shortNormalCurvaturePolynomial (A x)).coeff j
  have hInt (j : ℕ) : Integrable (fun x => a x j) μ := by
    letI : CompactSpace M := isCompact_iff_compactSpace.mp hM
    letI : IsFiniteMeasure μ := ⟨short_normal_finite_area hM charts⟩
    have hcont : Continuous (fun x => a x j) :=
      (continuous_shortNormalCurvaturePolynomial_coeff (m + 1) j).comp hAcont
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsum (x : M) (t : ℝ) :
      (shortNormalCurvaturePolynomial (A x)).eval t = ∑ j ∈ Finset.range (m + 1), a x j * t ^ j := by
    obtain ⟨c⟩ := charts x
    obtain ⟨e, he⟩ := c.exists_augmentation hunit
    simpa only [a, hA x c e he] using
      short_normal_chart_ambient_curvaturePolynomial_eval_coeff_sum c hν hunit e he t
  have hpos (x : M) (t : ℝ) (ht : |t| < δ) :
      0 < (shortNormalCurvaturePolynomial (A x)).eval t := by
    obtain ⟨c⟩ := charts x
    obtain ⟨e, he⟩ := c.exists_augmentation hunit
    rw [eval_shortNormalCurvaturePolynomial, hA x c e he,
      short_normal_chart_ambient_det_eq_tangent c e he (c.shape_compatible hν hunit),
      det_short_normal_shape_eq_prod (c.shape_symmetric hν hunit) (c.tangent_finrank hν hunit)]
    exact Finset.prod_pos fun i _ => hk x c i t ht
  have hvolume {I : Set ℝ} (hI : MeasurableSet I) (hIδ : ∀ t ∈ I, |t| < δ) :
      (volume (shortNormalMap ν '' (univ ×ˢ I))).toReal =
        (∫⁻ x, (∫⁻ t in I, ENNReal.ofReal (∑ j ∈ Finset.range (m + 1), a x j * t ^ j)) ∂μ).toReal := by
    have hinj : InjOn (shortNormalMap ν) (univ ×ˢ I) :=
      hbij.injOn.mono fun z hz => (hIδ z.2 hz.2).trans_le hδr
    rw [(short_normal_volume_with_shape_field hM charts hν hunit hAcont hA hI hinj).2]
    congr 1
    apply lintegral_congr
    intro x
    apply setLIntegral_congr_fun hI
    intro t ht
    change ENNReal.ofReal |LinearMap.det (LinearMap.id + t • (A x).toLinearMap)| = _
    rw [← eval_shortNormalCurvaturePolynomial,
      abs_of_pos (hpos x t (hIδ t ht)), hsum]
  intro ε hε hεδ
  have hI (t : ℝ) (ht : t ∈ Ioo (-ε) ε) : |t| < δ :=
    (abs_lt.mpr ht).trans hεδ
  have hP (t : ℝ) (ht : t ∈ Ioo 0 ε) : |t| < δ :=
    hI t ⟨(neg_lt_zero.mpr hε).trans ht.1, ht.2⟩
  have hN (t : ℝ) (ht : t ∈ Ioo (-ε) 0) : |t| < δ :=
    hI t ⟨ht.1, ht.2.trans hε⟩
  have hnn {I : Set ℝ} (hIδ : ∀ t ∈ I, |t| < δ) :
      ∀ᵐ x ∂μ, ∀ t ∈ I, 0 ≤ ∑ j ∈ Finset.range (m + 1), a x j * t ^ j :=
    Eventually.of_forall fun x t ht => hsum x t ▸ (hpos x t (hIδ t ht)).le
  have hInjε : InjOn (shortNormalMap ν) {z : M × ℝ | |z.2| < ε} :=
    hbij.injOn.mono fun _ hz => hz.trans (hεδ.trans_le hδr)
  have hImage :
      shortNormalMap ν '' (univ ×ˢ Ioo (-ε) ε) = shortNormalMetricTube M ε := by
    rw [univ_prod_symmetric_Ioo M ε]
    exact (short_normal_band_metric hM charts hunit hInjε).1.image_eq
  refine ⟨?_, ?_, ?_⟩
  · rw [← hImage, hvolume measurableSet_Ioo hI]
    exact short_normal_double_lintegral_symmetric μ a hε (fun j _ => hInt j) (hnn hI)
  · rw [hvolume measurableSet_Ioo hP]
    exact short_normal_double_lintegral_positive μ a hε (fun j _ => hInt j) (hnn hP)
  · rw [hvolume measurableSet_Ioo hN]
    exact short_normal_double_lintegral_negative μ a hε (fun j _ => hInt j) (hnn hN)

end MathLibrary.GeometricMeasureTheory
