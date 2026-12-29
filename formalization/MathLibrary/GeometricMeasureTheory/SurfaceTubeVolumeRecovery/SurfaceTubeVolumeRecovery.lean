import MathLibrary.GeometricMeasureTheory.SurfaceShortNormalSideVolume.SurfaceShortNormalSideVolume

/-! # Recovering surface area and integrated Gauss curvature from two tube volumes -/

open MeasureTheory Metric Set

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

local notation "Space" => EuclideanSpace ℝ (Fin 3)

/-- The real three-dimensional Lebesgue volume of the actual open metric tube. -/
def surfaceShortTubeVolume (M : Set Space) (r : ℝ) : ℝ :=
  (volume (shortNormalMetricTube M r)).toReal

private theorem surface_area_subtype_univ (M : Set Space) :
    (normalizedHausdorffMeasure 2 : Measure M).real univ =
      (normalizedHausdorffMeasure 2 : Measure Space).real M := by
  have hIso : Isometry (Subtype.val : M → Space) := isometry_subtype_coe
  have h : (normalizedHausdorffMeasure 2 : Measure Space) ((Subtype.val : M → Space) '' univ) =
      (normalizedHausdorffMeasure 2 : Measure M) univ := by
    simp only [normalizedHausdorffMeasure, Measure.smul_apply,
      hIso.hausdorffMeasure_image (Or.inl (by norm_num : 0 ≤ ((2 : ℕ) : ℝ)))]
  rw [image_univ, Subtype.range_coe_subtype] at h
  exact congrArg ENNReal.toReal h.symm

/-- The area and the curvature integral are determined by the cubic tube
volume law at two distinct positive radii. -/
theorem surface_tube_volume_recovery_of_two_measurements {M : Set Space}
    (K : M → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hV : ∀ r ∈ ({ε, 2 * ε} : Set ℝ),
      surfaceShortTubeVolume M r =
        2 * r * (normalizedHausdorffMeasure 2 : Measure Space).real M +
          (2 * r ^ 3 / 3) * (∫ x, K x ∂(normalizedHausdorffMeasure 2 : Measure M))) :
    (normalizedHausdorffMeasure 2 : Measure Space).real M =
      (8 * surfaceShortTubeVolume M ε - surfaceShortTubeVolume M (2 * ε)) / (12 * ε) ∧
    (∫ x, K x ∂(normalizedHausdorffMeasure 2 : Measure M)) =
      (surfaceShortTubeVolume M (2 * ε) - 2 * surfaceShortTubeVolume M ε) / (4 * ε ^ 3) := by
  have h₁ := hV ε (mem_insert _ _)
  have h₂ := hV (2 * ε) (mem_insert_of_mem _ (mem_singleton _))
  constructor
  · apply (eq_div_iff (by positivity : 12 * ε ≠ 0)).mpr
    rw [h₁, h₂]
    ring
  · apply (eq_div_iff (by positivity : 4 * ε ^ 3 ≠ 0)).mpr
    rw [h₁, h₂]
    ring

/-- In the actual short metric tube range, the two real Lebesgue volumes
recover the ambient normalized Hausdorff area and the integral of the
chartwise product of principal curvatures. -/
theorem exists_surface_short_normal_volume_recovery {M : Set Space} {ν : M → Space}
    (hM : IsCompact M) (charts : ∀ x : M, Nonempty (ShortNormalEmbeddedChart 2 M ν x))
    (hν : Continuous ν) (hunit : ∀ x, ‖ν x‖ = 1) :
    ∃ K : M → ℝ, Continuous K ∧
      Integrable K (normalizedHausdorffMeasure 2 : Measure M) ∧
      (∀ (x : M) (c : ShortNormalEmbeddedChart 2 M ν x),
        let κ := (c.shape_symmetric hν hunit).eigenvalues (c.tangent_finrank hν hunit)
        K x = κ 0 * κ 1) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → 2 * ε < δ →
        (normalizedHausdorffMeasure 2 : Measure Space).real M =
          (8 * surfaceShortTubeVolume M ε - surfaceShortTubeVolume M (2 * ε)) / (12 * ε) ∧
        (∫ x, K x ∂(normalizedHausdorffMeasure 2 : Measure M)) =
          (surfaceShortTubeVolume M (2 * ε) - 2 * surfaceShortTubeVolume M ε) / (4 * ε ^ 3) := by
  obtain ⟨A, hAcont, _, hCoefficients, δ, hδ, _, hTube⟩ :=
    exists_short_normal_tube_volume_formulas hM charts hν hunit
  let K (x : M) := (shortNormalCurvaturePolynomial (A x)).coeff 2
  have hKcont : Continuous K :=
    (continuous_shortNormalCurvaturePolynomial_coeff 3 2).comp hAcont
  have hKint : Integrable K (normalizedHausdorffMeasure 2 : Measure M) := by
    letI : CompactSpace M := isCompact_iff_compactSpace.mp hM
    letI : IsFiniteMeasure (normalizedHausdorffMeasure 2 : Measure M) :=
      ⟨short_normal_finite_area hM charts⟩
    exact hKcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace K)
  have hZero (x : M) : (shortNormalCurvaturePolynomial (A x)).coeff 0 = 1 := by
    obtain ⟨c⟩ := charts x
    rw [hCoefficients x c 0 (by decide)]
    exact (short_normal_surface_shape_sigmas (c.shape_symmetric hν hunit)
      (c.tangent_finrank hν hunit)).1
  have hArea : shortNormalCurvatureIntegral A 0 =
      (normalizedHausdorffMeasure 2 : Measure Space).real M := by
    rw [← surface_area_subtype_univ]
    change (∫ x, (shortNormalCurvaturePolynomial (A x)).coeff 0
      ∂(normalizedHausdorffMeasure 2 : Measure M)) = _
    simp only [hZero, integral_const, smul_eq_mul, mul_one]
  have hK : shortNormalCurvatureIntegral A 2 =
      ∫ x, K x ∂(normalizedHausdorffMeasure 2 : Measure M) := rfl
  have hEven : ((Finset.range (2 + 1)).filter Even) = ({0, 2} : Finset ℕ) := by decide
  have hVolume (r : ℝ) (hr : 0 < r) (hrδ : r < δ) :
      surfaceShortTubeVolume M r =
        2 * r * (normalizedHausdorffMeasure 2 : Measure Space).real M +
          (2 * r ^ 3 / 3) * (∫ x, K x ∂(normalizedHausdorffMeasure 2 : Measure M)) := by
    rw [surfaceShortTubeVolume, (hTube r hr hrδ).1, hEven,
      Finset.sum_insert (by decide), Finset.sum_singleton, hArea, hK]
    norm_num
  refine ⟨K, hKcont, hKint, ?_, δ, hδ, ?_⟩
  · intro x c
    exact (hCoefficients x c 2 (by decide)).trans
      (short_normal_surface_shape_sigmas (c.shape_symmetric hν hunit)
        (c.tangent_finrank hν hunit)).2.2
  · intro ε hε hεδ
    apply surface_tube_volume_recovery_of_two_measurements K hε
    intro r hr
    rw [mem_insert_iff, mem_singleton_iff] at hr
    rcases hr with hr | hr
    · rw [hr]
      exact hVolume ε hε (by linarith)
    · rw [hr]
      exact hVolume (2 * ε) (by positivity) hεδ

end MathLibrary.GeometricMeasureTheory
