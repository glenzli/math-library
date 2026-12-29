import MathLibrary.GeometricMeasureTheory.ShortNormalTubeVolume.ShortNormalAmbientDeterminant
import MathLibrary.GeometricMeasureTheory.ShortNormalTubeVolume.ShortNormalEmbeddedShape
import MathLibrary.GeometricMeasureTheory.ShortNormalTubeVolume.ShortNormalJacobian
import MathLibrary.GeometricMeasureTheory.ShortNormalTubeVolume.ShortNormalShapeField
import MathLibrary.GeometricMeasureTheory.ShortNormalTubeVolume.ShortNormalVolumeOnPieces

/-! # The intrinsic Jacobian factor of a short normal band -/

open MathLibrary.Analysis MeasureTheory Set
open scoped ContDiff ENNReal Topology

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

local notation "V[" m "]" => EuclideanSpace ℝ (Fin m)

variable {m : ℕ} {M : Set V[m + 1]} {ν : M → V[m + 1]}

/-- The field agrees with the actual derivative of the normal in each
genuine chart, extended by zero in the normal direction. -/
def ShortNormalRepresentsShape (ν : M → V[m + 1]) (A : M → (V[m + 1] →L[ℝ] V[m + 1])) :
    Prop :=
  ∀ (x : M) (c : ShortNormalEmbeddedChart m M ν x) (e : (V[m] × ℝ) ≃L[ℝ] V[m + 1]),
    (e : (V[m] × ℝ) →L[ℝ] V[m + 1]) =
      shortNormalChartDerivative (fderiv ℝ c.position c.center) (c.normal c.center) →
    A x = shortNormalChartAmbientShape c e

theorem ShortNormalEmbeddedChart.exists_augmentation {x : M}
    (c : ShortNormalEmbeddedChart m M ν x) (hunit : ∀ q, ‖ν q‖ = 1) :
    ∃ e : (V[m] × ℝ) ≃L[ℝ] V[m + 1], (e : (V[m] × ℝ) →L[ℝ] V[m + 1]) =
      shortNormalChartDerivative (fderiv ℝ c.position c.center) (c.normal c.center) := by
  have hn : c.normal c.center ≠ 0 :=
    norm_ne_zero_iff.mp ((hunit (c.coordinates c.center)).trans_ne one_ne_zero)
  exact exists_short_normal_chart_derivative_equiv _ _ c.regular hn c.orthogonal.self_of_nhds

/-- The true factor multiplying the base area density, for any injective
choice of displacement band. -/
def shortNormalJacobianKernel (A : M → (V[m + 1] →L[ℝ] V[m + 1])) (z : M × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal |LinearMap.det (LinearMap.id + z.2 • (A z.1).toLinearMap)|

theorem continuous_shortNormalJacobianKernel {A : M → (V[m + 1] →L[ℝ] V[m + 1])}
    (hA : Continuous A) : Continuous (shortNormalJacobianKernel A) := by
  have hmap : Continuous (fun z : M × ℝ =>
      ContinuousLinearMap.id ℝ V[m + 1] + z.2 • A z.1) :=
    continuous_const.add (continuous_snd.smul (hA.comp continuous_fst))
  exact ENNReal.continuous_ofReal.comp (continuous_abs.comp
    (ContinuousLinearMap.continuous_det.comp hmap))

/-- A continuous actual shape field factors the global volume element into
the normalized Hausdorff area on the base and its true normal Jacobian. -/
theorem short_normal_volume_with_shape_field
    (hM : IsCompact M) (charts : ∀ x : M, Nonempty (ShortNormalEmbeddedChart m M ν x))
    (hν : Continuous ν) (hunit : ∀ q, ‖ν q‖ = 1)
    {A : M → (V[m + 1] →L[ℝ] V[m + 1])} (hAcont : Continuous A)
    (hA : ShortNormalRepresentsShape ν A)
    {I : Set ℝ} (hI : MeasurableSet I)
    (hinj : InjOn (shortNormalMap ν) (univ ×ˢ I)) :
    MeasurableSet (shortNormalMap ν '' (univ ×ˢ I)) ∧
      volume (shortNormalMap ν '' (univ ×ˢ I)) =
        ∫⁻ y, (∫⁻ t in I, shortNormalJacobianKernel A (y, t))
          ∂(normalizedHausdorffMeasure m : Measure M) := by
  apply short_normal_volume_from_chart_factors hM charts hν hunit hI hinj
    (continuous_shortNormalJacobianKernel hAcont).measurable
  intro x c u hu t _
  let d := c.recenter u hu
  obtain ⟨e, he⟩ := d.exists_augmentation hunit
  have hD := d.smooth.differentiableAt (by norm_num)
  have hN := (d.normal_contDiffAt hν hunit).differentiableAt one_ne_zero
  have hdet := abs_det_fderiv_short_normal_physical hD hN d.regular
    (hunit (d.coordinates d.center)) d.orthogonal.self_of_nhds
    (d.shape_compatible hν hunit) t
  have hambient := short_normal_chart_ambient_det_eq_tangent d e he
    (d.shape_compatible hν hunit) t
  have hAeq : A (c.coordinates u) = shortNormalChartAmbientShape d e := hA _ d e he
  change ENNReal.ofReal |(fderiv ℝ (shortNormalChartMap d.position d.normal ∘ shortNormalPairCoordinates m)
      ((shortNormalPairCoordinates m).symm (d.center, t))).det| =
    ENNReal.ofReal (rectangular_gram_jacobian (fderiv ℝ d.position d.center)) *
      ENNReal.ofReal |LinearMap.det (LinearMap.id + t • (A (c.coordinates u)).toLinearMap)|
  rw [hdet, hAeq, hambient, ENNReal.ofReal_mul (le_of_lt ((rectangular_gram_jacobian_pos_iff _).mpr d.regular))]

/-- Compactness and the operator norm of the actual shape field bound every
principal curvature uniformly, so all normal stretch factors are positive
on one common open band. -/
theorem exists_short_normal_positive_principal_factors
    (hM : IsCompact M) (hν : Continuous ν) (hunit : ∀ q, ‖ν q‖ = 1)
    {A : M → (V[m + 1] →L[ℝ] V[m + 1])} (hAcont : Continuous A)
    (hA : ShortNormalRepresentsShape ν A) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (x : M) (c : ShortNormalEmbeddedChart m M ν x)
      (i : Fin m) (t : ℝ), |t| < ρ →
      0 < 1 + t * (c.shape_symmetric hν hunit).eigenvalues (c.tangent_finrank hν hunit) i := by
  letI : CompactSpace M := isCompact_iff_compactSpace.mp hM
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hAcont.continuousOn
  let B := max C 0
  have hB : 0 ≤ B := le_max_right _ _
  have hBp : 0 < B + 1 := by linarith
  refine ⟨1 / (B + 1), div_pos one_pos hBp, ?_⟩
  intro x c i t ht
  obtain ⟨e, he⟩ := c.exists_augmentation hunit
  let hs := c.shape_symmetric hν hunit
  let hm := c.tangent_finrank hν hunit
  let v := hs.eigenvectorBasis hm i
  let κ := hs.eigenvalues hm i
  have hvnorm : ‖(v : V[m + 1])‖ = 1 := (hs.eigenvectorBasis hm).norm_eq_one i
  have hvAct : A x (v : V[m + 1]) = κ • (v : V[m + 1]) := by
    rw [hA x c e he, short_normal_chart_ambient_shape_on_tangent c e he
      (c.shape_compatible hν hunit)]
    exact congrArg Subtype.val (hs.apply_eigenvectorBasis hm i)
  have hκ : |κ| ≤ B := calc
    _ = ‖κ • (v : V[m + 1])‖ := by rw [norm_smul, Real.norm_eq_abs, hvnorm, mul_one]
    _ = ‖A x (v : V[m + 1])‖ := congrArg norm hvAct.symm
    _ ≤ ‖A x‖ * ‖(v : V[m + 1])‖ := (A x).le_opNorm _
    _ ≤ B := by rw [hvnorm, mul_one]; exact (hC x (mem_univ x)).trans (le_max_left _ _)
  have htκ : |t * κ| < 1 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hκ.trans (by linarith : B ≤ B + 1)) (abs_nonneg t)).trans_lt
      ((lt_div_iff₀ hBp).mp ht)
  change 0 < 1 + t * κ
  linarith [(abs_lt.mp htκ).1]

end MathLibrary.GeometricMeasureTheory
