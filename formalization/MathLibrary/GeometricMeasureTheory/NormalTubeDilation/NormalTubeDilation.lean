import MathLibrary.GeometricMeasureTheory.NormalTubeDilation.NormalChartSymmetry
import MathLibrary.GeometricMeasureTheory.NormalTubeDilation.NormalTubeDilationArea
import MathLibrary.GeometricMeasureTheory.NormalTubeDilation.NormalTubeDilationShape
import MathLibrary.GeometricMeasureTheory.NormalTubeDilation.NormalTubeDilationVolume
import MathLibrary.GeometricMeasureTheory.NormalTubeDilation.TubeCurvatureSymmetric
import Mathlib.Logic.Equiv.Set
import Mathlib.MeasureTheory.Group.MeasurableEquiv

/-! # Dilating an oriented hypersurface and the terms of its tube formula -/

open Filter MeasureTheory Metric Module Set
open scoped ContDiff ENNReal Pointwise Topology

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

local notation "P[" m "]" => NormalTubeEuclidean m
local notation "E[" m "]" => NormalTubeEuclidean (m + 1)

/-- A true regular local parametrization at a point of an oriented
hypersurface, together with the local expression of its given normal field. -/
structure TubeSurfaceChart (m : ℕ) {M : Set (E[m])}
    (ν : M → E[m]) (x : M) where
  param : P[m] → E[m]
  atParam : P[m]
  centered : param atParam = (x : E[m])
  regular : Function.Injective (fderiv ℝ param atParam)
  smooth : ContDiffAt ℝ 2 param atParam
  patch : ∃ U V, IsOpen U ∧ atParam ∈ U ∧ IsOpen V ∧ (x : E[m]) ∈ V ∧
    InjOn param U ∧ param '' U = M ∩ V
  normalAlong : P[m] → E[m]
  normalDiff : DifferentiableAt ℝ normalAlong atParam
  agrees : ∀ᶠ q in 𝓝 atParam, ∃ h : param q ∈ M, normalAlong q = ν ⟨param q, h⟩
  normalOrthogonal : ∀ᶠ q in 𝓝 atParam, ∀ u, inner ℝ (normalAlong q) (fderiv ℝ param q u) = 0

variable {m : ℕ} {M : Set (E[m])} {ν : M → E[m]} {x : M}

private theorem TubeSurfaceChart.unitNear (c : TubeSurfaceChart m ν x)
    (hν : ∀ y, ‖ν y‖ = 1) : ∀ᶠ q in 𝓝 c.atParam, ‖c.normalAlong q‖ = 1 := by
  filter_upwards [c.agrees] with q hq
  obtain ⟨hm, heq⟩ := hq
  rw [heq, hν]

private theorem TubeSurfaceChart.shape_exists (c : TubeSurfaceChart m ν x)
    (hν : ∀ y, ‖ν y‖ = 1) :
    ∃! S : normalTubeChartTangent c.param c.atParam →ₗ[ℝ] normalTubeChartTangent c.param c.atParam,
      NormalTubeChartShapeCompatible c.param c.normalAlong c.atParam S :=
  existsUnique_normal_tube_chart_shape c.regular c.normalDiff (c.unitNear hν)
    c.normalOrthogonal.self_of_nhds

/-- The actual differential of the oriented unit normal on the tangent plane. -/
def TubeSurfaceChart.shape (c : TubeSurfaceChart m ν x) (hν : ∀ y, ‖ν y‖ = 1) :
    normalTubeChartTangent c.param c.atParam →ₗ[ℝ] normalTubeChartTangent c.param c.atParam :=
  (c.shape_exists hν).exists.choose

theorem TubeSurfaceChart.shape_compatible (c : TubeSurfaceChart m ν x) (hν : ∀ y, ‖ν y‖ = 1) :
    NormalTubeChartShapeCompatible c.param c.normalAlong c.atParam (c.shape hν) :=
  (c.shape_exists hν).exists.choose_spec

theorem TubeSurfaceChart.shape_symmetric (c : TubeSurfaceChart m ν x) (hν : ∀ y, ‖ν y‖ = 1) :
    (c.shape hν).IsSymmetric := by
  intro v w
  obtain ⟨a, ha⟩ := v.property
  obtain ⟨b, hb⟩ := w.property
  have hva : normalTubeTangentLift c.param c.atParam a = v := Subtype.ext ha
  have hwb : normalTubeTangentLift c.param c.atParam b = w := Subtype.ext hb
  rw [← hva, ← hwb]
  change inner ℝ (↑(c.shape hν (normalTubeTangentLift c.param c.atParam a)) : E[m])
      (fderiv ℝ c.param c.atParam b) =
    inner ℝ (fderiv ℝ c.param c.atParam a)
      (↑(c.shape hν (normalTubeTangentLift c.param c.atParam b)) : E[m])
  rw [c.shape_compatible hν a, c.shape_compatible hν b,
    ← real_inner_comm (fderiv ℝ c.param c.atParam a) (fderiv ℝ c.normalAlong c.atParam b)]
  exact normal_chart_derivative_inner_symmetric c.smooth c.normalDiff c.normalOrthogonal a b

theorem TubeSurfaceChart.tangent_finrank (c : TubeSurfaceChart m ν x) :
    finrank ℝ (normalTubeChartTangent c.param c.atParam) = m :=
  (LinearEquiv.ofInjective (fderiv ℝ c.param c.atParam).toLinearMap c.regular).symm.finrank_eq.trans
    finrank_euclideanSpace_fin

/-- The true degree-j curvature is the elementary symmetric function of
the m principal curvatures of the actual normal derivative. -/
theorem TubeSurfaceChart.sigma_eq_principal_curvatures (c : TubeSurfaceChart m ν x)
    (hν : ∀ y, ‖ν y‖ = 1) (j : ℕ) :
    tubeCurvatureSigma (c.shape hν) j =
      (Finset.univ.val.map ((c.shape_symmetric hν).eigenvalues c.tangent_finrank)).esymm j :=
  tube_curvature_sigma_eq_principal_curvatures (c.shape_symmetric hν) c.tangent_finrank j

/-- Multiplication by a positive scalar identifies the surface with its image. -/
def normalTubeSurfaceDilationEquiv {s : ℝ} (hs : 0 < s) (M : Set (E[m])) : M ≃ (s • M : Set (E[m])) :=
  (LinearEquiv.smulOfNeZero ℝ (E[m]) s hs.ne').toEquiv.image M

/-- The oriented unit normal transported by a positive dilation. -/
def normalTubeDilatedNormal {s : ℝ} (hs : 0 < s) (ν : M → E[m]) :
    (s • M : Set (E[m])) → E[m] :=
  fun y => ν ((normalTubeSurfaceDilationEquiv hs M).symm y)

theorem normal_tube_dilated_normal_unit {s : ℝ} (hs : 0 < s) (hν : ∀ y, ‖ν y‖ = 1)
    (y : (s • M : Set (E[m]))) : ‖normalTubeDilatedNormal hs ν y‖ = 1 :=
  hν ((normalTubeSurfaceDilationEquiv hs M).symm y)

/-- An actual local patch dilates to a local patch of the scaled carrier.
The pulled-back unit normal along the parametrization stays the same. -/
def TubeSurfaceChart.dilate {s : ℝ} (hs : 0 < s) (c : TubeSurfaceChart m ν x) :
    TubeSurfaceChart m (normalTubeDilatedNormal hs ν) (normalTubeSurfaceDilationEquiv hs M x) where
  param := normalTubeDilatedChart s c.param
  atParam := c.atParam
  centered := congrArg (s • ·) c.centered
  regular := normal_tube_dilation_regular hs (c.smooth.differentiableAt two_ne_zero) c.regular
  smooth := c.smooth.const_smul s
  patch := by
    obtain ⟨U, V, hU, hpU, hV, hxV, hInj, hImage⟩ := c.patch
    let e := LinearEquiv.smulOfNeZero ℝ (E[m]) s hs.ne'
    refine ⟨U, s • V, hU, hpU, isOpenMap_smul₀ hs.ne' V hV, smul_mem_smul_set hxV, ?_, ?_⟩
    · exact fun _ ha _ hb hab => hInj ha hb (e.injective hab)
    · calc
        (normalTubeDilatedChart s c.param) '' U = (fun y : E[m] => s • y) '' (c.param '' U) :=
          (image_image (fun y : E[m] => s • y) c.param U).symm
        _ = s • M ∩ s • V := by
          rw [hImage]
          exact image_inter e.injective
  normalAlong := c.normalAlong
  normalDiff := c.normalDiff
  agrees := by
    filter_upwards [c.agrees] with q hq
    obtain ⟨hm, heq⟩ := hq
    let y : M := ⟨c.param q, hm⟩
    let e := normalTubeSurfaceDilationEquiv hs M
    refine ⟨(e y).property, ?_⟩
    change c.normalAlong q = ν (e.symm (e y))
    simpa only [Equiv.symm_apply_apply] using heq
  normalOrthogonal := by
    have hd : ∀ᶠ q in 𝓝 c.atParam, DifferentiableAt ℝ c.param q :=
      (c.smooth.eventually (by simp)).mono fun _ h => h.differentiableAt two_ne_zero
    filter_upwards [c.normalOrthogonal, hd] with q hq hDiff v
    rw [normal_tube_dilation_fderiv s hDiff, ContinuousLinearMap.smul_apply, real_inner_smul_right,
      hq v, mul_zero]

/-- A chart family chosen at each point transports along the actual dilation. -/
def normalTubeDilationCharts {s : ℝ} (hs : 0 < s) (charts : ∀ y, TubeSurfaceChart m ν y)
    (z : (s • M : Set (E[m]))) : TubeSurfaceChart m (normalTubeDilatedNormal hs ν) z :=
  let e := normalTubeSurfaceDilationEquiv hs M
  (e.apply_symm_apply z) ▸ (charts (e.symm z)).dilate hs

theorem TubeSurfaceChart.sigma_dilate {s : ℝ} (hs : 0 < s) (c : TubeSurfaceChart m ν x)
    (hν : ∀ y, ‖ν y‖ = 1) (j : ℕ) :
    tubeCurvatureSigma ((c.dilate hs).shape (normal_tube_dilated_normal_unit hs hν)) j =
      (s⁻¹) ^ j * tubeCurvatureSigma (c.shape hν) j := by
  let hx := c.smooth.differentiableAt two_ne_zero
  let e := normalTubeDilationTangentEquiv hs hx
  have hShape := normal_tube_dilation_shape_eq (x := c.param) (n := c.normalAlong)
    (p := c.atParam) hs hx (c.shape_compatible hν)
    ((c.dilate hs).shape_compatible (normal_tube_dilated_normal_unit hs hν))
  change (c.dilate hs).shape (normal_tube_dilated_normal_unit hs hν) =
    s⁻¹ • e.symm.conj (c.shape hν) at hShape
  rw [hShape, ← map_smul]
  have hSigma : tubeCurvatureSigma (e.symm.conj (s⁻¹ • c.shape hν)) j =
      tubeCurvatureSigma (s⁻¹ • c.shape hν) j := by
    simp only [tubeCurvatureSigma, LinearEquiv.charpoly_conj]
  exact hSigma.trans (tube_curvature_sigma_smul (c.shape_symmetric hν) s⁻¹ j)

/-- The degree-j curvature density on the surface, extended by zero off its carrier. -/
def normalTubeCurvatureDensity (charts : ∀ y, TubeSurfaceChart m ν y) (hν : ∀ y, ‖ν y‖ = 1)
    (j : ℕ) (y : E[m]) : ℝ := by
  classical
  exact if h : y ∈ M then tubeCurvatureSigma ((charts ⟨y, h⟩).shape hν) j else 0

/-- A surface curvature coefficient integrated against actual normalized Hausdorff area. -/
def normalTubeCurvatureIntegral (charts : ∀ y, TubeSurfaceChart m ν y) (hν : ∀ y, ‖ν y‖ = 1)
    (j : ℕ) : ℝ :=
  ∫ y in M, normalTubeCurvatureDensity charts hν j y ∂normalizedHausdorffMeasure m

private theorem normalTubeDilationCharts_at {s : ℝ} (hs : 0 < s)
    (charts : ∀ y, TubeSurfaceChart m ν y) (y : M) :
    normalTubeDilationCharts hs charts (normalTubeSurfaceDilationEquiv hs M y) =
      (charts y).dilate hs := by
  let e := normalTubeSurfaceDilationEquiv hs M
  have h (z : M) (hz : z = y) :
      (congrArg e hz) ▸ (charts z).dilate hs = (charts y).dilate hs := by
    subst z
    rfl
  exact h (e.symm (e y)) (e.symm_apply_apply y)

private theorem normalTubeCurvatureDensity_dilate_eqOn {s : ℝ} (hs : 0 < s)
    (charts : ∀ y, TubeSurfaceChart m ν y) (hν : ∀ y, ‖ν y‖ = 1) (j : ℕ) :
    EqOn (fun y => normalTubeCurvatureDensity (normalTubeDilationCharts hs charts)
        (normal_tube_dilated_normal_unit hs hν) j (s • y))
      (fun y => (s⁻¹) ^ j * normalTubeCurvatureDensity charts hν j y) M := by
  intro y hy
  let z : M := ⟨y, hy⟩
  let e := normalTubeSurfaceDilationEquiv hs M
  have hmScale : s • y ∈ s • M := (e z).property
  simp only [normalTubeCurvatureDensity, dif_pos hmScale, dif_pos hy]
  change tubeCurvatureSigma
      ((normalTubeDilationCharts hs charts (e z)).shape (normal_tube_dilated_normal_unit hs hν)) j =
    (s⁻¹) ^ j * tubeCurvatureSigma ((charts z).shape hν) j
  rw [normalTubeDilationCharts_at]
  exact (charts z).sigma_dilate hs hν j

/-- Ordinary integrability is preserved under the same transport. -/
theorem normal_tube_curvature_integrable_dilation_iff {s : ℝ} (hs : 0 < s)
    (charts : ∀ y, TubeSurfaceChart m ν y) (hν : ∀ y, ‖ν y‖ = 1)
    (hM : MeasurableSet M) (j : ℕ) :
    IntegrableOn (normalTubeCurvatureDensity (normalTubeDilationCharts hs charts)
        (normal_tube_dilated_normal_unit hs hν) j) (s • M) (normalizedHausdorffMeasure m) ↔
      IntegrableOn (normalTubeCurvatureDensity charts hν j) M (normalizedHausdorffMeasure m) := by
  have hMap : MeasurableEmbedding (fun y : E[m] => s • y) :=
    measurableEmbedding_const_smul₀ hs.ne'
  have hscale : ENNReal.ofReal (s ^ m) ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hs m)).ne'
  have hEq := normalTubeCurvatureDensity_dilate_eqOn hs charts hν j
  have hae : (fun y => normalTubeCurvatureDensity (normalTubeDilationCharts hs charts)
          (normal_tube_dilated_normal_unit hs hν) j (s • y)) =ᵐ[(normalizedHausdorffMeasure m).restrict M]
      (fun y => (s⁻¹) ^ j * normalTubeCurvatureDensity charts hν j y) :=
    (ae_restrict_iff' hM).mpr (Eventually.of_forall hEq)
  unfold IntegrableOn
  rw [normalizedHausdorffMeasure_restrict_dilation m hs,
    integrable_smul_measure hscale ENNReal.ofReal_ne_top, hMap.integrable_map_iff]
  exact (integrable_congr hae).trans
    (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero hs.ne'))) _)

/-- The integrated degree-j elementary symmetric curvature scales by the
intrinsic area power less the curvature degree.

Math Workspace anchor: h-d1e261989841b6ae
-/
theorem normal_tube_curvature_integral_dilation {s : ℝ} (hs : 0 < s)
    (charts : ∀ y, TubeSurfaceChart m ν y) (hν : ∀ y, ‖ν y‖ = 1)
    (hM : MeasurableSet M) {j : ℕ} (hj : j ≤ m) :
    normalTubeCurvatureIntegral (normalTubeDilationCharts hs charts)
        (normal_tube_dilated_normal_unit hs hν) j =
      s ^ (m - j) * normalTubeCurvatureIntegral charts hν j := by
  unfold normalTubeCurvatureIntegral
  rw [integral_normalizedHausdorffMeasure_dilation m hs, smul_eq_mul]
  rw [setIntegral_congr_fun hM (normalTubeCurvatureDensity_dilate_eqOn hs charts hν j),
    integral_const_mul, ← mul_assoc, tube_curvature_area_scale hs hj]

/-- Actual metric tube volume scales by the ambient power. Every term
of the tube formula transforms by exactly the same radius and volume scaling.

Math Workspace anchor: h-6c52d2def13e5f5e
-/
theorem normal_tube_dilation_volume_and_terms {s : ℝ} (hs : 0 < s)
    (charts : ∀ y, TubeSurfaceChart m ν y) (hν : ∀ y, ‖ν y‖ = 1)
    (hM : IsCompact M) (ε : ℝ) :
    volume.real (Metric.thickening ε (s • M)) =
      s ^ (m + 1) * volume.real (Metric.thickening (ε / s) M) ∧
    ∀ j ≤ m,
      2 * ε ^ (j + 1) / ((j : ℝ) + 1) *
          normalTubeCurvatureIntegral (normalTubeDilationCharts hs charts)
            (normal_tube_dilated_normal_unit hs hν) j =
        s ^ (m + 1) * (2 * (ε / s) ^ (j + 1) / ((j : ℝ) + 1) *
          normalTubeCurvatureIntegral charts hν j) := by
  refine ⟨euclidean_thickening_pos_smul_volume_real hs ε M, ?_⟩
  intro j hj
  rw [normal_tube_curvature_integral_dilation hs charts hν hM.isClosed.measurableSet hj]
  exact tube_curvature_term_scale hs hj ε _

end MathLibrary.GeometricMeasureTheory
