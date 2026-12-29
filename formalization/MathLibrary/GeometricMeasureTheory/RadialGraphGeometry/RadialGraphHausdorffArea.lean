import MathLibrary.GeometricMeasureTheory.RadialGraphGeometry.RadialGraphChartJacobian
import MathLibrary.GeometricMeasureTheory.RadialGraphVolume.RadialSphereArea
import MathLibrary.GeometricMeasureTheory.SmoothArea.SmoothInjectiveAreaFormula

/-! # The Hausdorff area of the actual radial graph -/

open Filter Function MathLibrary.Analysis MeasureTheory Metric Set
open scoped ENNReal Manifold Topology

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)
local notation "𝕊[" m "]" => sphere (0 : 𝔼[m + 1]) 1

local instance (m : ℕ) : Fact (Module.finrank ℝ 𝔼[m + 1] = m + 1) :=
  ⟨by simp [finrank_euclideanSpace]⟩

private theorem normalized_hausdorff_singleton_zero {m n : ℕ} (hm : 0 < m) (x : 𝔼[n]) :
    (normalizedHausdorffMeasure m : Measure 𝔼[n]) {x} = 0 := by
  letI : NoAtoms (Measure.hausdorffMeasure (m : ℝ) : Measure 𝔼[n]) :=
    Measure.noAtoms_hausdorff 𝔼[n] (by exact_mod_cast hm)
  simp [normalizedHausdorffMeasure]

private theorem radial_sphere_chart_pushforward (m : ℕ) (a : 𝕊[m]) :
    ((volume : Measure 𝔼[m]).withDensity (rectifiableAreaDensity (radial_sphere_chart_surface a))).map
        (radial_sphere_chart_parameter a) =
      (radialSphereArea m).restrict (range (radial_sphere_chart_parameter a)) := by
  let ψ := radial_sphere_chart_parameter a
  have hψ := (radial_sphere_chart_parameter_contMDiff a).continuous.measurable
  apply Measure.ext
  intro T hT
  rw [Measure.map_apply hψ hT, withDensity_apply _ (hψ hT), Measure.restrict_apply hT, radialSphereArea_apply]
  have hImage : radial_sphere_chart_surface a '' (ψ ⁻¹' T) =
      (Subtype.val : 𝕊[m] → 𝔼[m + 1]) '' (T ∩ range ψ) := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨ψ x, ⟨hx, mem_range_self x⟩, rfl⟩
    · rintro ⟨θ, ⟨hθ, ⟨x, rfl⟩⟩, rfl⟩
      exact ⟨x, hθ, rfl⟩
  rw [← hImage]
  exact (smoothInjective_areaFormula isOpen_univ (hψ hT) (subset_univ _)
    (radial_sphere_chart_surface_contDiff a).contDiffOn
    (Subtype.val_injective.comp (radial_sphere_chart_parameter_injective a)).injOn
    (fun x _ => radial_sphere_chart_surface_fderiv_injective a x)).2.symm

private theorem radial_sphere_chart_jacobian_pos {m : ℕ} (a : 𝕊[m]) (x : 𝔼[m]) :
    0 < rectangular_gram_jacobian (fderiv ℝ (radial_sphere_chart_surface a) x) :=
  (rectangular_gram_jacobian_pos_iff _).mpr (radial_sphere_chart_surface_fderiv_injective a x)

private theorem radial_graph_area_factor_in_chart {m : ℕ} (a : 𝕊[m]) {r : 𝕊[m] → ℝ}
    (hr : ContMDiff (𝓡 m) 𝓘(ℝ, ℝ) 1 r) (hPositive : ∀ θ, 0 < r θ) (x : 𝔼[m]) :
    radial_graph_area_factor r (radial_sphere_chart_parameter a x) =
      rectangular_gram_jacobian (fderiv ℝ (radial_graph_chart_surface a r) x) /
        rectangular_gram_jacobian (fderiv ℝ (radial_sphere_chart_surface a) x) :=
  (eq_div_iff (radial_sphere_chart_jacobian_pos a x).ne').mpr
    (radial_graph_chart_jacobian a hr hPositive x).symm

private theorem continuous_radial_graph_chart_ratio {m : ℕ} (a : 𝕊[m]) {r : 𝕊[m] → ℝ}
    (hr : ContMDiff (𝓡 m) 𝓘(ℝ, ℝ) 1 r) :
    Continuous (fun x => rectangular_gram_jacobian (fderiv ℝ (radial_graph_chart_surface a r) x) /
      rectangular_gram_jacobian (fderiv ℝ (radial_sphere_chart_surface a) x)) := by
  apply ((continuous_areaGramJacobian m (m + 1)).comp
    ((radial_graph_chart_surface_contDiff a hr).continuous_fderiv one_ne_zero)).div
  · exact (continuous_areaGramJacobian m (m + 1)).comp
      ((radial_sphere_chart_surface_contDiff a).continuous_fderiv one_ne_zero)
  · exact fun x => (radial_sphere_chart_jacobian_pos a x).ne'

/-- The intrinsic area factor is continuous, as seen in each genuine sphere
chart using the ratio of the two positive-dimensional Gram Jacobians. -/
theorem continuous_radial_graph_area_factor {m : ℕ} {r : 𝕊[m] → ℝ}
    (hr : ContMDiff (𝓡 m) 𝓘(ℝ, ℝ) 1 r) (hPositive : ∀ θ, 0 < r θ) :
    Continuous (radial_graph_area_factor r) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  have hCont := (continuous_radial_graph_chart_ratio a hr).continuousAt.comp
    (continuousAt_extChartAt (I := 𝓡 m) a)
  apply hCont.congr
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 m) a] with θ hθ
  have hEq := radial_graph_area_factor_in_chart a hr hPositive (extChartAt (𝓡 m) a θ)
  rw [show radial_sphere_chart_parameter a (extChartAt (𝓡 m) a θ) = θ from
    (extChartAt (𝓡 m) a).left_inv hθ] at hEq
  exact hEq.symm

private theorem radial_graph_area_factor_nonneg {m : ℕ} {r : 𝕊[m] → ℝ}
    (hPositive : ∀ θ, 0 < r θ) (θ : 𝕊[m]) : 0 ≤ radial_graph_area_factor r θ :=
  mul_nonneg (pow_nonneg (hPositive θ).le m) (Real.sqrt_nonneg _)

/-- The exact measure of the actual radial image, using the normalized
Hausdorff measure of the unit sphere as the angular measure. -/
theorem normalized_hausdorff_measure_radial_graph_image {m : ℕ} (hm : 0 < m) {r : 𝕊[m] → ℝ}
    (hr : ContMDiff (𝓡 m) 𝓘(ℝ, ℝ) 1 r) (hPositive : ∀ θ, 0 < r θ) :
    (normalizedHausdorffMeasure m : Measure 𝔼[m + 1]) (range (radial_graph_surface_map r)) =
      ∫⁻ θ, ENNReal.ofReal (radial_graph_area_factor r θ) ∂radialSphereArea m := by
  obtain ⟨a₀, ha₀⟩ : (sphere (0 : 𝔼[m + 1]) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  let a : 𝕊[m] := ⟨a₀, ha₀⟩
  let ψ := radial_sphere_chart_parameter a
  let F := radial_graph_chart_surface a r
  let S := radial_sphere_chart_surface a
  let H : Measure 𝔼[m + 1] := normalizedHausdorffMeasure m
  let w (θ : 𝕊[m]) := ENNReal.ofReal (radial_graph_area_factor r θ)
  have hw : Measurable w :=
    ENNReal.measurable_ofReal.comp (continuous_radial_graph_area_factor hr hPositive).measurable
  have hEmbed : MeasurableEmbedding ψ :=
    (radial_sphere_chart_parameter_contMDiff a).continuous.measurableEmbedding
      (radial_sphere_chart_parameter_injective a)
  have hRange : range (radial_graph_surface_map r) = range F ∪ {radial_graph_surface_map r (-a)} := by
    change _ = range (radial_graph_surface_map r ∘ ψ) ∪ _
    have hSingle : radial_graph_surface_map r '' {(-a : 𝕊[m])} = {radial_graph_surface_map r (-a)} :=
      image_singleton
    rw [range_comp, radial_sphere_chart_parameter_range, ← hSingle, ← image_union,
      compl_union_self, image_univ]
  have hArea : H (range (radial_graph_surface_map r)) = H (range F) := by
    rw [hRange]
    refine le_antisymm ((measure_union_le _ _).trans_eq ?_) (measure_mono subset_union_left)
    rw [normalized_hausdorff_singleton_zero hm, add_zero]
  have hSphereNull : radialSphereArea m (range ψ)ᶜ = 0 := by
    rw [radial_sphere_chart_parameter_range, compl_compl,
      radialSphereArea_apply, image_singleton, normalized_hausdorff_singleton_zero hm]
  have hMiss : (∫⁻ θ in (range ψ)ᶜ, w θ ∂radialSphereArea m) = 0 := by
    rw [Measure.restrict_eq_zero.mpr hSphereNull, lintegral_zero_measure]
  have hChartArea : H (range F) = ∫⁻ x, rectifiableAreaDensity F x := by
    have hInj : Injective F :=
      (radial_graph_surface_map_injective hPositive).comp (radial_sphere_chart_parameter_injective a)
    have h := (smoothInjective_areaFormula (U := univ) (S := univ)
      isOpen_univ MeasurableSet.univ (subset_univ _)
      (radial_graph_chart_surface_contDiff a hr).contDiffOn hInj.injOn
      (fun x _ => radial_graph_chart_surface_fderiv_injective a hr hPositive x)).2
    simpa only [image_univ, setLIntegral_univ] using h
  have hDensity (x : 𝔼[m]) :
      rectifiableAreaDensity F x = rectifiableAreaDensity S x * w (ψ x) := by
    simp only [F, S, ψ, w, rectifiableAreaDensity, radial_graph_chart_jacobian a hr hPositive x]
    rw [ENNReal.ofReal_mul (radial_graph_area_factor_nonneg hPositive (ψ x)), mul_comm]
  calc
    _ = H (range F) := hArea
    _ = ∫⁻ x, rectifiableAreaDensity F x := hChartArea
    _ = ∫⁻ x, rectifiableAreaDensity S x * w (ψ x) := lintegral_congr hDensity
    _ = ∫⁻ x, w (ψ x) ∂(volume : Measure 𝔼[m]).withDensity (rectifiableAreaDensity S) :=
      (lintegral_withDensity_eq_lintegral_mul _ (measurable_rectifiableAreaDensity S)
        (hw.comp hEmbed.measurable)).symm
    _ = ∫⁻ θ in range ψ, w θ ∂radialSphereArea m := by
      rw [← radial_sphere_chart_pushforward m a, hEmbed.lintegral_map]
    _ = _ := by
      have hSplit := lintegral_add_compl (μ := radialSphereArea m) w hEmbed.measurableSet_range
      rw [hMiss, add_zero] at hSplit
      exact hSplit

/-- The ordinary real surface area equals the integral of the true
spherical area factor. The integral is finite for a positive smooth radius. -/
theorem normalized_hausdorff_measure_real_radial_graph_image {m : ℕ} (hm : 0 < m)
    {r : 𝕊[m] → ℝ} (hr : ContMDiff (𝓡 m) 𝓘(ℝ, ℝ) 1 r) (hPositive : ∀ θ, 0 < r θ) :
    (normalizedHausdorffMeasure m : Measure 𝔼[m + 1]).real (range (radial_graph_surface_map r)) =
      ∫ θ, radial_graph_area_factor r θ ∂radialSphereArea m := by
  have hInt : Integrable (radial_graph_area_factor r) (radialSphereArea m) :=
    (continuous_radial_graph_area_factor hr hPositive).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hNonneg := radial_graph_area_factor_nonneg hPositive
  have hEq := normalized_hausdorff_measure_radial_graph_image hm hr hPositive
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall hNonneg)] at hEq
  change ((normalizedHausdorffMeasure m : Measure 𝔼[m + 1]) (range (radial_graph_surface_map r))).toReal = _
  rw [hEq, ENNReal.toReal_ofReal (integral_nonneg hNonneg)]

end MathLibrary.GeometricMeasureTheory
