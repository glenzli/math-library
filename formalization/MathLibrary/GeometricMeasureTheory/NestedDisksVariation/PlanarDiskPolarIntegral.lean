import MathLibrary.GeometricMeasureTheory.FractionalRectangleVariation.FractionalCircleAngular
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section

open Filter Function MathLibrary.Analysis MeasureTheory Metric Set
open scoped ENNReal Topology

namespace MathLibrary.GeometricMeasureTheory

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Circle" => sphere (0 : Plane) 1
local notation "Ray" => Ioi (0 : ℝ)
local notation "Turn" => Ico (0 : ℝ) (2 * Real.pi)
local notation "γ" => unit_circle_parametrization

private theorem circle_param_continuous : Continuous γ :=
  continuous_iff_continuousAt.mpr fun t => (threeHalfCircle_hasDerivAt t).continuousAt

/-- The actual full-turn angular measure on the circle, applied to real integrands. -/
theorem radial_circle_integral_param {f : Plane → ℝ} (hf : Measurable f) :
    (∫ θ : Circle, f θ.val ∂radialSphereArea 1) = ∫ t in Turn, f (γ t) := by
  have hγ := circle_param_continuous.measurable
  have hmap : Measure.map γ (volume.restrict Turn) =
      Measure.map (fun θ : Circle => θ.val) (radialSphereArea 1) := by
    apply Measure.ext
    intro E hE
    rw [Measure.map_apply hγ hE, Measure.map_apply measurable_subtype_coe hE]
    have h := radial_circle_lintegral_param (f := E.indicator (fun _ => (1 : ℝ≥0∞)))
      (measurable_const.indicator hE)
    have hLeft : (fun θ : Circle => E.indicator (fun _ => (1 : ℝ≥0∞)) θ.val) =
        (Subtype.val ⁻¹' E : Set Circle).indicator (fun _ => 1) := by
      ext θ
      by_cases hθ : θ.val ∈ E <;> simp [hθ]
    have hRight : (fun t : ℝ => E.indicator (fun _ => (1 : ℝ≥0∞)) (γ t)) =
        (γ ⁻¹' E).indicator (fun _ => 1) := by
      ext t
      by_cases ht : γ t ∈ E <;> simp [ht]
    rw [hLeft, hRight, lintegral_indicator (measurable_subtype_coe hE),
      lintegral_indicator (hγ hE)] at h
    simpa only [lintegral_const, one_mul, Measure.restrict_apply_univ] using h.symm
  change (∫ θ : Circle, f (Subtype.val θ) ∂radialSphereArea 1) =
    ∫ t, f (γ t) ∂volume.restrict Turn
  rw [← integral_map measurable_subtype_coe.aemeasurable hf.aestronglyMeasurable,
    ← integral_map hγ.aemeasurable hf.aestronglyMeasurable, hmap]

/-- Real integration over a genuine centered open disk in polar coordinates. -/
theorem planar_disk_polar_integral {R : ℝ} (hR : 0 < R) {f : Plane → ℝ} (hf : Continuous f) :
    (∫ x in ball (0 : Plane) R, f x) =
      ∫ t in 0..(2 * Real.pi), ∫ s in 0..R, s * f (s • γ t) := by
  let E : Set Plane := ball 0 R
  let Punct : Set Plane := ({0} : Set Plane)ᶜ
  let μ : Measure Plane := volume
  let e := homeomorphUnitSphereProd Plane
  let G : Plane → ℝ := E.indicator f
  let H (p : Circle × Ray) := G (((e.symm p : Punct) : Plane))
  let ν := (radialSphereArea 1).prod (Measure.volumeIoiPow 1)
  have hPolar := μ.measurePreserving_homeomorphUnitSphereProd
  rw [show Module.finrank ℝ Plane - 1 = 1 by simp,
    show μ.toSphere = radialSphereArea 1 from volume_unitSphere_measure_eq_normalized_hausdorff 1] at hPolar
  have hG : Integrable G μ := ((hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Plane) R)).mono_set
    ball_subset_closedBall).integrable_indicator measurableSet_ball
  have hPull : H ∘ e = fun x : Punct => G x := by ext x; simp [H]
  have hInt : Integrable H ν := by
    apply (hPolar.integrable_comp_emb e.measurableEmbedding).mp
    rw [hPull]
    change Integrable (G ∘ (Subtype.val : Punct → Plane)) _
    rw [← (MeasurableEmbedding.subtype_coe (measurableSet_singleton _).compl).integrable_map_iff,
      map_comap_subtype_coe (measurableSet_singleton _).compl, restrict_compl_singleton]
    exact hG
  have hDensity : Measurable (fun s : Ray => ENNReal.ofReal (s.val ^ (1 : ℕ))) :=
    (measurable_subtype_coe.pow_const _).ennreal_ofReal
  have hSection (θ : Circle) :
      (∫ s : Ray, H (θ, s) ∂Measure.volumeIoiPow 1) =
        ∫ s in 0..R, s * f (s • (θ : Plane)) := by
    rw [Measure.volumeIoiPow,
      integral_withDensity_eq_integral_toReal_smul hDensity
        (ae_of_all _ fun s => ENNReal.ofReal_lt_top) (fun s => H (θ, s))]
    have hNorm : ‖(θ : Plane)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.property
    have hEH (s : Ray) : H (θ, s) = G (s.val • (θ : Plane)) := by
      dsimp only [H]
      rw [homeomorphUnitSphereProd_symm_apply_coe]
    simp_rw [hEH, pow_one, ENNReal.toReal_ofReal (le_of_lt (Subtype.property _)), smul_eq_mul]
    rw [integral_subtype_comap measurableSet_Ioi (fun s : ℝ => s * G (s • (θ : Plane)))]
    simp only [intervalIntegral.integral_of_le hR.le, integral_Ioc_eq_integral_Ioo]
    rw [← integral_indicator measurableSet_Ioo]
    rw [← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    exact ae_of_all _ fun s => by
      by_cases hs : 0 < s
      · have hp : s • (θ : Plane) ∈ E ↔ s < R := by
          change dist (s • (θ : Plane)) 0 < R ↔ _
          rw [dist_zero_right, norm_smul, hNorm, mul_one, Real.norm_of_nonneg hs.le]
        by_cases hsr : s < R
        · simp [G, hs, indicator_of_mem (hp.mpr hsr), indicator_of_mem (show s ∈ Ioo 0 R from ⟨hs, hsr⟩)]
        · simp [G, hs, indicator_of_notMem (mt hp.mp hsr), indicator_of_notMem (show s ∉ Ioo 0 R from fun h => hsr h.2)]
      · have hso : s ∉ Ioi (0 : ℝ) := hs
        have hsi : s ∉ Ioo (0 : ℝ) R := fun h => hs h.1
        simp [indicator_of_notMem hso, indicator_of_notMem hsi]
  have hA : Measurable (fun θ : Plane => ∫ s in 0..R, s * f (s • θ)) := by
    rw [show (fun θ : Plane => ∫ s in 0..R, s * f (s • θ)) =
      fun θ => ∫ s in Ioc (0 : ℝ) R, s * f (s • θ) by
        ext θ; exact intervalIntegral.integral_of_le hR.le]
    have hc : Continuous (fun p : Plane × ℝ => p.2 * f (p.2 • p.1)) := by fun_prop
    exact (hc.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) R))).measurable
  calc
    (∫ x in E, f x) = ∫ x, G x ∂μ := (integral_indicator measurableSet_ball).symm
    _ = ∫ x : Punct, G x ∂μ.comap Subtype.val := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
    _ = ∫ p, H p ∂ν := by
      have h := hPolar.integral_comp e.measurableEmbedding H
      change (∫ x : Punct, (H ∘ e) x ∂μ.comap Subtype.val) = ∫ p, H p ∂ν at h
      simpa only [hPull] using h
    _ = ∫ θ : Circle, (∫ s in 0..R, s * f (s • (θ : Plane))) ∂radialSphereArea 1 := by
      rw [integral_prod H hInt]
      exact integral_congr_ae (ae_of_all _ hSection)
    _ = _ := by
      rw [radial_circle_integral_param hA, intervalIntegral.integral_of_le (by positivity)]
      rw [integral_Ioc_eq_integral_Ioo, integral_Ico_eq_integral_Ioo]

end MathLibrary.GeometricMeasureTheory
