import MathLibrary.GeometricMeasureTheory.NestedDisksVariation.PlanarDiskPolarIntegral
import MathLibrary.GeometricMeasureTheory.RadialGraphVolume.RadialGraphVolume
import MathLibrary.GeometricMeasureTheory.RieszProjection.PlanarScalarProjection

noncomputable section

open Filter Function MathLibrary.Analysis MeasureTheory Metric Set
open scoped ENNReal Topology

namespace MathLibrary.GeometricMeasureTheory

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Circle" => sphere (0 : Plane) 1
local notation "Ray" => Ioi (0 : ℝ)
local notation "Turn" => Ico (0 : ℝ) (2 * Real.pi)
local notation "γ" => unit_circle_parametrization

private theorem gamma_norm (t : ℝ) : ‖γ t‖ = 1 := norm_planeUnitDirection t

/-- Positive points on an actual ray are in the radial graph domain precisely
below the radius on that ray. -/
theorem planar_radial_graph_mem_ray {r : Circle → ℝ} (θ : Circle) {s : ℝ} (hs : 0 < s) :
    s • (θ : Plane) ∈ radial_graph_domain r ↔ s < r θ := by
  constructor
  · rintro ⟨φ, t, ht, htr, heq⟩
    have hφ := mem_sphere_zero_iff_norm.mp φ.property
    have hθ := mem_sphere_zero_iff_norm.mp θ.property
    have hNorm := congrArg norm heq
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ht, Real.norm_of_nonneg hs.le, hφ, hθ,
      mul_one, mul_one] at hNorm
    subst t
    have hEqDirections : φ = θ := Subtype.ext ((smul_right_injective Plane hs.ne') heq)
    simpa [hEqDirections] using htr
  · exact fun h => ⟨θ, s, hs.le, h, rfl⟩

/-- The true weighted planar change of variables for a positive radial graph.
The Cartesian integral and both polar integrals are ordinary Bochner integrals. -/
theorem planar_radial_graph_polar_integral {ρ f : Plane → ℝ} (hρ : Continuous ρ) (hf : Continuous f)
    (hpos : ∀ θ : Circle, 0 < ρ θ.val) {M : ℝ} (hM : ∀ θ : Circle, ρ θ.val ≤ M) :
    (∫ x in radial_graph_domain (fun θ : Circle => ρ θ.val), f x) =
      ∫ t in 0..(2 * Real.pi), ∫ s in 0..(ρ (γ t)), s * f (s • γ t) := by
  let r (θ : Circle) := ρ θ.val
  let E := radial_graph_domain r
  let E₀ : Set Plane := E \ {0}
  let Punct : Set Plane := ({0} : Set Plane)ᶜ
  let μ : Measure Plane := volume
  let e := homeomorphUnitSphereProd Plane
  let G : Plane → ℝ := E₀.indicator f
  let H (p : Circle × Ray) := G ((e.symm p : Punct) : Plane)
  let U : Set (Circle × Ray) := {p | (p.2 : ℝ) < r p.1}
  let ν := (radialSphereArea 1).prod (Measure.volumeIoiPow 1)
  have hU : MeasurableSet U :=
    measurableSet_lt (measurable_subtype_coe.comp measurable_snd)
      ((hρ.measurable.comp measurable_subtype_coe).comp measurable_fst)
  have hImage : (Subtype.val : Punct → Plane) '' (e ⁻¹' U) = E₀ := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨?_, z.property⟩
      have heq : ((e.symm (e z) : Punct) : Plane) = ((e z).2 : ℝ) • ((e z).1 : Plane) :=
        homeomorphUnitSphereProd_symm_apply_coe _ (e z)
      rw [e.symm_apply_apply] at heq
      rw [heq]
      exact (planar_radial_graph_mem_ray (e z).1 (e z).2.property).2 hz
    · rintro ⟨hx, hx₀⟩
      let z : Punct := ⟨x, hx₀⟩
      refine ⟨z, ?_, rfl⟩
      have heq := homeomorphUnitSphereProd_symm_apply_coe Plane (e z)
      rw [e.symm_apply_apply] at heq
      change (z : Plane) ∈ E at hx
      rw [heq] at hx
      exact (planar_radial_graph_mem_ray (e z).1 (e z).2.property).1 hx
  have hEmb := MeasurableEmbedding.subtype_coe (measurableSet_singleton (0 : Plane)).compl
  have hE₀ : MeasurableSet E₀ := by
    rw [← hImage]
    exact hEmb.measurableSet_image.mpr (e.measurable hU)
  have hBound : E₀ ⊆ closedBall (0 : Plane) M := by
    rintro x ⟨⟨θ, s, hs, hsr, rfl⟩, _⟩
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hs,
      mem_sphere_zero_iff_norm.mp θ.property, mul_one]
    exact hsr.le.trans (hM θ)
  have hPolar := μ.measurePreserving_homeomorphUnitSphereProd
  rw [show Module.finrank ℝ Plane - 1 = 1 by simp,
    show μ.toSphere = radialSphereArea 1 from volume_unitSphere_measure_eq_normalized_hausdorff 1] at hPolar
  have hG : Integrable G μ := ((hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
    hBound).integrable_indicator hE₀
  have hPull : H ∘ e = fun x : Punct => G x := by ext x; simp [H]
  have hInt : Integrable H ν := by
    apply (hPolar.integrable_comp_emb e.measurableEmbedding).mp
    rw [hPull]
    change Integrable (G ∘ (Subtype.val : Punct → Plane)) _
    rw [← hEmb.integrable_map_iff, map_comap_subtype_coe (measurableSet_singleton _).compl,
      restrict_compl_singleton]
    exact hG
  have hDensity : Measurable (fun s : Ray => ENNReal.ofReal (s.val ^ (1 : ℕ))) :=
    (measurable_subtype_coe.pow_const _).ennreal_ofReal
  have hSection (θ : Circle) :
      (∫ s : Ray, H (θ, s) ∂Measure.volumeIoiPow 1) =
        ∫ s in Ioo 0 (r θ), s * f (s • (θ : Plane)) := by
    rw [Measure.volumeIoiPow,
      integral_withDensity_eq_integral_toReal_smul hDensity
        (ae_of_all _ fun s => ENNReal.ofReal_lt_top) (fun s => H (θ, s))]
    have hEH (s : Ray) : H (θ, s) = G (s.val • (θ : Plane)) := by
      dsimp only [H]
      rw [homeomorphUnitSphereProd_symm_apply_coe]
    simp_rw [hEH, pow_one, ENNReal.toReal_ofReal (le_of_lt (Subtype.property _)), smul_eq_mul]
    rw [integral_subtype_comap measurableSet_Ioi (fun s : ℝ => s * G (s • (θ : Plane))),
      ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    exact ae_of_all _ fun s => by
      by_cases hs : 0 < s
      · have hp : s • (θ : Plane) ∈ E₀ ↔ s < r θ := by
          have hn : ‖s • (θ : Plane)‖ = s := by
            rw [norm_smul, Real.norm_of_nonneg hs.le, mem_sphere_zero_iff_norm.mp θ.property, mul_one]
          refine ⟨fun h => (planar_radial_graph_mem_ray θ hs).1 h.1, fun h => ⟨?_, ?_⟩⟩
          · exact (planar_radial_graph_mem_ray θ hs).2 h
          · exact norm_ne_zero_iff.mp (hn.trans_ne hs.ne')
        by_cases hsr : s < r θ
        · simp [G, hs, indicator_of_mem (hp.mpr hsr), indicator_of_mem (show s ∈ Ioo 0 (r θ) from ⟨hs, hsr⟩)]
        · simp [G, hs, indicator_of_notMem (mt hp.mp hsr),
            indicator_of_notMem (show s ∉ Ioo 0 (r θ) from fun h => hsr h.2)]
      · exact (indicator_of_notMem (show s ∉ Ioi (0 : ℝ) from hs) _).trans
          (indicator_of_notMem (show s ∉ Ioo (0 : ℝ) (r θ) from fun h => hs h.1) _).symm
  let K (θ : Plane) := ∫ s in Ioo 0 (ρ θ), s * f (s • θ)
  have hK : Measurable K := by
    let D : Set (Plane × ℝ) := {p | 0 < p.2 ∧ p.2 < ρ p.1}
    have hD : MeasurableSet D := (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (hρ.measurable.comp measurable_fst))
    have hCont : Continuous (fun p : Plane × ℝ => p.2 * f (p.2 • p.1)) := by fun_prop
    have h := ((hCont.measurable.indicator hD).stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure ℝ))).measurable
    convert h using 1
    funext θ
    dsimp only [K]
    rw [← integral_indicator measurableSet_Ioo]
    rfl
  have hΓpos (t : ℝ) : 0 < ρ (γ t) := hpos ⟨γ t, mem_sphere_zero_iff_norm.mpr (gamma_norm t)⟩
  calc
    (∫ x in E, f x) = ∫ x in E₀, f x := by
      change (∫ x in E, f x) = ∫ x in E \ {0}, f x
      apply setIntegral_congr_set
      have hNZ : ∀ᵐ x : Plane ∂volume, x ≠ 0 := by
        rw [ae_iff]
        simpa only [ne_eq, not_not, setOf_eq_eq_singleton] using measure_singleton (0 : Plane)
      filter_upwards [hNZ] with x hx
      exact propext ⟨fun h => ⟨h, hx⟩, fun h => h.1⟩
    _ = ∫ x, G x ∂μ := (integral_indicator hE₀).symm
    _ = ∫ x : Punct, G x ∂μ.comap Subtype.val := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
    _ = ∫ p, H p ∂ν := by
      have h := hPolar.integral_comp e.measurableEmbedding H
      change (∫ x : Punct, (H ∘ e) x ∂μ.comap Subtype.val) = ∫ p, H p ∂ν at h
      simpa only [hPull] using h
    _ = ∫ θ : Circle, K θ.val ∂radialSphereArea 1 := by
      rw [integral_prod H hInt]
      exact integral_congr_ae (ae_of_all _ hSection)
    _ = _ := by
      rw [radial_circle_integral_param hK, intervalIntegral.integral_of_le (by positivity)]
      rw [integral_Ioc_eq_integral_Ioo, integral_Ico_eq_integral_Ioo]
      apply integral_congr_ae
      exact ae_of_all _ fun t => by
        change K (γ t) = ∫ s in 0..(ρ (γ t)), s * f (s • γ t)
        rw [intervalIntegral.integral_of_le (hΓpos t).le, integral_Ioc_eq_integral_Ioo]

end MathLibrary.GeometricMeasureTheory
