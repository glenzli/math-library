import MathLibrary.GeometricMeasureTheory.RadialGraphSymmetricDifference.RadialGraphSymmetricDifference
import Mathlib.MeasureTheory.Integral.Prod

namespace MathLibrary.GeometricMeasureTheory

open Filter MeasureTheory Metric Set
open scoped ENNReal

local notation "𝔼[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "𝕊[" d "]" => sphere (0 : 𝔼[d]) 1
local notation "Rays" => Ioi (0 : ℝ)

/-- The position vector is Bochner integrable over the actual continuous radial domain. -/
theorem integrableOn_radial_graph_position {d : ℕ} {r : 𝕊[d] → ℝ} (hr : Continuous r) :
    IntegrableOn (fun x : 𝔼[d] => x) (radial_graph_domain r) (volume : Measure 𝔼[d]) := by
  obtain ⟨R, hR⟩ := isCompact_univ.exists_bound_of_continuousOn hr.continuousOn
  have hSub : radial_graph_domain r ⊆ closedBall (0 : 𝔼[d]) R := by
    rintro x ⟨θ, t, ht, hlt, rfl⟩
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht,
      mem_sphere_zero_iff_norm.mp θ.property, mul_one]
    exact hlt.le.trans ((le_abs_self (r θ)).trans (by simpa only [Real.norm_eq_abs] using hR θ (mem_univ θ)))
  exact (continuous_id.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set hSub

/-- The weighted sphere position vector is Bochner integrable against its normalized Hausdorff measure. -/
theorem integrable_radial_graph_position_moment {m : ℕ} {r : 𝕊[m + 1] → ℝ} (hr : Continuous r) :
    Integrable (fun θ => r θ ^ (m + 2) • (θ : 𝔼[m + 1])) (radialSphereArea m) :=
  ((hr.pow _).smul continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem integral_volumeIoiPow_Iio_weight {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (n : ℕ) (a : Rays) (f : Rays → V) :
    (∫ t in Iio a, f t ∂Measure.volumeIoiPow n) =
      ∫ t in Iio a, (t.val ^ n) • f t ∂(volume : Measure ℝ).comap Subtype.val := by
  have hMeas : Measurable (fun t : Rays => ENNReal.ofReal (t.val ^ n)) :=
    (measurable_subtype_coe.pow_const _).ennreal_ofReal
  rw [Measure.volumeIoiPow, setIntegral_withDensity_eq_setIntegral_toReal_smul hMeas
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f measurableSet_Iio]
  exact setIntegral_congr_fun measurableSet_Iio fun t _ => by
    rw [ENNReal.toReal_ofReal (pow_nonneg t.property.le _)]

/-- The factor `t` in the position vector raises the exponent of the polar radial measure by one. -/
theorem radial_volumeIoiPow_position_Iio {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (m : ℕ) (a : Rays) (v : V) :
    (∫ t in Iio a, t.val • v ∂Measure.volumeIoiPow m) = (a.val ^ (m + 2) / ((m + 2 : ℕ) : ℝ)) • v := by
  calc
    _ = ∫ t in Iio a, (t.val ^ m) • (t.val • v) ∂(volume : Measure ℝ).comap Subtype.val :=
      integral_volumeIoiPow_Iio_weight m a _
    _ = ∫ t in Iio a, t.val ^ (m + 1) • v ∂(volume : Measure ℝ).comap Subtype.val := by
      exact setIntegral_congr_fun measurableSet_Iio fun t _ => by rw [smul_smul, ← pow_succ]
    _ = ∫ _ in Iio a, v ∂Measure.volumeIoiPow (m + 1) := (integral_volumeIoiPow_Iio_weight (m + 1) a _).symm
    _ = _ := by
      rw [setIntegral_const, measureReal_def, Measure.volumeIoiPow_apply_Iio,
        ENNReal.toReal_ofReal (div_nonneg (pow_nonneg a.property.le _) (by positivity))]
      norm_num [Nat.cast_add, add_assoc]

private def positionUnder {d : ℕ} (r : 𝕊[d] → ℝ) : Set (𝕊[d] × Rays) :=
  {p | p.2.val < r p.1}

private def polarPosition {d : ℕ} (p : 𝕊[d] × Rays) : 𝔼[d] := p.2.val • (p.1 : 𝔼[d])

/-- The actual position integral of a continuous positive radial graph.
The angular measure is the normalized Hausdorff measure on the unit sphere.

Math Workspace anchor: h-f3df72fe980b360c
-/
theorem integral_radial_graph_position {m : ℕ} {r : 𝕊[m + 1] → ℝ} (hr : Continuous r)
    (hpos : ∀ θ, 0 < r θ) :
    (∫ x in radial_graph_domain r, x ∂(volume : Measure 𝔼[m + 1])) =
      (1 / ((m + 2 : ℕ) : ℝ)) • ∫ θ, (r θ ^ (m + 2)) • (θ : 𝔼[m + 1]) ∂radialSphereArea m := by
  classical
  let μ : Measure 𝔼[m + 1] := volume
  let Punct := ({0}ᶜ : Set 𝔼[m + 1])
  let e := homeomorphUnitSphereProd 𝔼[m + 1]
  let F := (radial_graph_domain r).indicator (fun x : 𝔼[m + 1] => x)
  let H := (positionUnder r).indicator polarPosition
  let ν := (radialSphereArea m).prod (Measure.volumeIoiPow m)
  have hPunct : MeasurableSet Punct := (measurableSet_singleton _).compl
  have hOrigin : μ.restrict Punct = μ := restrict_compl_singleton 0
  have hPolar := μ.measurePreserving_homeomorphUnitSphereProd
  rw [show Module.finrank ℝ 𝔼[m + 1] - 1 = m by simp,
    show μ.toSphere = radialSphereArea m from volume_unitSphere_measure_eq_normalized_hausdorff m] at hPolar
  have hPull : (fun x : Punct => F x) = fun x : Punct => H (e x) := by
    funext x
    have hMem : (x : 𝔼[m + 1]) ∈ radial_graph_domain r ↔ e x ∈ positionUnder r := by
      rw [mem_radial_graph_domain_polar, ← homeomorphUnitSphereProd_apply_snd_coe]
      rfl
    by_cases hx : (x : 𝔼[m + 1]) ∈ radial_graph_domain r
    · unfold F H
      rw [indicator_of_mem hx, indicator_of_mem (hMem.mp hx)]
      exact (congrArg Subtype.val (e.symm_apply_apply x)).symm.trans
        (homeomorphUnitSphereProd_symm_apply_coe _ (e x))
    · unfold F H
      rw [indicator_of_notMem hx, indicator_of_notMem (hMem.not.mp hx)]
  have hFInt : Integrable F μ := (integrable_indicator_iff (measurableSet_radial_graph_domain hr)).2
    (integrableOn_radial_graph_position hr)
  have hOn : IntegrableOn F Punct μ := by rwa [IntegrableOn, hOrigin]
  have hCutInt : Integrable (fun x : Punct => F x) (μ.comap Subtype.val) :=
    (integrableOn_iff_comap_subtypeVal hPunct).1 hOn
  have hHInt : Integrable H ν := (hPolar.integrable_comp_emb (Homeomorph.measurableEmbedding _)).mp
    (by rwa [Function.comp_def, ← hPull])
  calc
    _ = ∫ x, F x ∂μ := (integral_indicator (measurableSet_radial_graph_domain hr)).symm
    _ = ∫ x : Punct, F x ∂μ.comap Subtype.val := by rw [integral_subtype_comap hPunct, hOrigin]
    _ = ∫ p, H p ∂ν := by
      rw [hPull]
      exact hPolar.integral_comp (Homeomorph.measurableEmbedding _) H
    _ = ∫ θ, ∫ t, H (θ, t) ∂Measure.volumeIoiPow m ∂radialSphereArea m := integral_prod H hHInt
    _ = ∫ θ, (r θ ^ (m + 2) / ((m + 2 : ℕ) : ℝ)) • (θ : 𝔼[m + 1]) ∂radialSphereArea m := by
      apply integral_congr_ae
      filter_upwards with θ
      let a : Rays := ⟨r θ, hpos θ⟩
      have hs : (fun t : Rays => H (θ, t)) = (Iio a).indicator (fun t : Rays => t.val • (θ : 𝔼[m + 1])) := rfl
      rw [hs, integral_indicator measurableSet_Iio]
      exact radial_volumeIoiPow_position_Iio m a (θ : 𝔼[m + 1])
    _ = _ := by
      have h (θ : 𝕊[m + 1]) : (r θ ^ (m + 2) / ((m + 2 : ℕ) : ℝ)) • (θ : 𝔼[m + 1]) =
          (1 / ((m + 2 : ℕ) : ℝ)) • ((r θ ^ (m + 2)) • (θ : 𝔼[m + 1])) := by
        rw [smul_smul, one_div, div_eq_mul_inv, mul_comm (r θ ^ (m + 2))]
      simp_rw [h]
      rw [integral_smul]

end MathLibrary.GeometricMeasureTheory
