import MathLibrary.GeometricMeasureTheory.RadialGraphPositionIntegral.RadialGraphPositionIntegral

/-! # The first absolute coordinate moment in physical polar coordinates -/

open MeasureTheory Metric Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)
local notation "𝕊[" m "]" => sphere (0 : 𝔼[m + 1]) 1
local notation "Rays" => Ioi (0 : ℝ)

/-- The absolute first moment of a unit ball in polar coordinates, using the
true normalized Hausdorff area on the physical sphere. -/
theorem bv_unit_ball_first_coordinate_polar (m : ℕ) :
    (∫ x in ball (0 : 𝔼[m + 1]) 1, |x 0|) =
      (1 / ((m + 2 : ℕ) : ℝ)) * (∫ θ : 𝕊[m], |θ.val 0| ∂radialSphereArea m) := by
  let μ : Measure 𝔼[m + 1] := volume
  let Punct := ({0}ᶜ : Set 𝔼[m + 1])
  let e := homeomorphUnitSphereProd 𝔼[m + 1]
  let a : Rays := ⟨1, zero_lt_one' ℝ⟩
  let F := (ball (0 : 𝔼[m + 1]) 1).indicator (fun x : 𝔼[m + 1] => |x 0|)
  let H (p : 𝕊[m] × Rays) :=
    (Iio a).indicator (fun t : Rays => t.val • |p.1.val 0|) p.2
  let ν := (radialSphereArea m).prod (Measure.volumeIoiPow m)
  have hPunct : MeasurableSet Punct := (measurableSet_singleton _).compl
  have hOrigin : μ.restrict Punct = μ := restrict_compl_singleton 0
  have hPolar := μ.measurePreserving_homeomorphUnitSphereProd
  rw [show Module.finrank ℝ 𝔼[m + 1] - 1 = m by simp,
    show μ.toSphere = radialSphereArea m from volume_unitSphere_measure_eq_normalized_hausdorff m] at hPolar
  have hPull : (fun x : Punct => F x) = fun x : Punct => H (e x) := by
    funext x
    have hMem : (x : 𝔼[m + 1]) ∈ ball 0 1 ↔ (e x).2 ∈ Iio a := by
      rw [mem_ball_zero_iff, Set.mem_Iio]
      change ‖(x : 𝔼[m + 1])‖ < 1 ↔ ((e x).2 : ℝ) < 1
      rw [homeomorphUnitSphereProd_apply_snd_coe]
    have hVec : (x : 𝔼[m + 1]) = (e x).2.val • ((e x).1 : 𝔼[m + 1]) :=
      (congrArg Subtype.val (e.symm_apply_apply x)).symm.trans
        (homeomorphUnitSphereProd_symm_apply_coe _ (e x))
    by_cases hx : (x : 𝔼[m + 1]) ∈ ball 0 1
    · unfold F H
      rw [indicator_of_mem hx, indicator_of_mem (hMem.mp hx)]
      have hCoord : (x : 𝔼[m + 1]) 0 = ((e x).2.val • ((e x).1 : 𝔼[m + 1])) 0 :=
        congrArg (fun z : 𝔼[m + 1] => z 0) hVec
      have ht : 0 < ((e x).2 : ℝ) := (e x).2.property
      simp only [hCoord, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht]
    · unfold F H
      rw [indicator_of_notMem hx, indicator_of_notMem (hMem.not.mp hx)]
  have hFCont : Continuous (fun x : 𝔼[m + 1] => |x 0|) :=
    (PiLp.continuous_apply 2 (fun _ : Fin (m + 1) => ℝ) 0).abs
  have hFInt : Integrable F μ :=
    (hFCont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : 𝔼[m + 1]) 1)).mono_set
      ball_subset_closedBall |>.integrable_indicator measurableSet_ball
  have hOn : IntegrableOn F Punct μ := by rwa [IntegrableOn, hOrigin]
  have hCutInt : Integrable (fun x : Punct => F x) (μ.comap Subtype.val) :=
    (integrableOn_iff_comap_subtypeVal hPunct).1 hOn
  have hHInt : Integrable H ν := (hPolar.integrable_comp_emb (Homeomorph.measurableEmbedding _)).mp
    (by rwa [Function.comp_def, ← hPull])
  have hInner (θ : 𝕊[m]) :
      (∫ t, H (θ, t) ∂Measure.volumeIoiPow m) =
        (1 / ((m + 2 : ℕ) : ℝ)) * |θ.val 0| := by
    have hs : (fun t : Rays => H (θ, t)) = (Iio a).indicator (fun t : Rays => t.val • |θ.val 0|) := rfl
    rw [hs, integral_indicator measurableSet_Iio]
    simpa only [a, one_pow, smul_eq_mul] using radial_volumeIoiPow_position_Iio m a |θ.val 0|
  calc
    _ = ∫ x, F x ∂μ := (integral_indicator measurableSet_ball).symm
    _ = ∫ x : Punct, F x ∂μ.comap Subtype.val := by rw [integral_subtype_comap hPunct, hOrigin]
    _ = ∫ p, H p ∂ν := by
      rw [hPull]
      exact hPolar.integral_comp (Homeomorph.measurableEmbedding _) H
    _ = ∫ θ, ∫ t, H (θ, t) ∂Measure.volumeIoiPow m ∂radialSphereArea m := integral_prod H hHInt
    _ = _ := by simp_rw [hInner, integral_const_mul]

end MathLibrary.GeometricMeasureTheory
