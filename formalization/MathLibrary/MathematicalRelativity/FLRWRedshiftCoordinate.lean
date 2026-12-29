import MathLibrary.MathematicalRelativity.FLRWPhotonDistances
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.Order.Compact

/-! The FLRW redshift coordinate obtained by inverting the cosmic-time redshift. -/

open Filter Set MeasureTheory
open scoped Topology Interval

namespace MathLibrary.MathematicalRelativity

/-- Redshift associated with a fixed receiving time and a variable cosmic emission time.
Math Workspace anchor: h-7246499826d871d2 -/
noncomputable def flrwTemporalRedshift (a : ℝ → ℝ) (obs t : ℝ) : ℝ := a obs / a t - 1

/-- The Hubble rate with respect to actual cosmic time.
Math Workspace anchor: h-7246499826d871d2 -/
noncomputable def flrwCosmicHubble (a : ℝ → ℝ) (t : ℝ) : ℝ := deriv a t / a t

/-- The derivative of temporal redshift on a regular positive-scale epoch.
Math Workspace anchor: h-7246499826d871d2 -/
theorem flrw_temporal_redshift_derivative {a : ℝ → ℝ} (obs : ℝ) {t : ℝ}
    (ha : 0 < a t) (hDiff : DifferentiableAt ℝ a t) :
    HasDerivAt (flrwTemporalRedshift a obs)
      (-(1 + flrwTemporalRedshift a obs t) * flrwCosmicHubble a t) t := by
  have h := ((hDiff.hasDerivAt.inv ha.ne').const_mul (a obs)).sub_const 1
  simpa only [flrwTemporalRedshift, flrwCosmicHubble, div_eq_mul_inv] using (show
    HasDerivAt (fun q => a obs * (a q)⁻¹ - 1)
      (-(1 + (a obs * (a t)⁻¹ - 1)) * (deriv a t * (a t)⁻¹)) t by
        convert h using 1
        field_simp [ha.ne']
        ring)

/-- On a strictly expanding smooth epoch, the redshift coordinate has an actual continuous
inverse on the whole interval from zero to the source redshift.
Math Workspace anchor: h-7246499826d871d2 -/
theorem flrw_temporal_redshift_inverse {a : ℝ → ℝ} {em obs : ℝ} (h : em < obs)
    (hA : ∀ t ∈ Icc em obs, 0 < a t ∧ 0 < deriv a t ∧ ContDiffAt ℝ 1 a t) :
    let z := flrwTemporalRedshift a obs
    let J := Icc 0 (z em)
    z obs = 0 ∧ StrictAntiOn z (Icc em obs) ∧ MapsTo z (Icc em obs) J ∧
    ∃ tOfZ : ℝ → ℝ, ContinuousOn tOfZ J ∧ MapsTo tOfZ J (Icc em obs) ∧
      (∀ t ∈ Icc em obs, tOfZ (z t) = t) ∧ ∀ r ∈ J, z (tOfZ r) = r := by
  classical
  let z := flrwTemporalRedshift a obs
  let M := Icc em obs
  let J := Icc 0 (z em)
  have hO : obs ∈ M := ⟨h.le, le_rfl⟩
  have haO := (hA obs hO).1
  have hzO : z obs = 0 := by simp [z, flrwTemporalRedshift, div_self haO.ne']
  have hDerivative (t : ℝ) (ht : t ∈ M) := flrw_temporal_redshift_derivative obs (hA t ht).1
    ((hA t ht).2.2.differentiableAt (by norm_num))
  have hCont : ContinuousOn z M := fun t ht => (hDerivative t ht).continuousAt.continuousWithinAt
  have hAnti : StrictAntiOn z M := strictAntiOn_of_deriv_neg (convex_Icc em obs) hCont (fun t ht => by
    have hv : t ∈ M := interior_subset ht
    rw [(hDerivative t hv).deriv]
    have hplus : 1 + flrwTemporalRedshift a obs t = a obs/a t := by simp [flrwTemporalRedshift]
    rw [hplus, flrwCosmicHubble]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (div_pos haO (hA t hv).1))
      (div_pos (hA t hv).2.1 (hA t hv).1))
  have hImg : z '' M = J := by
    change z '' Icc em obs = Icc 0 (z em)
    rw [hCont.image_Icc_of_antitoneOn h.le hAnti.antitoneOn, hzO]
  have hMap : MapsTo z M J := mapsTo_iff_image_subset.mpr hImg.le
  let F : M → J := fun t => ⟨z t, hMap t.property⟩
  have hFinj : Function.Injective F := by
    intro v w hEq
    exact Subtype.ext (hAnti.injOn v.property w.property (congrArg Subtype.val hEq))
  have hFsurj : Function.Surjective F := by
    intro x
    have hx : x.val ∈ z '' M := hImg.symm ▸ x.property
    obtain ⟨t, ht, htz⟩ := hx
    exact ⟨⟨t, ht⟩, Subtype.ext htz⟩
  have hFCont : Continuous F := hCont.restrict.subtype_mk _
  let E := Equiv.ofBijective F ⟨hFinj, hFsurj⟩
  letI : CompactSpace M := isCompact_iff_compactSpace.mp isCompact_Icc
  have hE : Continuous E := hFCont
  let homeo := hE.homeoOfEquivCompactToT2
  let inv : ℝ → ℝ := fun r => if hr : r ∈ J then (homeo.symm ⟨r, hr⟩).val else obs
  have hinvCont : ContinuousOn inv J := by
    apply continuousOn_iff_continuous_restrict.mpr
    have hC : Continuous (fun r : J => (homeo.symm r).val) := continuous_subtype_val.comp homeo.symm.continuous
    convert hC using 1
    funext r
    exact dif_pos r.property
  have hinvMap : MapsTo inv J M := by
    intro r hr
    rw [show inv r = (homeo.symm ⟨r, hr⟩).val from dif_pos hr]
    exact (homeo.symm ⟨r, hr⟩).property
  refine ⟨hzO, hAnti, hMap, inv, hinvCont, hinvMap, ?_, ?_⟩
  · intro t ht
    rw [show inv (z t) = (homeo.symm (F ⟨t, ht⟩)).val from dif_pos (hMap ht)]
    exact congrArg Subtype.val (homeo.symm_apply_apply ⟨t, ht⟩)
  · intro r hr
    rw [show inv r = (homeo.symm ⟨r, hr⟩).val from dif_pos hr]
    exact congrArg Subtype.val (homeo.apply_symm_apply ⟨r, hr⟩)

/-- The actual conformal distance rewritten in the monotone redshift coordinate, and the angular
distance at every corresponding regular point. The Hubble integrand uses the continuous cosmic-time
inverse built from the same expanding epoch.
Math Workspace anchor: h-7246499826d871d2 -/
theorem flrw_distance_as_redshift {a : ℝ → ℝ} {em obs : ℝ} (h : em < obs)
    (hA : ∀ t ∈ Icc em obs, 0 < a t ∧ 0 < deriv a t ∧ ContDiffAt ℝ 1 a t) :
    let z := flrwTemporalRedshift a obs
    let J := Icc 0 (z em)
    ∃ tOfZ : ℝ → ℝ, ContinuousOn tOfZ J ∧ MapsTo tOfZ J (Icc em obs) ∧
      (∀ t ∈ Icc em obs, tOfZ (z t) = t) ∧
      ∀ r ∈ J,
        z (tOfZ r) = r ∧
        (∫ t in tOfZ r..obs, (a t)⁻¹) = (1/a obs) *
          (∫ w in 0..r, (flrwCosmicHubble a (tOfZ w))⁻¹) ∧
        ∀ K (sky : OpticalScreenMatrix), sky.det ≠ 0 →
          0 < flrwSpatialRadius K (∫ t in tOfZ r..obs, (a t)⁻¹) →
          flrwAngularDiameterDistance
            (a (tOfZ r) * flrwSpatialRadius K (∫ t in tOfZ r..obs, (a t)⁻¹)) sky =
              a obs / (1+r) * flrwSpatialRadius K (∫ t in tOfZ r..obs, (a t)⁻¹) := by
  let z := flrwTemporalRedshift a obs
  let I := Icc em obs
  let J := Icc 0 (z em)
  obtain ⟨hzO, _, hzMap, k, hkCont, hkMap, hkLeft, hkRight⟩ := flrw_temporal_redshift_inverse h hA
  change z obs = 0 at hzO
  change MapsTo z I J at hzMap
  change ContinuousOn k J at hkCont
  change MapsTo k J I at hkMap
  change ∀ t ∈ I, k (z t) = t at hkLeft
  change ∀ r ∈ J, z (k r) = r at hkRight
  have hObs : obs ∈ I := ⟨h.le, le_rfl⟩
  have hposObs := (hA obs hObs).1
  have hDiff (t : ℝ) (ht : t ∈ I) := (hA t ht).2.2.differentiableAt (by norm_num)
  have hPlus (t : ℝ) : 1+z t = a obs/a t := by simp [z, flrwTemporalRedshift]
  have hAc : ContinuousOn a I := fun t ht => (hDiff t ht).continuousAt.continuousWithinAt
  have hDAc : ContinuousOn (deriv a) I := fun t ht =>
    ((hA t ht).2.2.derivWithin (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  have hHubPos (t : ℝ) (ht : t ∈ I) : 0 < flrwCosmicHubble a t :=
    div_pos (hA t ht).2.1 (hA t ht).1
  have hHubbleContinuous : ContinuousOn (flrwCosmicHubble a) I := by
    exact hDAc.div hAc (fun t ht => (hA t ht).1.ne')
  let g : ℝ → ℝ := fun w => (flrwCosmicHubble a (k w))⁻¹
  have hg : ContinuousOn g J := (hHubbleContinuous.comp hkCont hkMap).inv₀ (fun w hw => (hHubPos _ (hkMap hw)).ne')
  let zd : ℝ → ℝ := fun t => -(1+z t) * flrwCosmicHubble a t
  have hZd (t : ℝ) (ht : t ∈ I) : HasDerivAt z (zd t) t :=
    flrw_temporal_redshift_derivative obs (hA t ht).1 (hDiff t ht)
  have hzCont : ContinuousOn z I := fun t ht => (hZd t ht).continuousAt.continuousWithinAt
  have hZdCont : ContinuousOn zd I :=
    ((continuousOn_const.add hzCont).neg).mul hHubbleContinuous
  refine ⟨k, hkCont, hkMap, hkLeft, ?_⟩
  intro r hr
  have hkr := hkMap hr
  have hkrObs : k r ≤ obs := hkr.2
  have hIntSub : uIcc (k r) obs ⊆ I := by
    rw [uIcc_of_le hkrObs]
    exact Icc_subset_Icc_left hkr.1
  have hSub := intervalIntegral.integral_comp_mul_deriv' (a := k r) (b := obs) (f := z) (f' := zd) (g := g)
    (fun q hq => hZd q (hIntSub hq)) (hZdCont.mono hIntSub)
    (hg.mono (mapsTo_iff_image_subset.mp (fun q hq => hzMap (hIntSub hq))))
  have hFunEq : (∫ q in k r..obs, (g ∘ z) q * zd q) =
      ∫ q in k r..obs, -(a obs * (a q)⁻¹) := by
    apply intervalIntegral.integral_congr
    intro q hq
    have hqI := hIntSub hq
    simp only [g, zd, Function.comp_apply, hkLeft q hqI]
    rw [hPlus, inv_mul_eq_div]
    field_simp [(hA q hqI).1.ne', (hHubPos q hqI).ne']
  rw [hFunEq, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, hkRight r hr, hzO,
    intervalIntegral.integral_symm 0 r] at hSub
  have hIntegral : (∫ t in k r..obs, (a t)⁻¹) = (1/a obs) * (∫ w in 0..r, g w) := by
    have hMul := neg_injective hSub
    calc
      (∫ t in k r..obs, (a t)⁻¹) = (∫ w in 0..r, g w) / a obs :=
        (eq_div_iff hposObs.ne').mpr (by simpa only [mul_comm] using hMul)
      _ = (1/a obs) * (∫ w in 0..r, g w) := by simp [div_eq_mul_inv, mul_comm]
  refine ⟨hkRight r hr, hIntegral, ?_⟩
  intro K sky hSky hR
  have hval : a (k r) = a obs / (1+r) := by
    have hm : 1+r = a obs/a (k r) := by
      calc
        1+r = 1+z (k r) := by rw [hkRight r hr]
        _ = _ := hPlus (k r)
    rw [hm, div_div_eq_mul_div, mul_comm, mul_div_cancel_right₀ _ hposObs.ne']
  rw [flrw_angular_diameter_distance_eq (mul_pos (hA _ hkr).1 hR) hSky, hval]

end MathLibrary.MathematicalRelativity
