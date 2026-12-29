import MathLibrary.GeometricMeasureTheory.FractionalCutoffTail.FractionalTranslationL1
import MathLibrary.GeometricMeasureTheory.RadialGraphVolume.RadialSphereArea
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

open Filter Function MeasureTheory Metric Set
open scoped ENNReal

local notation "𝔼[" m "]" => EuclideanSpace ℝ (Fin (m + 1))
local notation "𝕊[" m "]" => sphere (0 : 𝔼[m]) 1
local notation "Ray" => Ioi (0 : ℝ)

/-- The Euclidean fractional kernel in dimension m+1. -/
def euclideanFractionalKernel (m : ℕ) (s : ℝ) (x y : 𝔼[m]) : ℝ≥0∞ :=
  ENNReal.ofReal (‖x - y‖ ^ (-(((m + 1 : ℕ) : ℝ) + s)))

/-- The Slobodeckij seminorm as a nonnegative integral against actual product volume. -/
def euclideanSlobodeckijSeminorm (m : ℕ) (s : ℝ) (u : 𝔼[m] → ℝ) : ℝ≥0∞ :=
  ∫⁻ p : 𝔼[m] × 𝔼[m], ENNReal.ofReal |u p.1 - u p.2| * euclideanFractionalKernel m s p.1 p.2
    ∂(volume : Measure 𝔼[m]).prod volume

/-- The kernel form of the Slobodeckij integrand agrees with the real quotient
lifted to the nonnegative extended reals. The numerator is zero on the diagonal. -/
theorem euclidean_fractional_integrand_eq_div {m : ℕ} (s : ℝ) (u : 𝔼[m] → ℝ) (x y : 𝔼[m]) :
    ENNReal.ofReal |u x - u y| * euclideanFractionalKernel m s x y =
      ENNReal.ofReal (|u x - u y| / ‖x - y‖ ^ (((m + 1 : ℕ) : ℝ) + s)) := by
  rw [euclideanFractionalKernel, Real.rpow_neg (norm_nonneg _), ← ENNReal.ofReal_mul (abs_nonneg _),
    div_eq_mul_inv]

private theorem measurable_euclidean_fractional_integrand {m : ℕ} (s : ℝ) {u : 𝔼[m] → ℝ}
    (hu : Measurable u) :
    Measurable (fun p : 𝔼[m] × 𝔼[m] =>
      ENNReal.ofReal |u p.1 - u p.2| * euclideanFractionalKernel m s p.1 p.2) := by
  have hAbs : Measurable (fun p : 𝔼[m] × 𝔼[m] => |u p.1 - u p.2|) :=
    continuous_abs.measurable.comp ((hu.comp measurable_fst).sub (hu.comp measurable_snd))
  exact hAbs.ennreal_ofReal.mul (by unfold euclideanFractionalKernel; fun_prop)

theorem euclidean_slobodeckij_seminorm_eq_iterated {m : ℕ} (s : ℝ) {u : 𝔼[m] → ℝ} (hu : Measurable u) :
    euclideanSlobodeckijSeminorm m s u =
      ∫⁻ x : 𝔼[m], ∫⁻ y : 𝔼[m], ENNReal.ofReal |u x - u y| * euclideanFractionalKernel m s x y :=
  lintegral_prod _ (measurable_euclidean_fractional_integrand s hu).aemeasurable

private theorem measurable_euclidean_shift_integrand {m : ℕ} {u : 𝔼[m] → ℝ} (hu : Measurable u) :
    Measurable (fun p : 𝔼[m] × 𝔼[m] => ENNReal.ofReal |u (p.2 + p.1) - u p.2|) :=
  (continuous_abs.measurable.comp
    ((hu.comp (measurable_snd.add measurable_fst)).sub (hu.comp measurable_snd))).ennreal_ofReal

set_option maxHeartbeats 650000 in
/-- Haar translation on the second coordinate and Tonelli give the integral over shifts. -/
theorem euclidean_slobodeckij_seminorm_eq_lintegral_translation {m : ℕ} (s : ℝ)
    {u : 𝔼[m] → ℝ} (hu : Measurable u) :
    euclideanSlobodeckijSeminorm m s u =
      ∫⁻ z : 𝔼[m], ENNReal.ofReal (‖z‖ ^ (-(((m + 1 : ℕ) : ℝ) + s))) *
        ∫⁻ x : 𝔼[m], ENNReal.ofReal |u (x + z) - u x| := by
  let K (z : 𝔼[m]) := ENNReal.ofReal (‖z‖ ^ (-(((m + 1 : ℕ) : ℝ) + s)))
  let D (z x : 𝔼[m]) := ENNReal.ofReal |u (x + z) - u x|
  have hD : Measurable (uncurry D) := measurable_euclidean_shift_integrand hu
  have hK : Measurable K := by dsimp [K]; fun_prop
  have hInner (x : 𝔼[m]) :
      (∫⁻ y : 𝔼[m], ENNReal.ofReal |u x - u y| * euclideanFractionalKernel m s x y) =
        ∫⁻ z : 𝔼[m], K z * D z x := by
    have hMeas : Measurable (fun y : 𝔼[m] => ENNReal.ofReal |u x - u y| * euclideanFractionalKernel m s x y) :=
      (measurable_euclidean_fractional_integrand s hu).comp (measurable_const.prodMk measurable_id)
    calc
      _ = ∫⁻ z : 𝔼[m], ENNReal.ofReal |u x - u (x + z)| * euclideanFractionalKernel m s x (x + z) :=
        ((measurePreserving_add_left (volume : Measure 𝔼[m]) x).lintegral_comp hMeas).symm
      _ = _ := by
        refine lintegral_congr fun z => ?_
        change _ = ENNReal.ofReal (‖z‖ ^ (-(((m + 1 : ℕ) : ℝ) + s))) * ENNReal.ofReal |u (x + z) - u x|
        rw [euclideanFractionalKernel, show x - (x + z) = -z by abel, norm_neg,
          abs_sub_comm (u x) (u (x + z))]
        exact mul_comm _ _
  have hKD : Measurable (uncurry fun x z => K z * D z x) :=
    (hK.comp measurable_snd).mul (hD.comp measurable_swap)
  calc
    _ = ∫⁻ x : 𝔼[m], ∫⁻ z : 𝔼[m], K z * D z x := by
      rw [euclidean_slobodeckij_seminorm_eq_iterated s hu]
      exact lintegral_congr hInner
    _ = ∫⁻ z : 𝔼[m], ∫⁻ x : 𝔼[m], K z * D z x := lintegral_lintegral_swap hKD.aemeasurable
    _ = _ := lintegral_congr fun z =>
      lintegral_const_mul (K z) (hD.comp (measurable_const.prodMk measurable_id))

private theorem lintegral_euclidean_polar {m : ℕ} {F : 𝔼[m] → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z : 𝔼[m], F z) =
      ∫⁻ θ : 𝕊[m], ∫⁻ r in Ray, ENNReal.ofReal (r ^ m) * F (r • (θ : 𝔼[m])) ∂volume ∂radialSphereArea m := by
  let μ : Measure 𝔼[m] := volume
  let Punct := ({0}ᶜ : Set 𝔼[m])
  let e := homeomorphUnitSphereProd 𝔼[m]
  let H (p : 𝕊[m] × Ray) := F ((e.symm p : Punct) : 𝔼[m])
  let ν := (radialSphereArea m).prod (Measure.volumeIoiPow m)
  have hPolar := μ.measurePreserving_homeomorphUnitSphereProd
  rw [show Module.finrank ℝ 𝔼[m] - 1 = m by simp,
    show μ.toSphere = radialSphereArea m from volume_unitSphere_measure_eq_normalized_hausdorff m] at hPolar
  have hH : Measurable H := hF.comp (measurable_subtype_coe.comp e.symm.measurable)
  have hPull (x : Punct) : H (e x) = F x := by simp [H]
  have hRadialWeight : Measurable (fun r : Ray => ENNReal.ofReal (r.val ^ m)) :=
    (measurable_subtype_coe.pow_const _).ennreal_ofReal
  calc
    _ = ∫⁻ x : Punct, F x ∂μ.comap Subtype.val := by
      rw [lintegral_subtype_comap (measurableSet_singleton _).compl F, restrict_compl_singleton]
    _ = ∫⁻ p, H p ∂ν := by
      simpa only [← hPull] using hPolar.lintegral_comp_emb e.measurableEmbedding H
    _ = ∫⁻ θ, ∫⁻ r, H (θ, r) ∂Measure.volumeIoiPow m ∂radialSphereArea m := lintegral_prod H hH.aemeasurable
    _ = ∫⁻ θ : 𝕊[m], ∫⁻ r : Ray, ENNReal.ofReal (r.val ^ m) * F (r.val • (θ : 𝔼[m]))
        ∂(volume : Measure ℝ).comap Subtype.val ∂radialSphereArea m := by
      refine lintegral_congr fun θ => ?_
      have hSection : Measurable (fun r : Ray => H (θ, r)) :=
        hH.comp (measurable_const.prodMk measurable_id)
      rw [Measure.volumeIoiPow]
      calc
        _ = ∫⁻ r : Ray, ENNReal.ofReal (r.val ^ m) * H (θ, r)
            ∂(volume : Measure ℝ).comap Subtype.val :=
          lintegral_withDensity_eq_lintegral_mul _ hRadialWeight hSection
        _ = _ := by
          refine lintegral_congr fun r => ?_
          change ENNReal.ofReal (r.val ^ m) * F ((e.symm (θ, r) : Punct) : 𝔼[m]) = _
          rw [homeomorphUnitSphereProd_symm_apply_coe]
    _ = _ := lintegral_congr fun θ => lintegral_subtype_comap measurableSet_Ioi
      (fun r : ℝ => ENNReal.ofReal (r ^ m) * F (r • (θ : 𝔼[m])))

private theorem euclidean_fractional_polar_weight {m : ℕ} (s : ℝ) (θ : 𝕊[m]) {r : ℝ}
    (hr : 0 < r) :
    ENNReal.ofReal (r ^ m) * ENNReal.ofReal (‖r • (θ : 𝔼[m])‖ ^ (-(((m + 1 : ℕ) : ℝ) + s))) =
      ENNReal.ofReal (r ^ (-(1 + s))) := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, mem_sphere_zero_iff_norm.mp θ.property, mul_one,
    ← ENNReal.ofReal_mul (pow_nonneg hr.le _), ← Real.rpow_natCast, ← Real.rpow_add hr]
  congr 2
  push_cast
  ring

private theorem euclidean_slobodeckij_seminorm_eq_spherical_of_measurable {m : ℕ}
    (s : ℝ) {u : 𝔼[m] → ℝ} (hu : Measurable u) :
    euclideanSlobodeckijSeminorm m s u =
      ∫⁻ θ : 𝕊[m], ∫⁻ r in Ray, ENNReal.ofReal (r ^ (-(1 + s))) *
        (∫⁻ x : 𝔼[m], ENNReal.ofReal |u (x + r • (θ : 𝔼[m])) - u x|) ∂volume ∂radialSphereArea m := by
  let F (z : 𝔼[m]) := ENNReal.ofReal (‖z‖ ^ (-(((m + 1 : ℕ) : ℝ) + s))) *
    ∫⁻ x : 𝔼[m], ENNReal.ofReal |u (x + z) - u x|
  have hF : Measurable F := (by
    fun_prop : Measurable (fun z : 𝔼[m] => ENNReal.ofReal (‖z‖ ^ (-(((m + 1 : ℕ) : ℝ) + s))))).mul
      (measurable_euclidean_shift_integrand hu).lintegral_prod_right'
  rw [euclidean_slobodeckij_seminorm_eq_lintegral_translation s hu]
  change (∫⁻ z, F z) = _
  rw [lintegral_euclidean_polar hF]
  refine lintegral_congr fun θ => setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  dsimp only [F]
  rw [← mul_assoc, euclidean_fractional_polar_weight s θ (mem_Ioi.mp hr)]

theorem euclidean_slobodeckij_seminorm_congr_ae {m : ℕ} (s : ℝ) {u v : 𝔼[m] → ℝ}
    (huv : u =ᵐ[(volume : Measure 𝔼[m])] v) :
    euclideanSlobodeckijSeminorm m s u = euclideanSlobodeckijSeminorm m s v := by
  apply lintegral_congr_ae
  filter_upwards [
    (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure 𝔼[m])) (ν := volume)).ae_eq_comp huv,
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure 𝔼[m])) (ν := volume)).ae_eq_comp huv]
    with p hFirst hSecond
  change u p.1 = v p.1 at hFirst
  change u p.2 = v p.2 at hSecond
  rw [hFirst, hSecond]

private theorem euclidean_shift_lintegral_congr_ae {m : ℕ} {u v : 𝔼[m] → ℝ}
    (huv : u =ᵐ[(volume : Measure 𝔼[m])] v) (z : 𝔼[m]) :
    (∫⁻ x : 𝔼[m], ENNReal.ofReal |u (x + z) - u x|) = ∫⁻ x : 𝔼[m], ENNReal.ofReal |v (x + z) - v x| := by
  have hShift := (measurePreserving_add_right (volume : Measure 𝔼[m]) z).quasiMeasurePreserving.ae_eq_comp huv
  apply lintegral_congr_ae
  filter_upwards [hShift, huv] with x hx hxx
  change u (x + z) = v (x + z) at hx
  rw [hx, hxx]

/-- For an almost everywhere measurable function, the full nonnegative
Slobodeckij integral equals its spherical translation integral. -/
theorem euclidean_slobodeckij_seminorm_eq_spherical_translation {m : ℕ}
    (s : ℝ) {u : 𝔼[m] → ℝ} (hu : AEMeasurable u volume) :
    euclideanSlobodeckijSeminorm m s u =
      ∫⁻ θ : 𝕊[m], ∫⁻ r in Ray, ENNReal.ofReal (r ^ (-(1 + s))) *
        (∫⁻ x : 𝔼[m], ENNReal.ofReal |u (x + r • (θ : 𝔼[m])) - u x|) ∂volume ∂radialSphereArea m := by
  rw [euclidean_slobodeckij_seminorm_congr_ae s hu.ae_eq_mk,
    euclidean_slobodeckij_seminorm_eq_spherical_of_measurable s hu.measurable_mk]
  refine lintegral_congr fun θ => lintegral_congr fun r => ?_
  rw [euclidean_shift_lintegral_congr_ae hu.ae_eq_mk (r • (θ : 𝔼[m]))]

private theorem integrable_euclidean_translation_difference {m : ℕ} {u : 𝔼[m] → ℝ}
    (hu : Integrable u volume) (z : 𝔼[m]) : Integrable (fun x => u (x + z) - u x) volume :=
  ((measurePreserving_add_right (volume : Measure 𝔼[m]) z).integrable_comp_of_integrable hu).sub hu

/-- The true Bochner L¹ element of the translated difference. -/
def euclideanTranslationDifferenceL1 {m : ℕ} {u : 𝔼[m] → ℝ}
    (hu : Integrable u volume) (z : 𝔼[m]) : 𝔼[m] →₁[volume] ℝ :=
  (integrable_euclidean_translation_difference hu z).toL1 (fun x => u (x + z) - u x)

/-- The real translation difference integral is the norm of the actual L¹ element. -/
theorem fractional_translation_l1_eq_euclidean_shift_norm {m : ℕ} {u : 𝔼[m] → ℝ}
    (hu : Integrable u volume) (z : 𝔼[m]) :
    fractionalTranslationL1 u z = ‖euclideanTranslationDifferenceL1 hu z‖ := by
  have hDiff := integrable_euclidean_translation_difference hu z
  rw [L1.norm_eq_integral_norm, fractionalTranslationL1, fractionalL1Norm]
  apply integral_congr_ae
  filter_upwards [hDiff.coeFn_toL1] with x hx
  change euclideanTranslationDifferenceL1 hu z x = u (x + z) - u x at hx
  rw [hx, Real.norm_eq_abs]

/-- The nonnegative shift integral equals the real Bochner difference integral lifted to ENNReal. -/
theorem euclidean_shift_lintegral_eq_fractional_translation_l1 {m : ℕ} {u : 𝔼[m] → ℝ}
    (hu : Integrable u volume) (z : 𝔼[m]) :
    (∫⁻ x : 𝔼[m], ENNReal.ofReal |u (x + z) - u x|) =
      ENNReal.ofReal (fractionalTranslationL1 u z) :=
  (ofReal_integral_eq_lintegral_ofReal (integrable_euclidean_translation_difference hu z).abs
    (Eventually.of_forall fun _ => abs_nonneg _)).symm

/-- The polar formula expressed with the real Lebesgue L¹ difference integral. -/
theorem euclidean_slobodeckij_seminorm_eq_spherical_l1 {m : ℕ} (s : ℝ)
    {u : 𝔼[m] → ℝ} (hu : Integrable u volume) :
    euclideanSlobodeckijSeminorm m s u =
      ∫⁻ θ : 𝕊[m], ∫⁻ r in Ray,
        ENNReal.ofReal (fractionalTranslationL1 u (r • (θ : 𝔼[m])) * r ^ (-1 - s))
        ∂volume ∂radialSphereArea m := by
  rw [euclidean_slobodeckij_seminorm_eq_spherical_translation s hu.aemeasurable]
  refine lintegral_congr fun θ => setLIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  rw [euclidean_shift_lintegral_eq_fractional_translation_l1 hu, show -(1 + s) = -1 - s by ring,
    mul_comm, ← ENNReal.ofReal_mul (fractional_translation_l1_nonneg _ _)]

/-- The actual Euclidean product Slobodeckij integral equals the spherical
integral of genuine Lebesgue L¹ translation differences. The angular measure is
the normalized Hausdorff measure on the unit sphere of dimension m.

Math Workspace anchor: h-0fe91131b99b3c9c
-/
theorem euclidean_slobodeckij_seminorm_eq_spherical_l1_norm {m : ℕ} (s : ℝ)
    {u : 𝔼[m] → ℝ} (hu : Integrable u volume) :
    euclideanSlobodeckijSeminorm m s u =
      ∫⁻ θ : 𝕊[m], ∫⁻ r in Ray,
        ENNReal.ofReal (‖euclideanTranslationDifferenceL1 hu (r • (θ : 𝔼[m]))‖ / r ^ (1 + s))
        ∂volume ∂radialSphereArea m := by
  rw [euclidean_slobodeckij_seminorm_eq_spherical_l1 s hu]
  refine lintegral_congr fun θ => setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  rw [fractional_translation_l1_eq_euclidean_shift_norm hu, show -1 - s = -(1 + s) by ring,
    Real.rpow_neg (mem_Ioi.mp hr).le, div_eq_mul_inv]

end MathLibrary.GeometricMeasureTheory
