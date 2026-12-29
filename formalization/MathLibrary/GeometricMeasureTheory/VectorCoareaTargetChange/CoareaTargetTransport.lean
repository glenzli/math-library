import MathLibrary.GeometricMeasureTheory.VectorCoareaTargetChange.CoareaTargetJacobian
import MathLibrary.GeometricMeasureTheory.HausdorffNormalization.NormalizedHausdorffMeasure
import Mathlib.MeasureTheory.Function.Jacobian

namespace MathLibrary.GeometricMeasureTheory

open MeasureTheory Set Function Filter
open scoped ENNReal Topology

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

noncomputable section

variable {d k : ℕ} {U : Set 𝔼[d]} {f : 𝔼[d] → 𝔼[k]} {Φ : OpenPartialHomeomorph 𝔼[k] 𝔼[k]}

/-- The true fiber of the indicated function on its open source domain.

Math Workspace anchor: h-ae296502ee643f71
-/
def coarea_level_fiber (U : Set 𝔼[d]) (f : 𝔼[d] → 𝔼[k]) (t : 𝔼[k]) : Set 𝔼[d] := U ∩ f ⁻¹' {t}

/-- The factor carried by target Lebesgue measure under target coordinate change. -/
def coarea_target_density (Φ : OpenPartialHomeomorph 𝔼[k] 𝔼[k]) (t : 𝔼[k]) : ℝ≥0∞ :=
  ENNReal.ofReal |(fderiv ℝ Φ t).det|

/-- The weight on the original source after changing target coordinates. -/
def coarea_target_weight (Φ : OpenPartialHomeomorph 𝔼[k] 𝔼[k]) (f : 𝔼[d] → 𝔼[k])
    (g : 𝔼[d] → ℝ≥0∞) (x : 𝔼[d]) : ℝ≥0∞ := g x * coarea_target_density Φ (f x)

/-- Removing the target coordinate change preserves the actual fiber point for point.

Math Workspace anchor: h-ae296502ee643f71
-/
theorem coarea_target_fiber_comp (hMaps : MapsTo f U Φ.source) {t : 𝔼[k]} (ht : t ∈ Φ.source) :
    coarea_level_fiber U ((Φ : 𝔼[k] → 𝔼[k]) ∘ f) (Φ t) = coarea_level_fiber U f t := by
  ext x
  change (x ∈ U ∧ Φ (f x) = Φ t) ↔ (x ∈ U ∧ f x = t)
  exact ⟨fun h => ⟨h.1, Φ.injOn (hMaps h.1) ht h.2⟩, fun h => ⟨h.1, congrArg Φ h.2⟩⟩

private theorem coarea_level_fiber_measurableSet (hU : IsOpen U) (hf : ContinuousOn f U) (t : 𝔼[k]) :
    MeasurableSet (coarea_level_fiber U f t) := by
  have hEq : coarea_level_fiber U f t = (Subtype.val : U → 𝔼[d]) '' (U.restrict f ⁻¹' {t}) := by
    ext x
    constructor
    · intro hx
      exact ⟨⟨x, hx.1⟩, hx.2, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
  have hMeas : Measurable (U.restrict f) := (continuousOn_iff_continuous_restrict.mp hf).measurable
  rw [hEq]
  exact (MeasurableEmbedding.subtype_coe hU.measurableSet).measurableSet_image.mpr
    ((measurableSet_singleton t).preimage hMeas)

/-- The determinant factor of a genuine (C^1) target diffeomorphism is strictly positive. -/
theorem coarea_target_density_pos (hΦ : ContDiffOn ℝ 1 Φ Φ.source)
    (hInv : ContDiffOn ℝ 1 Φ.symm Φ.target) {t : 𝔼[k]} (ht : t ∈ Φ.source) :
    0 < coarea_target_density Φ t := by
  have hTarget := Φ.mapsTo ht
  have hAt := (hΦ.differentiableOn (by norm_num) t ht).differentiableAt (Φ.open_source.mem_nhds ht)
  have hInvAt := (hInv.differentiableOn (by norm_num) (Φ t) hTarget).differentiableAt
    (Φ.open_target.mem_nhds hTarget)
  have hInverse : (id : 𝔼[k] → 𝔼[k]) =ᶠ[𝓝 t] ((Φ.symm : 𝔼[k] → 𝔼[k]) ∘ Φ) := by
    filter_upwards [Φ.open_source.mem_nhds ht] with u hu
    exact (Φ.left_inv hu).symm
  have hDerivative := ((hInvAt.hasFDerivAt.comp t hAt.hasFDerivAt).congr_of_eventuallyEq hInverse).fderiv
  rw [fderiv_id] at hDerivative
  have hProduct :
      (LinearMap.det (fderiv ℝ Φ.symm (Φ t)).toLinearMap) *
        (LinearMap.det (fderiv ℝ Φ t).toLinearMap) = 1 := by
    rw [← LinearMap.det_comp]
    change ((fderiv ℝ Φ.symm (Φ t)).comp (fderiv ℝ Φ t)).det = 1
    rw [← hDerivative]
    exact LinearMap.det_id
  have hNe : (fderiv ℝ Φ t).det ≠ 0 := by
    intro hZero
    change LinearMap.det (fderiv ℝ Φ t).toLinearMap = 0 at hZero
    rw [hZero, mul_zero] at hProduct
    exact zero_ne_one hProduct
  exact ENNReal.ofReal_pos.mpr (abs_pos.mpr hNe)

/-- A nonnegative Borel weight on the original source remains Borel after multiplying by the target factor. -/
theorem coarea_target_weight_measurable (hf : ContinuousOn f U) (hΦ : ContDiffOn ℝ 1 Φ Φ.source)
    (hMaps : MapsTo f U Φ.source) {g : 𝔼[d] → ℝ≥0∞} (hg : Measurable (U.restrict g)) :
    Measurable (U.restrict (coarea_target_weight Φ f g)) := by
  have hAbsDet : ContinuousOn (fun t : 𝔼[k] => |(fderiv ℝ Φ t).det|) Φ.source :=
    (continuous_abs.comp ContinuousLinearMap.continuous_det).comp_continuousOn
      (hΦ.continuousOn_fderiv_of_isOpen Φ.open_source le_rfl)
  have hReal : ContinuousOn (fun x : 𝔼[d] => |(fderiv ℝ Φ (f x)).det|) U := hAbsDet.comp hf hMaps
  exact hg.mul (continuousOn_iff_continuous_restrict.mp hReal).measurable.ennreal_ofReal

/-- The Hausdorff integral over the true fiber, with the textbook normalization. -/
def coarea_fiber_integral (U : Set 𝔼[d]) (f : 𝔼[d] → 𝔼[k]) (g : 𝔼[d] → ℝ≥0∞)
    (t : 𝔼[k]) : ℝ≥0∞ :=
  ∫⁻ x in coarea_level_fiber U f t, g x ∂(normalizedHausdorffMeasure (d - k) : Measure 𝔼[d])

private theorem coarea_fiber_integral_restrict {V : Set 𝔼[k]} (hV : MeasurableSet V)
    (hMaps : MapsTo f U V) (g : 𝔼[d] → ℝ≥0∞) :
    (∫⁻ t in V, coarea_fiber_integral U f g t) = ∫⁻ t, coarea_fiber_integral U f g t := by
  have hZero : (∫⁻ t in Vᶜ, coarea_fiber_integral U f g t) = 0 := by
    rw [← lintegral_zero (μ := (volume : Measure 𝔼[k]).restrict Vᶜ)]
    apply setLIntegral_congr_fun hV.compl
    intro t ht
    have hEmpty : coarea_level_fiber U f t = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      intro x hx
      exact ht ((show f x = t from hx.2) ▸ hMaps hx.1)
    simp [coarea_fiber_integral, hEmpty]
  simpa only [hZero, add_zero] using
    lintegral_add_compl (μ := (volume : Measure 𝔼[k])) (coarea_fiber_integral U f g) hV

/-- Target Lebesgue substitution sends the full fiber-integral side to the same fibers with the
reweighted source integrand. Both sides allow infinite fiber integrals.

Math Workspace anchor: h-ae296502ee643f71
-/
theorem coarea_target_fiber_integral_change (hU : IsOpen U) (hf : ContinuousOn f U)
    (hΦ : ContDiffOn ℝ 1 Φ Φ.source) (hMaps : MapsTo f U Φ.source) (g : 𝔼[d] → ℝ≥0∞) :
    (∫⁻ z, coarea_fiber_integral U ((Φ : 𝔼[k] → 𝔼[k]) ∘ f) g z) =
      ∫⁻ t, coarea_fiber_integral U f (coarea_target_weight Φ f g) t := by
  have hCompMaps : MapsTo ((Φ : 𝔼[k] → 𝔼[k]) ∘ f) U Φ.target := Φ.mapsTo.comp hMaps
  have hDeriv (t : 𝔼[k]) (ht : t ∈ Φ.source) :
      HasFDerivWithinAt Φ (fderiv ℝ Φ t) Φ.source t := by
    have hAt := (hΦ.differentiableOn (by norm_num) t ht).differentiableAt (Φ.open_source.mem_nhds ht)
    exact hAt.hasFDerivAt.hasFDerivWithinAt
  calc
    _ = ∫⁻ z in Φ.target, coarea_fiber_integral U ((Φ : 𝔼[k] → 𝔼[k]) ∘ f) g z :=
      (coarea_fiber_integral_restrict Φ.open_target.measurableSet hCompMaps g).symm
    _ = ∫⁻ t in Φ.source,
        coarea_target_density Φ t * coarea_fiber_integral U ((Φ : 𝔼[k] → 𝔼[k]) ∘ f) g (Φ t) := by
      simpa only [coarea_target_density, Φ.image_source_eq_target] using
        lintegral_image_eq_lintegral_abs_det_fderiv_mul volume Φ.open_source.measurableSet hDeriv Φ.injOn
          (coarea_fiber_integral U ((Φ : 𝔼[k] → 𝔼[k]) ∘ f) g)
    _ = ∫⁻ t in Φ.source, coarea_fiber_integral U f (coarea_target_weight Φ f g) t := by
      apply setLIntegral_congr_fun Φ.open_source.measurableSet
      intro t ht
      simp only [coarea_fiber_integral]
      rw [coarea_target_fiber_comp hMaps ht]
      have hReplace :
          (∫⁻ x in coarea_level_fiber U f t, coarea_target_weight Φ f g x
            ∂(normalizedHausdorffMeasure (d - k) : Measure 𝔼[d])) =
            ∫⁻ x in coarea_level_fiber U f t, g x * coarea_target_density Φ t
              ∂(normalizedHausdorffMeasure (d - k) : Measure 𝔼[d]) := by
        apply setLIntegral_congr_fun (coarea_level_fiber_measurableSet hU hf t)
        intro x hx
        rw [coarea_target_weight, show f x = t from hx.2]
      have hFinite : coarea_target_density Φ t ≠ ∞ := ENNReal.ofReal_ne_top
      rw [hReplace, lintegral_mul_const' (coarea_target_density Φ t) g hFinite, mul_comm]
    _ = _ := coarea_fiber_integral_restrict Φ.open_source.measurableSet hMaps (coarea_target_weight Φ f g)

/-- The volume-integral side has exactly the same reweighting as the fiber-integral side.

Math Workspace anchor: h-ae296502ee643f71
-/
theorem coarea_target_volume_integral_change (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (hΦ : ContDiffOn ℝ 1 Φ Φ.source) (hMaps : MapsTo f U Φ.source) (g : 𝔼[d] → ℝ≥0∞) :
    (∫⁻ x in U, g x * ENNReal.ofReal (coarea_gram_jacobian
      (fderiv ℝ ((Φ : 𝔼[k] → 𝔼[k]) ∘ f) x))) =
      ∫⁻ x in U, coarea_target_weight Φ f g x * ENNReal.ofReal (coarea_gram_jacobian (fderiv ℝ f x)) := by
  apply setLIntegral_congr_fun hU.measurableSet
  intro x hx
  simp only [coarea_target_jacobian_comp hU hf hΦ hMaps hx, ENNReal.ofReal_mul (abs_nonneg _),
    coarea_target_weight, coarea_target_density, mul_assoc]

/-- Applying vector coarea before or after a smooth target change is the same equality
once the original weight is multiplied by the target determinant.

Math Workspace anchor: h-afdccdfca580da65
-/
theorem coarea_target_formula_iff (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (hΦ : ContDiffOn ℝ 1 Φ Φ.source) (hMaps : MapsTo f U Φ.source) (g : 𝔼[d] → ℝ≥0∞) :
    ((∫⁻ x in U, g x * ENNReal.ofReal (coarea_gram_jacobian
        (fderiv ℝ ((Φ : 𝔼[k] → 𝔼[k]) ∘ f) x))) =
      ∫⁻ z, coarea_fiber_integral U ((Φ : 𝔼[k] → 𝔼[k]) ∘ f) g z) ↔
      ((∫⁻ x in U, coarea_target_weight Φ f g x * ENNReal.ofReal (coarea_gram_jacobian (fderiv ℝ f x))) =
        ∫⁻ t, coarea_fiber_integral U f (coarea_target_weight Φ f g) t) := by
  rw [coarea_target_volume_integral_change hU hf hΦ hMaps g,
    coarea_target_fiber_integral_change hU hf.continuousOn hΦ hMaps g]

end

end MathLibrary.GeometricMeasureTheory
