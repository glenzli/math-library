import MathLibrary.GeometricMeasureTheory.LipschitzCurveArea.CurveAreaLineCoordinates
import MathLibrary.Analysis.AreaFormula.LipschitzAreaFormula
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.Bochner.Set

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace MathLibrary.GeometricMeasureTheory

open MathLibrary.Analysis

local notation "𝔼[" d "]" => EuclideanSpace ℝ (Fin d)

/-- The actual parameter fiber of a curve restricted to the Borel parameter
set `A`. This includes repeated visits and endpoint visits.

Math Workspace anchor: h-cbe1ed4af14be25f
-/
def closedCurveFiber {a b : ℝ} {n : ℕ} (γ : Icc a b → 𝔼[n]) (A : Set ℝ) (y : 𝔼[n]) :
    Set (Icc a b) := {t | (t : ℝ) ∈ A ∧ γ t = y}

/-- The speed is the norm of the real derivative within the actual closed
parameter interval. The clipped extension agrees with the curve on the
whole interval and supplies a concrete ambient representative.

Math Workspace anchor: h-cbe1ed4af14be25f
-/
noncomputable def closedCurveSpeed {a b : ℝ} {n : ℕ} (hab : a ≤ b) (γ : Icc a b → 𝔼[n])
    (t : ℝ) : ℝ := ‖derivWithin (IccExtend hab γ) (Icc a b) t‖

/-- Clipping the parameter to the closed interval preserves the Lipschitz
constant of the curve.

Math Workspace anchor: h-cbe1ed4af14be25f
-/
theorem lipschitzWith_closedCurveExtend {a b : ℝ} {n : ℕ} (hab : a ≤ b)
    {γ : Icc a b → 𝔼[n]} {K : ℝ≥0} (hγ : LipschitzWith K γ) :
    LipschitzWith K (IccExtend hab γ) := by
  simpa only [IccExtend, mul_one] using hγ.comp (LipschitzWith.projIcc hab)

theorem closedCurveSpeed_eq_norm_deriv_of_mem_Ioo {a b : ℝ} {n : ℕ} (hab : a ≤ b)
    (γ : Icc a b → 𝔼[n]) {t : ℝ} (ht : t ∈ Ioo a b) :
    closedCurveSpeed hab γ t = ‖deriv (IccExtend hab γ) t‖ := by
  rw [closedCurveSpeed, derivWithin_of_mem_nhds
    (mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self)]

private theorem ae_closedCurveSpeed_eq_norm_deriv {a b : ℝ} {n : ℕ} (hab : a ≤ b)
    (γ : Icc a b → 𝔼[n]) {A : Set ℝ} (hA : MeasurableSet A) (hAI : A ⊆ Icc a b) :
    (closedCurveSpeed hab γ) =ᵐ[(volume : Measure ℝ).restrict A]
      (fun t => ‖deriv (IccExtend hab γ) t‖) := by
  have hInner : Ioo a b =ᵐ[(volume : Measure ℝ)] Icc a b := Ioo_ae_eq_Icc
  filter_upwards [ae_restrict_mem hA, ae_restrict_of_ae hInner] with t ht hEq
  exact closedCurveSpeed_eq_norm_deriv_of_mem_Ioo hab γ (hEq.mpr (hAI ht))

/-- On every Borel subset of the closed parameter interval the actual speed
has a finite Lebesgue integral.

Math Workspace anchor: h-cbe1ed4af14be25f
-/
theorem integrableOn_closedCurveSpeed {a b : ℝ} {n : ℕ} (hab : a ≤ b)
    {γ : Icc a b → 𝔼[n]} {K : ℝ≥0} (hγ : LipschitzWith K γ)
    {A : Set ℝ} (hA : MeasurableSet A) (hAI : A ⊆ Icc a b) :
    IntegrableOn (closedCurveSpeed hab γ) A := by
  have hFinite : (volume : Measure ℝ) A ≠ ∞ :=
    ((measure_mono hAI).trans_lt (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne
  have hConst : IntegrableOn (fun _ : ℝ => (K : ℝ)) A := integrableOn_const hFinite
  have hDeriv : IntegrableOn (fun t => ‖deriv (IccExtend hab γ) t‖) A := by
    refine Integrable.mono hConst (measurable_deriv _).norm.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), abs_of_nonneg K.coe_nonneg] using
      (norm_deriv_le_of_lipschitz (x₀ := t) (lipschitzWith_closedCurveExtend hab hγ))
  exact hDeriv.congr (ae_closedCurveSpeed_eq_norm_deriv hab γ hA hAI).symm

private noncomputable def closedCurveFiberEquiv {a b : ℝ} {n : ℕ} (hab : a ≤ b)
    (γ : Icc a b → 𝔼[n]) {A : Set ℝ} (hAI : A ⊆ Icc a b) (y : 𝔼[n]) :
    {x : 𝔼[1] | euclideanLineCoordinate x ∈ A ∧ (IccExtend hab γ) (euclideanLineCoordinate x) = y} ≃
      closedCurveFiber γ A y where
  toFun x := by
    have hx : euclideanLineCoordinate x ∈ A := x.property.1
    refine ⟨⟨euclideanLineCoordinate x, hAI hx⟩, hx, ?_⟩
    have hValue : IccExtend hab γ (euclideanLineCoordinate x) = y := x.property.2
    rwa [Set.IccExtend_of_mem hab γ (hAI hx)] at hValue
  invFun t := by
    refine ⟨euclideanLineCoordinate.symm t.val.val, ?_⟩
    change euclideanLineCoordinate (euclideanLineCoordinate.symm t.val.val) ∈ A ∧
      IccExtend hab γ (euclideanLineCoordinate (euclideanLineCoordinate.symm t.val.val)) = y
    rw [euclideanLineCoordinate.apply_symm_apply, Set.IccExtend_of_mem hab γ t.val.property]
    exact t.property
  left_inv x := by
    apply Subtype.ext
    exact euclideanLineCoordinate.symm_apply_apply x.val
  right_inv t := by
    apply Subtype.ext
    apply Subtype.ext
    exact euclideanLineCoordinate.apply_symm_apply t.val.val

private theorem lintegral_closedCurveSpeed_transport {a b : ℝ} {n : ℕ} (hab : a ≤ b)
    (γ : Icc a b → 𝔼[n]) {A : Set ℝ} (hA : MeasurableSet A) (hAI : A ⊆ Icc a b)
    {w : ℝ → ℝ≥0∞} (hw : Measurable w) :
    (∫⁻ x in euclideanLineCoordinate ⁻¹' A, w (euclideanLineCoordinate x) *
      ENNReal.ofReal (rectangular_gram_jacobian (fderiv ℝ ((IccExtend hab γ) ∘ euclideanLineCoordinate) x))) =
      ∫⁻ t in A, w t * ENNReal.ofReal (closedCurveSpeed hab γ t) := by
  simp_rw [gramJacobian_comp_euclideanLineCoordinate]
  rw [euclideanLineCoordinate.measurePreserving.setLIntegral_comp_preimage hA
    (hw.mul (measurable_deriv _).norm.ennreal_ofReal)]
  apply lintegral_congr_ae
  filter_upwards [ae_closedCurveSpeed_eq_norm_deriv hab γ hA hAI] with t ht
  rw [ht]

private theorem euclideanHausdorffMeasure_curve_dimension {n : ℕ} :
    (μHE[1] : Measure 𝔼[n]) = Measure.hausdorffMeasure 1 :=
  (normalizedHausdorffMeasure_eq_euclideanHausdorffMeasure 1).symm.trans
    normalizedHausdorffMeasure_one_eq_hausdorffMeasure

/-- The one-dimensional area formula on every Borel subset of an actual
closed real parameter interval. The full fiber count is measurable for the
completed one-dimensional Hausdorff measure, and its integral equals speed
integrated with respect to the original time parameter.

Math Workspace anchor: h-cbe1ed4af14be25f
-/
theorem lipschitz_curve_area_formula_Icc {a b : ℝ} {n : ℕ} (hab : a ≤ b)
    {γ : Icc a b → 𝔼[n]} {K : ℝ≥0} (hγ : LipschitzWith K γ)
    {A : Set ℝ} (hA : MeasurableSet A) (hAI : A ⊆ Icc a b) :
    AEMeasurable (fun y => (closedCurveFiber γ A y).encard.toENNReal) (Measure.hausdorffMeasure 1) ∧
    (∫⁻ t in A, ENNReal.ofReal (closedCurveSpeed hab γ t)) =
      ∫⁻ y, (closedCurveFiber γ A y).encard.toENNReal ∂(Measure.hausdorffMeasure 1) := by
  let f := (IccExtend hab γ) ∘ euclideanLineCoordinate
  let S := euclideanLineCoordinate ⁻¹' A
  have hf : LipschitzWith K f := by
    simpa only [mul_one] using (lipschitzWith_closedCurveExtend hab hγ).comp
      euclideanLineCoordinate.isometry.lipschitz
  have hS : MeasurableSet S := hA.preimage euclideanLineCoordinate.continuous.measurable
  obtain ⟨hMeas, hArea⟩ := lipschitz_area_formula_unweighted (by decide : 0 < (1 : ℕ))
    isOpen_univ hf.lipschitzOnWith (subset_univ S) hS
  have hCount : (fun y => ({x ∈ S | f x = y}).encard.toENNReal) =
      (fun y => (closedCurveFiber γ A y).encard.toENNReal) := by
    funext y
    exact congrArg ENat.toENNReal (Set.encard_congr (closedCurveFiberEquiv hab γ hAI y))
  rw [hCount, euclideanHausdorffMeasure_curve_dimension] at hMeas hArea
  refine ⟨hMeas, ?_⟩
  have hIntegral := lintegral_closedCurveSpeed_transport hab γ hA hAI
    (w := fun _ => (1 : ℝ≥0∞)) measurable_const
  simp only [one_mul] at hIntegral
  exact hIntegral.symm.trans hArea

/-- The equivalent ordinary real integral identity for the integrable speed.
The real value on the right is the value of the nonnegative Hausdorff
integral of the same full fiber count.

Math Workspace anchor: h-cbe1ed4af14be25f
-/
theorem lipschitz_curve_area_formula_Icc_real {a b : ℝ} {n : ℕ} (hab : a ≤ b)
    {γ : Icc a b → 𝔼[n]} {K : ℝ≥0} (hγ : LipschitzWith K γ)
    {A : Set ℝ} (hA : MeasurableSet A) (hAI : A ⊆ Icc a b) :
    (∫ t in A, closedCurveSpeed hab γ t) =
      (∫⁻ y, (closedCurveFiber γ A y).encard.toENNReal ∂(Measure.hausdorffMeasure 1)).toReal := by
  have hNonneg : 0 ≤ᵐ[(volume : Measure ℝ).restrict A] closedCurveSpeed hab γ :=
    Eventually.of_forall fun _ => norm_nonneg _
  rw [integral_eq_lintegral_of_nonneg_ae hNonneg
    (integrableOn_closedCurveSpeed hab hγ hA hAI).aestronglyMeasurable,
    (lipschitz_curve_area_formula_Icc hab hγ hA hAI).2]

/-- The weighted transport sums the nonnegative weight at the actual visits,
including a fiber with infinitely many parameters. -/
theorem lipschitz_curve_area_formula_Icc_weighted {a b : ℝ} {n : ℕ} (hab : a ≤ b)
    {γ : Icc a b → 𝔼[n]} {K : ℝ≥0} (hγ : LipschitzWith K γ)
    {A : Set ℝ} (hA : MeasurableSet A) (hAI : A ⊆ Icc a b) {w : ℝ → ℝ≥0∞} (hw : Measurable w) :
    AEMeasurable (fun y => ∑' t : closedCurveFiber γ A y, w t.val.val) (Measure.hausdorffMeasure 1) ∧
    (∫⁻ t in A, w t * ENNReal.ofReal (closedCurveSpeed hab γ t)) =
      ∫⁻ y, (∑' t : closedCurveFiber γ A y, w t.val.val) ∂(Measure.hausdorffMeasure 1) := by
  let f := (IccExtend hab γ) ∘ euclideanLineCoordinate
  let S := euclideanLineCoordinate ⁻¹' A
  have hf : LipschitzWith K f := by
    simpa only [mul_one] using (lipschitzWith_closedCurveExtend hab hγ).comp
      euclideanLineCoordinate.isometry.lipschitz
  have hS : MeasurableSet S := hA.preimage euclideanLineCoordinate.continuous.measurable
  obtain ⟨hMeas, hArea⟩ := lipschitz_area_formula_weighted (by decide : 0 < (1 : ℕ))
    isOpen_univ hf.lipschitzOnWith (subset_univ S) hS (hw.comp euclideanLineCoordinate.continuous.measurable)
  have hCount : (fun y => ∑' x : {x ∈ S | f x = y}, w (euclideanLineCoordinate x)) =
      (fun y => ∑' t : closedCurveFiber γ A y, w t.val.val) := by
    funext y
    let e := closedCurveFiberEquiv hab γ hAI y
    calc
      _ = ∑' x : {x ∈ S | f x = y}, w (e x).val.val := tsum_congr fun _ => rfl
      _ = _ := e.tsum_eq (fun t => w t.val.val)
  simp only [Function.comp_apply] at hMeas hArea
  rw [hCount, euclideanHausdorffMeasure_curve_dimension] at hMeas hArea
  exact ⟨hMeas, (lintegral_closedCurveSpeed_transport hab γ hA hAI hw).symm.trans hArea⟩

/-- A Borel weight on the actual parameter subset can be used directly, with
its inherited Lebesgue measure on the source and its true values in the fiber sum. -/
theorem lipschitz_curve_area_formula_Icc_weighted_on_subtype {a b : ℝ} {n : ℕ} (hab : a ≤ b)
    {γ : Icc a b → 𝔼[n]} {K : ℝ≥0} (hγ : LipschitzWith K γ)
    {A : Set ℝ} (hA : MeasurableSet A) (hAI : A ⊆ Icc a b) (w : A → ℝ≥0∞) (hw : Measurable w) :
    AEMeasurable (fun y => ∑' t : closedCurveFiber γ A y, w ⟨t.val.val, t.property.1⟩)
      (Measure.hausdorffMeasure 1) ∧
    (∫⁻ t : A, w t * ENNReal.ofReal (closedCurveSpeed hab γ t.val)
      ∂((volume : Measure ℝ).comap Subtype.val)) =
      ∫⁻ y, (∑' t : closedCurveFiber γ A y, w ⟨t.val.val, t.property.1⟩)
        ∂(Measure.hausdorffMeasure 1) := by
  let W := Function.extend (Subtype.val : A → ℝ) w (fun _ => 0)
  have hEmb := MeasurableEmbedding.subtype_coe hA
  have hW : Measurable W := hEmb.measurable_extend hw measurable_const
  have hValue (t : A) : W t.val = w t := hEmb.injective.extend_apply _ _ _
  obtain ⟨hMeas, hArea⟩ := lipschitz_curve_area_formula_Icc_weighted hab hγ hA hAI hW
  have hAgree : (fun y => ∑' t : closedCurveFiber γ A y, W t.val.val) =
      (fun y => ∑' t : closedCurveFiber γ A y, w ⟨t.val.val, t.property.1⟩) := by
    funext y
    exact tsum_congr fun t => hValue ⟨t.val.val, t.property.1⟩
  rw [hAgree] at hMeas hArea
  refine ⟨hMeas, ?_⟩
  calc
    _ = ∫⁻ t : A, W t.val * ENNReal.ofReal (closedCurveSpeed hab γ t.val)
          ∂((volume : Measure ℝ).comap Subtype.val) := lintegral_congr fun t => by rw [hValue]
    _ = ∫⁻ t in A, W t * ENNReal.ofReal (closedCurveSpeed hab γ t) :=
      lintegral_subtype_comap (μ := volume) hA
        (fun t : ℝ => W t * ENNReal.ofReal (closedCurveSpeed hab γ t))
    _ = _ := hArea

end MathLibrary.GeometricMeasureTheory
