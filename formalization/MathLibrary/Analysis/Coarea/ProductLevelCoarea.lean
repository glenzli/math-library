import MathLibrary.Analysis.AreaFormula.LipschitzAreaFormula
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MathLibrary.Analysis.ProductLevelCoarea

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

noncomputable section

local notation "Line" => EuclideanSpace ℝ (Fin 1)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private def planeCoordinates : Plane ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ))

private def lineCoordinate : Line ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

def point (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

private theorem point_eq_coordinates_symm (x y : ℝ) : point x y = planeCoordinates.symm (x, y) := by
  ext i
  fin_cases i <;> rfl

private theorem lineCoordinate_apply (z : Line) : lineCoordinate z = z 0 := rfl

private theorem measurePreserving_planeCoordinates : MeasurePreserving planeCoordinates volume volume :=
  (volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ)).comp (PiLp.volume_preserving_ofLp (Fin 2))

private theorem measurePreserving_lineCoordinate : MeasurePreserving lineCoordinate volume volume :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))

def domain : Set Plane := {p | p 0 ∈ Ioo 1 2 ∧ p 1 ∈ Ioo 0 1}

def productValue (p : Plane) : ℝ := p 0 * p 1

def weight (p : Plane) : ℝ := p 0 / Real.sqrt ((p 0) ^ 2 + (p 1) ^ 2)

def slice (t : ℝ) : Set Plane := {p ∈ domain | productValue p = t}

def heightGraph (t : ℝ) (p : Line) : Plane := point (p 0) (t / p 0)

def graphDomain (t : ℝ) : Set Line :=
  if 0 < t then lineCoordinate ⁻¹' Ioo (max 1 t) 2 else ∅

private def planeProjection (i : Fin 2) : Plane →L[ℝ] ℝ :=
  PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) i

private def lineProjection : Line →L[ℝ] ℝ :=
  PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 => ℝ) 0

theorem hasFDerivAt_productValue (p : Plane) :
    HasFDerivAt productValue (p 0 • planeProjection 1 + p 1 • planeProjection 0) p :=
  (planeProjection 0).hasFDerivAt.mul (planeProjection 1).hasFDerivAt

theorem hasGradientAt_productValue (p : Plane) : HasGradientAt productValue (point (p 1) (p 0)) p := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hDual : InnerProductSpace.toDual ℝ Plane (point (p 1) (p 0)) =
      p 0 • planeProjection 1 + p 1 • planeProjection 0 := by
    apply ContinuousLinearMap.ext
    intro q
    rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
    have hInner (a b : ℝ) : ⟪a, b⟫ = a * b := by
      first
      | rfl
      | exact mul_comm b a
    simp [point, planeProjection, hInner, add_comm]
  rw [hDual]
  exact hasFDerivAt_productValue p

theorem gradient_norm_productValue (p : Plane) :
    ‖gradient productValue p‖ = Real.sqrt ((p 0) ^ 2 + (p 1) ^ 2) := by
  rw [(hasGradientAt_productValue p).gradient, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [point, Real.norm_eq_abs, add_comm]

theorem weight_nonneg {p : Plane} (hp : p ∈ domain) : 0 ≤ weight p :=
  div_nonneg (by linarith [hp.1.1]) (Real.sqrt_nonneg _)

theorem weighted_gradient_eq_first {p : Plane} (hp : p ∈ domain) :
    weight p * ‖gradient productValue p‖ = p 0 := by
  have hX : 0 < p 0 := by linarith [hp.1.1]
  have hRoot : 0 < Real.sqrt ((p 0) ^ 2 + (p 1) ^ 2) := by positivity
  rw [weight, gradient_norm_productValue, div_mul_cancel₀ _ hRoot.ne']

theorem measurableSet_domain : MeasurableSet domain := by
  change MeasurableSet (planeCoordinates ⁻¹' (Ioo 1 2 ×ˢ Ioo 0 1))
  exact (measurableSet_Ioo.prod measurableSet_Ioo).preimage planeCoordinates.measurable

theorem measurable_weight : Measurable weight :=
  (planeProjection 0).continuous.measurable.div
    (Real.continuous_sqrt.comp (((planeProjection 0).continuous.pow 2).add
      ((planeProjection 1).continuous.pow 2))).measurable

theorem measurableSet_slice (t : ℝ) : MeasurableSet (slice t) := by
  have hVal : Continuous productValue :=
    (planeProjection 0).continuous.mul (planeProjection 1).continuous
  exact measurableSet_domain.inter ((measurableSet_singleton t).preimage hVal.measurable)

theorem measurableSet_graphDomain (t : ℝ) : MeasurableSet (graphDomain t) := by
  by_cases ht : 0 < t
  · rw [graphDomain, if_pos ht]
    exact measurableSet_Ioo.preimage lineCoordinate.measurable
  · rw [graphDomain, if_neg ht]
    exact MeasurableSet.empty

theorem slice_eq_graph_image (t : ℝ) : slice t = heightGraph t '' graphDomain t := by
  ext p
  by_cases ht : 0 < t
  · rw [graphDomain, if_pos ht]
    constructor
    · rintro ⟨⟨hx, hy⟩, hValue⟩
      have hX : 0 < p 0 := by linarith [hx.1]
      have hEq : p 0 * p 1 = t := hValue
      have hY : p 1 = t / p 0 := (eq_div_iff hX.ne').mpr (by rwa [mul_comm])
      have hHeight : t < p 0 := by
        have hMul := mul_lt_mul_of_pos_left hy.2 hX
        rwa [hEq, mul_one] at hMul
      let x : Line := lineCoordinate.symm (p 0)
      have hxCoord : x 0 = p 0 := lineCoordinate.apply_symm_apply (p 0)
      refine ⟨x, ?_, ?_⟩
      · exact ⟨max_lt_iff.mpr ⟨hx.1, hHeight⟩, hx.2⟩
      · rw [heightGraph, hxCoord, ← hY, point_eq_coordinates_symm]
        exact planeCoordinates.symm_apply_apply p
    · rintro ⟨x, hx, rfl⟩
      have hx' : x 0 ∈ Ioo (max 1 t) 2 := hx
      have hBounds := max_lt_iff.mp hx'.1
      have hX : 0 < x 0 := by linarith [hBounds.1]
      change ((x 0 ∈ Ioo (1 : ℝ) 2) ∧ (t / x 0 ∈ Ioo (0 : ℝ) 1)) ∧ x 0 * (t / x 0) = t
      exact ⟨⟨⟨hBounds.1, hx'.2⟩, ⟨div_pos ht hX, (div_lt_iff₀ hX).mpr (by simpa only [one_mul] using hBounds.2)⟩⟩,
        mul_div_cancel₀ t hX.ne'⟩
  · rw [graphDomain, if_neg ht, image_empty]
    simp only [mem_empty_iff_false, iff_false]
    rintro ⟨⟨hx, hy⟩, hValue⟩
    exact ht (hValue ▸ mul_pos (by linarith [hx.1]) hy.1)

theorem slice_outside {t : ℝ} (ht : t ≤ 0 ∨ 2 ≤ t) : slice t = ∅ := by
  rw [slice_eq_graph_image]
  have hEmpty : graphDomain t = ∅ := by
    rcases ht with hLow | hHigh
    · simp [graphDomain, not_lt.mpr hLow]
    · rw [graphDomain, if_pos (by linarith : 0 < t), max_eq_right (by linarith : 1 ≤ t),
        Ioo_eq_empty_of_le hHigh, preimage_empty]
  rw [hEmpty, image_empty]

theorem injective_heightGraph (t : ℝ) : Injective (heightGraph t) := by
  intro p q hEq
  have h := congrArg (fun z : Plane => z 0) hEq
  exact lineCoordinate.injective (show p 0 = q 0 from h)

theorem measurable_heightGraph (t : ℝ) : Measurable (heightGraph t) := by
  have hProj := lineCoordinate.measurable
  simpa only [heightGraph, point_eq_coordinates_symm, lineCoordinate_apply, Function.comp_apply] using
    planeCoordinates.symm.measurable.comp (hProj.prodMk (measurable_const.div hProj))

private def heightGraphNeighborhood : Set Line := {x | 1 < x 0}

private theorem isOpen_heightGraphNeighborhood : IsOpen heightGraphNeighborhood :=
  isOpen_lt continuous_const lineProjection.continuous

private theorem graphDomain_subset_neighborhood (t : ℝ) : graphDomain t ⊆ heightGraphNeighborhood := by
  by_cases ht : 0 < t
  · rw [graphDomain, if_pos ht]
    intro p hp
    exact lt_of_le_of_lt (le_max_left 1 t) (show max 1 t < p 0 from hp.1)
  · rw [graphDomain, if_neg ht]
    exact empty_subset _

private theorem dist_line (p q : Line) : dist p q = |p 0 - q 0| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.sqrt_sq dist_nonneg, Real.dist_eq]

private theorem dist_point_le (x y x' y' : ℝ) :
    dist (point x y) (point x' y') ≤ |x - x'| + |y - y'| := by
  apply (sq_le_sq₀ dist_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))).mp
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  change dist x x' ^ 2 + dist y y' ^ 2 ≤ (|x - x'| + |y - y'|) ^ 2
  simp only [Real.dist_eq]
  nlinarith only [mul_nonneg (abs_nonneg (x - x')) (abs_nonneg (y - y'))]

/-- The height graph is Lipschitz on the open half-line containing every relevant parameter set. -/
theorem lipschitzOn_heightGraph (t : ℝ) :
    LipschitzOnWith (1 + Real.nnabs t) (heightGraph t) heightGraphNeighborhood := by
  apply LipschitzOnWith.of_dist_le_mul
  intro p hp q hq
  change 1 < p 0 at hp
  change 1 < q 0 at hq
  have hp0 : 0 < p 0 := by linarith
  have hq0 : 0 < q 0 := by linarith
  have hpq : 1 ≤ p 0 * q 0 := by
    calc
      1 ≤ p 0 := hp.le
      _ ≤ p 0 * q 0 := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hq.le hp0.le
  have hSub : t / p 0 - t / q 0 = t * (q 0 - p 0) / (p 0 * q 0) := by
    field_simp [hp0.ne', hq0.ne']
  have hRatio : |t / p 0 - t / q 0| ≤ |t| * |p 0 - q 0| := by
    rw [hSub, abs_div, abs_mul, abs_of_pos (mul_pos hp0 hq0), abs_sub_comm (q 0) (p 0)]
    exact div_le_self (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hpq
  rw [dist_line]
  calc
    _ ≤ |p 0 - q 0| + |t / p 0 - t / q 0| := dist_point_le _ _ _ _
    _ ≤ |p 0 - q 0| + |t| * |p 0 - q 0| := add_le_add_right hRatio _
    _ = _ := by simp [add_mul]

def graphDifferential (t x : ℝ) : Line →L[ℝ] Plane :=
  lineProjection.smulRight (point 1 (-(t / x ^ 2)))

theorem hasFDerivAt_heightGraph (t : ℝ) {p : Line} (hp : p 0 ≠ 0) :
    HasFDerivAt (heightGraph t) (graphDifferential t (p 0)) p := by
  have hScalar : HasDerivAt (fun x : ℝ => t / x) (-(t / (p 0) ^ 2)) (p 0) := by
    simpa [div_eq_mul_inv] using (((hasDerivAt_id' (p 0)).inv hp).const_mul t)
  apply hasFDerivWithinAt_univ.mp
  apply (hasFDerivWithinAt_piLp 2).mpr
  intro i
  apply HasFDerivAt.hasFDerivWithinAt
  fin_cases i
  · convert lineProjection.hasFDerivAt (x := p) using 1
    apply ContinuousLinearMap.ext
    intro x
    simp [graphDifferential, lineProjection, point]
  · convert hScalar.comp_hasFDerivAt p lineProjection.hasFDerivAt using 1
    apply ContinuousLinearMap.ext
    intro x
    simp [graphDifferential, lineProjection, point, mul_comm]

theorem graph_gram_jacobian (t : ℝ) {p : Line} (hp : p 0 ≠ 0) :
    rectangular_gram_jacobian (fderiv ℝ (heightGraph t) p) =
      Real.sqrt (1 + (t / (p 0) ^ 2) ^ 2) := by
  let M := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (graphDifferential t (p 0)).toLinearMap
  have hEntry (i : Fin 2) : M i 0 = (point 1 (-(t / (p 0) ^ 2))) i := by
    change (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (graphDifferential t (p 0)).toLinearMap) i 0 = _
    rw [LinearMap.toMatrix_apply]
    change (EuclideanSpace.basisFun (Fin 2) ℝ).repr
        (graphDifferential t (p 0) (EuclideanSpace.basisFun (Fin 1) ℝ 0)) i = _
    simp [graphDifferential, lineProjection]
  rw [(hasFDerivAt_heightGraph t hp).fderiv, rectangular_gram_jacobian]
  change Real.sqrt (M.transpose * M).det = _
  rw [Matrix.det_fin_one, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Matrix.transpose_apply, hEntry]
  change Real.sqrt (1 * 1 + (-(t / (p 0) ^ 2)) * (-(t / (p 0) ^ 2))) = _
  simp [pow_two]

theorem graph_weight_times_gram (t : ℝ) {p : Line} (hp : 0 < p 0) :
    weight (heightGraph t p) * rectangular_gram_jacobian (fderiv ℝ (heightGraph t) p) = 1 := by
  rw [graph_gram_jacobian t hp.ne']
  change p 0 / Real.sqrt ((p 0) ^ 2 + (t / p 0) ^ 2) *
    Real.sqrt (1 + (t / (p 0) ^ 2) ^ 2) = 1
  have hSq : (p 0) ^ 2 + (t / p 0) ^ 2 = (p 0) ^ 2 * (1 + (t / (p 0) ^ 2) ^ 2) := by
    field_simp [hp.ne']
  have hJ : 0 < Real.sqrt (1 + (t / (p 0) ^ 2) ^ 2) := by positivity
  rw [hSq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hp.le]
  field_simp [hp.ne', hJ.ne']

/-- The actual weighted Hausdorff integral over the height-`t` slice. -/
def weightedSliceIntegral (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ p in slice t, ENNReal.ofReal (weight p) ∂μHE[1]

private theorem weightedFiber_eq_indicator (t : ℝ) (q : Plane) :
    (∑' p : {p ∈ graphDomain t | heightGraph t p = q},
      ENNReal.ofReal (weight (heightGraph t p))) =
    (heightGraph t '' graphDomain t).indicator (fun p => ENNReal.ofReal (weight p)) q := by
  by_cases hImage : q ∈ heightGraph t '' graphDomain t
  · rw [indicator_of_mem hImage]
    obtain ⟨p, hp, hEq⟩ := hImage
    let p₀ : {p ∈ graphDomain t | heightGraph t p = q} := ⟨p, hp, hEq⟩
    calc
      _ = ENNReal.ofReal (weight (heightGraph t p₀)) := by
        apply tsum_eq_single p₀
        intro x hx
        exact (hx (Subtype.ext ((injective_heightGraph t) (x.2.2.trans hEq.symm)))).elim
      _ = _ := by
        change ENNReal.ofReal (weight (heightGraph t p)) = _
        rw [hEq]
  · letI : IsEmpty {p ∈ graphDomain t | heightGraph t p = q} :=
      ⟨fun p => hImage ⟨p.1, p.2.1, p.2.2⟩⟩
    rw [tsum_empty, indicator_of_notMem hImage]

/-- The weighted area formula on the injective height graph gives its parameter length. -/
theorem weightedSliceIntegral_eq_graphDomain_volume (t : ℝ) :
    weightedSliceIntegral t = volume (graphDomain t) := by
  have hWeight : Measurable (fun p => ENNReal.ofReal (weight (heightGraph t p))) :=
    ENNReal.continuous_ofReal.measurable.comp (measurable_weight.comp (measurable_heightGraph t))
  have hArea := (lipschitz_area_formula_weighted (by norm_num : 0 < (1 : ℕ))
    isOpen_heightGraphNeighborhood (lipschitzOn_heightGraph t) (graphDomain_subset_neighborhood t)
    (measurableSet_graphDomain t) hWeight).2
  have hInput :
      (∫⁻ p in graphDomain t, ENNReal.ofReal (weight (heightGraph t p)) *
        ENNReal.ofReal (rectangular_gram_jacobian (fderiv ℝ (heightGraph t) p))) =
      volume (graphDomain t) := by
    rw [← setLIntegral_one (graphDomain t)]
    apply setLIntegral_congr_fun (measurableSet_graphDomain t)
    intro p hp
    have hpX : 1 < p 0 := graphDomain_subset_neighborhood t hp
    have hpPos : 0 < p 0 := by linarith
    have hW : 0 ≤ weight (heightGraph t p) :=
      div_nonneg hpPos.le (Real.sqrt_nonneg _)
    change ENNReal.ofReal (weight (heightGraph t p)) *
      ENNReal.ofReal (rectangular_gram_jacobian (fderiv ℝ (heightGraph t) p)) = 1
    rw [← ENNReal.ofReal_mul hW, graph_weight_times_gram t hpPos, ENNReal.ofReal_one]
  have hOutput :
      (∫⁻ q : Plane, ∑' p : {p ∈ graphDomain t | heightGraph t p = q},
        ENNReal.ofReal (weight (heightGraph t p)) ∂μHE[1]) = weightedSliceIntegral t := by
    simp_rw [weightedFiber_eq_indicator t]
    rw [← slice_eq_graph_image, lintegral_indicator (measurableSet_slice t)]
    rfl
  exact hOutput.symm.trans (hArea.symm.trans hInput)

/-- Math Workspace anchor: h-3cb8b87b95233496
-/
theorem weightedSliceIntegral_eq (t : ℝ) :
    weightedSliceIntegral t = if 0 < t then ENNReal.ofReal (2 - max 1 t) else 0 := by
  rw [weightedSliceIntegral_eq_graphDomain_volume, graphDomain]
  by_cases ht : 0 < t
  · rw [if_pos ht, if_pos ht,
      measurePreserving_lineCoordinate.measure_preimage measurableSet_Ioo.nullMeasurableSet,
      Real.volume_Ioo]
  · rw [if_neg ht, if_neg ht, measure_empty]

/-- Math Workspace anchor: h-3cb8b87b95233496
-/
theorem weightedSliceIntegral_endpoints :
    weightedSliceIntegral 0 = 0 ∧ weightedSliceIntegral 1 = 1 ∧ weightedSliceIntegral 2 = 0 := by
  norm_num [weightedSliceIntegral_eq]

theorem weightedSliceIntegral_eq_indicators (t : ℝ) :
    weightedSliceIntegral t = (Ioc (0 : ℝ) 1).indicator (fun _ => 1) t +
      (Ioo (1 : ℝ) 2).indicator (fun s => ENNReal.ofReal (2 - s)) t := by
  rw [weightedSliceIntegral_eq]
  by_cases h0 : 0 < t
  · rw [if_pos h0]
    rcases le_or_gt t 1 with hLeft | hRight
    · have hIn : t ∈ Ioc 0 1 := ⟨h0, hLeft⟩
      have hOut : t ∉ Ioo 1 2 := fun h => (not_lt.mpr hLeft) h.1
      rw [max_eq_left hLeft, indicator_of_mem hIn, indicator_of_notMem hOut, add_zero]
      norm_num
    · have hOut : t ∉ Ioc 0 1 := fun h => (not_le.mpr hRight) h.2
      rw [max_eq_right hRight.le, indicator_of_notMem hOut, zero_add]
      rcases lt_or_ge t 2 with hInterior | hAbove
      · rw [indicator_of_mem (show t ∈ Ioo (1 : ℝ) 2 from ⟨hRight, hInterior⟩)]
      · have hOff : t ∉ Ioo 1 2 := fun h => (not_lt.mpr hAbove) h.2
        rw [indicator_of_notMem hOff, ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr hAbove)]
  · have hLeft : t ∉ Ioc 0 1 := fun h => h0 h.1
    have hRight : t ∉ Ioo 1 2 := fun h => h0 (by linarith [h.1])
    rw [if_neg h0, indicator_of_notMem hLeft, indicator_of_notMem hRight, add_zero]

theorem measurable_weightedSliceIntegral : Measurable weightedSliceIntegral := by
  rw [funext weightedSliceIntegral_eq_indicators]
  exact (measurable_const.indicator measurableSet_Ioc).add
    ((ENNReal.continuous_ofReal.measurable.comp (measurable_const.sub measurable_id)).indicator
      measurableSet_Ioo)

private theorem lintegral_first_Ioo :
    (∫⁻ x in Ioo (1 : ℝ) 2, ENNReal.ofReal x) = ENNReal.ofReal (3 / 2) := by
  have hInt : IntegrableOn (fun x : ℝ => x) (Ioo (1 : ℝ) 2) :=
    (continuous_id.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hAE : ∀ᵐ x ∂volume.restrict (Ioo (1 : ℝ) 2), 0 ≤ x :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hx => by linarith [hx.1]
  rw [← ofReal_integral_eq_lintegral_ofReal hInt hAE, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2), integral_id]
  norm_num

/-- The nonnegative integral on the original rectangle is three halves. -/
theorem lintegral_weighted_gradient_eq :
    (∫⁻ p in domain, ENNReal.ofReal (weight p) * ENNReal.ofReal ‖gradient productValue p‖) =
      ENNReal.ofReal (3 / 2) := by
  calc
    _ = ∫⁻ p in domain, ENNReal.ofReal (p 0) := by
      apply setLIntegral_congr_fun measurableSet_domain
      intro p hp
      change ENNReal.ofReal (weight p) * ENNReal.ofReal ‖gradient productValue p‖ =
        ENNReal.ofReal (p 0)
      rw [← ENNReal.ofReal_mul (weight_nonneg hp), weighted_gradient_eq_first hp]
    _ = ∫⁻ q in Ioo (1 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 1, ENNReal.ofReal q.1 := by
      change (∫⁻ p in planeCoordinates ⁻¹' (Ioo (1 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 1),
        ENNReal.ofReal (planeCoordinates p).1) = _
      exact measurePreserving_planeCoordinates.setLIntegral_comp_preimage_emb
        planeCoordinates.measurableEmbedding (fun q => ENNReal.ofReal q.1)
        (Ioo (1 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 1)
    _ = ∫⁻ x in Ioo (1 : ℝ) 2, ∫⁻ _ in Ioo (0 : ℝ) 1, ENNReal.ofReal x :=
      setLIntegral_prod _ (ENNReal.continuous_ofReal.measurable.comp measurable_fst).aemeasurable
    _ = _ := by
      simp_rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]
      exact lintegral_first_Ioo

private theorem lintegral_height_tail :
    (∫⁻ t in Ioo (1 : ℝ) 2, ENNReal.ofReal (2 - t)) = ENNReal.ofReal (1 / 2) := by
  have hCont : Continuous (fun t : ℝ => 2 - t) := continuous_const.sub continuous_id
  have hInt : IntegrableOn (fun t : ℝ => 2 - t) (Ioo (1 : ℝ) 2) :=
    (hCont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hAE : ∀ᵐ t ∂volume.restrict (Ioo (1 : ℝ) 2), 0 ≤ 2 - t :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ ht => sub_nonneg.mpr ht.2.le
  have hConst : IntervalIntegrable (fun _ : ℝ => (2 : ℝ)) volume 1 2 :=
    continuous_const.intervalIntegrable 1 2
  have hId : IntervalIntegrable (fun t : ℝ => t) volume 1 2 :=
    continuous_id.intervalIntegrable 1 2
  rw [← ofReal_integral_eq_lintegral_ofReal hInt hAE, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2),
    intervalIntegral.integral_sub hConst hId, intervalIntegral.integral_const, integral_id]
  norm_num

/-- The weighted slice integrals add to three halves over all heights. -/
theorem lintegral_weighted_slices_eq :
    (∫⁻ t : ℝ, weightedSliceIntegral t) = ENNReal.ofReal (3 / 2) := by
  simp_rw [weightedSliceIntegral_eq_indicators]
  rw [lintegral_add_left (measurable_const.indicator measurableSet_Ioc),
    lintegral_indicator measurableSet_Ioc, setLIntegral_one, Real.volume_Ioc, sub_zero,
    lintegral_indicator measurableSet_Ioo, lintegral_height_tail,
    ← ENNReal.ofReal_add (by norm_num : 0 ≤ (1 : ℝ)) (by norm_num : 0 ≤ (1 / 2 : ℝ))]
  norm_num

/-- The direct weighted scalar coarea equality for the `xy` example.

Math Workspace anchor: h-3cb8b87b95233496
-/
theorem coarea_product_weight :
    (∫⁻ p in domain, ENNReal.ofReal (weight p) * ENNReal.ofReal ‖gradient productValue p‖) =
      ∫⁻ t : ℝ, ∫⁻ p in slice t, ENNReal.ofReal (weight p) ∂μHE[1] :=
  lintegral_weighted_gradient_eq.trans lintegral_weighted_slices_eq.symm

end
end MathLibrary.Analysis.ProductLevelCoarea
