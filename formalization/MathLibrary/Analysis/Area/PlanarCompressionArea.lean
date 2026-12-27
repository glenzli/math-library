import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MathLibrary.Analysis.PlanarCompressionArea

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

def sourceRect : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo (-1) 1

def imageRect : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ico 0 1

def upperRect : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo 0 1

def bottomEdge : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ ({0} : Set ℝ)

/-- The lower half is projected vertically onto the bottom edge. -/
def compress (p : ℝ × ℝ) : ℝ × ℝ := (p.1, max 0 p.2)

def fiber (q : ℝ × ℝ) : Set (ℝ × ℝ) := {p ∈ sourceRect | compress p = q}

def horizontalProjection : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap (0 : ℝ →L[ℝ] ℝ)

def jacobian (p : ℝ × ℝ) : ℝ := |(fderiv ℝ compress p).toLinearMap.det|

theorem hasFDerivAt_upper {p : ℝ × ℝ} (hp : 0 < p.2) :
    HasFDerivAt compress (ContinuousLinearMap.id ℝ (ℝ × ℝ)) p := by
  apply (ContinuousLinearMap.id ℝ (ℝ × ℝ)).hasFDerivAt.congr_of_eventuallyEq
  have hNeighborhood : {q : ℝ × ℝ | 0 < q.2} ∈ 𝓝 p :=
    (isOpen_lt continuous_const continuous_snd).mem_nhds hp
  filter_upwards [hNeighborhood] with q hq
  simp [compress, max_eq_right (show 0 ≤ q.2 from (show 0 < q.2 from hq).le)]

theorem hasFDerivAt_lower {p : ℝ × ℝ} (hp : p.2 < 0) :
    HasFDerivAt compress horizontalProjection p := by
  apply horizontalProjection.hasFDerivAt.congr_of_eventuallyEq
  have hNeighborhood : {q : ℝ × ℝ | q.2 < 0} ∈ 𝓝 p :=
    (isOpen_lt continuous_snd continuous_const).mem_nhds hp
  filter_upwards [hNeighborhood] with q hq
  simp [compress, horizontalProjection, Prod.map,
    max_eq_left (show q.2 ≤ 0 from (show q.2 < 0 from hq).le)]

/-- The vertical component has a corner on the horizontal axis. -/
theorem not_differentiableAt_on_axis {p : ℝ × ℝ} (hp : p.2 = 0) :
    ¬ DifferentiableAt ℝ compress p := by
  intro hDiff
  have hPoint : ((p.1, 0) : ℝ × ℝ) = p := Prod.ext rfl hp.symm
  have hAt : DifferentiableAt ℝ compress ((p.1, 0) : ℝ × ℝ) := hPoint ▸ hDiff
  have hLine : DifferentiableAt ℝ (fun t : ℝ => (p.1, t)) 0 :=
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 (0 : ℝ)).differentiableAt
  have hScalar : DifferentiableAt ℝ (fun t : ℝ => max 0 t) 0 :=
    (hAt.comp 0 hLine).snd
  have hAbs : DifferentiableAt ℝ (fun t : ℝ => 2 * max 0 t - t) 0 :=
    (hScalar.const_mul 2).sub differentiableAt_id
  have hIdentity : (fun t : ℝ => 2 * max 0 t - t) = abs := by
    funext t
    rcases le_total t 0 with h | h
    · rw [max_eq_left h, abs_of_nonpos h]
      ring
    · rw [max_eq_right h, abs_of_nonneg h]
      ring
  rw [hIdentity] at hAbs
  exact not_differentiableAt_abs_zero hAbs

theorem det_fderiv_upper {p : ℝ × ℝ} (hp : 0 < p.2) :
    (fderiv ℝ compress p).toLinearMap.det = 1 := by
  rw [(hasFDerivAt_upper hp).fderiv]
  exact LinearMap.det_id

theorem det_fderiv_lower {p : ℝ × ℝ} (hp : p.2 < 0) :
    (fderiv ℝ compress p).toLinearMap.det = 0 := by
  rw [(hasFDerivAt_lower hp).fderiv, horizontalProjection, ContinuousLinearMap.coe_prodMap,
    LinearMap.det_prodMap]
  simp [LinearMap.det_ring]

/-- At the corner Lean's totalized derivative gives the zero extension of the Jacobian. -/
theorem det_fderiv_on_axis {p : ℝ × ℝ} (hp : p.2 = 0) :
    (fderiv ℝ compress p).toLinearMap.det = 0 := by
  rw [fderiv_zero_of_not_differentiableAt (not_differentiableAt_on_axis hp)]
  exact LinearMap.det_zero' (Module.Basis.finTwoProd ℝ)

/-- Math Workspace anchor: h-bdeedb6e04af029f
-/
theorem jacobian_eq_if (p : ℝ × ℝ) :
    jacobian p = if 0 < p.2 then 1 else 0 := by
  rcases lt_trichotomy p.2 0 with hNeg | hZero | hPos
  · rw [jacobian, det_fderiv_lower hNeg, abs_zero, if_neg (not_lt.mpr hNeg.le)]
  · rw [jacobian, det_fderiv_on_axis hZero, abs_zero, hZero, if_neg (lt_irrefl 0)]
  · rw [jacobian, det_fderiv_upper hPos, abs_one, if_pos hPos]

theorem image_eq_imageRect : compress '' sourceRect = imageRect := by
  ext q
  constructor
  · rintro ⟨p, ⟨hpX, hpY⟩, rfl⟩
    exact ⟨hpX, ⟨le_max_left _ _, max_lt_iff.mpr ⟨zero_lt_one, hpY.2⟩⟩⟩
  · rintro ⟨hqX, hqY⟩
    exact ⟨q, ⟨hqX, ⟨by linarith [hqY.1], hqY.2⟩⟩, Prod.ext rfl (max_eq_right hqY.1)⟩

/-- Every point strictly above the bottom of the image has exactly its identical preimage. -/
theorem fiber_upper {q : ℝ × ℝ} (hq : q ∈ upperRect) : fiber q = {q} := by
  ext p
  change (p ∈ sourceRect ∧ (p.1, max 0 p.2) = q) ↔ p ∈ ({q} : Set (ℝ × ℝ))
  rw [mem_singleton_iff]
  constructor
  · rintro ⟨_, hFold⟩
    have hx := congrArg (Prod.fst : ℝ × ℝ → ℝ) hFold
    have hy : max 0 p.2 = q.2 := congrArg (Prod.snd : ℝ × ℝ → ℝ) hFold
    have hNonneg : 0 ≤ p.2 := by
      by_contra! h
      rw [max_eq_left h.le] at hy
      linarith [hq.2.1]
    rw [max_eq_right hNonneg] at hy
    exact Prod.ext hx hy
  · rintro rfl
    exact ⟨⟨hq.1, ⟨by linarith [hq.2.1], hq.2.2⟩⟩, Prod.ext rfl (max_eq_right hq.2.1.le)⟩

/-- A bottom point has the full vertical half-segment as its parameter fiber. -/
theorem fiber_bottom {q : ℝ × ℝ} (hq : q ∈ bottomEdge) :
    fiber q = {q.1} ×ˢ Ioc (-1) 0 := by
  have hqZero : q.2 = 0 := hq.2
  ext p
  change (p ∈ sourceRect ∧ (p.1, max 0 p.2) = q) ↔ p ∈ ({q.1} : Set ℝ) ×ˢ Ioc (-1) 0
  simp only [mem_prod, mem_singleton_iff]
  constructor
  · rintro ⟨⟨_, hpY⟩, hFold⟩
    have hx := congrArg (Prod.fst : ℝ × ℝ → ℝ) hFold
    have hy : max 0 p.2 = q.2 := congrArg (Prod.snd : ℝ × ℝ → ℝ) hFold
    have hYLe : p.2 ≤ 0 := by simpa only [hy, hqZero] using le_max_right (0 : ℝ) p.2
    exact ⟨hx, ⟨hpY.1, hYLe⟩⟩
  · rintro ⟨hx, hy⟩
    have hpX : p.1 ∈ Ioo 0 1 := hx.symm ▸ hq.1
    exact ⟨⟨hpX, ⟨hy.1, by linarith [hy.2]⟩⟩, Prod.ext hx ((max_eq_left hy.2).trans hqZero.symm)⟩

/-- Math Workspace anchor: h-bdeedb6e04af029f
-/
theorem infinite_fiber_bottom {q : ℝ × ℝ} (hq : q ∈ bottomEdge) : (fiber q).Infinite := by
  rw [fiber_bottom hq, singleton_prod]
  exact (Ioc_infinite (by norm_num : (-1 : ℝ) < 0)).image (Prod.mk_right_injective q.1).injOn

theorem fiber_outside {q : ℝ × ℝ} (hq : q ∉ imageRect) : fiber q = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr ?_
  rintro p ⟨hp, hEq⟩
  exact hq (image_eq_imageRect ▸ ⟨p, hp, hEq⟩)

/-- Extended cardinality is essential on the bottom edge. -/
def multiplicity (q : ℝ × ℝ) : ℝ≥0∞ := (fiber q).encard.toENNReal

theorem multiplicity_upper {q : ℝ × ℝ} (hq : q ∈ upperRect) : multiplicity q = 1 := by
  rw [multiplicity, fiber_upper hq, encard_singleton, ENat.toENNReal_one]

theorem multiplicity_bottom {q : ℝ × ℝ} (hq : q ∈ bottomEdge) : multiplicity q = ⊤ := by
  rw [multiplicity, (infinite_fiber_bottom hq).encard_eq, ENat.toENNReal_top]

theorem multiplicity_outside {q : ℝ × ℝ} (hq : q ∉ imageRect) : multiplicity q = 0 := by
  rw [multiplicity, fiber_outside hq, encard_empty, ENat.toENNReal_zero]

private theorem upper_or_bottom_of_mem_image {q : ℝ × ℝ} (hq : q ∈ imageRect) :
    q ∈ upperRect ∨ q ∈ bottomEdge := by
  rcases eq_or_lt_of_le (show 0 ≤ q.2 from hq.2.1) with hZero | hPos
  · exact Or.inr ⟨hq.1, hZero.symm⟩
  · exact Or.inl ⟨hq.1, ⟨hPos, hq.2.2⟩⟩

private theorem measurableSet_sourceRect : MeasurableSet sourceRect :=
  measurableSet_Ioo.prod measurableSet_Ioo

private theorem measurableSet_upperRect : MeasurableSet upperRect :=
  measurableSet_Ioo.prod measurableSet_Ioo

private theorem measurableSet_bottomEdge : MeasurableSet bottomEdge :=
  measurableSet_Ioo.prod (measurableSet_singleton 0)

theorem multiplicity_eq_indicators (q : ℝ × ℝ) :
    multiplicity q =
      upperRect.indicator (fun _ => 1) q + bottomEdge.indicator (fun _ => ⊤) q := by
  by_cases hUpper : q ∈ upperRect
  · have hOff : q ∉ bottomEdge := fun h => (ne_of_gt hUpper.2.1) (show q.2 = 0 from h.2)
    rw [multiplicity_upper hUpper, indicator_of_mem hUpper, indicator_of_notMem hOff, add_zero]
  · by_cases hBottom : q ∈ bottomEdge
    · rw [multiplicity_bottom hBottom, indicator_of_notMem hUpper, indicator_of_mem hBottom, zero_add]
    · have hOut : q ∉ imageRect := fun h => (upper_or_bottom_of_mem_image h).elim hUpper hBottom
      rw [multiplicity_outside hOut, indicator_of_notMem hUpper, indicator_of_notMem hBottom, add_zero]

theorem measurable_multiplicity : Measurable multiplicity := by
  simp_rw [funext multiplicity_eq_indicators]
  exact (measurable_const.indicator measurableSet_upperRect).add
    (measurable_const.indicator measurableSet_bottomEdge)

/-- Math Workspace anchor: h-bdeedb6e04af029f
-/
theorem volume_bottomEdge_eq_zero : volume bottomEdge = 0 := by
  rw [bottomEdge, Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, mul_zero]

private theorem volume_upperRect_eq_one : volume upperRect = 1 := by
  rw [upperRect, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
  norm_num

/-- The original Jacobian integral is the area of the surviving upper rectangle.

Math Workspace anchor: h-bdeedb6e04af029f
-/
theorem integral_jacobian_eq_one : (∫ p in sourceRect, jacobian p) = 1 := by
  have hAE : jacobian =ᵐ[volume.restrict sourceRect] upperRect.indicator (fun _ => (1 : ℝ)) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_sourceRect] with p hp
    by_cases hUpper : p ∈ upperRect
    · rw [jacobian_eq_if, if_pos hUpper.2.1, indicator_of_mem hUpper]
    · have hNotPos : ¬ 0 < p.2 := fun h => hUpper ⟨hp.1, ⟨h, hp.2.2⟩⟩
      rw [jacobian_eq_if, if_neg hNotPos, indicator_of_notMem hUpper]
  have hSubset : upperRect ⊆ sourceRect := by
    rintro p ⟨hpX, hpY⟩
    exact ⟨hpX, ⟨by linarith [hpY.1], hpY.2⟩⟩
  rw [integral_congr_ae hAE, integral_indicator measurableSet_upperRect, setIntegral_const,
    measureReal_def, Measure.restrict_apply measurableSet_upperRect, inter_eq_left.mpr hSubset,
    volume_upperRect_eq_one, ENNReal.toReal_one, one_smul]

/-- The infinite multiplicity on the null bottom edge leaves the nonnegative integral at one.

Math Workspace anchor: h-bdeedb6e04af029f
-/
theorem lintegral_multiplicity_eq_one : (∫⁻ q : ℝ × ℝ, multiplicity q) = 1 := by
  have hOff : ∀ᵐ q : ℝ × ℝ ∂volume, q ∉ bottomEdge :=
    measure_eq_zero_iff_ae_notMem.mp volume_bottomEdge_eq_zero
  have hAE : multiplicity =ᵐ[volume] upperRect.indicator (fun _ => (1 : ℝ≥0∞)) := by
    filter_upwards [hOff] with q hq
    rw [multiplicity_eq_indicators, indicator_of_notMem hq, add_zero]
  rw [lintegral_congr_ae hAE, lintegral_indicator measurableSet_upperRect, setLIntegral_one,
    volume_upperRect_eq_one]

end
end MathLibrary.Analysis.PlanarCompressionArea
