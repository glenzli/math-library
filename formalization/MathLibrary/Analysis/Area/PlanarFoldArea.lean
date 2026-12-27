import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MathLibrary.Analysis.PlanarFoldArea

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Interval Topology

noncomputable section

/-- The open rectangle that is folded along its vertical midline. -/
def sourceRect : Set (ℝ × ℝ) := Ioo (-1) 1 ×ˢ Ioo 0 1

def imageRect : Set (ℝ × ℝ) := Ico 0 1 ×ˢ Ioo 0 1

def positiveImage : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo 0 1

/-- The fold acts on the first coordinate and preserves the second. -/
def fold (p : ℝ × ℝ) : ℝ × ℝ := (|p.1|, p.2)

def fiber (q : ℝ × ℝ) : Set (ℝ × ℝ) := {p ∈ sourceRect | fold p = q}

def weight (p : ℝ × ℝ) : ℝ := p.1 ^ 2 + p.2

/-- The derivative on a half-plane is diagonal with entries `(c, 1)`. -/
def diagonal (c : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (c • ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.id ℝ ℝ)

def jacobian (p : ℝ × ℝ) : ℝ := |(fderiv ℝ fold p).toLinearMap.det|

theorem determinant_diagonal (c : ℝ) : (diagonal c).toLinearMap.det = c := by
  rw [diagonal, ContinuousLinearMap.coe_prodMap, LinearMap.det_prodMap]
  simp [LinearMap.det_ring]

theorem hasFDerivAt_positive {p : ℝ × ℝ} (hp : 0 < p.1) :
    HasFDerivAt fold (diagonal 1) p := by
  apply (diagonal 1).hasFDerivAt.congr_of_eventuallyEq
  have hNeighborhood : {q : ℝ × ℝ | 0 < q.1} ∈ 𝓝 p :=
    (isOpen_lt continuous_const continuous_fst).mem_nhds hp
  filter_upwards [hNeighborhood] with q hq
  simp [fold, diagonal, abs_of_pos (show 0 < q.1 from hq)]

theorem hasFDerivAt_negative {p : ℝ × ℝ} (hp : p.1 < 0) :
    HasFDerivAt fold (diagonal (-1)) p := by
  apply (diagonal (-1)).hasFDerivAt.congr_of_eventuallyEq
  have hNeighborhood : {q : ℝ × ℝ | q.1 < 0} ∈ 𝓝 p :=
    (isOpen_lt continuous_fst continuous_const).mem_nhds hp
  filter_upwards [hNeighborhood] with q hq
  simp [fold, diagonal, Prod.map, abs_of_neg (show q.1 < 0 from hq)]

private theorem ae_fst_ne_zero : ∀ᵐ p : ℝ × ℝ ∂volume, p.1 ≠ 0 := by
  have hNull : volume (({0} : Set ℝ) ×ˢ (univ : Set ℝ)) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]
  have hOff : ∀ᵐ p : ℝ × ℝ ∂volume, p ∉ ({0} : Set ℝ) ×ˢ (univ : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.mp hNull
  filter_upwards [hOff] with p hp
  simpa only [mem_prod, mem_singleton_iff, mem_univ, and_true] using hp

/-- The absolute determinant of the actual Fréchet derivative is one almost everywhere.

Math Workspace anchor: h-c69a8b1f596d83cd
-/
theorem jacobian_ae_eq_one : ∀ᵐ p : ℝ × ℝ ∂volume, jacobian p = 1 := by
  filter_upwards [ae_fst_ne_zero] with p hp
  rcases lt_or_gt_of_ne hp with hNeg | hPos
  · rw [jacobian, (hasFDerivAt_negative hNeg).fderiv, determinant_diagonal, abs_neg, abs_one]
  · rw [jacobian, (hasFDerivAt_positive hPos).fderiv, determinant_diagonal, abs_one]

theorem image_eq_imageRect : fold '' sourceRect = imageRect := by
  ext q
  constructor
  · rintro ⟨p, ⟨hpX, hpY⟩, rfl⟩
    exact ⟨⟨abs_nonneg _, abs_lt.mpr hpX⟩, hpY⟩
  · rintro ⟨⟨hqXLower, hqXUpper⟩, hqY⟩
    refine ⟨q, ⟨⟨by linarith, hqXUpper⟩, hqY⟩, ?_⟩
    exact Prod.ext (abs_of_nonneg hqXLower) rfl

private theorem distinct_reflections {q : ℝ × ℝ} (hq : 0 < q.1) :
    q ≠ (-q.1, q.2) := by
  intro h
  have hx : q.1 = -q.1 := congrArg Prod.fst h
  linarith

/-- Positive image coordinates give exactly the two reflected points. -/
theorem fiber_positive {q : ℝ × ℝ} (hq : q ∈ positiveImage) :
    fiber q = {q, (-q.1, q.2)} := by
  ext p
  change (p ∈ sourceRect ∧ (|p.1|, p.2) = q) ↔ p ∈ {q, (-q.1, q.2)}
  simp only [mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨_, hFold⟩
    have hx : |p.1| = q.1 := congrArg Prod.fst hFold
    have hy := congrArg (Prod.snd : ℝ × ℝ → ℝ) hFold
    rcases le_or_gt 0 p.1 with hPos | hNeg
    · rw [abs_of_nonneg hPos] at hx
      exact Or.inl (Prod.ext hx hy)
    · rw [abs_of_neg hNeg] at hx
      exact Or.inr (Prod.ext (by linarith) hy)
  · have hLower : 0 < q.1 := hq.1.1
    have hUpper : q.1 < 1 := hq.1.2
    rintro (rfl | rfl)
    · exact ⟨⟨⟨by linarith, hUpper⟩, hq.2⟩, Prod.ext (abs_of_pos hLower) rfl⟩
    · refine ⟨⟨⟨by linarith, by linarith⟩, hq.2⟩, Prod.ext ?_ rfl⟩
      exact (abs_neg q.1).trans (abs_of_pos hLower)

/-- An image point on the crease has just its original zero first coordinate. -/
theorem fiber_on_crease {q : ℝ × ℝ} (hX : q.1 = 0) (hY : q.2 ∈ Ioo 0 1) :
    fiber q = {q} := by
  ext p
  change (p ∈ sourceRect ∧ (|p.1|, p.2) = q) ↔ p ∈ ({q} : Set (ℝ × ℝ))
  simp only [mem_singleton_iff]
  constructor
  · rintro ⟨_, hFold⟩
    have hx : |p.1| = q.1 := congrArg Prod.fst hFold
    have hy := congrArg (Prod.snd : ℝ × ℝ → ℝ) hFold
    exact Prod.ext ((abs_eq_zero.mp (hx.trans hX)).trans hX.symm) hy
  · rintro rfl
    exact ⟨⟨⟨by linarith, by linarith⟩, hY⟩, Prod.ext (by simp [hX]) rfl⟩

theorem fiber_outside {q : ℝ × ℝ} (hq : q ∉ imageRect) : fiber q = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr ?_
  rintro p ⟨hp, hEq⟩
  exact hq (image_eq_imageRect ▸ ⟨p, hp, hEq⟩)

theorem finite_fiber (q : ℝ × ℝ) : (fiber q).Finite := by
  by_cases hq : q ∈ imageRect
  · rcases eq_or_lt_of_le (show 0 ≤ q.1 from hq.1.1) with hZero | hPos
    · rw [fiber_on_crease hZero.symm hq.2]
      exact finite_singleton _
    · rw [fiber_positive ⟨⟨hPos, hq.1.2⟩, hq.2⟩]
      exact (finite_singleton _).insert _
  · rw [fiber_outside hq]
    exact finite_empty

theorem ncard_fiber_positive {q : ℝ × ℝ} (hq : q ∈ positiveImage) : (fiber q).ncard = 2 := by
  rw [fiber_positive hq, ncard, encard_pair (distinct_reflections hq.1.1)]
  rfl

theorem ncard_fiber_on_crease {q : ℝ × ℝ} (hX : q.1 = 0) (hY : q.2 ∈ Ioo 0 1) :
    (fiber q).ncard = 1 := by
  rw [fiber_on_crease hX hY, ncard_singleton]

theorem ncard_fiber_outside {q : ℝ × ℝ} (hq : q ∉ imageRect) : (fiber q).ncard = 0 := by
  rw [fiber_outside hq, ncard_empty]

/-- Math Workspace anchor: h-c69a8b1f596d83cd
-/
theorem volume_image_eq_one : volume (fold '' sourceRect) = 1 := by
  rw [image_eq_imageRect, imageRect, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ioo]
  norm_num

private theorem volume_source_eq_two : volume sourceRect = 2 := by
  rw [sourceRect, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
  norm_num

private theorem volume_positiveImage_eq_one : volume positiveImage = 1 := by
  rw [positiveImage, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
  norm_num

/-- The Jacobian integral over the original rectangle is two.

Math Workspace anchor: h-c69a8b1f596d83cd
-/
theorem integral_jacobian_eq_two : (∫ p in sourceRect, jacobian p) = 2 := by
  rw [integral_congr_ae (ae_restrict_of_ae jacobian_ae_eq_one), setIntegral_const, measureReal_def,
    volume_source_eq_two]
  norm_num

private theorem mem_positiveImage_of_ne_zero {q : ℝ × ℝ} (hX : q.1 ≠ 0) (hq : q ∈ imageRect) :
    q ∈ positiveImage :=
  ⟨⟨lt_of_le_of_ne hq.1.1 hX.symm, hq.1.2⟩, hq.2⟩

private theorem measurableSet_positiveImage : MeasurableSet positiveImage :=
  measurableSet_Ioo.prod measurableSet_Ioo

/-- Integrating the actual finite fiber cardinalities over the plane gives two.

Math Workspace anchor: h-c69a8b1f596d83cd
-/
theorem integral_multiplicity_eq_two : (∫ q : ℝ × ℝ, ((fiber q).ncard : ℝ)) = 2 := by
  have hAE : (fun q : ℝ × ℝ => ((fiber q).ncard : ℝ)) =ᵐ[volume]
      positiveImage.indicator (fun _ => (2 : ℝ)) := by
    filter_upwards [ae_fst_ne_zero] with q hX
    by_cases hq : q ∈ positiveImage
    · simp only [ncard_fiber_positive hq, Nat.cast_ofNat, indicator_of_mem hq]
    · have hOutside : q ∉ imageRect := fun h => hq (mem_positiveImage_of_ne_zero hX h)
      simp only [ncard_fiber_outside hOutside, Nat.cast_zero, indicator_of_notMem hq]
  rw [integral_congr_ae hAE, integral_indicator measurableSet_positiveImage, setIntegral_const,
    measureReal_def, volume_positiveImage_eq_one, ENNReal.toReal_one, one_smul]

/-- The sum of the prescribed weights evaluated at the actual preimages in `sourceRect`. -/
def weightedFiber (q : ℝ × ℝ) : ℝ := by
  classical
  exact ∑ p ∈ (finite_fiber q).toFinset, weight p

theorem weightedFiber_positive {q : ℝ × ℝ} (hq : q ∈ positiveImage) :
    weightedFiber q = 2 * weight q := by
  classical
  have hFinset : (finite_fiber q).toFinset = {q, (-q.1, q.2)} := by
    apply Finset.coe_injective
    simp [fiber_positive hq]
  rw [weightedFiber, hFinset, Finset.sum_insert, Finset.sum_singleton]
  · change (q.1 ^ 2 + q.2) + ((-q.1) ^ 2 + q.2) = 2 * (q.1 ^ 2 + q.2)
    ring
  · simp [distinct_reflections hq.1.1]

theorem weightedFiber_on_crease {q : ℝ × ℝ} (hX : q.1 = 0) (hY : q.2 ∈ Ioo 0 1) :
    weightedFiber q = q.2 := by
  classical
  have hFinset : (finite_fiber q).toFinset = {q} := by
    apply Finset.coe_injective
    simp [fiber_on_crease hX hY]
  rw [weightedFiber, hFinset, Finset.sum_singleton]
  simp [weight, hX]

theorem weightedFiber_outside {q : ℝ × ℝ} (hq : q ∉ imageRect) : weightedFiber q = 0 := by
  classical
  have hFinset : (finite_fiber q).toFinset = ∅ := by
    apply Finset.coe_injective
    simp [fiber_outside hq]
  rw [weightedFiber, hFinset, Finset.sum_empty]

private theorem integral_weight_rectangle {a b : ℝ} (hab : a ≤ b) :
    (∫ p in Ioo a b ×ˢ Ioo 0 1, weight p) = (b ^ 3 - a ^ 3) / 3 + (b - a) / 2 := by
  have hContinuous : Continuous weight := (continuous_fst.pow 2).add continuous_snd
  have hCompact : IsCompact (Icc a b ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hIntegrable : IntegrableOn weight (Ioo a b ×ˢ Ioo 0 1) volume :=
    (hContinuous.continuousOn.integrableOn_compact hCompact).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [Measure.volume_eq_prod] at hIntegrable ⊢
  rw [setIntegral_prod weight hIntegrable]
  have hInner (x : ℝ) : (∫ y in Ioo (0 : ℝ) 1, weight (x, y)) = x ^ 2 + 1 / 2 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    change (∫ y in (0 : ℝ)..1, x ^ 2 + y) = x ^ 2 + 1 / 2
    have hConst : IntervalIntegrable (fun _ : ℝ => x ^ 2) volume 0 1 :=
      continuous_const.intervalIntegrable 0 1
    have hLinear : IntervalIntegrable (fun y : ℝ => y) volume 0 1 :=
      continuous_id.intervalIntegrable 0 1
    rw [intervalIntegral.integral_add hConst hLinear, intervalIntegral.integral_const, integral_id]
    norm_num
  simp_rw [hInner]
  have hPower : IntervalIntegrable (fun x : ℝ => x ^ 2) volume a b :=
    (continuous_id.pow 2).intervalIntegrable a b
  have hConst : IntervalIntegrable (fun _ : ℝ => (1 / 2 : ℝ)) volume a b :=
    continuous_const.intervalIntegrable a b
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_add hPower hConst, integral_pow, intervalIntegral.integral_const]
  norm_num
  ring

/-- The integral of the original weight times the actual Jacobian is five thirds.

Math Workspace anchor: h-c69a8b1f596d83cd
-/
theorem integral_weighted_jacobian_eq_five_thirds :
    (∫ p in sourceRect, weight p * jacobian p) = 5 / 3 := by
  have hAE : (fun p => weight p * jacobian p) =ᵐ[volume.restrict sourceRect] weight := by
    filter_upwards [ae_restrict_of_ae jacobian_ae_eq_one] with p hp
    rw [hp, mul_one]
  rw [integral_congr_ae hAE, sourceRect, integral_weight_rectangle (by norm_num : (-1 : ℝ) ≤ 1)]
  norm_num

/-- Integrating the true sum of input weights over the image fibers gives five thirds.

Math Workspace anchor: h-c69a8b1f596d83cd
-/
theorem integral_weighted_fiber_eq_five_thirds :
    (∫ q : ℝ × ℝ, weightedFiber q) = 5 / 3 := by
  have hAE : weightedFiber =ᵐ[volume] positiveImage.indicator (fun q => 2 * weight q) := by
    filter_upwards [ae_fst_ne_zero] with q hX
    by_cases hq : q ∈ positiveImage
    · rw [indicator_of_mem hq, weightedFiber_positive hq]
    · have hOutside : q ∉ imageRect := fun h => hq (mem_positiveImage_of_ne_zero hX h)
      rw [indicator_of_notMem hq, weightedFiber_outside hOutside]
  rw [integral_congr_ae hAE, integral_indicator measurableSet_positiveImage, integral_const_mul,
    positiveImage, integral_weight_rectangle zero_le_one]
  norm_num

end
end MathLibrary.Analysis.PlanarFoldArea
