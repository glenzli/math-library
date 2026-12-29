import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.Algebra.Order.Field.Pointwise

open MeasureTheory Set
open scoped ENNReal NNReal

namespace MathLibrary.GeometricMeasureTheory

private theorem antilipschitz_of_dist_lower {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (f : X → Y) {m : ℝ} (hm : 0 < m) (h : ∀ x y, m * dist x y ≤ dist (f x) (f y)) :
    AntilipschitzWith (m⁻¹).toNNReal f := by
  apply AntilipschitzWith.of_le_mul_dist
  intro x y
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr hm.le), ← div_eq_inv_mul]
  exact (le_div_iff₀ hm).2 (by simpa only [mul_comm] using h x y)

/-- The actual inverse from the metric range has the reciprocal Lipschitz constant.

Math Workspace anchor: h-c462f8745a0afd54
-/
theorem lipschitzWith_rangeInverse_of_dist_lower {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (f : X → Y) {m : ℝ} (hm : 0 < m) (h : ∀ x y, m * dist x y ≤ dist (f x) (f y)) :
    ∃ hinj : Function.Injective f, LipschitzWith (m⁻¹).toNNReal (Equiv.ofInjective f hinj).symm := by
  have anti := antilipschitz_of_dist_lower f hm h
  let e := Equiv.ofInjective f anti.injective
  have antiRange : AntilipschitzWith (m⁻¹).toNNReal e := by
    apply AntilipschitzWith.of_le_mul_dist
    exact anti.le_mul_dist
  exact ⟨anti.injective, antiRange.to_rightInverse e.apply_symm_apply⟩

/-- The two metric inequalities give the exact Hausdorff measure bounds for
all subsets, including those with infinite Hausdorff measure.

Math Workspace anchor: h-c462f8745a0afd54
-/
theorem hausdorffMeasure_image_bilipschitz_dist_bounds {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    (f : X → Y) {m L s : ℝ} (hm : 0 < m) (hmL : m ≤ L) (hs : 0 < s)
    (h : ∀ x y, m * dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ L * dist x y)
    (E : Set X) :
    (ENNReal.ofReal m)^s * μH[s] E ≤ μH[s] (f '' E) ∧
      μH[s] (f '' E) ≤ (ENNReal.ofReal L)^s * μH[s] E := by
  have hLip : LipschitzWith L.toNNReal f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.coe_toNNReal _ (hm.le.trans hmL)]
    exact (h x y).2
  have hAnti := antilipschitz_of_dist_lower f hm (fun x y => (h x y).1)
  have hLower := hAnti.le_hausdorffMeasure_image hs.le E
  change μH[s] E ≤ (ENNReal.ofReal (m⁻¹))^s * μH[s] (f '' E) at hLower
  rw [ENNReal.ofReal_inv_of_pos hm, ENNReal.inv_rpow] at hLower
  have hNonzero : (ENNReal.ofReal m)^s ≠ 0 :=
    (ENNReal.rpow_pos_of_nonneg (ENNReal.ofReal_pos.mpr hm) hs.le).ne'
  have hFinite : (ENNReal.ofReal m)^s ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hs.le ENNReal.ofReal_ne_top
  have hScaled := mul_le_mul_right hLower ((ENNReal.ofReal m)^s)
  rw [ENNReal.mul_inv_cancel_left hNonzero hFinite] at hScaled
  exact ⟨hScaled, hLip.hausdorffMeasure_image_le hs.le E⟩

/-- The actual functions `t ↦ m*t` and `t ↦ L*t` obey the given two distance
constraints and attain the respective bounds on the closed unit interval.

Math Workspace anchor: h-c462f8745a0afd54
-/
theorem hausdorffMeasure_bilipschitz_unit_interval_equalities {m L : ℝ} (hm : 0 < m) (hmL : m ≤ L) :
    (∀ x y : ℝ, m * dist x y ≤ dist (m*x) (m*y) ∧ dist (m*x) (m*y) ≤ L * dist x y) ∧
    (∀ x y : ℝ, m * dist x y ≤ dist (L*x) (L*y) ∧ dist (L*x) (L*y) ≤ L * dist x y) ∧
    μH[1] ((fun t : ℝ => m*t) '' Icc 0 1) = ENNReal.ofReal m * μH[1] (Icc (0 : ℝ) 1) ∧
    μH[1] ((fun t : ℝ => L*t) '' Icc 0 1) = ENNReal.ofReal L * μH[1] (Icc (0 : ℝ) 1) := by
  have hdist (c : ℝ) (hc : 0 ≤ c) (x y : ℝ) : dist (c*x) (c*y) = c * dist x y := by
    simpa only [smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg hc] using dist_smul₀ c x y
  have hunit : μH[1] (Icc (0 : ℝ) 1) = 1 := by
    rw [hausdorffMeasure_real, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  have hmeasure (c : ℝ) (hc : 0 < c) :
      μH[1] ((fun t : ℝ => c*t) '' Icc 0 1) = ENNReal.ofReal c * μH[1] (Icc (0 : ℝ) 1) := by
    have himage : (fun t : ℝ => c*t) '' Icc 0 1 = Icc 0 c := by
      simpa only [OrderIso.mulLeft₀_apply, mul_zero, mul_one] using
        (OrderIso.mulLeft₀ c hc).image_Icc (0 : ℝ) 1
    rw [hunit, mul_one, himage, hausdorffMeasure_real, Real.volume_Icc, sub_zero]
  refine ⟨fun x y => ?_, fun x y => ?_, hmeasure m hm, hmeasure L (hm.trans_le hmL)⟩
  · rw [hdist m hm.le]
    exact ⟨le_rfl, mul_le_mul_of_nonneg_right hmL dist_nonneg⟩
  · rw [hdist L (hm.le.trans hmL)]
    exact ⟨mul_le_mul_of_nonneg_right hmL dist_nonneg, le_rfl⟩

end MathLibrary.GeometricMeasureTheory
