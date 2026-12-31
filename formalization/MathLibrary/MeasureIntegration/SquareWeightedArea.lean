import MathLibrary.Analysis.Banach.BanachWeightedSubstitution
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Real.Sign
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Weighted area and signed cancellation for the square function -/

open Filter MathLibrary.Analysis MeasureTheory Set
open scoped ENNReal Topology

namespace MathLibrary.MeasureIntegration

noncomputable section

/-- The square profile in the exercise. -/
def square_area_curve (x : ℝ) : ℝ := x ^ 2

/-- The domain weight in the exercise. -/
def square_area_weight (x : ℝ) : ℝ := 1 + x ^ 2

theorem square_area_deriv (x : ℝ) : deriv square_area_curve x = 2 * x := by
  have h : HasDerivAt square_area_curve (2 * x) x := by
    change HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x
    simpa using hasDerivAt_pow 2 x
  exact h.deriv

private theorem square_area_weight_nonneg (x : ℝ) : 0 ≤ square_area_weight x :=
  add_nonneg zero_le_one (sq_nonneg x)

private theorem square_area_absolutelyContinuous :
    AbsolutelyContinuousOnInterval square_area_curve (-1) 1 := by
  have hId : AbsolutelyContinuousOnInterval (id : ℝ → ℝ) (-1) 1 :=
    LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval
  change AbsolutelyContinuousOnInterval (fun t : ℝ ↦ t ^ 2) (-1) 1
  simpa only [pow_two] using hId.mul hId

/-- The actual closed-interval fiber. -/
def square_area_fiber (y : ℝ) : Set ℝ :=
  {x ∈ Icc (-1 : ℝ) 1 | square_area_curve x = y}

/-- Math Workspace anchor: h-9ff0ffddf61d9dfb
The inverse images of a height in the range are its positive and negative square roots. -/
theorem square_area_fiber_eq {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    square_area_fiber y = ({Real.sqrt y, -Real.sqrt y} : Set ℝ) := by
  have hSquare := Real.sq_sqrt hy.1
  have hLower := Real.sqrt_nonneg y
  have hUpper : Real.sqrt y ≤ 1 :=
    Real.sqrt_le_iff.mpr ⟨zero_le_one, by simpa only [one_pow] using hy.2⟩
  ext x
  constructor
  · rintro ⟨_, hx⟩
    change x ^ 2 = y at hx
    change x = Real.sqrt y ∨ x = -Real.sqrt y
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (hx.trans hSquare.symm)
  · intro hx
    change x = Real.sqrt y ∨ x = -Real.sqrt y at hx
    rcases hx with rfl | rfl
    · exact ⟨⟨by linarith, hUpper⟩, hSquare⟩
    · refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      change (-Real.sqrt y) ^ 2 = y
      simpa only [neg_sq] using hSquare

private theorem square_area_fiber_outside {y : ℝ} (hy : y ∉ Icc (0 : ℝ) 1) :
    square_area_fiber y = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr ?_
  rintro x ⟨hx, hValue⟩
  change x ^ 2 = y at hValue
  exact hy ⟨hValue ▸ sq_nonneg x, hValue ▸ ((sq_le_one_iff_abs_le_one x).mpr (abs_le.mpr hx))⟩

theorem square_area_fiber_finite (y : ℝ) : (square_area_fiber y).Finite := by
  by_cases h : y ∈ Icc (0 : ℝ) 1
  · rw [square_area_fiber_eq h]
    exact (Set.finite_singleton _).insert _
  · rw [square_area_fiber_outside h]
    exact Set.finite_empty

/-- Math Workspace anchor: h-9ff0ffddf61d9dfb
The two interior preimages are distinct. -/
theorem square_area_fiber_card_two {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    (square_area_fiber y).encard = 2 := by
  rw [square_area_fiber_eq ⟨hy.1.le, hy.2.le⟩]
  have hp : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy.1
  exact Set.encard_pair (ne_of_gt (by linarith))

/-- Math Workspace anchor: h-9ff0ffddf61d9dfb
Each actual preimage carries the weight one plus its height. -/
theorem square_area_weight_on_fiber {x y : ℝ} (hx : x ∈ square_area_fiber y) :
    square_area_weight x = 1 + y := by
  have hValue : x ^ 2 = y := hx.2
  rw [square_area_weight, hValue]

/-- The unsigned sum is taken over the actual subtype of the level fiber. -/
def square_area_unsigned_fiber_weight (y : ℝ) : ℝ≥0∞ :=
  ∑' x : square_area_fiber y, ENNReal.ofReal (square_area_weight (x : ℝ))

theorem square_area_unsigned_fiber_weight_eq (y : ℝ) :
    square_area_unsigned_fiber_weight y =
      ENNReal.ofReal (1 + y) * (square_area_fiber y).encard.toENNReal := by
  calc
    _ = ∑' _x : square_area_fiber y, ENNReal.ofReal (1 + y) := by
      apply tsum_congr
      intro x
      rw [square_area_weight_on_fiber x.property]
    _ = (square_area_fiber y).encard.toENNReal * ENNReal.ofReal (1 + y) :=
      ENNReal.tsum_set_const (square_area_fiber y) _
    _ = _ := mul_comm _ _

/-- Math Workspace anchor: h-9ff0ffddf61d9dfb
The two weights on every open regular level add to twice one plus the height. -/
theorem square_area_unsigned_fiber_weight_interior {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    square_area_unsigned_fiber_weight y = ENNReal.ofReal (2 * (1 + y)) := by
  rw [square_area_unsigned_fiber_weight_eq, square_area_fiber_card_two hy, ENat.toENNReal_ofNat 2,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [ENNReal.ofReal_ofNat 2, mul_comm]

private theorem square_area_layer_ae :
    square_area_unsigned_fiber_weight =ᵐ[volume]
      ((Ioo (0 : ℝ) 1).indicator (fun y ↦ ENNReal.ofReal (2 * (1 + y)))) := by
  filter_upwards [(Set.countable_singleton (0 : ℝ)).ae_notMem volume,
    (Set.countable_singleton (1 : ℝ)).ae_notMem volume] with y h0 h1
  by_cases hy : y ∈ Ioo (0 : ℝ) 1
  · rw [square_area_unsigned_fiber_weight_interior hy, indicator_of_mem hy]
  · have hOutside : y ∉ Icc (0 : ℝ) 1 := fun h ↦ hy
      ⟨lt_of_le_of_ne h.1 (fun e ↦ h0 (mem_singleton_iff.mpr e.symm)),
        lt_of_le_of_ne h.2 (fun e ↦ h1 (mem_singleton_iff.mpr e))⟩
    rw [square_area_unsigned_fiber_weight_eq, square_area_fiber_outside hOutside, Set.encard_empty,
      ENat.toENNReal_zero, mul_zero, indicator_of_notMem hy]

private theorem square_area_height_integral :
    (∫ y in (0 : ℝ)..1, 2 * (1 + y)) = 3 := by
  have hConst : IntervalIntegrable (fun _ : ℝ ↦ (2 : ℝ)) volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  have hLinear : IntervalIntegrable (fun y : ℝ ↦ 2 * y) volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 1
  calc
    _ = ∫ y in (0 : ℝ)..1, 2 + 2 * y := by
      apply intervalIntegral.integral_congr
      intro y _
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add hConst hLinear, intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul, integral_id]
      norm_num

/-- Math Workspace anchor: h-9ff0ffddf61d9dfb
The integral of the actual unsigned fiber weights is three. -/
theorem square_area_unsigned_fiber_integral :
    (∫⁻ y : ℝ, square_area_unsigned_fiber_weight y ∂volume) = ENNReal.ofReal 3 := by
  have hContinuous : Continuous (fun y : ℝ ↦ 2 * (1 + y)) :=
    continuous_const.mul (continuous_const.add continuous_id)
  have hIcc : IntegrableOn (fun y : ℝ ↦ 2 * (1 + y)) (Icc 0 1) :=
    hContinuous.continuousOn.integrableOn_Icc
  have hInt : IntegrableOn (fun y : ℝ ↦ 2 * (1 + y)) (Ioo 0 1) := hIcc.mono_set Ioo_subset_Icc_self
  have hNonneg : ∀ᵐ y ∂volume.restrict (Ioo (0 : ℝ) 1), 0 ≤ 2 * (1 + y) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun y hy ↦
      mul_nonneg (by norm_num) (add_nonneg zero_le_one hy.1.le)
  rw [lintegral_congr_ae square_area_layer_ae, lintegral_indicator measurableSet_Ioo,
    ← ofReal_integral_eq_lintegral_ofReal hInt hNonneg, restrict_Ioo_eq_restrict_Ioc,
    ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1), square_area_height_integral]

/-- Math Workspace anchor: h-9ff0ffddf61d9dfb
Weighted Banach substitution computes the original real absolute-derivative integral. -/
theorem square_area_unsigned_integral :
    (∫ x in (-1 : ℝ)..1, square_area_weight x * |deriv square_area_curve x|) = 3 := by
  let q (x : ℝ) := square_area_weight x * |deriv square_area_curve x|
  have hab : (-1 : ℝ) ≤ 1 := by norm_num
  have hContinuous : Continuous q := by
    unfold q square_area_weight
    simp_rw [square_area_deriv]
    exact (continuous_const.add (continuous_id.pow 2)).mul
      ((continuous_const.mul continuous_id).abs)
  have hInt : IntegrableOn q (Icc (-1 : ℝ) 1) := hContinuous.continuousOn.integrableOn_Icc
  have hNonneg (x : ℝ) : 0 ≤ q x :=
    mul_nonneg (square_area_weight_nonneg x) (abs_nonneg _)
  have hMeas : Measurable (fun y : ℝ ↦ ENNReal.ofReal (1 + y)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.add measurable_id)
  have hEq : ENNReal.ofReal (∫ x in (-1 : ℝ)..1, q x) = ENNReal.ofReal 3 := by
    calc
      _ = ∫⁻ x in Icc (-1 : ℝ) 1, ENNReal.ofReal (q x) := by
        rw [intervalIntegral.integral_of_le hab]
        change ENNReal.ofReal (∫ x, q x ∂volume.restrict (Ioc (-1 : ℝ) 1)) = _
        rw [restrict_Ioc_eq_restrict_Icc]
        exact ofReal_integral_eq_lintegral_ofReal hInt (Filter.Eventually.of_forall hNonneg)
      _ = ∫⁻ x in Icc (-1 : ℝ) 1, ENNReal.ofReal (1 + square_area_curve x) *
          ENNReal.ofReal |deriv square_area_curve x| := by
        apply lintegral_congr
        intro x
        change ENNReal.ofReal ((1 + x ^ 2) * |deriv square_area_curve x|) =
          ENNReal.ofReal (1 + x ^ 2) * ENNReal.ofReal |deriv square_area_curve x|
        exact ENNReal.ofReal_mul (square_area_weight_nonneg x)
      _ = ∫⁻ y : ℝ, square_area_unsigned_fiber_weight y ∂volume := by
        simpa only [square_area_unsigned_fiber_weight_eq, square_area_fiber] using
          banach_weighted_substitution hab square_area_absolutelyContinuous hMeas
      _ = _ := square_area_unsigned_fiber_integral
  exact (ENNReal.ofReal_eq_ofReal_iff (intervalIntegral.integral_nonneg_of_forall hab hNonneg)
    (by norm_num)).mp hEq

/-- Math Workspace anchor: h-9ff0ffddf61d9dfb
For each regular positive height the derivatives at the two roots have opposite signs. -/
theorem square_area_derivative_signs {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    Real.sign (deriv square_area_curve (Real.sqrt y)) = 1 ∧
    Real.sign (deriv square_area_curve (-Real.sqrt y)) = -1 := by
  have hRoot := Real.sqrt_pos.mpr hy.1
  simp only [square_area_deriv]
  exact ⟨Real.sign_of_pos (mul_pos (by norm_num) hRoot),
    Real.sign_of_neg (mul_neg_of_pos_of_neg (by norm_num) (neg_lt_zero.mpr hRoot))⟩

private theorem square_area_fiber_neg {x y : ℝ} (h : x ∈ square_area_fiber y) :
    -x ∈ square_area_fiber y := by
  obtain ⟨hx, hy⟩ := h
  refine ⟨⟨by linarith [hx.2], by linarith [hx.1]⟩, ?_⟩
  simpa only [square_area_curve, neg_sq] using hy

private def square_area_fiber_reflect (y : ℝ) : square_area_fiber y ≃ square_area_fiber y where
  toFun x := ⟨-(x : ℝ), square_area_fiber_neg x.property⟩
  invFun x := ⟨-(x : ℝ), square_area_fiber_neg x.property⟩
  left_inv x := Subtype.ext (neg_neg (x : ℝ))
  right_inv x := Subtype.ext (neg_neg (x : ℝ))

/-- The signed sum is taken over the actual fiber with its derivative signs. -/
def square_area_signed_fiber_weight (y : ℝ) : ℝ :=
  ∑' x : square_area_fiber y, square_area_weight (x : ℝ) * Real.sign (deriv square_area_curve (x : ℝ))

/-- Math Workspace anchor: h-9ff0ffddf61d9dfb
Negation pairs all signed fiber contributions into equal and opposite weights. -/
theorem square_area_signed_fiber_weight_zero (y : ℝ) : square_area_signed_fiber_weight y = 0 := by
  let q (x : square_area_fiber y) := square_area_weight (x : ℝ) * Real.sign (deriv square_area_curve (x : ℝ))
  have hReflect : (∑' x, q (square_area_fiber_reflect y x)) = ∑' x, q x :=
    (square_area_fiber_reflect y).tsum_eq q
  have hNeg : (∑' x, q (square_area_fiber_reflect y x)) = -(∑' x, q x) := by
    rw [← tsum_neg]
    apply tsum_congr
    intro x
    change square_area_weight (-(x : ℝ)) * Real.sign (deriv square_area_curve (-(x : ℝ))) =
      -(square_area_weight (x : ℝ) * Real.sign (deriv square_area_curve (x : ℝ)))
    simp only [square_area_weight, square_area_deriv, neg_sq, mul_neg, Real.sign_neg]
  change (∑' x, q x) = 0
  linarith [hReflect.symm.trans hNeg]

/-- Math Workspace anchor: h-9ff0ffddf61d9dfb
The original signed integral vanishes by odd reflection on the actual domain. -/
theorem square_area_signed_integral :
    (∫ x in (-1 : ℝ)..1, square_area_weight x * deriv square_area_curve x) = 0 := by
  let q (x : ℝ) := square_area_weight x * deriv square_area_curve x
  have hReflect : (∫ x in (-1 : ℝ)..1, q (-x)) = ∫ x in (-1 : ℝ)..1, q x := by
    simpa only [neg_neg] using (intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1) q)
  have hNeg : (∫ x in (-1 : ℝ)..1, q (-x)) = -(∫ x in (-1 : ℝ)..1, q x) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [q, square_area_weight, square_area_deriv, neg_sq, mul_neg]
  change (∫ x in (-1 : ℝ)..1, q x) = 0
  linarith [hReflect.symm.trans hNeg]

end

end MathLibrary.MeasureIntegration
