import MathLibrary.Analysis.Banach.BanachWeightedSubstitution
import MathLibrary.Analysis.Banach.Examples.SineCycleCrossingCounts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The area integral of the half-cycle sine below a height cutoff -/

open Filter MathLibrary.Analysis MeasureTheory Set
open scoped ENNReal Real Topology

namespace MathLibrary.MeasureIntegration

noncomputable section

/-- The original domain restriction on the first half of a sine period. -/
def sine_sublevel_domain (c : ℝ) : Set ℝ :=
  Icc (0 : ℝ) π ∩ (Real.sin ⁻¹' Iic c)

/-- Actual fibers of the sine function on the first half-period. -/
def sine_half_fiber (y : ℝ) : Set ℝ :=
  {x ∈ Icc (0 : ℝ) π | Real.sin x = y}

/-- Actual fibers within the set integrated in the exercise. -/
def sine_sublevel_fiber (c y : ℝ) : Set ℝ :=
  {x ∈ sine_sublevel_domain c | Real.sin x = y}

private theorem sine_half_fiber_of_cycle {y : ℝ} (hy : 0 < y) :
    sine_half_fiber y = (fun t : ℝ ↦ 2 * π * t) ''
      {t ∈ Icc (0 : ℝ) 1 | SineCycleCrossingCounts.sineCycle t = y} := by
  have hScale : 0 < 2 * π := mul_pos (by norm_num) Real.pi_pos
  ext x
  constructor
  · rintro ⟨hx, hSin⟩
    have hRound : 2 * π * (x / (2 * π)) = x := by
      rw [mul_comm (2 * π), div_mul_cancel₀ _ hScale.ne']
    have hTime : x / (2 * π) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hx.1 hScale.le, (div_le_one₀ hScale).mpr (by linarith [hx.2, Real.pi_pos])⟩
    exact ⟨x / (2 * π), ⟨hTime, by
      simpa only [SineCycleCrossingCounts.sineCycle, hRound] using hSin⟩, hRound⟩
  · rintro ⟨t, ⟨ht, hSin⟩, rfl⟩
    have hLeft : 0 ≤ 2 * π * t := mul_nonneg hScale.le ht.1
    have hRight : 2 * π * t ≤ 2 * π := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left ht.2 hScale.le
    change Real.sin (2 * π * t) = y at hSin
    have hHalf : 2 * π * t ≤ π := by
      by_contra! h
      have hReflect : 0 ≤ Real.sin (2 * π - 2 * π * t) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hRight]) (by linarith [h])
      rw [Real.sin_two_pi_sub, hSin] at hReflect
      linarith
    exact ⟨⟨hLeft, hHalf⟩, hSin⟩

theorem sine_half_fiber_card_two {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    (sine_half_fiber y).encard = 2 := by
  have hScale : 0 < 2 * π := mul_pos (by norm_num) Real.pi_pos
  have hInj : Function.Injective (fun t : ℝ ↦ 2 * π * t) :=
    fun _ _ h ↦ mul_left_cancel₀ hScale.ne' h
  rw [sine_half_fiber_of_cycle hy.1, hInj.encard_image]
  exact SineCycleCrossingCounts.fiber_encard_positive hy

/-- Math Workspace anchor: h-0f5d258e5c23d72f
The two exact preimages are the ascending and descending branch inverses. -/
theorem sine_half_fiber_eq {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    sine_half_fiber y = ({Real.arcsin y, π - Real.arcsin y} : Set ℝ) := by
  have hLower := Real.arcsin_pos.mpr hy.1
  have hUpper := Real.arcsin_lt_pi_div_two.mpr hy.2
  have hSin := Real.sin_arcsin' (show y ∈ Icc (-1 : ℝ) 1 from ⟨by linarith [hy.1], hy.2.le⟩)
  have hSubset : ({Real.arcsin y, π - Real.arcsin y} : Set ℝ) ⊆ sine_half_fiber y := by
    intro x hx
    change x = Real.arcsin y ∨ x = π - Real.arcsin y at hx
    rcases hx with rfl | rfl
    · exact ⟨⟨hLower.le, by linarith [Real.pi_pos]⟩, hSin⟩
    · exact ⟨⟨by linarith [Real.pi_pos], by linarith⟩, by rw [Real.sin_pi_sub, hSin]⟩
  have hFinite : ({Real.arcsin y, π - Real.arcsin y} : Set ℝ).Finite :=
    (Set.finite_singleton _).insert _
  have hNe : Real.arcsin y ≠ π - Real.arcsin y := ne_of_lt (by linarith)
  have hPair := Set.encard_pair hNe
  exact (hFinite.eq_of_subset_of_encard_le hSubset
    ((sine_half_fiber_card_two hy).trans hPair.symm).le).symm

/-- Math Workspace anchor: h-0f5d258e5c23d72f
The first and second roots have respectively positive and negative derivatives. -/
theorem sine_half_fiber_derivative_signs {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    0 < deriv Real.sin (Real.arcsin y) ∧ deriv Real.sin (π - Real.arcsin y) < 0 := by
  have hLower := Real.arcsin_pos.mpr hy.1
  have hUpper := Real.arcsin_lt_pi_div_two.mpr hy.2
  have hCos : 0 < Real.cos (Real.arcsin y) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hUpper⟩
  rw [Real.deriv_sin, Real.cos_pi_sub]
  exact ⟨hCos, neg_lt_zero.mpr hCos⟩

/-- Within the height cutoff the restriction retains the whole half-period fiber. -/
theorem sine_sublevel_fiber_eq_of_le {c y : ℝ} (hy : y ≤ c) :
    sine_sublevel_fiber c y = sine_half_fiber y := by
  ext x
  constructor
  · rintro ⟨⟨hx, _⟩, hValue⟩
    exact ⟨hx, hValue⟩
  · rintro ⟨hx, hValue⟩
    refine ⟨⟨hx, ?_⟩, hValue⟩
    change Real.sin x ≤ c
    rw [hValue]
    exact hy

/-- Math Workspace anchor: h-0f5d258e5c23d72f
Each positive height up to the cutoff retains both actual branch preimages. -/
theorem sine_sublevel_fiber_card_two {c y : ℝ} (hc : c < 1) (hy : y ∈ Ioc (0 : ℝ) c) :
    (sine_sublevel_fiber c y).encard = 2 := by
  rw [sine_sublevel_fiber_eq_of_le hy.2]
  exact sine_half_fiber_card_two ⟨hy.1, hy.2.trans_lt hc⟩

/-- Math Workspace anchor: h-0f5d258e5c23d72f
Above the cutoff the restricted fiber is empty. -/
theorem sine_sublevel_fiber_above {c y : ℝ} (hy : c < y) :
    sine_sublevel_fiber c y = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr ?_
  rintro x ⟨⟨_, hx⟩, hValue⟩
  have hBound : Real.sin x ≤ c := hx
  exact (not_le_of_gt hy) (hValue ▸ hBound)

private theorem sine_half_fiber_empty_of_neg {y : ℝ} (hy : y < 0) : sine_half_fiber y = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr ?_
  rintro x ⟨hx, hValue⟩
  exact (not_le_of_gt hy) (hValue ▸ Real.sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2)

/-- The target-height indicator for the upper cutoff. -/
def sine_cutoff_weight (c : ℝ) : ℝ → ℝ≥0∞ :=
  (Iic c).indicator (fun _ ↦ 1)

private theorem sine_cutoff_layer_ae {c : ℝ} (hc : c < 1) :
    (fun y ↦ sine_cutoff_weight c y * (sine_half_fiber y).encard.toENNReal) =ᵐ[volume]
      ((Ioc (0 : ℝ) c).indicator (fun _ ↦ (2 : ℝ≥0∞))) := by
  filter_upwards [(Set.countable_singleton (0 : ℝ)).ae_notMem volume] with y hZero
  by_cases hBand : y ∈ Ioc (0 : ℝ) c
  · rw [sine_cutoff_weight, indicator_of_mem (mem_Iic.mpr hBand.2), one_mul,
      sine_half_fiber_card_two ⟨hBand.1, hBand.2.trans_lt hc⟩,
      ENat.toENNReal_ofNat 2, indicator_of_mem hBand]
  · by_cases hCap : y ≤ c
    · have hNonpos : y ≤ 0 := le_of_not_gt (fun hPos ↦ hBand ⟨hPos, hCap⟩)
      have hNeg : y < 0 := lt_of_le_of_ne hNonpos (fun eq ↦ hZero (mem_singleton_iff.mpr eq))
      rw [sine_half_fiber_empty_of_neg hNeg, Set.encard_empty, ENat.toENNReal_zero, mul_zero,
        indicator_of_notMem hBand]
    · rw [sine_cutoff_weight, indicator_of_notMem (fun h : y ∈ Iic c ↦ hCap h), zero_mul,
        indicator_of_notMem hBand]

/-- Math Workspace anchor: h-0f5d258e5c23d72f
Integrating the cutoff multiplicity in the height variable gives the mass two c. -/
theorem sine_cutoff_level_integral {c : ℝ} (hc : c < 1) :
    (∫⁻ y : ℝ, sine_cutoff_weight c y * (sine_half_fiber y).encard.toENNReal ∂volume) =
      ENNReal.ofReal (2 * c) := by
  rw [lintegral_congr_ae (sine_cutoff_layer_ae hc), lintegral_indicator_const measurableSet_Ioc,
    Real.volume_Ioc, sub_zero, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_ofNat 2]

/-- Math Workspace anchor: h-0f5d258e5c23d72f
The actual integral of the absolute cosine over the sine sublevel set is twice the cutoff. -/
theorem sine_sublevel_integral {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    (∫ x in sine_sublevel_domain c, |Real.cos x| ∂volume) = 2 * c := by
  have hIntIcc : IntegrableOn (fun x : ℝ ↦ |Real.cos x|) (Icc 0 π) :=
    Real.continuous_cos.abs.continuousOn.integrableOn_Icc
  have hInt : IntegrableOn (fun x : ℝ ↦ |Real.cos x|) (sine_sublevel_domain c) :=
    hIntIcc.mono_set inter_subset_left
  have hCap : MeasurableSet (Real.sin ⁻¹' Iic c) := measurableSet_Iic.preimage Real.continuous_sin.measurable
  have hWeight : Measurable (sine_cutoff_weight c) :=
    measurable_const.indicator measurableSet_Iic
  have hAbsCont : AbsolutelyContinuousOnInterval Real.sin 0 π :=
    Real.lipschitzWith_sin.lipschitzOnWith.absolutelyContinuousOnInterval
  have hEq : ENNReal.ofReal (∫ x in sine_sublevel_domain c, |Real.cos x| ∂volume) =
      ENNReal.ofReal (2 * c) := by
    calc
      _ = ∫⁻ x in sine_sublevel_domain c, ENNReal.ofReal |Real.cos x| :=
        ofReal_integral_eq_lintegral_ofReal hInt (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      _ = ∫⁻ x in Icc 0 π, (Real.sin ⁻¹' Iic c).indicator (fun x ↦ ENNReal.ofReal |Real.cos x|) x := by
        rw [setLIntegral_indicator hCap, sine_sublevel_domain, inter_comm]
      _ = ∫⁻ x in Icc 0 π, sine_cutoff_weight c (Real.sin x) *
          ENNReal.ofReal |deriv Real.sin x| := by
        apply lintegral_congr
        intro x
        rw [Real.deriv_sin]
        by_cases hx : Real.sin x ≤ c
        · rw [indicator_of_mem (show x ∈ Real.sin ⁻¹' Iic c from hx), sine_cutoff_weight,
            indicator_of_mem (mem_Iic.mpr hx), one_mul]
        · rw [indicator_of_notMem (fun h : x ∈ Real.sin ⁻¹' Iic c ↦ hx h), sine_cutoff_weight,
            indicator_of_notMem (fun h : Real.sin x ∈ Iic c ↦ hx h), zero_mul]
      _ = ∫⁻ y : ℝ, sine_cutoff_weight c y * (sine_half_fiber y).encard.toENNReal :=
        banach_weighted_substitution Real.pi_pos.le hAbsCont hWeight
      _ = _ := sine_cutoff_level_integral hc1
  have hNonneg : 0 ≤ ∫ x in sine_sublevel_domain c, |Real.cos x| ∂volume :=
    integral_nonneg fun _ ↦ abs_nonneg _
  exact (ENNReal.ofReal_eq_ofReal_iff hNonneg (mul_nonneg (by norm_num) hc0.le)).mp hEq

end

end MathLibrary.MeasureIntegration
