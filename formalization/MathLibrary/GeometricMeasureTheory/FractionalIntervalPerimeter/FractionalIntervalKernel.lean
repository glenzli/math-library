import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

/-- The one-dimensional fractional kernel used on disjoint inside and outside points. -/
def fractional_interval_kernel (s x y : ℝ) : ℝ≥0∞ := ENNReal.ofReal (|x - y| ^ (-(1 + s)))

theorem fractional_interval_kernel_off_diagonal {s x y : ℝ} (hxy : x ≠ y) :
    fractional_interval_kernel s x y = ENNReal.ofReal (1 / |x - y| ^ (1 + s)) := by
  rw [fractional_interval_kernel, Real.rpow_neg (abs_pos.mpr (sub_ne_zero.mpr hxy)).le, one_div]

private theorem interval_tail_lintegral {s c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    (∫⁻ t in Ici c, ENNReal.ofReal (|t| ^ (-(1 + s)))) = ENNReal.ofReal (c ^ (-s) / s) := by
  have hPower : IntegrableOn (fun t : ℝ => t ^ (-(1 + s))) (Ioi c) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hc
  have hNonneg : 0 ≤ᵐ[volume.restrict (Ioi c)] fun t : ℝ => t ^ (-(1 + s)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact Real.rpow_nonneg (hc.le.trans (mem_Ioi.mp ht).le) _
  calc
    _ = ∫⁻ t in Ici c, ENNReal.ofReal (t ^ (-(1 + s))) := by
      refine setLIntegral_congr_fun measurableSet_Ici fun t ht => ?_
      rw [abs_of_nonneg (hc.le.trans (mem_Ici.mp ht))]
    _ = ∫⁻ t in Ioi c, ENNReal.ofReal (t ^ (-(1 + s))) := by
      rw [Measure.restrict_congr_set Ioi_ae_eq_Ici]
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hPower hNonneg,
        integral_Ioi_rpow_of_lt (by linarith) hc, show -(1 + s) + 1 = -s by ring, neg_div_neg_eq]

/-- The exact inner fractional integral over the complement of the actual interval. -/
theorem fractional_interval_kernel_outside {L s x : ℝ} (hs : 0 < s) (hx : x ∈ Ioo 0 L) :
    (∫⁻ y in (Ioo 0 L)ᶜ, fractional_interval_kernel s x y) =
      ENNReal.ofReal (x ^ (-s) / s + (L - x) ^ (-s) / s) := by
  let f (t : ℝ) := ENNReal.ofReal (|t| ^ (-(1 + s)))
  have hf : Measurable f := by fun_prop
  have hComplement : (Ioo (0 : ℝ) L)ᶜ = Iic 0 ∪ Ici L := by
    ext y
    simp only [mem_compl_iff, mem_Ioo, not_and_or, not_lt, mem_union, mem_Iic, mem_Ici]
  have hDisjoint : Disjoint (Iic (0 : ℝ)) (Ici L) := disjoint_left.mpr fun _ h₁ h₂ =>
    (not_le_of_gt (hx.1.trans hx.2)) ((mem_Ici.mp h₂).trans (mem_Iic.mp h₁))
  have hLeft : (fun y : ℝ => x - y) ⁻¹' Ici x = Iic 0 := by
    ext y
    simp only [mem_preimage, mem_Ici, mem_Iic]
    constructor <;> intro h <;> linarith
  have hRight : (fun y : ℝ => y - x) ⁻¹' Ici (L - x) = Ici L := by
    ext y
    simp
  have hLeftPreserving : MeasurePreserving (fun y : ℝ => x - y) volume volume := by
    simpa only [Function.comp_def, sub_eq_add_neg] using
      (measurePreserving_add_left (volume : Measure ℝ) x).comp (Measure.measurePreserving_neg volume)
  have hRightPreserving : MeasurePreserving (fun y : ℝ => y - x) volume volume := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure ℝ) (-x)
  have hLeftIntegral := hLeftPreserving.setLIntegral_comp_preimage (measurableSet_Ici (a := x)) hf
  have hRightIntegral := hRightPreserving.setLIntegral_comp_preimage (measurableSet_Ici (a := L - x)) hf
  rw [hLeft, interval_tail_lintegral hs hx.1] at hLeftIntegral
  rw [hRight, interval_tail_lintegral hs (sub_pos.mpr hx.2)] at hRightIntegral
  rw [hComplement, lintegral_union measurableSet_Ici hDisjoint]
  change (∫⁻ y in Iic 0, f (x - y)) + (∫⁻ y in Ici L, f (x - y)) = _
  have hRight' : (∫⁻ y in Ici L, f (x - y)) = ENNReal.ofReal ((L - x) ^ (-s) / s) := by
    simpa only [f, abs_sub_comm] using hRightIntegral
  rw [hLeftIntegral, hRight', ENNReal.ofReal_add (div_nonneg (Real.rpow_nonneg hx.1.le _) hs.le)
    (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _) hs.le)]

end MathLibrary.GeometricMeasureTheory
