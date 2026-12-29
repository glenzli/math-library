import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Lebesgue translation differences for the fractional perimeter kernel -/

open MeasureTheory

namespace MathLibrary.GeometricMeasureTheory

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

/-- The actual real Lebesgue (L^1) norm of an integrable representative. -/
noncomputable def fractionalL1Norm {m : ℕ} (u : 𝔼[m + 1] → ℝ) : ℝ :=
  ∫ x, |u x|

/-- The Lebesgue (L^1) difference of a function and its translate. -/
noncomputable def fractionalTranslationL1 {m : ℕ} (u : 𝔼[m + 1] → ℝ) (h : 𝔼[m + 1]) : ℝ :=
  fractionalL1Norm (fun x => u (x + h) - u x)

theorem fractional_l1_norm_nonneg {m : ℕ} (u : 𝔼[m + 1] → ℝ) :
    0 ≤ fractionalL1Norm u :=
  integral_nonneg (fun _ => abs_nonneg _)

theorem fractional_translation_l1_nonneg {m : ℕ} (u : 𝔼[m + 1] → ℝ) (h : 𝔼[m + 1]) :
    0 ≤ fractionalTranslationL1 u h :=
  fractional_l1_norm_nonneg _

theorem fractional_translation_l1_le_two_norm {m : ℕ} {u : 𝔼[m + 1] → ℝ}
    (hu : Integrable u) (h : 𝔼[m + 1]) :
    fractionalTranslationL1 u h ≤ 2 * fractionalL1Norm u := by
  have hShift : Integrable (fun x => u (x + h)) :=
    (measurePreserving_add_right (volume : Measure 𝔼[m + 1]) h).integrable_comp_of_integrable hu
  calc
    _ ≤ ∫ x, |u (x + h)| + |u x| := by
      apply integral_mono (hShift.sub hu).abs (hShift.abs.add hu.abs)
      intro x
      simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (u (x + h)) 0 (u x)
    _ = _ := by
      rw [integral_add hShift.abs hu.abs, integral_add_right_eq_self (fun x => |u x|) h,
        fractionalL1Norm, two_mul]

theorem fractional_translation_l1_congr_ae {m : ℕ} {u v : 𝔼[m + 1] → ℝ}
    (h : u =ᵐ[(volume : Measure 𝔼[m + 1])] v) (z : 𝔼[m + 1]) :
    fractionalTranslationL1 u z = fractionalTranslationL1 v z := by
  have hShift : (fun x => u (x + z)) =ᵐ[volume] (fun x => v (x + z)) :=
    (measurePreserving_add_right (volume : Measure 𝔼[m + 1]) z).quasiMeasurePreserving.ae_eq_comp h
  apply integral_congr_ae
  filter_upwards [hShift, h] with x hx hBase
  rw [hx, hBase]

/-- The entire function of the translation vector is measurable even when
the original integrable function is only measurable almost everywhere. -/
theorem measurable_fractional_translation_l1 {m : ℕ} {u : 𝔼[m + 1] → ℝ} (hu : Integrable u) :
    Measurable (fractionalTranslationL1 u) := by
  let v := hu.aemeasurable.mk u
  have hv : Measurable v := hu.aemeasurable.measurable_mk
  have hEq : fractionalTranslationL1 u = fractionalTranslationL1 v :=
    funext (fractional_translation_l1_congr_ae hu.aemeasurable.ae_eq_mk)
  rw [hEq]
  have hIntegrand : Measurable (fun p : 𝔼[m + 1] × 𝔼[m + 1] => |v (p.2 + p.1) - v p.2|) :=
    continuous_abs.measurable.comp
      ((hv.comp (measurable_snd.add measurable_fst)).sub (hv.comp measurable_snd))
  exact (hIntegrand.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

end MathLibrary.GeometricMeasureTheory
