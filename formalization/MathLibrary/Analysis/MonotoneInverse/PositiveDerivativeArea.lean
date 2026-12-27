import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

namespace MathLibrary.Analysis

open Filter Set MeasureTheory
open scoped Interval Topology

/-- For a monotone function, the derivative integral is the length of the
image of the interior points where its ordinary derivative is positive.

Math Workspace anchor: h-5315c250ce8037e4
-/
theorem integral_deriv_eq_real_volume_image_positive_interior {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hMono : MonotoneOn f (Icc a b)) :
    (∫ x in a..b, deriv f x) = (volume (f '' {x ∈ Ioo a b | 0 < deriv f x})).toReal := by
  let G : Set ℝ := {x ∈ Ioo a b | 0 < deriv f x}
  have hMeas : MeasurableSet G := measurableSet_Ioo.inter (measurable_deriv f measurableSet_Ioi)
  have hArea := integral_image_eq_integral_deriv_smul_of_monotoneOn hMeas
    (f' := deriv f)
    (fun x hx => (show DifferentiableAt ℝ f x from
      not_not.mp (fun h => hx.2.ne' (deriv_zero_of_not_differentiableAt h))).hasDerivAt.hasDerivWithinAt)
    (hMono.mono fun _ hx => Ioo_subset_Icc_self hx.1) (fun _ => (1 : ℝ))
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  have hRestrict : (∫ x in Ioo a b, deriv f x) = ∫ x in G, deriv f x := by
    apply setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioo (fun _ hx => hx.1)
    intro x hx
    have hNonneg : 0 ≤ deriv f x := by
      rw [← derivWithin_of_mem_nhds (mem_of_superset (isOpen_Ioo.mem_nhds hx.1) Ioo_subset_Icc_self)]
      exact hMono.derivWithin_nonneg
    exact le_antisymm (not_lt.mp fun hPos => hx.2 ⟨hx.1, hPos⟩) hNonneg
  rw [hRestrict]
  simpa only [integral_const, Measure.restrict_apply_univ, Measure.real_def, smul_eq_mul, mul_one]
    using hArea.symm

/-- Almost-everywhere positivity on the closed interval is equivalent to the
positive-derivative set in its interior having the entire interval length. -/
theorem ae_pos_deriv_iff_positive_interior_has_full_length {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    (∀ᵐ x ∂volume.restrict (Icc a b), 0 < deriv f x) ↔
      (volume {x ∈ Ioo a b | 0 < deriv f x}).toReal = b - a := by
  let G : Set ℝ := {x ∈ Ioo a b | 0 < deriv f x}
  have hMeas : MeasurableSet G := measurableSet_Ioo.inter (measurable_deriv f measurableSet_Ioi)
  have hSub : G ⊆ Ioo a b := fun _ hx => hx.1
  have hIoo : volume (Ioo a b) = ENNReal.ofReal (b - a) := Real.volume_Ioo
  have hFin : volume (Ioo a b) ≠ ⊤ := hIoo ▸ ENNReal.ofReal_ne_top
  have hGFin : volume G ≠ ⊤ := ne_top_of_le_ne_top hFin (measure_mono hSub)
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc, ae_restrict_iff' measurableSet_Ioo, ae_iff]
  have hBad : {x | ¬ (x ∈ Ioo a b → 0 < deriv f x)} = Ioo a b \ G := by
    ext x
    change (¬ (x ∈ Ioo a b → 0 < deriv f x)) ↔
      x ∈ Ioo a b ∧ ¬ (x ∈ Ioo a b ∧ 0 < deriv f x)
    push Not
    tauto
  rw [hBad]
  change volume (Ioo a b \ G) = 0 ↔ (volume G).toReal = b - a
  constructor
  · intro hNull
    have hSplit := measure_diff_add_inter (μ := volume) (Ioo a b) hMeas
    rw [inter_eq_right.mpr hSub, hNull, zero_add, hIoo] at hSplit
    rw [hSplit, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  · intro hLen
    have hVol : volume G = volume (Ioo a b) := by
      rw [← ENNReal.ofReal_toReal hGFin, hLen, ← hIoo]
    rw [measure_diff hSub hMeas.nullMeasurableSet hGFin, hVol, tsub_self]

end MathLibrary.Analysis
