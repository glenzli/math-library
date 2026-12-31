import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scalar Gram observer

For the shifted scalar generator, the improper Gram integral and the resulting
feedback are explicit. The actual error exponent gives the required decay rate.
-/

namespace MathLibrary.MathematicalControl

open MeasureTheory Set

noncomputable section

/-- The actual scalar observer Gram integral.
Math Workspace anchor: h-4431c9658c8b518d. -/
def scalarObserverGram (a c α : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-(a + α) * t) * c ^ 2 * Real.exp (-(a + α) * t)

/-- The corresponding scalar Gram gain.
Math Workspace anchor: h-4431c9658c8b518d. -/
def scalarObserverGain (a c α : ℝ) : ℝ := (scalarObserverGram a c α)⁻¹ * c

/-- Direct integration gives the scalar Gram coefficient.
Math Workspace anchor: h-4431c9658c8b518d. -/
theorem scalarObserverGram_eq (a c α : ℝ) (h : 0 < a + α) :
    scalarObserverGram a c α = c ^ 2 / (2 * (a + α)) := by
  have hex (t : ℝ) : Real.exp (-(a + α) * t) * c ^ 2 * Real.exp (-(a + α) * t) =
      c ^ 2 * Real.exp ((-2 * (a + α)) * t) := by
    rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
    congr 2
    ring
  unfold scalarObserverGram
  simp_rw [hex]
  rw [integral_const_mul, integral_exp_mul_Ioi (show -2 * (a + α) < 0 by linarith)]
  simp only [mul_zero, Real.exp_zero, neg_div, neg_mul, div_neg, neg_neg]
  ring

/-- The Gram integral is positive and the gain simplifies to the stated ratio.
Math Workspace anchor: h-4431c9658c8b518d. -/
theorem scalarObserverGain_eq (a c α : ℝ) (hc : c ≠ 0) (h : 0 < a + α) :
    0 < scalarObserverGram a c α ∧ scalarObserverGain a c α = 2 * (a + α) / c := by
  have hd : 2 * (a + α) ≠ 0 := (by linarith : 0 < 2 * (a + α)).ne'
  unfold scalarObserverGain
  rw [scalarObserverGram_eq a c α h]
  refine ⟨div_pos (sq_pos_of_ne_zero hc) (by linarith), ?_⟩
  field_simp [hc, hd]

/-- The actual closed-loop scalar rate is strictly greater than the prescribed rate.
Math Workspace anchor: h-4431c9658c8b518d. -/
theorem scalarObserver_error_rate (a c α : ℝ) (hc : c ≠ 0) (h : 0 < a + α) :
    a - scalarObserverGain a c α * c = -a - 2 * α ∧ α < a + 2 * α := by
  rw [(scalarObserverGain_eq a c α hc h).2, div_mul_cancel₀ _ hc]
  exact ⟨by ring, by linarith⟩

/-- The actual scalar homogeneous error transition decays at least at the requested rate.
Math Workspace anchor: h-4431c9658c8b518d. -/
theorem scalarObserver_error_exp_bound (a c α : ℝ) (hc : c ≠ 0) (h : 0 < a + α)
    (t : ℝ) (ht : 0 ≤ t) :
    Real.exp ((a - scalarObserverGain a c α * c) * t) ≤ Real.exp (-α * t) := by
  rw [(scalarObserver_error_rate a c α hc h).1]
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (by linarith) ht

end

end MathLibrary.MathematicalControl
