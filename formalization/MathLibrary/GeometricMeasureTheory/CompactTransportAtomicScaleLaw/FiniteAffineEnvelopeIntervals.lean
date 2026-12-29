import MathLibrary.GeometricMeasureTheory.CompactTransportAtomicScaleLaw.FiniteAffineEnvelope
import Mathlib.Topology.Order.IntermediateValue

/-! # Whole intervals of a finite affine lower envelope -/

open Set

namespace MathLibrary.GeometricMeasureTheory

/-- On any positive interval containing no candidate breakpoint, one of the
actual input lines realizes the minimum throughout the interval. This also
applies to unbounded intervals on the positive scale axis. -/
theorem exists_affine_eqOn_ordConnected_finite_affine_envelope {I : Type*} [Fintype I]
    {c d : I → ℝ} {f : ℝ → ℝ} {U : Set ℝ}
    (hEnvelope : ∀ x > 0, ∃ i, f x = c i + d i * x ∧ ∀ j, f x ≤ c j + d j * x)
    (hU : U.OrdConnected) (hNonempty : U.Nonempty) (hPositive : U ⊆ Ioi 0)
    (hNo : ∀ x ∈ U, x ∉ finiteAffineEnvelopeBreakpoints c d) :
    ∃ i, EqOn f (fun x => c i + d i * x) U := by
  obtain ⟨x₀, hx₀⟩ := hNonempty
  obtain ⟨i, hAt, hMin⟩ := hEnvelope x₀ (hPositive hx₀)
  refine ⟨i, ?_⟩
  intro y hy
  obtain ⟨j, hValue, hMinimum⟩ := hEnvelope y (hPositive hy)
  refine (hMinimum i).antisymm (le_trans ?_ hValue.symm.le)
  have hBase := hMin j
  rw [hAt] at hBase
  by_cases hSlope : d i = d j
  · rw [hSlope] at hBase ⊢
    linarith
  · by_contra! hFlip
    let gap (x : ℝ) := (c i + d i * x) - (c j + d j * x)
    have hContinuous : Continuous gap :=
      (continuous_const.add (continuous_const.mul continuous_id)).sub
        (continuous_const.add (continuous_const.mul continuous_id))
    have hBaseGap : gap x₀ ≤ 0 := sub_nonpos.mpr hBase
    have hEndGap : 0 ≤ gap y := (sub_pos.mpr hFlip).le
    have hZero : (0 : ℝ) ∈ uIcc (gap x₀) (gap y) :=
      ⟨(min_le_left _ _).trans hBaseGap, hEndGap.trans (le_max_right _ _)⟩
    obtain ⟨z, hz, hEqual⟩ := intermediate_value_uIcc hContinuous.continuousOn hZero
    exact hNo z (hU.uIcc_subset hx₀ hy hz)
      ((mem_finite_affine_envelope_breakpoints_iff c d z).mpr
        ⟨i, j, hSlope, sub_eq_zero.mp hEqual⟩)

end MathLibrary.GeometricMeasureTheory
