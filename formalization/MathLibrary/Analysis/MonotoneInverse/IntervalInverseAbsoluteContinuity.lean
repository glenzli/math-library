import MathLibrary.Analysis.MonotoneInverse.IntervalInversePositiveImages
import MathLibrary.Analysis.MonotoneInverse.MonotoneAbsoluteContinuityFromTotal
import MathLibrary.Analysis.MonotoneInverse.PositiveDerivativeArea

namespace MathLibrary.Analysis

open Set MeasureTheory
open scoped Interval

/-- The inverse of a continuous strictly increasing interval map is absolutely
continuous precisely when the forward derivative is positive almost everywhere.

Math Workspace anchor: h-5315c250ce8037e4
-/
theorem absolutelyContinuousOnInterval_inverse_iff_ae_pos_deriv
    {f g : ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b)
    (hf : StrictMonoOn f (Icc a b)) (hCont : ContinuousOn f (Icc a b))
    (ha : f a = c) (hb : f b = d) (hLeft : LeftInvOn g f (Icc a b)) :
    AbsolutelyContinuousOnInterval g c d ↔ ∀ᵐ x ∂volume.restrict (Icc a b), 0 < deriv f x := by
  have hcd : c ≤ d := by
    rw [← ha, ← hb]
    exact hf.monotoneOn ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  obtain ⟨-, -, -, hMonoG, -, hEndC, hEndD⟩ :=
    interval_inverse_data_of_leftInvOn hab hf hCont ha hb hLeft
  rw [absolutelyContinuousOnInterval_iff_integral_deriv_eq_sub_of_monotoneOn hcd hMonoG.monotoneOn,
    integral_deriv_eq_real_volume_image_positive_interior hcd hMonoG.monotoneOn,
    image_positive_deriv_interval_inverse_eq hab hf hCont ha hb hLeft, hEndD, hEndC]
  exact (ae_pos_deriv_iff_positive_interior_has_full_length hab).symm

end MathLibrary.Analysis
