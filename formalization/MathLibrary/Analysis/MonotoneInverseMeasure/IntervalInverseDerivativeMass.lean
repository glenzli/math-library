import MathLibrary.Analysis.MonotoneInverse.IntervalInversePositiveImages
import MathLibrary.Analysis.MonotoneInverse.PositiveDerivativeArea

namespace MathLibrary.Analysis

open Set MeasureTheory
open scoped Interval

/-- The derivative integral of an interval inverse equals the length of the
interior source set where the forward derivative is positive. -/
theorem intervalIntegral_deriv_inverse_eq_real_volume_positive_source
    {f g : ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b)
    (hf : StrictMonoOn f (Icc a b)) (hCont : ContinuousOn f (Icc a b))
    (ha : f a = c) (hb : f b = d) (hLeft : LeftInvOn g f (Icc a b)) :
    (∫ y in c..d, deriv g y) = (volume {x ∈ Ioo a b | 0 < deriv f x}).toReal := by
  have hcd : c ≤ d := by
    rw [← ha, ← hb]
    exact hf.monotoneOn ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  obtain ⟨-, -, -, hg, -, -, -⟩ := interval_inverse_data_of_leftInvOn hab hf hCont ha hb hLeft
  rw [integral_deriv_eq_real_volume_image_positive_interior hcd hg.monotoneOn,
    image_positive_deriv_interval_inverse_eq hab hf hCont ha hb hLeft]

end MathLibrary.Analysis
