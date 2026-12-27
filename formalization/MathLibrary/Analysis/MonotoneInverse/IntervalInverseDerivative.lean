import Mathlib.Analysis.Calculus.Deriv.Inverse

namespace MathLibrary.Analysis

open Filter Set
open scoped Topology

/-- An interval inverse has the reciprocal derivative at the image of an interior point
where the forward derivative is positive. The derivatives are ordinary two-sided derivatives.

Math Workspace anchor: h-34cc8271d54232f1
-/
theorem hasDerivAt_interval_inverse_of_pos_derivative
    {f g : ℝ → ℝ} {a b c d x r : ℝ}
    (hf : StrictMonoOn f (Icc a b)) (ha : f a = c) (hb : f b = d)
    (hg : ContinuousOn g (Icc c d)) (hInv : InvOn g f (Icc a b) (Icc c d))
    (hx : x ∈ Ioo a b) (hDeriv : HasDerivAt f r x) (hr : 0 < r) :
    HasDerivAt g r⁻¹ (f x) := by
  have hab : a ≤ b := hx.1.le.trans hx.2.le
  have hxClosed : x ∈ Icc a b := Ioo_subset_Icc_self hx
  have hImage : f x ∈ Ioo c d := by
    rw [← ha, ← hb]
    exact ⟨hf (left_mem_Icc.2 hab) hxClosed hx.1, hf hxClosed (right_mem_Icc.2 hab) hx.2⟩
  have hNear : Icc c d ∈ 𝓝 (f x) :=
    mem_of_superset (isOpen_Ioo.mem_nhds hImage) Ioo_subset_Icc_self
  have hDerivAtInv : HasDerivAt f r (g (f x)) := by
    rw [hInv.1 hxClosed]
    exact hDeriv
  exact hDerivAtInv.of_local_left_inverse (hg.continuousAt hNear) hr.ne'
    (mem_of_superset hNear (fun _ hy ↦ hInv.2 hy))

end MathLibrary.Analysis
