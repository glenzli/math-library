import MathLibrary.Analysis.MetricCurveLength
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

namespace MathLibrary.Analysis

open Filter MeasureTheory Set

private theorem planar_dist_le_coordinate_sum (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ≤ |x 0 - y 0| + |x 1 - y 1| := by
  rw [dist_eq_norm]
  apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))).mp
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply]
  nlinarith only [sq_abs (x 0 - y 0), sq_abs (x 1 - y 1),
    mul_nonneg (abs_nonneg (x 0 - y 0)) (abs_nonneg (x 1 - y 1))]

/-- An absolutely continuous Euclidean plane curve admits interval-integral control.
The sum of the absolute derivatives of its two coordinates is one such control. -/
theorem exists_intervalIntegralControl_of_absolutelyContinuous_planar
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ} (hab : a ≤ b)
    (hγ : AbsolutelyContinuousOnInterval γ a b) :
    ∃ g : ℝ → ℝ, HasIntervalIntegralControlOn γ a b g := by
  let u (i : Fin 2) (t : ℝ) := γ t i
  have hCoordAC (i : Fin 2) : AbsolutelyContinuousOnInterval (u i) a b := by
    rw [absolutelyContinuousOnInterval_iff] at hγ ⊢
    intro ε hε
    obtain ⟨δ, hδ, hSmall⟩ := hγ ε hε
    refine ⟨δ, hδ, fun E hE hLength => ?_⟩
    apply (Finset.sum_le_sum ?_).trans_lt (hSmall E hE hLength)
    intro j _
    exact PiLp.dist_apply_le (γ (E.2 j).1) (γ (E.2 j).2) i
  let g (t : ℝ) := |deriv (u 0) t| + |deriv (u 1) t|
  have hInt (i : Fin 2) : IntervalIntegrable (fun x => |deriv (u i) x|) volume a b :=
    (hCoordAC i).intervalIntegrable_deriv.abs
  refine ⟨g, (hInt 0).add (hInt 1), Filter.Eventually.of_forall fun _ =>
    add_nonneg (abs_nonneg _) (abs_nonneg _), ?_⟩
  intro s t hs ht hst
  have hSub : uIcc s t ⊆ uIcc a b := by
    rw [uIcc_of_le hst, uIcc_of_le hab]
    exact Icc_subset_Icc hs.1 ht.2
  have hChord (i : Fin 2) : |u i s - u i t| ≤ ∫ x in s..t, |deriv (u i) x| := by
    rw [abs_sub_comm, ← ((hCoordAC i).mono hSub).integral_deriv_eq_sub]
    exact intervalIntegral.abs_integral_le_integral_abs hst
  calc
    dist (γ s) (γ t) ≤ |u 0 s - u 0 t| + |u 1 s - u 1 t| :=
      planar_dist_le_coordinate_sum (γ s) (γ t)
    _ ≤ (∫ x in s..t, |deriv (u 0) x|) + ∫ x in s..t, |deriv (u 1) x| :=
      add_le_add (hChord 0) (hChord 1)
    _ = _ := (intervalIntegral.integral_add ((hInt 0).mono_set hSub) ((hInt 1).mono_set hSub)).symm

end MathLibrary.Analysis
