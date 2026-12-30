import Mathlib.Algebra.Module.Prod
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.UniformSpace.Real

/-!
# The difference norm on the real plane
-/

open Filter
open scoped Topology

namespace MathLibrary.FunctionalAnalysis

/-- The real plane equipped with the norm from exercise 1.1.

Math Workspace anchor: h-6b1e74956e9f588c
-/
def DifferencePlane := ℝ × ℝ

noncomputable instance : AddCommGroup DifferencePlane := inferInstanceAs (AddCommGroup (ℝ × ℝ))

noncomputable instance : Module ℝ DifferencePlane := inferInstanceAs (Module ℝ (ℝ × ℝ))

private noncomputable def differenceNorm : AddGroupNorm DifferencePlane where
  toFun x := |x.1| + |x.1 - x.2|
  map_zero' := by
    change |(0 : ℝ)| + |0 - 0| = 0
    simp
  add_le' x y := by
    change |x.1 + y.1| + |(x.1 + y.1) - (x.2 + y.2)| ≤
      |x.1| + |x.1 - x.2| + (|y.1| + |y.1 - y.2|)
    rw [show (x.1 + y.1) - (x.2 + y.2) = (x.1 - x.2) + (y.1 - y.2) by ring]
    linarith [abs_add_le x.1 y.1, abs_add_le (x.1 - x.2) (y.1 - y.2)]
  neg' x := by
    change |-x.1| + |-x.1 - -x.2| = |x.1| + |x.1 - x.2|
    rw [show -x.1 - -x.2 = -(x.1 - x.2) by ring, abs_neg, abs_neg]
  eq_zero_of_map_eq_zero' x h := by
    change |x.1| + |x.1 - x.2| = 0 at h
    have h₁ : |x.1| = 0 := by linarith [abs_nonneg x.1, abs_nonneg (x.1 - x.2)]
    have h₂ : |x.1 - x.2| = 0 := by linarith [abs_nonneg x.1]
    have hx₁ := abs_eq_zero.mp h₁
    have hx₂ := sub_eq_zero.mp (abs_eq_zero.mp h₂)
    exact Prod.ext hx₁ (hx₂.symm.trans hx₁)

noncomputable instance instNormedAddCommGroupDifferencePlane : NormedAddCommGroup DifferencePlane :=
  differenceNorm.toNormedAddCommGroup

/-- The induced norm has the two absolute values specified in the exercise.

Math Workspace anchor: h-6b1e74956e9f588c
-/
theorem differencePlane_norm (x : DifferencePlane) : ‖x‖ = |x.1| + |x.1 - x.2| := rfl

/-- The norm is absolutely homogeneous for the usual real scalar multiplication.

Math Workspace anchor: h-6b1e74956e9f588c
-/
theorem differencePlane_norm_smul (a : ℝ) (x : DifferencePlane) :
    ‖a • x‖ = |a| * ‖x‖ := by
  change |a * x.1| + |a * x.1 - a * x.2| = |a| * (|x.1| + |x.1 - x.2|)
  rw [← mul_sub, abs_mul, abs_mul, mul_add]

noncomputable instance instNormedSpaceDifferencePlane : NormedSpace ℝ DifferencePlane where
  norm_smul_le a x := by
    simpa only [Real.norm_eq_abs] using (differencePlane_norm_smul a x).le

/-- The two comparisons with the standard product norm.

Math Workspace anchor: h-6b1e74956e9f588c
-/
theorem differencePlane_comparison (x : ℝ × ℝ) :
    ‖x‖ ≤ ‖(show DifferencePlane from x)‖ ∧
      ‖(show DifferencePlane from x)‖ ≤ 3 * ‖x‖ := by
  rw [differencePlane_norm, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  have h₂ : |x.2| ≤ |x.1| + |x.1 - x.2| := by
    calc
      |x.2| = |x.1 - (x.1 - x.2)| := by rw [sub_sub_cancel]
      _ ≤ _ := abs_sub _ _
  constructor
  · exact max_le (le_add_of_nonneg_right (abs_nonneg _)) h₂
  · linarith [abs_sub x.1 x.2, le_max_left |x.1| |x.2|, le_max_right |x.1| |x.2|]

/-- The lower comparison constant is at most one, with equality at `(1, 1)`.

Math Workspace anchor: h-8526a341f0f181ae
-/
theorem differencePlane_lower_constant_iff (c : ℝ) :
    (∀ x : ℝ × ℝ, c * ‖x‖ ≤ ‖(show DifferencePlane from x)‖) ↔ c ≤ 1 := by
  constructor
  · intro h
    have h := h (1, 1)
    norm_num [differencePlane_norm, Prod.norm_def, Real.norm_eq_abs] at h
    exact h
  · intro hc x
    calc
      c * ‖x‖ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)
      _ = ‖x‖ := one_mul _
      _ ≤ _ := (differencePlane_comparison x).1

/-- The upper comparison constant is at least three, with equality at `(1, -1)`.

Math Workspace anchor: h-8526a341f0f181ae
-/
theorem differencePlane_upper_constant_iff (C : ℝ) :
    (∀ x : ℝ × ℝ, ‖(show DifferencePlane from x)‖ ≤ C * ‖x‖) ↔ 3 ≤ C := by
  constructor
  · intro h
    have h := h (1, -1)
    norm_num [differencePlane_norm, Prod.norm_def, Real.norm_eq_abs] at h
    exact h
  · intro hC x
    exact (differencePlane_comparison x).2.trans
      (mul_le_mul_of_nonneg_right hC (norm_nonneg _))

/-- Completeness transfers using both norm bounds and completeness for the maximum norm.

Math Workspace anchor: h-8526a341f0f181ae
-/
instance instCompleteSpaceDifferencePlane : CompleteSpace DifferencePlane := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  let v (n : ℕ) : ℝ × ℝ := u n
  have hv : CauchySeq v := Metric.cauchySeq_iff.mpr fun ε hε => by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have h := hN m hm n hn
    rw [dist_eq_norm] at h ⊢
    exact ((differencePlane_comparison (v m - v n)).1).trans_lt h
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hv
  refine ⟨(show DifferencePlane from x), Metric.tendsto_atTop.mpr ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hx (ε / 3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h := hN n hn
  rw [dist_eq_norm] at h ⊢
  refine ((differencePlane_comparison (v n - x)).2).trans_lt ?_
  change 3 * ‖v n - x‖ < ε
  linarith

end MathLibrary.FunctionalAnalysis
