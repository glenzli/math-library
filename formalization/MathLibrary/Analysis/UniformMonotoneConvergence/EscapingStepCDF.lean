import Mathlib.Probability.CDF
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace MathLibrary.Analysis

/-- The right-continuous step at the `n`th natural number. -/
noncomputable def escapingStepCDF (n : ℕ) (x : ℝ) : ℝ := if (n : ℝ) ≤ x then 1 else 0

/-- The step is the actual distribution function of unit mass at `n`.

Math Workspace anchor: h-df2378efc7b059e8
-/
theorem escapingStepCDF_eq_cdf_dirac (n : ℕ) (x : ℝ) :
    escapingStepCDF n x = cdf (Measure.dirac (n : ℝ)) x := by
  rw [cdf_eq_real, measureReal_def, Measure.dirac_apply]
  by_cases h : (n : ℝ) ≤ x <;> simp [escapingStepCDF, h, Set.indicator]

/-- These distribution functions have continuous pointwise limit zero, whose right-side
limit is incompatible with the distribution normalization. Their uniform error is one.

Math Workspace anchor: h-df2378efc7b059e8
-/
theorem escapingStepCDF_counterexample :
    (∀ x, Tendsto (fun n => escapingStepCDF n x) atTop (𝓝 0)) ∧
      Continuous (fun _ : ℝ => (0 : ℝ)) ∧
      (¬ Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 1)) ∧
      (∀ n, sSup (range fun x => |escapingStepCDF n x - 0|) = 1) ∧
      ¬ TendstoUniformly escapingStepCDF (fun _ => 0) atTop := by
  have hAtStep (n : ℕ) : escapingStepCDF n (n : ℝ) = 1 := if_pos le_rfl
  have hBdd (n : ℕ) (x : ℝ) : |escapingStepCDF n x - 0| ≤ 1 := by
    unfold escapingStepCDF
    split <;> norm_num
  refine ⟨?_, continuous_const, ?_, ?_, ?_⟩
  · intro x
    have hEventually : (fun n => escapingStepCDF n x) =ᶠ[atTop] fun _ => 0 := by
      filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop x] with n hn
      simp [escapingStepCDF, not_le.mpr hn]
    exact (tendsto_congr' hEventually).2 tendsto_const_nhds
  · intro h
    exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h)
  · intro n
    have hUpper : BddAbove (range fun x => |escapingStepCDF n x - 0|) := by
      refine ⟨1, ?_⟩
      rintro y ⟨x, rfl⟩
      exact hBdd n x
    apply le_antisymm
    · apply csSup_le (range_nonempty _)
      rintro y ⟨x, rfl⟩
      exact hBdd n x
    · apply le_csSup hUpper
      refine ⟨(n : ℝ), ?_⟩
      change |escapingStepCDF n (n : ℝ) - 0| = 1
      rw [hAtStep]
      norm_num
  · intro h
    obtain ⟨n, hn⟩ := (Metric.tendstoUniformly_iff.mp h (1 / 2) (by norm_num)).exists
    have hx := hn (n : ℝ)
    norm_num [Real.dist_eq, hAtStep] at hx

end MathLibrary.Analysis
