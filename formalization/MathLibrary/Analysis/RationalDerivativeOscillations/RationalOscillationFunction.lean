import MathLibrary.Analysis.RationalDerivativeOscillations.DenseDerivativeOscillation

namespace MathLibrary.Analysis

open Filter Set
open scoped Topology

/-- The actual weighted kernel series of the example. Natural number indexing starts
at zero, so term n has coefficient 2^(-(n+1)). -/
noncomputable def rationalOscillationFunction (x : ℝ) : ℝ :=
  ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * oscillatoryKernel (x - unitRationalCenter n)

theorem geometricOscillationWeights_hasSum :
    HasSum (fun n : ℕ => |(1 / 2 : ℝ) ^ (n + 1)|) 1 := by
  have h := (hasSum_geometric_of_norm_lt_one (ξ := (1 / 2 : ℝ))
    (by norm_num [Real.norm_eq_abs])).mul_left (1 / 2)
  convert h using 1
  · funext n
    rw [abs_of_nonneg (pow_nonneg (by norm_num) _), pow_succ']
  · norm_num

private theorem unitRationalCenter_mem_closed (n : ℕ) :
    unitRationalCenter n ∈ Icc (0 : ℝ) 1 :=
  Ioo_subset_Icc_self (unitRationalCenter_mem n)

theorem continuousOn_rationalOscillationFunction :
    ContinuousOn rationalOscillationFunction (Icc 0 1) :=
  continuousOn_oscillatorySeries unitRationalCenter_mem_closed geometricOscillationWeights_hasSum.summable

/-- Math Workspace anchor: h-53d861edd337591c
-/
theorem hasDerivAt_rationalOscillationFunction {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt rationalOscillationFunction
      (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * deriv oscillatoryKernel (x - unitRationalCenter n)) x :=
  hasDerivAt_oscillatorySeries unitRationalCenter_mem_closed geometricOscillationWeights_hasSum.summable hx

/-- Math Workspace anchor: h-53d861edd337591c
-/
theorem rationalOscillationFunction_uniformConvergence :
    TendstoUniformlyOn
        (fun N x => ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ (n + 1) * oscillatoryKernel (x - unitRationalCenter n))
        rationalOscillationFunction atTop (Icc 0 1) ∧
    TendstoUniformlyOn
        (fun N x => ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ (n + 1) * deriv oscillatoryKernel (x - unitRationalCenter n))
        (fun x => ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * deriv oscillatoryKernel (x - unitRationalCenter n))
        atTop (Icc 0 1) :=
  oscillatorySeries_uniformConvergence unitRationalCenter_mem_closed geometricOscillationWeights_hasSum.summable

/-- The ordinary derivative is continuous at precisely the irrational interior points.

Math Workspace anchor: h-53d861edd337591c
-/
theorem continuousAt_deriv_rationalOscillationFunction_iff {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt (deriv rationalOscillationFunction) x ↔ ¬ ∃ q : ℚ, (q : ℝ) = x := by
  rw [← mem_range_unitRationalCenter_iff hx]
  constructor
  · rintro h ⟨j, rfl⟩
    exact not_continuousAt_deriv_oscillatorySeries_at_center
      unitRationalCenter_mem geometricOscillationWeights_hasSum.summable
      unitRationalCenter_injective j (by positivity) h
  · intro hxNot
    exact continuousAt_deriv_oscillatorySeries_of_not_center unitRationalCenter_mem_closed
      geometricOscillationWeights_hasSum.summable hx fun j =>
        Or.inr fun hEq => hxNot ⟨j, hEq.symm⟩

end MathLibrary.Analysis
