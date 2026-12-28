import MathLibrary.Analysis.RationalDerivativeOscillations.RationalOscillationFunction
import MathLibrary.Analysis.OscillatoryDerivativeConsequences.OscillatoryLinearPerturbation
import MathLibrary.Analysis.OscillatoryDerivativeConsequences.DerivativeForwardDifferences

open Filter Set
open scoped Topology

namespace MathLibrary.Analysis

/-- The addition of `4x` to the actual rationally centered dyadic series. -/
noncomputable def rationalOscillationLinearPerturbation (x : ℝ) : ℝ :=
  4 * x + rationalOscillationFunction x

/-- The concrete perturbed series grows strictly on the full closed interval.
Its derivative has precisely the original rational discontinuities in the interior
and has neither direction of monotonicity.

Math Workspace anchor: h-f01e96e9dadb69be
-/
theorem rationalOscillationLinearPerturbation_consequences :
    (∀ x ∈ Ioo (0 : ℝ) 1, deriv rationalOscillationLinearPerturbation x =
      4 + deriv rationalOscillationFunction x ∧ 1 ≤ deriv rationalOscillationLinearPerturbation x) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, x ≤ y →
      y - x ≤ rationalOscillationLinearPerturbation y - rationalOscillationLinearPerturbation x) ∧
    StrictMonoOn rationalOscillationLinearPerturbation (Icc (0 : ℝ) 1) ∧
    (∀ x ∈ Ioo (0 : ℝ) 1, ContinuousAt (deriv rationalOscillationLinearPerturbation) x ↔
      ¬ ∃ q : ℚ, (q : ℝ) = x) ∧
    (¬ MonotoneOn (deriv rationalOscillationLinearPerturbation) (Ioo (0 : ℝ) 1)) ∧
      ¬ AntitoneOn (deriv rationalOscillationLinearPerturbation) (Ioo (0 : ℝ) 1) := by
  have ha (j : ℕ) : unitRationalCenter j ∈ Icc (0 : ℝ) 1 :=
    Ioo_subset_Icc_self (unitRationalCenter_mem j)
  have hBounds := dyadicOscillatoryPerturbation_bounds ha geometricOscillationWeights_hasSum
  have hProfile := dyadicOscillatoryPerturbation_deriv_profile ha
    geometricOscillationWeights_hasSum.summable (fun _ hx => continuousAt_deriv_rationalOscillationFunction_iff hx)
  refine ⟨?_, hBounds.2.1, hBounds.2.2, hProfile.1, hProfile.2.1, hProfile.2.2⟩
  intro x hx
  refine ⟨?_, hBounds.1 x hx⟩
  have hf := (hasDerivAt_rationalOscillationFunction hx).differentiableAt.hasDerivAt
  have hF := ((hasDerivAt_id x).const_mul (4 : ℝ)).add hf
  simpa only [id_eq, mul_one, rationalOscillationLinearPerturbation] using hF.deriv

/-- On every nondegenerate closed interval strictly inside the source domain,
the true forward quotients of the concrete series eventually use points in the domain,
converge pointwise to the derivative, and have no uniform limit.

Math Workspace anchor: h-288e14b6bf2b4ec7
-/
theorem rationalOscillation_forwardDifferenceQuotient_nonuniform_on_Icc {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    (∀ᶠ n : ℕ in atTop, 0 < n ∧ MapsTo (fun x : ℝ => x + 1 / (n : ℝ)) (Icc a b) (Icc 0 1)) ∧
    (∀ x ∈ Icc a b, Tendsto (fun n => forwardDifferenceQuotient rationalOscillationFunction n x)
      atTop (𝓝 (deriv rationalOscillationFunction x))) ∧
    ¬ ∃ g : ℝ → ℝ, TendstoUniformlyOn (forwardDifferenceQuotient rationalOscillationFunction) g atTop (Icc a b) := by
  refine ⟨eventually_mapsTo_forwardShift_Icc ha hb, ?_, ?_⟩
  · intro x hx
    have hx' : x ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩
    exact tendsto_forwardDifferenceQuotient_of_hasDerivAt
      (hasDerivAt_rationalOscillationFunction hx').differentiableAt.hasDerivAt
  · apply not_exists_tendstoUniformlyOn_forwardDifferenceQuotient_of_rat_discontinuous
      ha hab hb continuousOn_rationalOscillationFunction
      (fun _ hx => (hasDerivAt_rationalOscillationFunction hx).differentiableAt)
    intro q hq hCont
    exact (continuousAt_deriv_rationalOscillationFunction_iff hq).mp hCont ⟨q, rfl⟩

end MathLibrary.Analysis
