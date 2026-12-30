import Mathlib.Analysis.Normed.Operator.Completeness

/-!
# The pointwise construction of the operator-norm limit

Exercise 2.5 constructs the limit using completeness of the codomain and
keeps one cutoff for the error bound at every input.
-/

open Filter
open scoped Topology

namespace MathLibrary.FunctionalAnalysis

/-- A Cauchy sequence of bounded operators into a complete space has a pointwise
limit that is a bounded operator. Its error on every input obeys the bound with
the same cutoff in the exercise.

Math Workspace anchor: h-b6b78406b1cb2d7e
-/
theorem operatorCauchy_pointwise_limit_with_bound
    {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    (T : ℕ → E →L[𝕜] F) (hT : CauchySeq T) :
    ∃ S : E →L[𝕜] F, Tendsto T atTop (𝓝 S) ∧
      (∀ x, Tendsto (fun n => T n x) atTop (𝓝 (S x))) ∧
      ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ x, ‖T n x - S x‖ ≤ (ε / 2) * ‖x‖ := by
  have hpointwise (x : E) : CauchySeq (fun n => T n x) :=
    (ContinuousLinearMap.apply 𝕜 F x).uniformContinuous.comp_cauchySeq hT
  choose g hg using fun x => cauchySeq_tendsto_of_complete (hpointwise x)
  have herror (ε : ℝ) (hε : 0 < ε) :
      ∃ N, ∀ n ≥ N, ∀ x, ‖T n x - g x‖ ≤ (ε / 2) * ‖x‖ := by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hT (ε / 2) (by positivity)
    refine ⟨N, fun n hn x => ?_⟩
    have hlim : Tendsto (fun m => ‖T n x - T m x‖) atTop (𝓝 ‖T n x - g x‖) :=
      (tendsto_const_nhds.sub (hg x)).norm
    apply le_of_tendsto hlim
    filter_upwards [eventually_ge_atTop N] with m hm
    have hpair : ‖T n - T m‖ ≤ ε / 2 := by
      simpa only [dist_eq_norm] using (hN n hn m hm).le
    exact ((T n - T m).le_opNorm x).trans (mul_le_mul_of_nonneg_right hpair (norm_nonneg x))
  let gLinear : E →ₗ[𝕜] F :=
    { toFun := g
      map_add' := fun x y => tendsto_nhds_unique (hg (x + y))
        (by simpa only [map_add] using (hg x).add (hg y))
      map_smul' := fun c x => tendsto_nhds_unique (hg (c • x))
        (by simpa only [map_smul] using tendsto_const_nhds.smul (hg x)) }
  obtain ⟨N, hN⟩ := herror 1 one_pos
  have hbound (x : E) : ‖g x‖ ≤ (‖T N‖ + 1 / 2) * ‖x‖ := by
    calc
      ‖g x‖ = ‖(g x - T N x) + T N x‖ := by rw [sub_add_cancel]
      _ ≤ ‖g x - T N x‖ + ‖T N x‖ := norm_add_le _ _
      _ = ‖T N x - g x‖ + ‖T N x‖ := by rw [norm_sub_rev (g x)]
      _ ≤ (1 / 2) * ‖x‖ + ‖T N‖ * ‖x‖ := add_le_add (hN N le_rfl x) ((T N).le_opNorm x)
      _ = _ := by rw [add_mul, add_comm]
  let S := gLinear.mkContinuous (‖T N‖ + 1 / 2) hbound
  refine ⟨S, ?_, hg, herror⟩
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨Nε, hNε⟩ := herror ε hε
  refine ⟨Nε, fun n hn => ?_⟩
  rw [dist_eq_norm]
  exact (ContinuousLinearMap.opNorm_le_bound _ (by positivity) (hNε n hn)).trans_lt
    (half_lt_self hε)

end MathLibrary.FunctionalAnalysis
