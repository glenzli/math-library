import MathLibrary.FunctionalAnalysis.ClosedSubspaceReflexivity
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Topology.Algebra.Module.Basic

set_option autoImplicit false
noncomputable section
open Set TopologicalSpace
namespace MathLibrary.FunctionalAnalysis

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- An almost norming nonzero test exists for each nonzero functional.
No norm-attainment, completeness, or reflexivity of the domain is needed. -/
theorem dual_exists_halfNorm_test (g : StrongDual 𝕜 X) :
    ∃ x : X, g ≠ 0 → (‖g‖/2)*‖x‖ < ‖g x‖ := by
  by_cases hg : g = 0
  · exact ⟨0, fun h => (h hg).elim⟩
  have hp : 0 < ‖g‖ := norm_pos_iff.mpr hg
  by_contra hn
  have hle (x : X) : ‖g x‖ ≤ (‖g‖/2)*‖x‖ :=
    le_of_not_gt (fun h => hn ⟨x,fun _ => h⟩)
  have hb := g.opNorm_le_bound (by positivity : 0 ≤ ‖g‖/2) hle
  linarith

/-- The closed linear span of countably many almost-norming test points is
the entire original space when its actual norm-dual is separable.
Math Workspace anchor: h-0dd05627433fcd31 对偶可分时，原空间可数化 -/
theorem dualSeparable_countable_primal_span [SeparableSpace (StrongDual 𝕜 X)] :
    ∃ u : ℕ → X, (Submodule.span 𝕜 (Set.range u)).topologicalClosure = ⊤ := by
  let g : ℕ → StrongDual 𝕜 X := denseSeq (StrongDual 𝕜 X)
  choose u hu using fun j => dual_exists_halfNorm_test (g j)
  refine ⟨u,?_⟩
  let M := (Submodule.span 𝕜 (Set.range u)).topologicalClosure
  have hM : IsClosed (M : Set X) := Submodule.isClosed_topologicalClosure _
  change M = ⊤
  apply Submodule.eq_top_iff'.mpr
  intro x
  by_contra hx
  obtain ⟨f,hf,hfx⟩ := closedSubspace_exists_annihilating_dual M hM x hx
  have hfne : f ≠ 0 := fun h => hfx (by simp [h])
  have hfn : 0 < ‖f‖ := norm_pos_iff.mpr hfne
  obtain ⟨j,hj⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq (StrongDual 𝕜 X)) f
    (‖f‖/4) (by positivity)
  change dist f (g j) < ‖f‖/4 at hj
  have hd : ‖g j-f‖ < ‖f‖/4 := by
    rw [dist_eq_norm, norm_sub_rev] at hj
    exact hj
  have htri : ‖f‖ ≤ ‖g j-f‖+‖g j‖ := by
    calc
      ‖f‖ = ‖g j-(g j-f)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖g j‖+‖g j-f‖ := norm_sub_le _ _
      _ = _ := add_comm _ _
  have hgn : 0 < ‖g j‖ := by linarith
  have hgu : (‖g j‖/2)*‖u j‖ < ‖g j (u j)‖ := hu j (norm_pos_iff.mp hgn)
  have hum : u j ∈ M :=
    (Submodule.span 𝕜 (Set.range u)).le_topologicalClosure
      (Submodule.subset_span (Set.mem_range_self j))
  have hfu := hf ⟨u j, hum⟩
  change f (u j) = 0 at hfu
  have hbound : ‖g j (u j)‖ ≤ ‖g j-f‖*‖u j‖ := by
    calc
      ‖g j (u j)‖ = ‖(g j-f) (u j)‖ := by
        rw [ContinuousLinearMap.sub_apply, hfu, sub_zero]
      _ ≤ _ := (g j-f).le_opNorm _
  have hcoeff : ‖g j-f‖ ≤ ‖g j‖/2 := by linarith
  exact (not_lt_of_ge (hbound.trans (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)))) hgu

/-- Norm separability of the actual continuous dual implies norm separability
of its actual original normed real/complex space, without assuming the
original space complete or reflexive.
Math Workspace anchor: h-0dd05627433fcd31 对偶可分时，原空间可数化
Math Workspace anchor: h-bde273e847cc5cfd 对偶可分时，原空间可数化的解 -/
theorem dualSeparable_primal [SeparableSpace (StrongDual 𝕜 X)] : SeparableSpace X := by
  letI : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  obtain ⟨u,hu⟩ := dualSeparable_countable_primal_span (𝕜 := 𝕜) (X := X)
  have hs : IsSeparable (((Submodule.span 𝕜 (Set.range u)).topologicalClosure : Submodule 𝕜 X) : Set X) := by
    rw [Submodule.topologicalClosure_coe]
    exact ((Set.countable_range u).isSeparable.span (R := 𝕜)).closure
  rw [hu, Submodule.top_coe] at hs
  exact isSeparable_univ_iff.mp hs

end MathLibrary.FunctionalAnalysis
