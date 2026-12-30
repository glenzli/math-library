import MathLibrary.FunctionalAnalysis.ClosedSubspaceReflexivity
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Topology.Algebra.Module.Basic

set_option autoImplicit false
noncomputable section
open Set TopologicalSpace
namespace MathLibrary.FunctionalAnalysis

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A countable norming family chosen from the dense sequence detects every
vector. Choosing all dense vectors, not just the normalized nonzero ones,
also handles the zero space and avoids unnecessary normalization. -/
theorem separable_countable_norming [SeparableSpace X] :
    ∃ f : ℕ → StrongDual 𝕜 X, (∀ n, ‖f n‖ ≤ 1) ∧
      ∀ x : X, (∀ n, f n x = 0) → x = 0 := by
  let d := denseSeq X
  choose f hf hfd using fun n : ℕ => exists_dual_vector'' 𝕜 (d n)
  refine ⟨f,hf,?_⟩
  intro x hx
  by_contra hn
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr hn
  obtain ⟨n,hd⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq X) x (‖x‖/3) (by positivity)
  change dist x (d n) < _ at hd
  have hd' : ‖x-d n‖ < ‖x‖/3 := by rwa [dist_eq_norm] at hd
  have hdn : ‖d n‖ ≤ ‖x-d n‖ := calc
    ‖d n‖ = ‖f n (d n)‖ := by rw [hfd, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
    _ = ‖f n (d n-x)‖ := by rw [map_sub, hx, sub_zero]
    _ ≤ ‖f n‖*‖d n-x‖ := (f n).le_opNorm _
    _ ≤ ‖x-d n‖ := by
      rw [norm_sub_rev (d n) x]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hf n) (norm_nonneg (x-d n))
  have htri : ‖x‖ ≤ ‖x-d n‖ + ‖d n‖ := by
    calc
      ‖x‖ = ‖x-d n+d n‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  linarith

/-- The countable family spans densely in the actual norm topology on the
continuous dual, using true canonical reflexivity. -/
theorem reflexive_countable_dual_span [CompleteSpace X] [SeparableSpace X]
    (hX : BanachReflexive 𝕜 X) :
    ∃ f : ℕ → StrongDual 𝕜 X, (∀ n, ‖f n‖ ≤ 1) ∧
      (Submodule.span 𝕜 (Set.range f)).topologicalClosure = ⊤ := by
  obtain ⟨f,hf,hdetect⟩ := separable_countable_norming (𝕜 := 𝕜) (X := X)
  refine ⟨f,hf,?_⟩
  let N := (Submodule.span 𝕜 (Set.range f)).topologicalClosure
  change N = ⊤
  apply Submodule.eq_top_iff'.mpr
  intro g
  apply closedSubspace_mem_of_annihilators N (Submodule.isClosed_topologicalClosure _) g
  intro Φ hΦ
  obtain ⟨x,hx⟩ := hX Φ
  have hfx (n : ℕ) : f n x = 0 := by
    have hm : f n ∈ N :=
      (Submodule.span 𝕜 (Set.range f)).le_topologicalClosure (Submodule.subset_span (Set.mem_range_self n))
    have hv := hΦ ⟨f n,hm⟩
    change Φ (f n) = 0 at hv
    rw [← hx, NormedSpace.dual_def] at hv
    exact hv
  have hx0 := hdetect x hfx
  rw [← hx, NormedSpace.dual_def, hx0]
  exact g.map_zero

/-- Actual norm separability of the continuous dual of a separable reflexive
real or complex Banach space. The scalar field is separable by its
finite-dimensional real normed-space structure; taking a span and its
closure preserves separability.
Math Workspace anchor: h-99b12a4a479e3187 可分反射空间的对偶可分 -/
theorem separable_reflexive_dual [CompleteSpace X] [SeparableSpace X]
    (hX : BanachReflexive 𝕜 X) : SeparableSpace (StrongDual 𝕜 X) := by
  letI : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  obtain ⟨f,_,hspan⟩ := reflexive_countable_dual_span hX
  have hs : IsSeparable (Set.range f) := (Set.countable_range f).isSeparable
  have hs' : IsSeparable (((Submodule.span 𝕜 (Set.range f)).topologicalClosure : Submodule 𝕜 (StrongDual 𝕜 X)) : Set (StrongDual 𝕜 X)) := by
    rw [Submodule.topologicalClosure_coe]
    exact (hs.span (R := 𝕜)).closure
  rw [hspan, Submodule.top_coe] at hs'
  exact isSeparable_univ_iff.mp hs'

end MathLibrary.FunctionalAnalysis
