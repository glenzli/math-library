import MathLibrary.FunctionalAnalysis.WeakSequences
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Topology.Order.LiminfLimsup

set_option autoImplicit false

noncomputable section
open Filter Set
open scoped Topology

namespace MathLibrary.FunctionalAnalysis

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

-- Exact standard Hahn–Banach norming-vector interface combined with the standard
-- operator norm bound; no redundant exported theorem for the earlier norm formula.
example (x : E) : IsGreatest {r : ℝ | ∃ f : StrongDual 𝕜 E,
    ‖f‖ ≤ 1 ∧ ‖f x‖ = r} ‖x‖ := by
  obtain ⟨f, hf, hx⟩ := exists_dual_vector'' 𝕜 x
  refine ⟨⟨f, hf, ?_⟩, ?_⟩
  · rw [hx, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg x)]
  · rintro _ ⟨g, hg, rfl⟩
    exact (g.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) hg)

/-- Weak limits in a normed space are unique, without assuming completeness.
Math Workspace anchor: h-408e01cd34b5bf89 弱极限与一致估计 -/
theorem weakSeq_limit_unique (u : ℕ → E) (x y : E)
    (hx : Tendsto (fun n => toWeakSpace 𝕜 E (u n)) atTop (𝓝 (toWeakSpace 𝕜 E x)))
    (hy : Tendsto (fun n => toWeakSpace 𝕜 E (u n)) atTop (𝓝 (toWeakSpace 𝕜 E y))) :
    x = y := by
  apply (NormedSpace.inclusionInDoubleDualLi (E := E) 𝕜).injective
  apply ContinuousLinearMap.ext
  intro f
  change f x = f y
  exact tendsto_nhds_unique ((weakSeq_iff_dual (𝕜 := 𝕜) u x).mp hx f)
    ((weakSeq_iff_dual (𝕜 := 𝕜) u y).mp hy f)

/-- The actual double-dual evaluation maps turn pointwise weak convergence into
a uniform bound by Banach–Steinhaus, even if the original domain is not complete.
Math Workspace anchor: h-408e01cd34b5bf89 弱极限与一致估计 -/
theorem weakSeq_bddAbove_norm (u : ℕ → E) (x : E)
    (h : Tendsto (fun n => toWeakSpace 𝕜 E (u n)) atTop (𝓝 (toWeakSpace 𝕜 E x))) :
    BddAbove (Set.range fun n => ‖u n‖) := by
  let g (n : ℕ) : StrongDual 𝕜 (StrongDual 𝕜 E) :=
    NormedSpace.inclusionInDoubleDual 𝕜 E (u n)
  have hp (f : StrongDual 𝕜 E) : ∃ C : ℝ, ∀ n, ‖g n f‖ ≤ C := by
    have hf := (weakSeq_iff_dual (𝕜 := 𝕜) u x).mp h f
    obtain ⟨C, hC⟩ := hf.norm.bddAbove_range
    exact ⟨C, fun n => hC (Set.mem_range_self n)⟩
  obtain ⟨C, hC⟩ := banach_steinhaus (g := g) hp
  refine ⟨C, ?_⟩
  rintro z ⟨n, rfl⟩
  have hn := (NormedSpace.inclusionInDoubleDualLi (E := E) 𝕜).norm_map (u n)
  change ‖g n‖ = ‖u n‖ at hn
  change ‖u n‖ ≤ C
  rw [← hn]
  exact hC n

/-- Norm is weakly sequentially lower semicontinuous; all liminf terms are
ordinary real numbers and the boundedness hypothesis is derived, not assumed.
Math Workspace anchor: h-408e01cd34b5bf89 弱极限与一致估计 -/
theorem weakSeq_norm_le_liminf (u : ℕ → E) (x : E)
    (h : Tendsto (fun n => toWeakSpace 𝕜 E (u n)) atTop (𝓝 (toWeakSpace 𝕜 E x))) :
    ‖x‖ ≤ Filter.liminf (fun n => ‖u n‖) atTop := by
  obtain ⟨f, hf, hfx⟩ := exists_dual_vector'' 𝕜 x
  have hfn := ((weakSeq_iff_dual (𝕜 := 𝕜) u x).mp h f).norm
  rw [hfx, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg x)] at hfn
  obtain ⟨C, hC⟩ := weakSeq_bddAbove_norm u x h
  have hv : (atTop : Filter ℕ).IsCoboundedUnder (· ≥ ·) (fun n => ‖u n‖) :=
    isCoboundedUnder_ge_of_eventually_le atTop (Eventually.of_forall fun n => hC (Set.mem_range_self n))
  have hu : (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) (fun n => ‖f (u n)‖) :=
    isBoundedUnder_of_eventually_ge (a := (0 : ℝ)) (Eventually.of_forall fun n => norm_nonneg _)
  rw [← hfn.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun n => (f.le_opNorm (u n)).trans (mul_le_of_le_one_left (norm_nonneg (u n)) hf)) hu hv

/-- A bounded linear map is weak-to-weak continuous.
Math Workspace anchor: h-408e01cd34b5bf89 弱极限与一致估计 -/
theorem weakSeq_map (T : E →L[𝕜] F) (u : ℕ → E) (x : E)
    (h : Tendsto (fun n => toWeakSpace 𝕜 E (u n)) atTop (𝓝 (toWeakSpace 𝕜 E x))) :
    Tendsto (fun n => toWeakSpace 𝕜 F (T (u n))) atTop (𝓝 (toWeakSpace 𝕜 F (T x))) := by
  apply (weakSeq_iff_dual (𝕜 := 𝕜) (fun n => T (u n)) (T x)).mpr
  intro f
  exact (weakSeq_iff_dual (𝕜 := 𝕜) u x).mp h (f.comp T)

end MathLibrary.FunctionalAnalysis
