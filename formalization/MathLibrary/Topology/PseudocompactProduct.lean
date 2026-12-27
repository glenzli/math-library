import MathLibrary.Topology.PseudocompactGDelta
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Pseudocompactness and products with a compact factor
-/

open Set Topology TopologicalSpace

namespace MathLibrary.Topology.PseudocompactProduct

open PseudocompactGDelta

/-- Math Workspace anchor: h-9fe2ac0d62d2afc2
For a nonempty compact factor, the product is pseudocompact exactly
when the other factor is pseudocompact. Neither factor needs to be Hausdorff. -/
theorem pseudocompact_prod_iff {X K : Type*}
    [TopologicalSpace X] [TopologicalSpace K] [CompactSpace K] [Nonempty K] :
    Pseudocompact (X × K) ↔ Pseudocompact X := by
  constructor
  · intro hp f hf
    obtain ⟨M, hM⟩ := hp (fun p : X × K => f p.1) (hf.comp continuous_fst)
    exact ⟨M, fun x => hM (x, Classical.choice ‹Nonempty K›)⟩
  · intro hp f hf
    let g : C(X, C(K, ℝ)) := (⟨f, hf⟩ : C(X × K, ℝ)).curry
    have hg : Continuous (fun x : X => ‖g x‖) := g.continuous.norm
    obtain ⟨M, hM⟩ := hp _ hg
    refine ⟨M, fun p => ?_⟩
    have hpoint : |f p| ≤ ‖g p.1‖ := by
      simpa only [Real.norm_eq_abs, g, ContinuousMap.curry_apply] using
        (ContinuousMap.norm_coe_le_norm (g p.1) p.2)
    exact hpoint.trans ((le_abs_self _).trans (hM p.1))

end MathLibrary.Topology.PseudocompactProduct
