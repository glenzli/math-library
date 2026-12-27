import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Instances.RatLemmas
import Mathlib.Topology.UrysohnsLemma

/-!
# Failure of continuity of compact-open evaluation without a compact neighborhood
-/

open Set Filter Topology TopologicalSpace

namespace MathLibrary.Topology.CompactOpenEvalCounterexample

/-- In a normal Hausdorff space, the absence of a compact neighborhood at a point
obstructs continuity of compact-open evaluation at the constant zero map and that
point. The proof constructs a separating real-valued continuous function for
every proposed product neighborhood. -/
private theorem not_continuousAt_eval_of_no_compact_nhds
    {X : Type*} [TopologicalSpace X] [NormalSpace X] [T2Space X] (p : X)
    (hnocomp : ∀ K : Set X, IsCompact K → K ∉ 𝓝 p) :
    ¬ ContinuousAt (fun q : C(X, ℝ) × X => q.1 q.2)
      (ContinuousMap.const X (0 : ℝ), p) := by
  intro hc
  have he : (fun q : C(X, ℝ) × X => q.1 q.2) ⁻¹' Iio (1/2 : ℝ) ∈
      𝓝 (ContinuousMap.const X (0 : ℝ), p) :=
    hc.eventually_mem (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1/2))
  rw [nhds_prod_eq] at he
  obtain ⟨W, hW, O, hO, hWO⟩ := Filter.mem_prod_iff.mp he
  have hb := (nhds_basis_opens (0 : ℝ)).nhds_continuousMapConst (X := X)
  obtain ⟨⟨K,U⟩, ⟨hK, hU0, hUo⟩, hsub⟩ := hb.mem_iff.mp hW
  have hOsub : ¬ O ⊆ K := fun hOK => hnocomp K hK (mem_of_superset hO hOK)
  obtain ⟨q, hqO, hqK⟩ := Set.not_subset.mp hOsub
  obtain ⟨g, hgK, hgq, _⟩ := exists_continuous_zero_one_of_isClosed
    hK.isClosed isClosed_singleton (disjoint_singleton_right.mpr hqK)
  have hgW : g ∈ W := hsub fun y hy => by
    change g y ∈ U
    rw [show g y = 0 from hgK hy]
    exact hU0
  have hsmall := hWO (show (g,q) ∈ W ×ˢ O from ⟨hgW,hqO⟩)
  change g q < 1/2 at hsmall
  rw [show g q = 1 from hgq (mem_singleton q)] at hsmall
  norm_num at hsmall

/-- Math Workspace anchor: h-35138081928c0b0a
On the rational line with its usual topology, evaluation from the compact-open
space C(ℚ, ℝ) and ℚ is discontinuous at the constant zero function and zero. -/
theorem not_continuousAt_eval_rat_zero :
    ¬ ContinuousAt (fun q : C(ℚ, ℝ) × ℚ => q.1 q.2)
      (ContinuousMap.const ℚ (0 : ℝ), (0 : ℚ)) := by
  apply not_continuousAt_eval_of_no_compact_nhds
  intro K hK hnhds
  have hmem : (0 : ℚ) ∈ interior K := mem_interior_iff_mem_nhds.mpr hnhds
  rw [Rat.interior_compact_eq_empty hK] at hmem
  exact hmem

end MathLibrary.Topology.CompactOpenEvalCounterexample
