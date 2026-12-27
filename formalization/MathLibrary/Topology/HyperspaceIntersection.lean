import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.Sets.VietorisTopology
import Mathlib.Topology.Separation.Regular

/-!
# One-sided limit control for intersections of compact sets
-/

open Set Filter Topology TopologicalSpace Metric

namespace MathLibrary.Topology.HyperspaceIntersection

variable {X : Type*} [MetricSpace X]

private theorem mem_of_tendsto_mem {A : ℕ → NonemptyCompacts X}
    {K : NonemptyCompacts X} {p : ℕ → X} {x : X}
    (hA : Tendsto A atTop (𝓝 K)) (hp : Tendsto p atTop (𝓝 x))
    (hm : ∀ j, p j ∈ (A j : Set X)) : x ∈ (K : Set X) := by
  by_contra hnot
  have hdis : Disjoint ({x} : Set X) (K : Set X) := by
    simpa using hnot
  obtain ⟨U, V, hU, hV, hxU, hKV, hUV⟩ :=
    normal_separation isClosed_singleton K.isCompact.isClosed hdis
  have hpU : ∀ᶠ n in atTop, p n ∈ U := hp.eventually (hU.mem_nhds (hxU (mem_singleton x)))
  have hAV : ∀ᶠ n in atTop, (A n : Set X) ⊆ V :=
    hA.eventually ((NonemptyCompacts.isOpen_subsets_of_isOpen hV).mem_nhds hKV)
  obtain ⟨j, hj⟩ := (hpU.and hAV).exists
  exact (Set.disjoint_left.mp hUV) hj.1 (hj.2 (hm j))

/-- Math Workspace anchor: h-0baec7b9542fcf03
Limits of common points along an increasing sequence of indices belong
to both Hausdorff limit sets. No compactness of the ambient metric space
is required. -/
theorem mem_inter_of_tendsto_subsequence
    {A B : ℕ → NonemptyCompacts X} {K L : NonemptyCompacts X}
    (hA : Tendsto A atTop (𝓝 K)) (hB : Tendsto B atTop (𝓝 L))
    {n : ℕ → ℕ} (hn : StrictMono n) {p : ℕ → X} {x : X}
    (hp : Tendsto p atTop (𝓝 x)) (hm : ∀ j, p j ∈ ((A (n j) : Set X) ∩ B (n j))) :
    x ∈ ((K : Set X) ∩ L) :=
  ⟨mem_of_tendsto_mem (hA.comp hn.tendsto_atTop) hp (fun j => (hm j).1),
   mem_of_tendsto_mem (hB.comp hn.tendsto_atTop) hp (fun j => (hm j).2)⟩

/-- Math Workspace anchor: h-0baec7b9542fcf03
If the two Hausdorff limit sets are disjoint, all sufficiently late inputs
are disjoint. Normal separation and the upper Vietoris open sets prove
this without assuming the ambient metric space is compact. -/
theorem eventually_disjoint_of_tendsto
    {A B : ℕ → NonemptyCompacts X} {K L : NonemptyCompacts X}
    (hA : Tendsto A atTop (𝓝 K)) (hB : Tendsto B atTop (𝓝 L))
    (hKL : Disjoint (K : Set X) (L : Set X)) :
    ∃ N, ∀ n ≥ N, (A n : Set X) ∩ B n = ∅ := by
  obtain ⟨U, V, hU, hV, hKU, hLV, hUV⟩ :=
    normal_separation K.isCompact.isClosed L.isCompact.isClosed hKL
  have hAU : ∀ᶠ n in atTop, (A n : Set X) ⊆ U :=
    hA.eventually ((NonemptyCompacts.isOpen_subsets_of_isOpen hU).mem_nhds hKU)
  have hBV : ∀ᶠ n in atTop, (B n : Set X) ⊆ V :=
    hB.eventually ((NonemptyCompacts.isOpen_subsets_of_isOpen hV).mem_nhds hLV)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hAU.and hBV)
  refine ⟨N, fun n hn => ?_⟩
  exact Set.disjoint_iff_inter_eq_empty.mp (hUV.mono (hN n hn).1 (hN n hn).2)

end MathLibrary.Topology.HyperspaceIntersection
