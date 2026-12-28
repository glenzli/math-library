import MathLibrary.Topology.FiberOpenNeighborhoodBases
import Mathlib.Topology.MetricSpace.Thickening

open Set Topology TopologicalSpace Filter Function Metric

namespace MathLibrary.Topology.PerfectImageFirstCountable

open PerfectImageBasis FiberOpenNeighborhoodBases

variable {E B : Type*} [MetricSpace E] [TopologicalSpace B]

/-- Math Workspace anchor: h-b69cf3d049ac2328
The actual target point has an open neighborhood basis obtained by applying
the source saturated core to reciprocal-radius whole-fiber neighborhoods.
No openness or any separation axiom on the target is required. -/
theorem explicit_target_outerBasis (f : E → B) (hp : IsProperMap f)
    (hs : Surjective f) (b : B) :
    IsOpenOuterBasis {b}
      (fun n : ℕ => saturatedCore f {x : E | infDist x (f ⁻¹' {b}) < 1 / ((n : ℝ)+1)}) := by
  have hK : IsCompact (f ⁻¹' {b}) := hp.isCompact_preimage isCompact_singleton
  have hne : (f ⁻¹' {b}).Nonempty := by
    obtain ⟨x,hx⟩ := hs b
    exact ⟨x,hx⟩
  apply saturatedCore_outerBasis f hp.continuous hp.isClosedMap hs b
  have he (n : ℕ) : {x : E | infDist x (f ⁻¹' {b}) < 1 / ((n : ℝ)+1)} =
      thickening (1 / ((n : ℝ)+1)) (f ⁻¹' {b}) := by
    ext x
    exact (mem_thickening_iff_infDist_lt hne).symm
  simp_rw [he]
  constructor
  · intro n
    exact ⟨isOpen_thickening,self_subset_thickening (by positivity) _⟩
  · intro O hO hKO
    obtain ⟨δ,hδ,hsub⟩ := hK.exists_thickening_subset_open hO hKO
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hδ
    exact ⟨n,(thickening_mono hn.le _).trans hsub⟩

/-- Explicit true point neighborhood filter basis, using the same actual set
expressions and the standard notion of HasBasis. -/
theorem explicit_target_hasBasis (f : E → B) (hp : IsProperMap f)
    (hs : Surjective f) (b : B) :
    (𝓝 b).HasBasis (fun _ : ℕ => True)
      (fun n : ℕ => saturatedCore f {x : E | infDist x (f ⁻¹' {b}) < 1 / ((n : ℝ)+1)}) := by
  rw [← nhdsSet_singleton]
  exact (explicit_target_outerBasis f hp hs b).hasBasis

/-- Math Workspace anchor: h-b69cf3d049ac2328
Every perfect surjective image of a metric space is first countable in its
original target topology, even if the target is not given a metric. -/
theorem firstCountable_of_perfect (f : E → B) (hp : IsProperMap f)
    (hs : Surjective f) : FirstCountableTopology B :=
  ⟨fun b => (explicit_target_hasBasis f hp hs b).isCountablyGenerated⟩

/-- Math Workspace anchor: h-b69cf3d049ac2328
The statement written with the four original map conditions. -/
theorem firstCountable_of_closed_compact_fibers (f : E → B)
    (hc : Continuous f) (hcl : IsClosedMap f) (hs : Surjective f)
    (hK : ∀ b : B, IsCompact (f ⁻¹' {b})) : FirstCountableTopology B :=
  firstCountable_of_perfect f (isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨hc,hcl,hK⟩) hs

end MathLibrary.Topology.PerfectImageFirstCountable
