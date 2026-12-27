import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.DenseEmbedding
import Mathlib.Topology.GDelta.Basic

/-!
# Countable products of Čech-complete spaces
-/

open Set Topology

namespace MathLibrary.Topology.CechCompleteProduct

universe u v w

/-- Math Workspace anchor: h-892b880993a9c028
The product of countably many Gδ compactification witnesses is an actual
Gδ compactification of the product, with the coordinatewise embedding. -/
theorem product_gdelta_compactification
    {I : Type w} [Countable I] {X : I → Type u} {K : I → Type v}
    [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (K i)]
    [∀ i, CompactSpace (K i)] [∀ i, T2Space (K i)]
    {e : ∀ i, X i → K i} (he : ∀ i, IsDenseEmbedding (e i))
    (hg : ∀ i, IsGδ (range (e i))) :
    CompactSpace (∀ i, K i) ∧ T2Space (∀ i, K i) ∧
      IsDenseEmbedding (Pi.map e) ∧ IsGδ (range (Pi.map e)) := by
  classical
  refine ⟨inferInstance, inferInstance, ?_, ?_⟩
  · have hE := IsEmbedding.piMap (fun i => (he i).isEmbedding)
    exact ⟨⟨hE.isInducing, DenseRange.piMap (fun i => (he i).dense)⟩, hE.injective⟩
  · have hEq : range (Pi.map e) =
        ⋂ i : I, (fun z : ∀ j, K j => z i) ⁻¹' range (e i) := by
      rw [Set.range_piMap]
      ext z
      simp
    rw [hEq]
    exact IsGδ.iInter (fun i => isGδ_induced (continuous_apply i) (hg i))

/-- Math Workspace anchor: h-892b880993a9c028
Existence formulation of Čech completeness: a countable product of spaces
each admitting a Gδ compactification admits one itself. The compactifications
may be different spaces, independently chosen for each factor. -/
theorem exists_gdelta_compactification_pi
    {I : Type w} [Countable I] {X : I → Type u}
    [tX : ∀ i, TopologicalSpace (X i)]
    (h : ∀ i, ∃ (K : Type v) (t : TopologicalSpace K),
      @CompactSpace K t ∧ @T2Space K t ∧
        ∃ e : X i → K, @IsDenseEmbedding (X i) K (tX i) t e ∧
          @IsGδ K t (range e)) :
    ∃ (K : Type (max w v)) (t : TopologicalSpace K),
      @CompactSpace K t ∧ @T2Space K t ∧
        ∃ e : (∀ i, X i) → K, @IsDenseEmbedding (∀ i, X i) K inferInstance t e ∧
          @IsGδ K t (range e) := by
  classical
  choose K t hc ht e he hg using h
  letI : ∀ i, TopologicalSpace (K i) := t
  letI : ∀ i, CompactSpace (K i) := hc
  letI : ∀ i, T2Space (K i) := ht
  obtain ⟨hC, hT, hE, hG⟩ := product_gdelta_compactification he hg
  exact ⟨(∀ i, K i), inferInstance, hC, hT, Pi.map e, hE, hG⟩

end MathLibrary.Topology.CechCompleteProduct
