import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.UnitInterval

namespace MathLibrary.AlgebraicTopology

open Set Topology unitInterval

/-- Math Workspace anchor: h-5233dd96875e5208. The product of a quotient map with the
identity of the closed unit interval is a quotient map. -/
theorem isQuotientMap_prod_unitInterval {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {q : X → Y} (hq : IsQuotientMap q) : IsQuotientMap (Prod.map q (id : I → I)) := by
  let p : X × I → Y × I := Prod.map q id
  change IsQuotientMap p
  have hp : Continuous p := hq.continuous.prodMap continuous_id
  refine isQuotientMap_iff.mpr ⟨hq.surjective.prodMap Function.surjective_id, fun W => ?_⟩
  refine ⟨fun hW => hW.preimage hp, ?_⟩
  intro hW
  refine isOpen_prod_iff.mpr fun y t hyt => ?_
  obtain ⟨x, rfl⟩ := hq.surjective y
  have hxt : (x, t) ∈ p ⁻¹' W := hyt
  obtain ⟨U, V, _, hV, hx, ht, hUV⟩ := isOpen_prod_iff.mp hW x t hxt
  obtain ⟨K, hK, htK, hKV⟩ := exists_compact_subset hV ht
  let E : Set X := {z | ∀ s ∈ K, (q z, s) ∈ W}
  have hxE : x ∈ E := by
    intro s hs
    have hxs : (x, s) ∈ p ⁻¹' W := hUV ⟨hx, hKV hs⟩
    exact hxs
  have hE : IsOpen E := by
    refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
    have slice : ({z} : Set X) ×ˢ K ⊆ p ⁻¹' W := by
      rintro ⟨w, s⟩ ⟨hw, hs⟩
      obtain rfl := Set.mem_singleton_iff.mp hw
      exact hz s hs
    obtain ⟨N, V', hN, _, hzN, hKV', hNV'⟩ :=
      generalized_tube_lemma isCompact_singleton hK hW slice
    refine Filter.mem_of_superset (hN.mem_nhds (hzN (by simp))) ?_
    intro w hw s hs
    have hws : (w, s) ∈ p ⁻¹' W := hNV' ⟨hw, hKV' hs⟩
    exact hws
  have hpre : q ⁻¹' (q '' E) = E := by
    ext z
    constructor
    · rintro ⟨w, hw, hqw⟩ s hs
      change (q z, s) ∈ W
      rw [← hqw]
      exact hw s hs
    · exact fun hz => ⟨z, hz, rfl⟩
  have hqE : IsOpen (q '' E) := by
    apply hq.isOpen_preimage.mp
    rwa [hpre]
  refine ⟨q '' E, interior K, hqE, isOpen_interior, ⟨x, hxE, rfl⟩, htK, ?_⟩
  rintro ⟨y, s⟩ ⟨⟨z, hz, rfl⟩, hs⟩
  exact hz s (interior_subset hs)

end MathLibrary.AlgebraicTopology
