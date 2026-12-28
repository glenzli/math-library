import MathLibrary.Topology.CantorCharacterization

/-!
# Homogeneity of nonempty clopen Cantor subspaces

Use the existing first-difference metric, definitionally compatible with
the standard product topology, only locally. Check the three hypotheses
of the Cantor characterization on the genuine subtype.
-/

open Set Topology TopologicalSpace
open MathLibrary.Topology.CantorCharacterization

namespace MathLibrary.Topology.CantorClopenHomogeneity

/-- Math Workspace anchor: h-1f13c779e1570a80 every nonempty clopen subset of Cantor space with its
actual inherited topology is homeomorphic to the entire Cantor space. -/
theorem exists_homeomorph_clopen_cantor {F : Set (ℕ → Bool)}
    (hF : IsClopen F) (hFn : F.Nonempty) :
    Nonempty (F ≃ₜ (ℕ → Bool)) := by
  letI : MetricSpace (ℕ → Bool) := PiNat.metricSpace (E := fun _ => Bool)
  letI : Nonempty F := hFn.to_subtype
  haveI : CompactSpace F := isCompact_iff_compactSpace.mp hF.isClosed.isCompact
  apply cantor_characterization.mpr
  refine ⟨inferInstance, ?_, ?_⟩
  · apply (cantor_clopen_basis.isInducing IsInducing.subtypeVal).of_isOpen_of_subset
      (fun _ hU => hU.isOpen)
    rintro _ ⟨U, hU, rfl⟩
    exact hU.preimage continuous_subtype_val
  · intro x hx
    have ho := hF.isOpen.isOpenEmbedding_subtypeVal.isOpenMap {x} hx
    rw [Set.image_singleton] at ho
    exact cantor_no_isolated x.val ho

end MathLibrary.Topology.CantorClopenHomogeneity
