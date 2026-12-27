import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.DenseEmbedding
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff

/-!
# Mathlib reuse: Čech-complete spaces are Baire

The textbook theorem follows directly from the existing Baire theorem for
Gδ subspaces of locally compact Hausdorff spaces and the homeomorphism to
the actual image of an embedding. No equivalent named theorem is added.
-/

open Set Topology
universe u v

variable {X : Type u} {K : Type v} [TopologicalSpace X] [TopologicalSpace K]
    [CompactSpace K] [T2Space K]

-- A genuine Gδ compactification witness gives the Baire property.
example {e : X → K} (he : IsDenseEmbedding e) (hg : IsGδ (range e)) :
    BaireSpace X := by
  letI : BaireSpace (range e) := hg.of_t2Space_locallyCompactSpace
  exact he.isEmbedding.toHomeomorph.symm.baireSpace

-- The original definition: some compact Hausdorff Gδ compactification.
example {Y : Type u} [tY : TopologicalSpace Y]
    (h : ∃ (K' : Type v) (t : TopologicalSpace K'),
      @CompactSpace K' t ∧ @T2Space K' t ∧
        ∃ e : Y → K', @IsDenseEmbedding Y K' tY t e ∧ @IsGδ K' t (range e)) :
    @BaireSpace Y tY := by
  obtain ⟨K', t, hc, ht, e, he, hg⟩ := h
  letI : TopologicalSpace K' := t
  letI : CompactSpace K' := hc
  letI : T2Space K' := ht
  letI : BaireSpace (range e) := hg.of_t2Space_locallyCompactSpace
  exact he.isEmbedding.toHomeomorph.symm.baireSpace

-- The source's actual countable dense-open-intersection conclusion.
example {e : X → K} (he : IsDenseEmbedding e) (hg : IsGδ (range e))
    (V : ℕ → Set X) (ho : ∀ n, IsOpen (V n)) (hd : ∀ n, Dense (V n)) :
    Dense (⋂ n, V n) := by
  letI : BaireSpace (range e) := hg.of_t2Space_locallyCompactSpace
  letI : BaireSpace X := he.isEmbedding.toHomeomorph.symm.baireSpace
  exact BaireSpace.baire_property V ho hd
