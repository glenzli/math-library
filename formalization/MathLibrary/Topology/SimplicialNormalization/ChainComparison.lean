import MathLibrary.Topology.SimplicialNormalization.OrderedBasis
import MathLibrary.Topology.SimplicialNormalization.VertexMaps

/-!
# Transport from increasing words to the functorial oriented chains
-/

open CategoryTheory

namespace MathLibrary.Topology.SimplicialNormalization

open SimplicialPrism

universe u

variable {V W : Type u} [LinearOrder V] [DecidableEq W]
variable {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex W}

noncomputable section

theorem normalize_chain_map_f_apply (K : PreAbstractSimplicialComplex V) (k : ℕ)
    (c : orderedFaceChains K (k + 1)) :
    (((normalize_chain_map K).f k) c).val = normalize c.val := by
  change normalize (mapWord id c.val) = normalize c.val
  simpa only [oriented_word_map_normalize] using oriented_word_map_id (normalize c.val)

instance (K : PreAbstractSimplicialComplex V) : IsIso (normalize_chain_map K) := by
  haveI component (k : ℕ) : IsIso ((normalize_chain_map K).f k) := by
    apply (ConcreteCategory.isIso_iff_bijective _).2
    have eq : ⇑((normalize_chain_map K).f k) = ⇑(orderedOrientationEquiv K (k + 1)) := by
      funext c
      apply Subtype.ext
      rw [normalize_chain_map_f_apply, orderedOrientationEquiv_apply]
    rw [eq]
    exact (orderedOrientationEquiv K (k + 1)).bijective
  exact HomologicalComplex.Hom.isIso_of_components _

/-- Normalization identifies the two models as actual chain complexes.

Math Workspace anchor: h-bfdae12f57bff8ba -/
def normalization_iso (K : PreAbstractSimplicialComplex V) :
    orderedComplex K ≅ orientedComplex K :=
  asIso (normalize_chain_map K)

/-- Contiguous vertex maps are chain homotopic on the functorial model.

Math Workspace anchor: h-9f62ddd2f48adbce -/
def oriented_contiguous_homotopy {f g : V → W} (h : Rips.Contiguous K L f g)
    (hf : ∀ σ ∈ K.faces, σ.image f ∈ L.faces) (hg : ∀ σ ∈ K.faces, σ.image g ∈ L.faces) :
    Homotopy (oriented_chain_map g hg) (oriented_chain_map f hf) := by
  have before : Homotopy (normalize_chain_map K ≫ oriented_chain_map g hg)
      (normalize_chain_map K ≫ oriented_chain_map f hf) := by
    rw [normalize_chain_map_comp, normalize_chain_map_comp]
    exact contiguousChainHomotopy h
  simpa only [← Category.assoc, IsIso.inv_hom_id, Category.id_comp] using
    before.compLeft (inv (normalize_chain_map K))

end

end MathLibrary.Topology.SimplicialNormalization
