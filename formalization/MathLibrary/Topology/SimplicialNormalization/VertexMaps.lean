import MathLibrary.Topology.SimplicialPrism.SimplicialHomology

/-!
# Simplicial vertex maps on normalized oriented chains

A vertex map preserves the orientation relations on words. Its map on the orientation
quotient restricts to the chains supported on faces and commutes with the boundary.
Normalization of increasing source words recovers the vertex map used in the prism.
-/

open CategoryTheory

namespace MathLibrary.Topology.SimplicialNormalization

open MathLibrary.Topology.SimplicialPrism

universe u

variable {V W Z : Type u}

/-- Applying a vertex map takes orientation relations to orientation relations. -/
theorem map_word_respects_orientation (f : V → W) :
    orientationRelations V ≤ (orientationRelations W).comap (mapWord f) := by
  unfold orientationRelations
  apply (AddSubgroup.closure_le _).2
  intro c hc
  change mapWord f c ∈ AddSubgroup.closure _
  apply AddSubgroup.subset_closure
  cases hc with
  | duplicate pref a rest =>
      simp only [Set.mem_setOf_eq, mapWord_word, List.map_append, List.map_cons]
      constructor
  | swap pref a b rest =>
      simp only [Set.mem_setOf_eq, map_add, mapWord_word, List.map_append, List.map_cons]
      constructor

/-- The additive map on oriented words induced by a map of vertices.

Math Workspace anchor: h-bfdae12f57bff8ba -/
def oriented_word_map (f : V → W) : OrientedChains V →+ OrientedChains W :=
  QuotientAddGroup.map _ _ (mapWord f) (map_word_respects_orientation f)

@[simp] theorem oriented_word_map_normalize (f : V → W) (c : Chains V) :
    oriented_word_map f (normalize c) = normalize (mapWord f c) := rfl

private theorem map_word_id_apply (c : Chains V) : mapWord id c = c := by
  have h : mapWord id = AddMonoidHom.id (Chains V) := by
    apply FreeAbelianGroup.lift_ext
    intro xs
    simp
  exact DFunLike.congr_fun h c

private theorem map_word_comp_apply (f : V → W) (g : W → Z) (c : Chains V) :
    mapWord g (mapWord f c) = mapWord (g ∘ f) c := by
  have h : (mapWord g).comp (mapWord f) = mapWord (g ∘ f) := by
    apply FreeAbelianGroup.lift_ext
    intro xs
    simp [Function.comp_def]
  exact DFunLike.congr_fun h c

@[simp] theorem oriented_word_map_id (c : OrientedChains V) : oriented_word_map id c = c := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective (orientationRelations V) c
  change oriented_word_map id (normalize z) = normalize z
  rw [oriented_word_map_normalize, map_word_id_apply]

theorem oriented_word_map_comp (f : V → W) (g : W → Z) (c : OrientedChains V) :
    oriented_word_map g (oriented_word_map f c) = oriented_word_map (g ∘ f) c := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective (orientationRelations V) c
  change oriented_word_map g (oriented_word_map f (normalize z)) =
    oriented_word_map (g ∘ f) (normalize z)
  simp only [oriented_word_map_normalize, map_word_comp_apply]

theorem oriented_word_map_boundary (f : V → W) (c : OrientedChains V) :
    orientedBoundary (oriented_word_map f c) = oriented_word_map f (orientedBoundary c) := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective (orientationRelations V) c
  change orientedBoundary (oriented_word_map f (normalize z)) =
    oriented_word_map f (orientedBoundary (normalize z))
  simp only [oriented_word_map_normalize, orientedBoundary_normalize, boundary_mapWord]

section FaceMaps

variable [DecidableEq V] [DecidableEq W]
variable {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex W}

/-- The image of a normalized face chain under a simplicial vertex map stays in the target. -/
theorem oriented_word_map_mem_faces {f : V → W}
    (hf : ∀ σ ∈ K.faces, σ.image f ∈ L.faces) (m : ℕ)
    {c : OrientedChains V} (hc : c ∈ orientedFaceChains K m) :
    oriented_word_map f c ∈ orientedFaceChains L m := by
  have preserves : orientedFaceChains K m ≤
      (orientedFaceChains L m).comap (oriented_word_map f) := by
    apply (AddSubgroup.closure_le _).2
    rintro _ ⟨xs, hlen, support, rfl⟩
    change oriented_word_map f (normalize (word xs)) ∈ orientedFaceChains L m
    rw [oriented_word_map_normalize, mapWord_word]
    apply AddSubgroup.subset_closure
    refine ⟨xs.map f, by simpa using hlen, ?_, rfl⟩
    rcases support with h | hx
    · exact Or.inl (by simp [h])
    · right
      convert hf xs.toFinset hx using 1
      ext v
      simp [List.mem_map]
  exact preserves hc

noncomputable section

private def oriented_vertex_component (f : V → W)
    (hf : ∀ σ ∈ K.faces, σ.image f ∈ L.faces) (k : ℕ) :
    (orientedComplex K).X k ⟶ (orientedComplex L).X k :=
  ModuleCat.ofHom (((oriented_word_map f).comp (orientedFaceChains K (k + 1)).subtype).codRestrict
    (orientedFaceChains L (k + 1)) (fun c =>
      oriented_word_map_mem_faces hf (k + 1) c.property)).toIntLinearMap

/-- A simplicial vertex map induces a morphism of the ordinary oriented chain complexes.

Math Workspace anchor: h-bfdae12f57bff8ba -/
def oriented_chain_map (f : V → W) (hf : ∀ σ ∈ K.faces, σ.image f ∈ L.faces) :
    orientedComplex K ⟶ orientedComplex L :=
  ChainComplex.ofHom _ _ _ _ _ _ (oriented_vertex_component f hf) (fun k => by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    exact oriented_word_map_boundary f c.val)

theorem identity_simplicial (K : PreAbstractSimplicialComplex V) :
    ∀ σ ∈ K.faces, σ.image id ∈ K.faces :=
  fun _ hσ => by simpa using hσ

@[simp] theorem oriented_chain_map_id (K : PreAbstractSimplicialComplex V) :
    oriented_chain_map id (identity_simplicial K) = 𝟙 (orientedComplex K) := by
  ext k : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  apply Subtype.ext
  exact oriented_word_map_id c.val

omit [DecidableEq V] in
theorem composition_simplicial [DecidableEq Z] {M : PreAbstractSimplicialComplex Z}
    {f : V → W} {g : W → Z}
    (hf : ∀ σ ∈ K.faces, σ.image f ∈ L.faces)
    (hg : ∀ σ ∈ L.faces, σ.image g ∈ M.faces) :
    ∀ σ ∈ K.faces, σ.image (g ∘ f) ∈ M.faces := by
  intro σ hσ
  rw [← Finset.image_image]
  exact hg _ (hf σ hσ)

/-- Math Workspace anchor: h-bfdae12f57bff8ba -/
theorem oriented_chain_map_comp [DecidableEq Z] {M : PreAbstractSimplicialComplex Z}
    {f : V → W} {g : W → Z}
    (hf : ∀ σ ∈ K.faces, σ.image f ∈ L.faces)
    (hg : ∀ σ ∈ L.faces, σ.image g ∈ M.faces) :
    oriented_chain_map f hf ≫ oriented_chain_map g hg =
      oriented_chain_map (g ∘ f) (composition_simplicial hf hg) := by
  ext k : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  apply Subtype.ext
  exact oriented_word_map_comp f g c.val

end

end FaceMaps

section OrderedSource

variable [LinearOrder V] [DecidableEq W]
variable {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex W}

noncomputable section

/-- The normalization arrow sends each increasing source word to its orientation class. -/
def normalize_chain_map (K : PreAbstractSimplicialComplex V) :
    orderedComplex K ⟶ orientedComplex K :=
  vertexChainMap id (identity_simplicial K)

/-- The chain map used by the prism is normalization followed by the oriented vertex map.

Math Workspace anchor: h-bfdae12f57bff8ba -/
theorem normalize_chain_map_comp (f : V → W) (hf : ∀ σ ∈ K.faces, σ.image f ∈ L.faces) :
    normalize_chain_map K ≫ oriented_chain_map f hf = vertexChainMap f hf := by
  ext k : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  apply Subtype.ext
  change oriented_word_map f (normalize (mapWord id c.val)) = normalize (mapWord f c.val)
  rw [oriented_word_map_normalize, map_word_id_apply]

end

end OrderedSource

end MathLibrary.Topology.SimplicialNormalization
