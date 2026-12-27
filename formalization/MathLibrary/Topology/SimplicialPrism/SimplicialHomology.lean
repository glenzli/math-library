import MathLibrary.Topology.SimplicialPrism.FacePrism
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Homology.Homotopy

/-!
# Contiguous maps of oriented simplicial chains induce the same homology map
-/

open CategoryTheory

namespace MathLibrary.Topology.SimplicialPrism

universe u

variable {V W : Type u} [LinearOrder V] [DecidableEq W]
variable {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex W}

noncomputable section

private abbrev orderedModule (K : PreAbstractSimplicialComplex V) (k : ℕ) :=
  ModuleCat.of ℤ (orderedFaceChains K (k + 1))

private abbrev orientedModule (L : PreAbstractSimplicialComplex W) (k : ℕ) :=
  ModuleCat.of ℤ (orientedFaceChains L (k + 1))

private def orderedDifferential (K : PreAbstractSimplicialComplex V) (k : ℕ) :
    orderedModule K (k + 1) ⟶ orderedModule K k :=
  ModuleCat.ofHom (((boundary.comp (orderedFaceChains K (k + 1 + 1)).subtype).codRestrict
    (orderedFaceChains K (k + 1)) (fun c => boundary_mem_ordered_faces (k + 1) c.property)).toIntLinearMap)

private def orientedDifferential (L : PreAbstractSimplicialComplex W) (k : ℕ) :
    orientedModule L (k + 1) ⟶ orientedModule L k :=
  ModuleCat.ofHom (((orientedBoundary.comp (orientedFaceChains L (k + 1 + 1)).subtype).codRestrict
    (orientedFaceChains L (k + 1)) (fun c => orientedBoundary_mem_faces L (k + 1) c.property)).toIntLinearMap)

private theorem orderedDifferential_sq (K : PreAbstractSimplicialComplex V) (k : ℕ) :
    orderedDifferential K (k + 1) ≫ orderedDifferential K k = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  apply Subtype.ext
  exact boundary_squared c.val

private theorem orientedDifferential_sq (L : PreAbstractSimplicialComplex W) (k : ℕ) :
    orientedDifferential L (k + 1) ≫ orientedDifferential L k = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  apply Subtype.ext
  exact orientedBoundary_squared c.val

/-- Ordinary simplicial chains with the increasing source words as generators.

Math Workspace anchor: h-18bcd464a6bffbb1 -/
def orderedComplex (K : PreAbstractSimplicialComplex V) : ChainComplex (ModuleCat ℤ) ℕ :=
  ChainComplex.of (orderedModule K) (orderedDifferential K) (orderedDifferential_sq K)

/-- Ordinary simplicial chains as normalized oriented words supported on faces.

Math Workspace anchor: h-18bcd464a6bffbb1 -/
def orientedComplex (L : PreAbstractSimplicialComplex W) : ChainComplex (ModuleCat ℤ) ℕ :=
  ChainComplex.of (orientedModule L) (orientedDifferential L) (orientedDifferential_sq L)

private theorem orderedComplex_d (K : PreAbstractSimplicialComplex V) (k : ℕ) :
    (orderedComplex K).d (k + 1) k = orderedDifferential K k :=
  ChainComplex.of_d _ _ _ _

private theorem orientedComplex_d (L : PreAbstractSimplicialComplex W) (k : ℕ) :
    (orientedComplex L).d (k + 1) k = orientedDifferential L k :=
  ChainComplex.of_d _ _ _ _

private def vertexComponent (f : V → W) (simplicial : ∀ σ ∈ K.faces, σ.image f ∈ L.faces) (k : ℕ) :
    orderedModule K k ⟶ orientedModule L k :=
  ModuleCat.ofHom ((((normalize.comp (mapWord f)).comp (orderedFaceChains K (k + 1)).subtype).codRestrict
    (orientedFaceChains L (k + 1)) (fun c => vertex_map_mem_faces simplicial (k + 1) c.property)).toIntLinearMap)

/-- Apply a simplicial vertex map and take the orientation class in each degree. -/
def vertexChainMap (f : V → W) (simplicial : ∀ σ ∈ K.faces, σ.image f ∈ L.faces) :
    orderedComplex K ⟶ orientedComplex L :=
  ChainComplex.ofHom _ _ _ _ _ _ (vertexComponent f simplicial) (fun k => by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    change orientedBoundary (normalize (mapWord f c.val)) = normalize (mapWord f (boundary c.val))
    rw [orientedBoundary_normalize, boundary_mapWord])

omit [LinearOrder V] in
private theorem left_simplicial {f g : V → W} (h : Rips.Contiguous K L f g) :
    ∀ σ ∈ K.faces, σ.image f ∈ L.faces := by
  intro σ hσ
  exact (L.isRelLowerSet_faces (h σ hσ)).2 Finset.subset_union_left
    (Finset.image_nonempty.mpr (K.isRelLowerSet_faces hσ).1)

omit [LinearOrder V] in
private theorem right_simplicial {f g : V → W} (h : Rips.Contiguous K L f g) :
    ∀ σ ∈ K.faces, σ.image g ∈ L.faces := by
  intro σ hσ
  exact (L.isRelLowerSet_faces (h σ hσ)).2 Finset.subset_union_right
    (Finset.image_nonempty.mpr (K.isRelLowerSet_faces hσ).1)

private def prismComponent {f g : V → W} (contiguous : Rips.Contiguous K L f g) (k : ℕ) :
    (orderedComplex K).X k ⟶ (orientedComplex L).X (k + 1) :=
  ModuleCat.ofHom ((((normalize.comp (prism f g)).comp (orderedFaceChains K (k + 1)).subtype).codRestrict
    (orientedFaceChains L (k + 1 + 1)) (fun c => prism_mem_faces contiguous (k + 1) c.property)).toIntLinearMap)

private def prismFamily {f g : V → W} (contiguous : Rips.Contiguous K L f g) (i j : ℕ) :
    (orderedComplex K).X i ⟶ (orientedComplex L).X j :=
  if h : i + 1 = j then prismComponent contiguous i ≫ eqToHom (congrArg (orientedComplex L).X h)
  else 0

private theorem prismFamily_at_successor {f g : V → W} (h : Rips.Contiguous K L f g) (i : ℕ) :
    prismFamily h i (i + 1) = prismComponent h i := by
  simp [prismFamily]

omit [DecidableEq W] in
private theorem prism_zero_on_empty_words {f g : V → W} {c : Chains V}
    (hc : c ∈ orderedFaceChains K 0) : prism f g c = 0 := by
  have h : orderedFaceChains K 0 ≤ (prism f g).ker := by
    apply (AddSubgroup.closure_le _).2
    rintro x ⟨xs, len, _, _, rfl⟩
    have empty : xs = [] := List.length_eq_zero_iff.mp len
    subst xs
    simp [prismOn]
  exact h hc

/-- The explicit normalized prism gives an actual chain homotopy of ordinary complexes.

Math Workspace anchor: h-18bcd464a6bffbb1 -/
def contiguousChainHomotopy {f g : V → W} (h : Rips.Contiguous K L f g) :
    Homotopy (vertexChainMap g (right_simplicial h)) (vertexChainMap f (left_simplicial h)) where
  hom := prismFamily h
  zero i j bad := dif_neg (fun e => bad e)
  comm i := by
    cases i with
    | zero =>
      rw [dNext_eq_zero _ _ (by simp), zero_add,
        prevD_eq _ (show (ComplexShape.down ℕ).Rel 1 0 from rfl),
        prismFamily_at_successor, orientedComplex_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro c
      apply Subtype.ext
      change normalize (mapWord g c.val) =
        orientedBoundary (normalize (prism f g c.val)) + normalize (mapWord f c.val)
      have vanish := prism_zero_on_empty_words (f := f) (g := g)
        (boundary_mem_ordered_faces 0 c.property)
      have eq := normalized_prism_chain_identity f g c.val
      rw [vanish, map_zero, add_zero] at eq
      exact (sub_eq_iff_eq_add.mp eq.symm)
    | succ i =>
      rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (i + 1) i from rfl),
        prevD_eq _ (show (ComplexShape.down ℕ).Rel (i + 1 + 1) (i + 1) from rfl),
        prismFamily_at_successor, prismFamily_at_successor, orderedComplex_d, orientedComplex_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro c
      apply Subtype.ext
      change normalize (mapWord g c.val) =
        normalize (prism f g (boundary c.val)) + orientedBoundary (normalize (prism f g c.val)) +
        normalize (mapWord f c.val)
      have eq := normalized_prism_chain_identity f g c.val
      rw [add_comm (normalize (prism f g (boundary c.val)))]
      exact (sub_eq_iff_eq_add.mp eq.symm)

/-- Contiguous simplicial maps act identically on ordinary simplicial homology. -/
theorem contiguous_homologyMap_eq {f g : V → W} (h : Rips.Contiguous K L f g) (k : ℕ) :
    HomologicalComplex.homologyMap (vertexChainMap g (right_simplicial h)) k =
      HomologicalComplex.homologyMap (vertexChainMap f (left_simplicial h)) k :=
  (contiguousChainHomotopy h).homologyMap_eq k

/-- Coefficient extension from the integer simplicial chain groups. -/
def coefficients (F : Type u) [Field F] : ModuleCat.{u} ℤ ⥤ ModuleCat.{u} F :=
  ModuleCat.extendScalars (Int.castRingHom F)

instance (F : Type u) [Field F] : (coefficients F).Additive := by
  unfold coefficients
  letI := Limits.preservesBinaryBiproducts_of_preservesBinaryCoproducts
    (ModuleCat.extendScalars (Int.castRingHom F))
  exact Functor.additive_of_preservesBinaryBiproducts _

/-- The contiguous maps induce the same homology map over any coefficient field.

Math Workspace anchor: h-18bcd464a6bffbb1 -/
theorem contiguous_homologyMap_eq_over (F : Type u) [Field F] {f g : V → W}
    (h : Rips.Contiguous K L f g) (k : ℕ) :
    HomologicalComplex.homologyMap
      (((coefficients F).mapHomologicalComplex (ComplexShape.down ℕ)).map
        (vertexChainMap g (right_simplicial h))) k =
    HomologicalComplex.homologyMap
      (((coefficients F).mapHomologicalComplex (ComplexShape.down ℕ)).map
        (vertexChainMap f (left_simplicial h))) k :=
  ((coefficients F).mapHomotopy (contiguousChainHomotopy h)).homologyMap_eq k

end

end MathLibrary.Topology.SimplicialPrism
