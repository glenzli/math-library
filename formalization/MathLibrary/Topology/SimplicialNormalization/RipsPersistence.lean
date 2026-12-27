import MathLibrary.Topology.SimplicialNormalization.ChainComparison
import MathLibrary.Topology.Rips.Correspondence
import Mathlib.Data.Fintype.EquivFin
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Whiskering

/-!
# Removing duplicate vertices throughout a Rips filtration
-/

open CategoryTheory

namespace MathLibrary.Topology.SimplicialNormalization

open SimplicialPrism

universe u

variable {V W : Type u}

noncomputable section

/-- Ordinary oriented Rips chains and their actual threshold inclusions. -/
def ripsChains [DecidableEq V] (d : V → V → ℝ) : ℝ ⥤ ChainComplex (ModuleCat ℤ) ℕ where
  obj r := orientedComplex (Rips.rips d r)
  map {r s} h := oriented_chain_map id (fun σ hσ => by
    simpa using Rips.rips_mono d (leOfHom h) hσ)
  map_id r := oriented_chain_map_id _
  map_comp _ _ := by
    rw [oriented_chain_map_comp]
    rfl

/-- Ordinary persistent homology with coefficients in a fixed field.

Math Workspace anchor: h-9f62ddd2f48adbce -/
def ripsHomology [DecidableEq V] (d : V → V → ℝ) (F : Type u) [Field F] (k : ℕ) :
    ℝ ⥤ ModuleCat F :=
  ripsChains d ⋙ (coefficients F).mapHomologicalComplex (ComplexShape.down ℕ) ⋙
    HomologicalComplex.homologyFunctor (ModuleCat F) (ComplexShape.down ℕ) k

/-- Projection from the pullback dissimilarity is natural on oriented chains.

Math Workspace anchor: h-9f62ddd2f48adbce -/
def projectionChains [DecidableEq V] [DecidableEq W] (d : W → W → ℝ) (p : V → W) :
    ripsChains (Rips.pullback d p) ⟶ ripsChains d where
  app r := oriented_chain_map p (Rips.map_le_iff.mp (Rips.projection_map_le d p r))
  naturality r s step := by
    dsimp [ripsChains]
    rw [oriented_chain_map_comp, oriented_chain_map_comp]
    rfl

/-- A fixed section supplies a natural chain map at all thresholds.

Math Workspace anchor: h-9f62ddd2f48adbce -/
def sectionChains [DecidableEq V] [DecidableEq W] (d : W → W → ℝ) {p : V → W} {s : W → V}
    (hs : Function.LeftInverse p s) : ripsChains d ⟶ ripsChains (Rips.pullback d p) where
  app r := oriented_chain_map s (Rips.map_le_iff.mp (Rips.section_map_le d hs r))
  naturality r s step := by
    dsimp [ripsChains]
    rw [oriented_chain_map_comp, oriented_chain_map_comp]
    rfl

/-- Projection after a section is the identity at the chain level.

Math Workspace anchor: h-9f62ddd2f48adbce -/
theorem section_projection_chains [DecidableEq V] [DecidableEq W] (d : W → W → ℝ)
    {p : V → W} {s : W → V} (hs : Function.LeftInverse p s) (r : ℝ) :
    (sectionChains d hs).app r ≫ (projectionChains d p).app r = 𝟙 ((ripsChains d).obj r) := by
  dsimp [projectionChains, sectionChains, ripsChains]
  rw [oriented_chain_map_comp]
  have eq_for_id (f : W → W) (hf : ∀ σ ∈ (Rips.rips d r).faces, σ.image f ∈ (Rips.rips d r).faces)
      (eq : f = id) : oriented_chain_map f hf = 𝟙 _ := by
    subst f
    exact oriented_chain_map_id _
  exact eq_for_id (p ∘ s) _ (funext hs)

/-- Section after projection is homotopic to the identity at every threshold.

Math Workspace anchor: h-9f62ddd2f48adbce -/
def projection_section_homotopy [LinearOrder V] [DecidableEq W] (d : W → W → ℝ)
    {p : V → W} {s : W → V} (hs : Function.LeftInverse p s) (r : ℝ) :
    Homotopy (𝟙 ((ripsChains (Rips.pullback d p)).obj r))
      ((projectionChains d p).app r ≫ (sectionChains d hs).app r) := by
  dsimp [projectionChains, sectionChains, ripsChains]
  rw [oriented_chain_map_comp]
  simpa only [oriented_chain_map_id] using
    (oriented_contiguous_homotopy (Rips.section_projection_contiguous d hs r)
      (composition_simplicial (Rips.map_le_iff.mp (Rips.projection_map_le d p r))
        (Rips.map_le_iff.mp (Rips.section_map_le d hs r))) (identity_simplicial _))

/-- Removing duplicate vertices gives a natural isomorphism of ordinary Rips persistence.

Math Workspace anchor: h-9f62ddd2f48adbce -/
def pullback_rips_homology_iso [LinearOrder V] [DecidableEq W] (d : W → W → ℝ) {p : V → W} {s : W → V}
    (hs : Function.LeftInverse p s) (F : Type u) [Field F] (k : ℕ) :
    ripsHomology (Rips.pullback d p) F k ≅ ripsHomology d F k := by
  let coeff := coefficients F
  let coeffChains := coeff.mapHomologicalComplex (ComplexShape.down ℕ)
  let H := HomologicalComplex.homologyFunctor (ModuleCat F) (ComplexShape.down ℕ) k
  refine ⟨Functor.whiskerRight (projectionChains d p) (coeffChains ⋙ H),
    Functor.whiskerRight (sectionChains d hs) (coeffChains ⋙ H), ?_, ?_⟩
  · apply NatTrans.ext
    funext r
    change (coeffChains ⋙ H).map ((projectionChains d p).app r) ≫
      (coeffChains ⋙ H).map ((sectionChains d hs).app r) = 𝟙 _
    rw [← Functor.map_comp]
    change HomologicalComplex.homologyMap
      (coeffChains.map ((projectionChains d p).app r ≫ (sectionChains d hs).app r)) k = 𝟙 _
    have eq := ((coeff.mapHomotopy (projection_section_homotopy d hs r)).homologyMap_eq k).symm
    rw [eq, CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id]
  · apply NatTrans.ext
    funext r
    change (coeffChains ⋙ H).map ((sectionChains d hs).app r) ≫
      (coeffChains ⋙ H).map ((projectionChains d p).app r) = 𝟙 _
    rw [← Functor.map_comp, section_projection_chains d hs r, CategoryTheory.Functor.map_id]

/-- Surjectivity alone supplies one section for the entire persistence diagram. -/
def surjective_rips_homology_iso [LinearOrder V] [DecidableEq W] (d : W → W → ℝ) {p : V → W}
    (hp : Function.Surjective p) (F : Type u) [Field F] (k : ℕ) :
    ripsHomology (Rips.pullback d p) F k ≅ ripsHomology d F k :=
  pullback_rips_homology_iso d (Classical.choose_spec hp.hasRightInverse) F k

/-- The auxiliary vertex order is constructed internally for a finite source. -/
def finite_surjective_rips_homology_iso [Finite V] [DecidableEq V] [DecidableEq W]
    (d : W → W → ℝ) {p : V → W} (hp : Function.Surjective p) (F : Type u) [Field F] (k : ℕ) :
    ripsHomology (Rips.pullback d p) F k ≅ ripsHomology d F k := by
  letI : Fintype V := Fintype.ofFinite V
  let representativeOrder : LinearOrder V :=
    LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  have sameEq : representativeOrder.toDecidableEq = (inferInstance : DecidableEq V) :=
    Subsingleton.elim ..
  exact (congrArg (fun eqV : DecidableEq V =>
    @ripsHomology V eqV (Rips.pullback d p) F _ k ≅ ripsHomology d F k) sameEq).mp
      (@surjective_rips_homology_iso V W representativeOrder _ d p hp F _ k)

/-- Both projection pullbacks of a finite correspondence give its two original persistence diagrams.

Math Workspace anchor: h-9f62ddd2f48adbce -/
def correspondence_projection_isos {X Y : Type u} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [Finite X] [Finite Y] [DecidableEq X] [DecidableEq Y] (R : Rips.Correspondence X Y)
    (F : Type u) [Field F] (k : ℕ) :
    (ripsHomology R.fst_dist F k ≅ ripsHomology (dist : X → X → ℝ) F k) ×
      (ripsHomology R.snd_dist F k ≅ ripsHomology (dist : Y → Y → ℝ) F k) :=
  ⟨finite_surjective_rips_homology_iso dist R.fst_surjective F k,
    finite_surjective_rips_homology_iso dist R.snd_surjective F k⟩

end

end MathLibrary.Topology.SimplicialNormalization
