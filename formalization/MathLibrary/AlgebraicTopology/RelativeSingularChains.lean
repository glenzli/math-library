import MathLibrary.AlgebraicTopology.SingularConstantEdge
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.CategoryTheory.Limits.MonoCoprod

namespace MathLibrary.AlgebraicTopology.RelativeSingularChains

open CategoryTheory CategoryTheory.Limits Opposite Simplicial
open _root_.AlgebraicTopology
open SingularConstantEdge (chains integerCoefficients)

universe u

noncomputable section

private abbrev chainsFunctor : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℤ) ℕ :=
  (singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj integerCoefficients

private abbrev chainsEval (n : ℕ) := HomologicalComplex.eval (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) n

private abbrev Simplex (X : TopCat.{u}) (n : ℕ) := (TopCat.toSSet.obj X) _⦋n⦌

/-- The inclusion of a subspace with its induced topology. -/
def subspaceInclusion (X : TopCat.{u}) (A : Set X) : TopCat.of A ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

private abbrev simplexInclusion (X : TopCat.{u}) (A : Set X) (n : ℕ) :
    Simplex (TopCat.of A) n ⟶ Simplex X n :=
  (TopCat.toSSet.map (subspaceInclusion X A)).app (op ⦋n⦌)

private theorem simplexInclusion_apply (X : TopCat.{u}) (A : Set X) (n : ℕ)
    (s : Simplex (TopCat.of A) n) (t : stdSimplex ℝ (Fin (n + 1))) :
    X.toSSetObjEquiv (op ⦋n⦌) (simplexInclusion X A n s) t =
      ↑((TopCat.of A).toSSetObjEquiv (op ⦋n⦌) s t) := rfl

private theorem simplexInclusion_injective (X : TopCat.{u}) (A : Set X) (n : ℕ) :
    Function.Injective (simplexInclusion X A n) := by
  intro s t h
  apply ((TopCat.of A).toSSetObjEquiv (op ⦋n⦌)).injective
  apply ContinuousMap.ext
  intro z
  apply Subtype.ext
  rw [← simplexInclusion_apply, ← simplexInclusion_apply, h]

/-- A simplex in `X` comes from the subspace exactly when its image is contained in `A`. -/
theorem simplex_from_subspace_iff (X : TopCat.{u}) (A : Set X) (n : ℕ) (s : Simplex X n) :
    s ∈ Set.range (simplexInclusion X A n) ↔ Set.range (X.toSSetObjEquiv (op ⦋n⦌) s) ⊆ A := by
  constructor
  · rintro ⟨t, rfl⟩ _ ⟨z, rfl⟩
    rw [simplexInclusion_apply]
    exact ((TopCat.of A).toSSetObjEquiv (op ⦋n⦌) t z).property
  · intro h
    let f := X.toSSetObjEquiv (op ⦋n⦌) s
    let g : C(stdSimplex ℝ (Fin (n + 1)), A) :=
      ⟨_, f.continuous.subtype_mk fun z => h ⟨z, rfl⟩⟩
    refine ⟨((TopCat.of A).toSSetObjEquiv (op ⦋n⦌)).symm g, ?_⟩
    apply (X.toSSetObjEquiv (op ⦋n⦌)).injective
    apply ContinuousMap.ext
    intro z
    rw [simplexInclusion_apply, Equiv.apply_symm_apply]
    rfl

/-- Inclusion of the integer singular chains on a subspace. -/
def subspaceChains (X : TopCat.{u}) (A : Set X) : chains (TopCat.of A) ⟶ chains X :=
  chainsFunctor.map (subspaceInclusion X A)

/-- Singular chains on the subspace embed degree by degree. -/
theorem subspaceChains_mono (X : TopCat.{u}) (A : Set X) : Mono (subspaceChains X A) := by
  apply HomologicalComplex.mono_of_mono_f
  intro n
  let f := simplexInclusion X A n
  letI : Mono f := (mono_iff_injective f).2 (simplexInclusion_injective X A n)
  change Mono ((sigmaConst.obj integerCoefficients).map f)
  infer_instance

/-- Math Workspace anchor: h-bb2e433dbf23d59b. The relative singular chain complex
of `X` modulo its subspace `A`. -/
def relativeChains (X : TopCat.{u}) (A : Set X) : ChainComplex (ModuleCat.{u} ℤ) ℕ :=
  cokernel (subspaceChains X A)

/-- Projection from singular chains to relative chains. -/
def projection (X : TopCat.{u}) (A : Set X) : chains X ⟶ relativeChains X A :=
  cokernel.π (subspaceChains X A)

/-- The integer relative homology of the pair. -/
def relativeHomology (X : TopCat.{u}) (A : Set X) (n : ℕ) : ModuleCat.{u} ℤ :=
  (relativeChains X A).homology n

/-- The inclusion and quotient form the short complex of a pair. -/
def pairSequence (X : TopCat.{u}) (A : Set X) : ShortComplex (ChainComplex (ModuleCat.{u} ℤ) ℕ) :=
  ShortComplex.mk (subspaceChains X A) (projection X A) (cokernel.condition _)

/-- The short complex of a pair is short exact. -/
theorem pairSequence_shortExact (X : TopCat.{u}) (A : Set X) : (pairSequence X A).ShortExact where
  exact := ShortComplex.exact_cokernel (subspaceChains X A)
  mono_f := subspaceChains_mono X A
  epi_g := by
    change Epi (cokernel.π (subspaceChains X A))
    infer_instance

private abbrev subspaceRange (X : TopCat.{u}) (A : Set X) (n : ℕ) :=
  LinearMap.range ((subspaceChains X A).f n).hom

private abbrev quotientModule (X : TopCat.{u}) (A : Set X) (n : ℕ) : ModuleCat.{u} ℤ :=
  @ModuleCat.of ℤ _ ((chains X).X n ⧸ subspaceRange X A n) _ (Submodule.Quotient.module _)

/-- The degreewise identification with the quotient by the subspace chains. -/
def degreeQuotient (X : TopCat.{u}) (A : Set X) (n : ℕ) : (relativeChains X A).X n ≅ quotientModule X A n :=
  PreservesCokernel.iso (chainsEval n) (subspaceChains X A) ≪≫
    ModuleCat.cokernelIsoRangeQuotient ((subspaceChains X A).f n)

/-- The relative projection is the quotient map under the degreewise identification. -/
theorem projection_degreeQuotient (X : TopCat.{u}) (A : Set X) (n : ℕ) :
    (projection X A).f n ≫ (degreeQuotient X A n).hom =
      ConcreteCategory.ofHom (C := ModuleCat.{u} ℤ) (X := (chains X).X n)
        (Y := quotientModule X A n) (subspaceRange X A n).mkQ := by
  let F := chainsEval n
  let i := subspaceChains X A
  change F.map (cokernel.π i) ≫ ((PreservesCokernel.iso F i) ≪≫
    ModuleCat.cokernelIsoRangeQuotient (F.map i)).hom = _
  rw [Iso.trans_hom, ← Category.assoc, PreservesCokernel.π_iso_hom,
    ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom]
  rfl

/-- Every relative chain has a representative in the ambient space. -/
theorem projection_surjective (X : TopCat.{u}) (A : Set X) (n : ℕ) :
    Function.Surjective ((projection X A).f n) := by
  letI : Epi (projection X A) := (pairSequence_shortExact X A).epi_g
  exact (ModuleCat.epi_iff_surjective ((projection X A).f n)).1 inferInstance

private theorem projection_eq_zero_iff (X : TopCat.{u}) (A : Set X) (n : ℕ) (c : (chains X).X n) :
    (projection X A).f n c = 0 ↔ c ∈ LinearMap.range ((subspaceChains X A).f n).hom := by
  let e := degreeQuotient X A n
  have h := congrArg (fun f => f c) (projection_degreeQuotient X A n)
  change e.hom ((projection X A).f n c) = Submodule.Quotient.mk (p := subspaceRange X A n) c at h
  constructor
  · intro hz
    rw [hz, map_zero] at h
    exact (Submodule.Quotient.mk_eq_zero _).mp h.symm
  · intro hc
    apply e.toLinearEquiv.injective
    change e.hom ((projection X A).f n c) = e.hom 0
    rw [h, map_zero]
    exact (Submodule.Quotient.mk_eq_zero _).mpr hc

/-- In positive degree a chain represents a relative cycle exactly when its boundary lies in `A`. -/
theorem relativeCycle_iff (X : TopCat.{u}) (A : Set X) (n : ℕ) (c : (chains X).X (n + 1)) :
    (relativeChains X A).d (n + 1) n ((projection X A).f (n + 1) c) = 0 ↔
      (chains X).d (n + 1) n c ∈ LinearMap.range ((subspaceChains X A).f n).hom := by
  have h := congrArg (fun f => f c) ((projection X A).comm (n + 1) n)
  change (relativeChains X A).d (n + 1) n ((projection X A).f (n + 1) c) =
    (projection X A).f n ((chains X).d (n + 1) n c) at h
  rw [h, projection_eq_zero_iff]

private def restrictedMap {X Y : TopCat.{u}} {A : Set X} {B : Set Y} (f : X ⟶ Y)
    (hf : Set.MapsTo f A B) : TopCat.of A ⟶ TopCat.of B :=
  TopCat.ofHom ⟨_, (f.hom.continuous.comp continuous_subtype_val).subtype_mk fun x : A => hf x.property⟩

private theorem subspaceChains_square {X Y : TopCat.{u}} {A : Set X} {B : Set Y}
    (f : X ⟶ Y) (hf : Set.MapsTo f A B) :
    subspaceChains X A ≫ chainsFunctor.map f =
      chainsFunctor.map (restrictedMap f hf) ≫ subspaceChains Y B := by
  unfold subspaceChains
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1

/-- A continuous map of pairs induces a map of the quotient complexes. -/
def map {X Y : TopCat.{u}} {A : Set X} {B : Set Y} (f : X ⟶ Y) (hf : Set.MapsTo f A B) :
    relativeChains X A ⟶ relativeChains Y B :=
  cokernel.map (subspaceChains X A) (subspaceChains Y B) (chainsFunctor.map (restrictedMap f hf))
    (chainsFunctor.map f) (subspaceChains_square f hf)

/-- A map of pairs acts on relative representatives by the ambient chain map. -/
theorem projection_map {X Y : TopCat.{u}} {A : Set X} {B : Set Y} (f : X ⟶ Y)
    (hf : Set.MapsTo f A B) : projection X A ≫ map f hf = chainsFunctor.map f ≫ projection Y B :=
  cokernel.π_desc _ _ _

end

end MathLibrary.AlgebraicTopology.RelativeSingularChains
