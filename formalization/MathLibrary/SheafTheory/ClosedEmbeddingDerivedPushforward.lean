import MathLibrary.SheafTheory.ClosedComplementPushforward
import MathLibrary.SheafTheory.DerivedGlobalSections

/-! # Derived direct image and cohomology along a closed embedding -/

namespace MathLibrary.SheafTheory

open CategoryTheory CategoryTheory.Limits Opposite TopCat TopologicalSpace

universe u

noncomputable section

variable {X Y : TopCat.{u}}

local instance (X : TopCat.{u}) : EnoughInjectives (X.Sheaf AddCommGrpCat.{u}) :=
  abelianSheavesEnoughInjectives X

local instance (f : X ⟶ Y) : (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).Additive :=
  abelianSheafPushforward_additive f

/-- Direct image along any continuous map preserves injective abelian sheaves.

Math Workspace anchor: h-5e7a56bbab8d4bee -/
theorem injective_abelianSheafPushforward (f : X ⟶ Y) (I : X.Sheaf AddCommGrpCat.{u})
    (hI : Injective I) : Injective ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).obj I) := by
  let L := TopCat.Sheaf.pullback AddCommGrpCat.{u} f
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f
  letI : L.Additive := adj.left_adjoint_additive
  letI : L.PreservesMonomorphisms := L.preservesMonomorphisms_of_map_exact
    (fun S hS => abelianSheafPullback_exact f S hS)
  exact adj.map_injective I hI

/-- On an inducing map's image, the direct-image stalk is naturally the source stalk.

Math Workspace anchor: h-622d8888624a59d1 -/
def abelianSheafPushforwardStalkIsoOfInducing (f : X ⟶ Y) (hf : Topology.IsInducing f) (x : X) :
    TopCat.Sheaf.pushforward AddCommGrpCat.{u} f ⋙
        (TopCat.Sheaf.forget AddCommGrpCat.{u} Y ⋙ Presheaf.stalkFunctor AddCommGrpCat.{u} (f x)) ≅
      TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙ Presheaf.stalkFunctor AddCommGrpCat.{u} x := by
  let e (F : X.Sheaf AddCommGrpCat.{u}) := F.presheaf.stalkPushforward AddCommGrpCat.{u} f x
  let eIso (F : X.Sheaf AddCommGrpCat.{u}) := by
    haveI : IsIso (e F) :=
      Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing _ hf F.presheaf x
    exact asIso (e F)
  exact NatIso.ofComponents eIso (fun g => additiveStalkPushforward_naturality f x g.1)

private def outsideClosedImage (i : X ⟶ Y) (hi : Topology.IsClosedEmbedding i) : Opens Y :=
  ⟨(Set.range i)ᶜ, hi.isClosed_range.isOpen_compl⟩

private def ontoClosedImage (i : X ⟶ Y) (hi : Topology.IsClosedEmbedding i) :
    X ⟶ closedComplement (outsideClosedImage i hi) := by
  have h : Set.range i = ((outsideClosedImage i hi : Set Y)ᶜ) := (compl_compl _).symm
  let e := hi.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr h)
  exact TopCat.ofHom ⟨e, e.continuous⟩

private theorem ontoClosedImage_comp (i : X ⟶ Y) (hi : Topology.IsClosedEmbedding i) :
    ontoClosedImage i hi ≫ closedComplementInclusion (outsideClosedImage i hi) = i := by
  ext x
  rfl

/-- For a closed embedding, all direct-image stalks outside the image vanish.

Math Workspace anchor: h-622d8888624a59d1 -/
theorem closedEmbeddingPushforward_isZero_stalk (i : X ⟶ Y) (hi : Topology.IsClosedEmbedding i)
    (F : X.Sheaf AddCommGrpCat.{u}) {y : Y} (hy : y ∉ Set.range i) :
    IsZero (((TopCat.Sheaf.pushforward AddCommGrpCat.{u} i).obj F).presheaf.stalk y) := by
  rw [← ontoClosedImage_comp i hi]
  exact closedComplementPushforward_isZero_stalk (outsideClosedImage i hi)
    ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} (ontoClosedImage i hi)).obj F) hy

/-- The direct image along a closed embedding is exact, as checked on both kinds of stalks.

Math Workspace anchor: h-622d8888624a59d1 -/
theorem closedEmbeddingPushforward_exact (i : X ⟶ Y) (hi : Topology.IsClosedEmbedding i)
    (S : ShortComplex (X.Sheaf AddCommGrpCat.{u})) (hS : S.Exact) :
    (S.map (TopCat.Sheaf.pushforward AddCommGrpCat.{u} i)).Exact := by
  apply (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).mpr
  intro y
  by_cases hy : y ∈ Set.range i
  · obtain ⟨x, rfl⟩ := hy
    exact ShortComplex.exact_of_iso (S.mapNatIso (abelianSheafPushforwardStalkIsoOfInducing i hi.isInducing x).symm)
      ((TopCat.Sheaf.exact_iff_stalkFunctor_map_exact S).mp hS x)
  · exact ShortComplex.exact_of_isZero_X₂ _ (closedEmbeddingPushforward_isZero_stalk i hi S.X₂ hy)

/-- The `q`-th right derived direct image of an abelian sheaf.

Math Workspace anchor: h-622d8888624a59d1 -/
def abelianSheafHigherDirectImage (f : X ⟶ Y) (q : ℕ) :
    X.Sheaf AddCommGrpCat.{u} ⥤ Y.Sheaf AddCommGrpCat.{u} :=
  (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).rightDerived q

/-- The degree-zero derived direct image is canonically the ordinary direct image.

Math Workspace anchor: h-622d8888624a59d1 -/
def abelianSheafHigherDirectImageZeroIso (f : X ⟶ Y) :
    abelianSheafHigherDirectImage f 0 ≅ TopCat.Sheaf.pushforward AddCommGrpCat.{u} f :=
  (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).rightDerivedZeroIsoSelf

/-- Applying the direct image along a closed embedding to an injective resolution gives a resolution.

Math Workspace anchor: h-622d8888624a59d1 -/
def closedEmbeddingPushforwardResolution (i : X ⟶ Y) (hi : Topology.IsClosedEmbedding i)
    {F : X.Sheaf AddCommGrpCat.{u}} (I : InjectiveResolution F) :
    InjectiveResolution ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} i).obj F) := by
  let P := TopCat.Sheaf.pushforward AddCommGrpCat.{u} i
  letI : P.PreservesHomology := P.preservesHomology_of_map_exact
    (fun S hS => closedEmbeddingPushforward_exact i hi S hS)
  let e := (HomologicalComplex.singleMapHomologicalComplex P (ComplexShape.up ℕ) 0).app F
  refine
    { cocomplex := (P.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
      injective := fun n => injective_abelianSheafPushforward i _ (I.injective n)
      ι := e.inv ≫ (P.mapHomologicalComplex (ComplexShape.up ℕ)).map I.ι
      quasiIso := ?_ }
  have hMap : QuasiIso ((P.mapHomologicalComplex (ComplexShape.up ℕ)).map I.ι) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology I.ι P
  have hInv : QuasiIso e.inv := quasiIso_of_isIso e.inv
  exact quasiIso_comp (hφ := hInv) (hφ' := hMap) e.inv ((P.mapHomologicalComplex (ComplexShape.up ℕ)).map I.ι)

/-- The higher direct images of a closed embedding are zero in every positive degree.

Math Workspace anchor: h-622d8888624a59d1 -/
theorem isZero_abelianSheafHigherDirectImage_closedEmbedding (i : X ⟶ Y)
    (hi : Topology.IsClosedEmbedding i) (F : X.Sheaf AddCommGrpCat.{u}) (q : ℕ) (hq : 0 < q) :
    IsZero ((abelianSheafHigherDirectImage i q).obj F) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq)
  let I := InjectiveResolution.of F
  let J := closedEmbeddingPushforwardResolution i hi I
  exact (J.cocomplex_exactAt_succ q).isZero_homology.of_iso
    (I.isoRightDerivedObj (TopCat.Sheaf.pushforward AddCommGrpCat.{u} i) (q + 1))

/-- Global sections of a pushed-forward sheaf are precisely the original global sections.

Math Workspace anchor: h-622d8888624a59d1 -/
def abelianSheafPushforwardGlobalSectionsIso (f : X ⟶ Y) :
    TopCat.Sheaf.pushforward AddCommGrpCat.{u} f ⋙ abelianSheafGlobalSections Y ≅
      abelianSheafGlobalSections X := Iso.refl _

/-- The original and pushed-forward injective resolutions give the same cohomology.

Math Workspace anchor: h-622d8888624a59d1 -/
def closedEmbeddingCohomologyIsoOfResolution (i : X ⟶ Y) (hi : Topology.IsClosedEmbedding i)
    {F : X.Sheaf AddCommGrpCat.{u}} (I : InjectiveResolution F) (n : ℕ) :
    (abelianSheafCohomology X n).obj F ≅
      (abelianSheafCohomology Y n).obj ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} i).obj F) :=
  abelianSheafCohomologyIsoOfResolution I n ≪≫
    (abelianSheafCohomologyIsoOfResolution (closedEmbeddingPushforwardResolution i hi I) n).symm

private theorem closedEmbeddingPushforwardResolution_ι_zero (i : X ⟶ Y)
    (hi : Topology.IsClosedEmbedding i) {F : X.Sheaf AddCommGrpCat.{u}} (I : InjectiveResolution F) :
    (closedEmbeddingPushforwardResolution i hi I).ι.f 0 =
      (TopCat.Sheaf.pushforward AddCommGrpCat.{u} i).map (I.ι.f 0) := by
  simp [closedEmbeddingPushforwardResolution, HomologicalComplex.comp_f]

private theorem closedEmbeddingCohomologyIsoOfResolution_naturality (i : X ⟶ Y)
    (hi : Topology.IsClosedEmbedding i) {F G : X.Sheaf AddCommGrpCat.{u}} (g : F ⟶ G)
    (I : InjectiveResolution F) (J : InjectiveResolution G) (φ : I.cocomplex ⟶ J.cocomplex)
    (hφ : I.ι.f 0 ≫ φ.f 0 = g ≫ J.ι.f 0) (n : ℕ) :
    (abelianSheafCohomology X n).map g ≫ (closedEmbeddingCohomologyIsoOfResolution i hi J n).hom =
      (closedEmbeddingCohomologyIsoOfResolution i hi I n).hom ≫
        (abelianSheafCohomology Y n).map ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} i).map g) := by
  let P := TopCat.Sheaf.pushforward AddCommGrpCat.{u} i
  let I' := closedEmbeddingPushforwardResolution i hi I
  let J' := closedEmbeddingPushforwardResolution i hi J
  let ψ := (P.mapHomologicalComplex (ComplexShape.up ℕ)).map φ
  have hψ : I'.ι.f 0 ≫ ψ.f 0 = P.map g ≫ J'.ι.f 0 := by
    change (closedEmbeddingPushforwardResolution i hi I).ι.f 0 ≫ P.map (φ.f 0) =
      P.map g ≫ (closedEmbeddingPushforwardResolution i hi J).ι.f 0
    rw [closedEmbeddingPushforwardResolution_ι_zero, closedEmbeddingPushforwardResolution_ι_zero]
    change P.map (I.ι.f 0) ≫ P.map (φ.f 0) = P.map g ≫ P.map (J.ι.f 0)
    simpa only [P.map_comp] using congrArg (fun k => P.map k) hφ
  let αI := abelianSheafCohomologyIsoOfResolution I n
  let αJ := abelianSheafCohomologyIsoOfResolution J n
  let βI := abelianSheafCohomologyIsoOfResolution I' n
  let βJ := abelianSheafCohomologyIsoOfResolution J' n
  let v := ((abelianSheafGlobalSections X).mapHomologicalComplex (ComplexShape.up ℕ) ⋙
    HomologicalComplex.homologyFunctor AddCommGrpCat.{u} (ComplexShape.up ℕ) n).map φ
  have hL : (abelianSheafCohomology X n).map g ≫ αJ.hom = αI.hom ≫ v :=
    abelianSheafCohomologyIsoOfResolution_naturality g I J φ hφ n
  have hR : (abelianSheafCohomology Y n).map (P.map g) ≫ βJ.hom = βI.hom ≫ v :=
    abelianSheafCohomologyIsoOfResolution_naturality (P.map g) I' J' ψ hψ n
  apply (cancel_mono βJ.hom).mp
  change ((abelianSheafCohomology X n).map g ≫ (αJ.hom ≫ βJ.inv)) ≫ βJ.hom =
    ((αI.hom ≫ βI.inv) ≫ (abelianSheafCohomology Y n).map (P.map g)) ≫ βJ.hom
  calc
    _ = (abelianSheafCohomology X n).map g ≫ αJ.hom := by
      simpa only [Category.assoc, Category.comp_id] using
        congrArg (fun k => ((abelianSheafCohomology X n).map g ≫ αJ.hom) ≫ k) βJ.inv_hom_id
    _ = αI.hom ≫ v := hL
    _ = _ := by
      rw [Category.assoc, Category.assoc, hR]
      exact (congrArg (fun k => αI.hom ≫ k) (βI.inv_hom_id_assoc v)).symm

/-- Cohomology along a closed embedding agrees naturally in the source sheaf.

Math Workspace anchor: h-622d8888624a59d1 -/
def closedEmbeddingCohomologyNatIso (i : X ⟶ Y) (hi : Topology.IsClosedEmbedding i) (n : ℕ) :
    abelianSheafCohomology X n ≅ TopCat.Sheaf.pushforward AddCommGrpCat.{u} i ⋙ abelianSheafCohomology Y n :=
  NatIso.ofComponents (fun F => closedEmbeddingCohomologyIsoOfResolution i hi (InjectiveResolution.of F) n)
    (fun {F G} g => closedEmbeddingCohomologyIsoOfResolution_naturality i hi g
      (InjectiveResolution.of F) (InjectiveResolution.of G) _ (InjectiveResolution.desc_commutes_zero g _ _) n)

end

end MathLibrary.SheafTheory
