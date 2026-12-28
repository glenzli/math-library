import MathLibrary.HomologicalAlgebra.GrothendieckConstructiveIntegration
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.SingleHomology

/-! Natural comparison of the actual finite bands and their signed totals.
This is integration evidence and introduces no new source-object record. -/
namespace MathLibrary.HomologicalAlgebra.GrothendieckAugmentationComparison
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits ZeroObject
open HomologicalComplex HomologicalComplex₂
open GrothendieckSpectralConstruction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
attribute [local instance] GrothendieckSpectralConstruction.cochainTensorSigns
attribute [local instance] GrothendieckSpectralConstruction.cochainTotalSymmetry

variable {C : Type*} [Category C] [Abelian C] {J L : Bi C} (f : J ⟶ L)

def bandComparison (i j : ℤ) : band J i j ⟶ band L i j :=
  HomologicalComplex₂.homMk
    (fun qp => maskedHom (active i j qp.2) (active i j qp.2) ((f.f qp.1).f qp.2))
    (by
      intro q q' p _
      change maskedHom _ _ ((f.f q).f p) ≫ bandH L i j q q' p =
        bandH J i j q q' p ≫ maskedHom _ _ ((f.f q').f p)
      rw [bandH,bandH,maskedHom_comp _ _ _ _ _ (by tauto),
        maskedHom_comp _ _ _ _ _ (by tauto)]
      congr 1
      exact congrArg (fun g : J.X q ⟶ L.X q' => g.f p) (f.comm q q'))
    (by
      intro q p p' _
      change maskedHom _ _ ((f.f q).f p) ≫ bandV L i j q p p' =
        bandV J i j q p p' ≫ maskedHom _ _ ((f.f q).f p')
      rw [bandV,bandV,maskedHom_comp _ _ _ _ _ (by tauto),
        maskedHom_comp _ _ _ _ _ (by tauto),(f.f q).comm])

lemma bandComparison_f (i j : ℤ) (q p : ℕ) :
    ((bandComparison f i j).f q).f p =
      maskedHom (active i j p) (active i j p) ((f.f q).f p) := rfl

lemma bandComparison_natural (i j i' j' : ℤ) (hi : i ≤ i') (hj : j ≤ j') :
    bandComparison f i j ≫ bandMap L i j i' j' hi hj =
      bandMap J i j i' j' hi hj ≫ bandComparison f i' j' := by
  ext q p : 2
  change _ ≫ bandMapAt L i j i' j' q p =
    bandMapAt J i j i' j' q p ≫ _
  rw [bandComparison_f,bandComparison_f,bandMapAt,bandMapAt,
    maskedHom_comp _ _ _ _ _ (by tauto),maskedHom_comp _ _ _ _ _ (by tauto),
    comp_id,id_comp]

def totalBandComparison (i j : ℤ) : bandTotal J i j ⟶ bandTotal L i j :=
  total.map (bandComparison f i j) upN

lemma totalBandComparison_natural (i j i' j' : ℤ) (hi : i ≤ i') (hj : j ≤ j') :
    totalBandComparison f i j ≫ bandTotalMap L i j i' j' hi hj =
      bandTotalMap J i j i' j' hi hj ≫ totalBandComparison f i' j' := by
  unfold totalBandComparison bandTotalMap
  rw [← total.map_comp,← total.map_comp,bandComparison_natural]

def bandComparisonShort (i j k : ℤ) (hij : i≤j) (hjk : j≤k) :
    bandSequence J i j k hij hjk ⟶ bandSequence L i j k hij hjk where
  τ₁ := totalBandComparison f i j
  τ₂ := totalBandComparison f i k
  τ₃ := totalBandComparison f j k
  comm₁₂ := totalBandComparison_natural f i j i k le_rfl hjk
  comm₂₃ := totalBandComparison_natural f i k j k hij le_rfl

lemma fullProjection_natural (l : ℤ) :
    f ≫ fullProjection L l = fullProjection J l ≫ bandComparison f l 0 := by
  ext q p : 2
  change (f.f q).f p ≫ projectionAt L l q p =
    projectionAt J l q p ≫ _
  rw [bandComparison_f]
  by_cases h : active l 0 p <;> simp [projectionAt,maskedHom,h]

lemma totalProjection_natural (l : ℤ) :
    total.map f upN ≫ totalProjection L l =
      totalProjection J l ≫ totalBandComparison f l 0 := by
  change total.map f upN ≫ total.map (fullProjection L l) upN =
    total.map (fullProjection J l) upN ≫ total.map (bandComparison f l 0) upN
  rw [← total.map_comp,← total.map_comp,fullProjection_natural]

abbrev flippedMap := (flipFunctor C upN upN).map f

lemma shiftedLayer_natural (p : ℕ) :
    totalBandComparison f (-((p+1:ℕ):ℤ)) (-(p:ℤ)) ≫ (layerShiftIso L p).hom =
      (layerShiftIso J p).hom ≫ extendMap ((flippedMap f).f p) (shiftBy p) := by
  ext n : 1
  apply HomologicalComplex₂.total.hom_ext (K:=layer J p) (c₁₂:=upN)
  intro q t h
  change q+t=n at h
  by_cases ht : t=p
  · subst t
    change _ ≫ ((total.map (bandComparison f (-((p+1:ℕ):ℤ)) (-(p:ℤ))) upN).f n ≫
        layerProjection L p n) =
      _ ≫ (layerProjection J p n ≫ (extendMap ((flippedMap f).f p) (shiftBy p)).f n)
    rw [ιTotal_map_assoc,layerProjection_retained,layerProjection_retained_assoc]
    rw [bandComparison_f,maskedHom_kept _ ((layer_active p p).2 rfl) ((layer_active p p).2 rfl)]
    rw [extendMap_f _ _ h]
    simp [layerKeep,flippedMap,assoc]
  · exact (maskedZero _ (mt (layer_active p t).1 ht)).eq_of_src _ _

lemma layerComparisonQuasiIso (p : ℕ) (hp : QuasiIso ((flippedMap f).f p)) :
    QuasiIso (totalBandComparison f (-((p+1:ℕ):ℤ)) (-(p:ℤ))) := by
  letI := hp
  haveI : QuasiIso (extendMap ((flippedMap f).f p) (shiftBy p)) := inferInstance
  have h := shiftedLayer_natural f p
  apply (quasiIso_iff_comp_right _ (layerShiftIso L p).hom).mp
  rw [h]
  infer_instance

section Middle
open CategoryTheory.ComposableArrows CategoryTheory.Abelian
variable {S T : ShortComplex (CochainComplex C ℤ)} (g : S ⟶ T)
  (hS : S.ShortExact) (hT : T.ShortExact)

def middleFive (S : ShortComplex (CochainComplex C ℤ)) (hS : S.ShortExact) (n : ℤ) :
    ComposableArrows C 4 :=
  mk₄ (hS.δ (n-1) n (by change n-1+1=n; omega))
    (homologyMap S.f n) (homologyMap S.g n) (hS.δ n (n+1) rfl)

lemma middleFiveExact (S : ShortComplex (CochainComplex C ℤ)) (hS : S.ShortExact) (n : ℤ) :
    (middleFive S hS n).Exact :=
  exact_of_δ₀ (hS.homology_exact₁ (n-1) n (by change n-1+1=n; omega)).exact_toComposableArrows
    (exact_of_δ₀ (hS.homology_exact₂ n).exact_toComposableArrows
      (hS.homology_exact₃ n (n+1) rfl).exact_toComposableArrows)

def middleFiveMap (n : ℤ) : middleFive S hS n ⟶ middleFive T hT n :=
  homMk₄ (homologyMap g.τ₃ (n-1)) (homologyMap g.τ₁ n) (homologyMap g.τ₂ n)
    (homologyMap g.τ₃ n) (homologyMap g.τ₁ (n+1))
    (HomologySequence.δ_naturality g hS hT _ _ _)
    (by change homologyMap S.f n ≫ homologyMap g.τ₂ n = homologyMap g.τ₁ n ≫ homologyMap T.f n; rw [← homologyMap_comp,← homologyMap_comp,g.comm₁₂])
    (by change homologyMap S.g n ≫ homologyMap g.τ₃ n = homologyMap g.τ₂ n ≫ homologyMap T.g n; rw [← homologyMap_comp,← homologyMap_comp,g.comm₂₃])
    (HomologySequence.δ_naturality g hS hT _ _ _)

include hS hT in
lemma middleQuasiIso (h1 : QuasiIso g.τ₁) (h3 : QuasiIso g.τ₃) : QuasiIso g.τ₂ := by
  letI := h1
  letI := h3
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact isIso_of_epi_of_isIso_of_isIso_of_mono (φ:=middleFiveMap g hS hT n)
    (middleFiveExact S hS n) (middleFiveExact T hT n)
    (by dsimp [middleFiveMap]; infer_instance)
    (by dsimp [middleFiveMap]; infer_instance)
    (by dsimp [middleFiveMap]; infer_instance)
    (by dsimp [middleFiveMap]; infer_instance)

end Middle

lemma bandComparisonQuasiIso (h : ∀ p : ℕ, QuasiIso ((flippedMap f).f p)) (N : ℕ) :
    QuasiIso (totalBandComparison f (-(N:ℤ)) 0) := by
  induction N with
  | zero =>
    rw [quasiIso_iff]
    intro n
    rw [quasiIsoAt_iff_isIso_homologyMap]
    have hJ := ShortComplex.isZero_homology_of_isZero_X₂ (S:=(bandTotal J 0 0).sc n) (bandTotalZero J 0 0 n (by unfold active; omega))
    have hL := ShortComplex.isZero_homology_of_isZero_X₂ (S:=(bandTotal L 0 0).sc n) (bandTotalZero L 0 0 n (by unfold active; omega))
    let e := hJ.iso hL
    rw [hJ.eq_of_src (homologyMap _ n) e.hom]
    infer_instance
  | succ N ih =>
    let S := bandSequence J (-((N+1:ℕ):ℤ)) (-(N:ℤ)) 0 (by omega) (by omega)
    let T := bandSequence L (-((N+1:ℕ):ℤ)) (-(N:ℤ)) 0 (by omega) (by omega)
    let g := bandComparisonShort f (-((N+1:ℕ):ℤ)) (-(N:ℤ)) 0 (by omega) (by omega)
    let ge := (extensionFunctor (C:=C)).mapShortComplex.map g
    have h1 : QuasiIso g.τ₁ := layerComparisonQuasiIso f N (h N)
    have h3 : QuasiIso g.τ₃ := ih
    have h2 : QuasiIso ge.τ₂ := middleQuasiIso ge
      (extendShortExact S (bandSequenceExact J _ _ _ _ _))
      (extendShortExact T (bandSequenceExact L _ _ _ _ _))
      ((quasiIso_extendMap_iff _ _ _ _).2 h1) ((quasiIso_extendMap_iff _ _ _ _).2 h3)
    exact (quasiIso_extendMap_iff _ _ _ _).1 h2

/-- A morphism of first-quadrant bicomplexes that is a quasi-isomorphism on
every horizontal row induces a quasi-isomorphism of actual signed totals.
The proof is a finite filtered comparison, not just an objectwise iso. -/
theorem rowwiseTotalQuasiIso (h : ∀ p : ℕ, QuasiIso ((flippedMap f).f p)) :
    QuasiIso (total.map f upN) := by
  rw [quasiIso_iff]
  intro n
  let l : ℤ := -((n+2:ℕ):ℤ)
  have hiJ : IsIso (homologyMap (extendMap (totalProjection J l) natExtend) (n:ℤ)) :=
    inferInstanceAs (IsIso (totalCutHomologyIso J l (n:ℤ) (by dsimp [l]; omega)).hom)
  have hiL : IsIso (homologyMap (extendMap (totalProjection L l) natExtend) (n:ℤ)) :=
    inferInstanceAs (IsIso (totalCutHomologyIso L l (n:ℤ) (by dsimp [l]; omega)).hom)
  haveI hb : QuasiIso (totalBandComparison f l 0) := bandComparisonQuasiIso f h (n+2)
  have hn : extendMap (total.map f upN) natExtend ≫ extendMap (totalProjection L l) natExtend =
    extendMap (totalProjection J l) natExtend ≫ extendMap (totalBandComparison f l 0) natExtend := by
    change (extensionFunctor (C:=C)).map _ ≫ (extensionFunctor (C:=C)).map _ =
      (extensionFunctor (C:=C)).map _ ≫ (extensionFunctor (C:=C)).map _
    rw [← Functor.map_comp,← Functor.map_comp,totalProjection_natural]
  have hc := congrArg (fun k => homologyMap k (n:ℤ)) hn
  simp only [homologyMap_comp] at hc
  haveI : IsIso (homologyMap (extendMap (total.map f upN) natExtend) (n:ℤ) ≫
      homologyMap (extendMap (totalProjection L l) natExtend) (n:ℤ)) := by
    rw [hc]
    infer_instance
  haveI : IsIso (homologyMap (extendMap (total.map f upN) natExtend) (n:ℤ)) :=
    IsIso.of_isIso_comp_right _ (homologyMap (extendMap (totalProjection L l) natExtend) (n:ℤ))
  exact (quasiIsoAt_extendMap_iff _ _ (show natExtend.f n=(n:ℤ) from rfl)).1
    ((quasiIsoAt_iff_isIso_homologyMap _ _).2 inferInstance)

lemma totalFlip_natural :
    total.map (flippedMap f) upN ≫ (L.totalFlipIso upN).hom =
      (J.totalFlipIso upN).hom ≫ total.map f upN := by
  ext n : 1
  apply HomologicalComplex₂.total.hom_ext (K:=J.flip) (c₁₂:=upN)
  intro p q h
  change _ ≫ ((total.map (flippedMap f) upN).f n ≫ (L.totalFlipIso upN).hom.f n) =
    _ ≫ ((J.totalFlipIso upN).hom.f n ≫ (total.map f upN).f n)
  rw [ιTotal_map_assoc]
  change (f.f q).f p ≫ L.flip.ιTotal upN p q n h ≫ (L.totalFlipIso upN).hom.f n = _
  rw [ιTotal_totalFlipIso_f_hom,ιTotal_totalFlipIso_f_hom_assoc,
    Linear.comp_units_smul,Linear.units_smul_comp,ιTotal_map]

theorem columnwiseTotalQuasiIso (h : ∀ q : ℕ, QuasiIso (f.f q)) :
    QuasiIso (total.map f upN) := by
  haveI : QuasiIso (total.map (flippedMap f) upN) :=
    rowwiseTotalQuasiIso (flippedMap f) h
  apply (quasiIso_iff_comp_left (J.totalFlipIso upN).hom _).mp
  rw [← totalFlip_natural]
  infer_instance

section Concentrated
variable (K : CochainComplex C ℕ)

def singleColumns : Bi C := ((CochainComplex.single₀ C).mapHomologicalComplex upN).obj K

lemma singleColumns_horizontal (q q' : ℕ) :
    ((singleColumns K).d q q').f 0 = K.d q q' := CochainComplex.single₀_map_f_zero _

def singleColumnsRowIso : K ≅ (singleColumns K).flip.X 0 :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro q q' h
    change 𝟙 _ ≫ ((singleColumns K).d q q').f 0 = K.d q q' ≫ 𝟙 _
    simp [singleColumns_horizontal])

lemma singleColumnsVertZero :
    (singleColumnsRowIso K).hom ≫ (singleColumns K).flip.d 0 1=0 := by
  ext q
  change _ ≫ ((CochainComplex.single₀ C).obj (K.X q)).d 0 1=0
  rw [single_obj_d,comp_zero]

def singleColumnsTotalMap : K ⟶ (singleColumns K).total upN :=
  GrothendieckEdgeMap.augTotal (singleColumnsRowIso K).hom (singleColumnsVertZero K)

lemma singleColumnsTotalMapIso : IsIso (singleColumnsTotalMap K) := by
  let a := singleColumnsTotalMap K
  haveI : ∀ n, IsIso (a.f n) := by
    intro n
    let inv := GrothendieckEdgeMap.projHead (singleColumns K) n ≫ (singleColumnsRowIso K).inv.f n
    refine ⟨inv, ?_, ?_⟩
    · change ((singleColumnsRowIso K).hom.f n ≫ (singleColumns K).ιTotal upN n 0 n _) ≫ inv = _
      dsimp [inv]
      rw [assoc,GrothendieckEdgeMap.ι_projHead_assoc,GrothendieckEdgeMap.summandHead_head, id_comp]
      exact congrArg (fun g => HomologicalComplex.Hom.f g n) (singleColumnsRowIso K).hom_inv_id
    · apply HomologicalComplex₂.total.hom_ext (K:=singleColumns K) (c₁₂:=upN)
      intro q p hp
      change q+p=n at hp
      cases p with
      | zero =>
        have heqn : q=n := by omega
        subst q
        change _ ≫ (inv ≫ ((singleColumnsRowIso K).hom.f n ≫ _)) = _
        dsimp [inv]
        rw [← assoc,GrothendieckEdgeMap.ι_projHead_assoc,GrothendieckEdgeMap.summandHead_head,id_comp,
          ← assoc]
        have he := congrArg (fun g => HomologicalComplex.Hom.f g n) (singleColumnsRowIso K).inv_hom_id
        change (singleColumnsRowIso K).inv.f n ≫ (singleColumnsRowIso K).hom.f n = 𝟙 _ at he
        rw [he]; simp
      | succ p =>
        exact (isZero_single_obj_X upN 0 (K.X q) (p+1) (by omega)).eq_of_src _ _
  exact HomologicalComplex.Hom.isIso_of_components a

variable {K} {D : Bi C} (a : K ⟶ D.flip.X 0) (ha : a ≫ D.flip.d 0 1=0)

def singleColumnAug (q : ℕ) : (singleColumns K).X q ⟶ D.X q :=
  (CochainComplex.fromSingle₀Equiv (D.X q) (K.X q)).symm
    ⟨a.f q,HomologicalComplex.congr_hom ha q⟩

@[simp]
lemma singleColumnAug_f_zero (q : ℕ) : (singleColumnAug a ha q).f 0 = a.f q :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

def singleColumnsComparison : singleColumns K ⟶ D where
  f := singleColumnAug a ha
  comm' q q' h := by
    apply from_single_hom_ext
    symm
    change ((singleColumns K).d q q').f 0 ≫ (singleColumnAug a ha q').f 0 =
      (singleColumnAug a ha q).f 0 ≫ (D.d q q').f 0
    rw [singleColumns_horizontal,singleColumnAug_f_zero,singleColumnAug_f_zero]
    exact (a.comm q q').symm

lemma singleColumnsComparison_total :
    singleColumnsTotalMap K ≫ total.map (singleColumnsComparison a ha) upN =
      GrothendieckEdgeMap.augTotal a ha := by
  ext n
  change ((singleColumnsRowIso K).hom.f n ≫ (singleColumns K).ιTotal upN n 0 n _) ≫
      (total.map (singleColumnsComparison a ha) upN).f n =
    a.f n ≫ D.ιTotal upN n 0 n _
  rw [assoc,ιTotal_map]
  change 𝟙 _ ≫ (singleColumnAug a ha n).f 0 ≫ _ = _
  rw [singleColumnAug_f_zero,id_comp]

theorem specificAugmentationQuasiIso
    (h : ∀ q : ℕ, QuasiIso (singleColumnAug a ha q)) :
    QuasiIso (GrothendieckEdgeMap.augTotal a ha) := by
  rw [← singleColumnsComparison_total]
  haveI : IsIso (singleColumnsTotalMap K) := singleColumnsTotalMapIso K
  haveI : QuasiIso (total.map (singleColumnsComparison a ha) upN) :=
    columnwiseTotalQuasiIso (singleColumnsComparison a ha) h
  infer_instance

end Concentrated
section ActualCE
open CartanEilenbergConstruction
open GrothendieckConstructiveIntegration
universe u w
variable {R : Type u} [Ring R] {S : Type w} [Ring S]
  (G : ModuleCat.{u} R ⥤ ModuleCat.{w} S) [G.Additive] [PreservesFiniteLimits G]
  (K : CochainComplex (ModuleCat.{u} R) ℕ) (T : EndResolutions K)

abbrev D := GrothendieckEdgeMap.Gdouble G (bicomplex K T)
abbrev GK := (G.mapHomologicalComplex upN).obj K
abbrev ga := GrothendieckEdgeMap.mappedAug G (augmentation K T)
abbrev gaZero := GrothendieckEdgeMap.mappedAug_vertical G (augmentation K T) (actualAugVerticalZero K T)

/-- The actual vertical column of GJ is G applied to the actual
injective resolution of K^q. -/
abbrev augColumn (q : ℕ) := singleColumnAug (ga G K T) (gaZero G K T) q

lemma augColumn_zero_cohomology (q : ℕ) :
    IsIso (homologyMap (augColumn G K T q) 0) := by
  let P := JR K T q
  let A := G.obj (K.X q)
  let M := (CochainComplex.single₀ (ModuleCat.{w} S)).obj A
  let N := (G.mapHomologicalComplex upN).obj P.cocomplex
  let φ : M ⟶ N := augColumn G K T q
  let e := singleObjCyclesSelfIso upN 0 A
  haveI : IsIso (P.toRightDerivedZero' G) := inferInstance
  have hc : e.inv ≫ cyclesMap φ 0 = P.toRightDerivedZero' G := by
    apply (cancel_mono (N.iCycles 0)).mp
    rw [assoc,cyclesMap_i,← assoc,singleObjCyclesSelfIso_inv_iCycles,
      P.toRightDerivedZero'_comp_iCycles G]
    change 𝟙 _ ≫ φ.f 0 = G.map (P.ι.f 0)
    rw [id_comp]
    exact singleColumnAug_f_zero _ _ _
  haveI : IsIso (e.inv ≫ cyclesMap φ 0) := by rw [hc]; infer_instance
  haveI : IsIso (cyclesMap φ 0) := IsIso.of_isIso_comp_left e.inv _
  have he := homologyπ_naturality φ 0
  haveI : IsIso (M.homologyπ 0 ≫ homologyMap φ 0) := by
    rw [he]
    infer_instance
  exact IsIso.of_isIso_comp_left (M.homologyπ 0) _

variable [EnoughInjectives (ModuleCat.{u} R)]
  (acyclic : ∀ q n : ℕ, IsZero ((G.rightDerived (n+1)).obj (K.X q)))
include acyclic

lemma augColumnQuasiIso (q : ℕ) : QuasiIso (augColumn G K T q) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  cases n with
  | zero => exact augColumn_zero_cohomology G K T q
  | succ n =>
    let P := JR K T q
    let A := G.obj (K.X q)
    let M := (CochainComplex.single₀ (ModuleCat.{w} S)).obj A
    let N := (G.mapHomologicalComplex upN).obj P.cocomplex
    let φ : M ⟶ N := augColumn G K T q
    have hzM := isZero_single_obj_homology upN 0 A (n+1) (by omega)
    have hzN : IsZero (N.homology (n+1)) :=
      IsZero.of_iso (acyclic q n) (P.isoRightDerivedObj G (n+1)).symm
    let e := hzM.iso hzN
    change IsIso (homologyMap φ (n+1))
    rw [hzM.eq_of_src (homologyMap φ (n+1)) e.hom]
    infer_instance

/-- Genuine augmentation-induced quasi-isomorphism: the specific map
of Exercise 30.5, not an arbitrary isomorphism of homology objects. -/
theorem actualCEAugmentationQuasiIso :
    QuasiIso (GrothendieckEdgeMap.augTotalG G (augmentation K T) (actualAugVerticalZero K T)) :=
  specificAugmentationQuasiIso (ga G K T) (gaZero G K T) (augColumnQuasiIso G K T acyclic)

theorem actualCEAugmentationHomologyIso (n : ℕ) :
    IsIso (homologyMap (GrothendieckEdgeMap.augTotalG G (augmentation K T)
      (actualAugVerticalZero K T)) n) := by
  haveI := actualCEAugmentationQuasiIso G K T acyclic
  infer_instance

/-- With precisely the column-acyclicity assumption of Theorem 30.1,
both previous conditions of the genuine edge map are now established. -/
def fullyConstructedEdge (n : ℕ) :=
  letI := actualCEAugmentationHomologyIso G K T acyclic n
  edgeWithActualKernel G K T n

theorem fullyConstructedEdge_after_aug (n : ℕ) :
    homologyMap (GrothendieckEdgeMap.augTotalG G (augmentation K T) (actualAugVerticalZero K T)) n ≫
      fullyConstructedEdge G K T acyclic n = GrothendieckEdgeMap.cochainCompare (G:=G) K n := by
  haveI := actualCEAugmentationHomologyIso G K T acyclic n
  exact GrothendieckEdgeMap.edge_after_aug G (augmentation K T) (actualAugVerticalZero K T) n
    (edgeKernelInput K T n)

theorem fullyConstructedEdge_on_cycles (n : ℕ) :
    (GK G K).homologyπ n ≫
      homologyMap (GrothendieckEdgeMap.augTotalG G (augmentation K T) (actualAugVerticalZero K T)) n ≫
      fullyConstructedEdge G K T acyclic n =
    (GrothendieckEdgeMap.cycleIso G (K.sc n)).hom ≫ G.map (K.homologyπ n) := by
  rw [fullyConstructedEdge_after_aug]
  exact GrothendieckEdgeMap.compare_on_cycles G (K.sc n)

end ActualCE

section DerivedEdge
open CartanEilenbergConstruction
universe u w
variable {A : Type*} [Category A] [Abelian A] [EnoughInjectives A]
  {R : Type u} [Ring R] {S : Type w} [Ring S]
  [EnoughInjectives (ModuleCat.{u} R)]
  (F : A ⥤ ModuleCat.{u} R) [F.Additive] [PreservesFiniteLimits F]
  (G : ModuleCat.{u} R ⥤ ModuleCat.{w} S) [G.Additive] [PreservesFiniteLimits G]
  {X : A} (I : InjectiveResolution X)
  (acyclic : ∀ (Y:A), Injective Y → ∀ n : ℕ, IsZero ((G.rightDerived (n+1)).obj (F.obj Y)))
include acyclic

omit [EnoughInjectives A] [PreservesFiniteLimits F] [PreservesFiniteLimits G] in
/-- The acyclicity of the actual columns follows from the hypotheses of
Theorem 30.1, not an extra assumption on its desired comparison. -/
lemma resolutionColumnsAcyclic (q n : ℕ) :
    IsZero ((G.rightDerived (n+1)).obj ((mappedResolution F I).X q)) :=
  acyclic _ (I.injective q) n

/-- Derived-target orientation of the authentic p=0 edge for F(I):
the total identification is the actual augmentation, now proved to be
a cohomology isomorphism. -/
def actualDerivedEdge (n : ℕ) :
    ((F ⋙ G).rightDerived n).obj X ⟶ G.obj ((F.rightDerived n).obj X) :=
  let K := mappedResolution F I
  let T := chosenEnds F I
  let h := resolutionColumnsAcyclic F G I acyclic
  (I.isoRightDerivedObj (F ⋙ G) n).hom ≫
    homologyMap (GrothendieckEdgeMap.augTotalG G (augmentation K T)
      (GrothendieckConstructiveIntegration.actualAugVerticalZero K T)) n ≫
    fullyConstructedEdge G K T h n ≫ G.map (I.isoRightDerivedObj F n).inv

omit [PreservesFiniteLimits F] in
theorem actualDerivedEdge_formula (n : ℕ) :
    actualDerivedEdge F G I acyclic n =
      (I.isoRightDerivedObj (F ⋙ G) n).hom ≫
        GrothendieckEdgeMap.cochainCompare (G:=G) (mappedResolution F I) n ≫
        G.map (I.isoRightDerivedObj F n).inv := by
  unfold actualDerivedEdge
  dsimp
  rw [← assoc (homologyMap _ n),fullyConstructedEdge_after_aug]

end DerivedEdge
end
end MathLibrary.HomologicalAlgebra.GrothendieckAugmentationComparison
