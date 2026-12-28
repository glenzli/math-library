import MathLibrary.HomologicalAlgebra.GrothendieckSpectralConstruction
import MathLibrary.HomologicalAlgebra.GrothendieckDegenerateAxes
import MathLibrary.HomologicalAlgebra.GrothendieckEdgeMap
import Mathlib.Algebra.Homology.Embedding.HomEquiv

/-! Integration of the previously verified Theorem 30.1 construction
with the exact hypotheses of Exercise 30.2; no additional source count. -/
namespace MathLibrary.HomologicalAlgebra.GrothendieckConstructiveIntegration
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open HomologicalComplex
open GrothendieckSpectralConstruction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section

def castPair (p : ℕ×ℕ) : ℤ×ℤ := (p.1,p.2)

def quadrantEmbedding (r : ℤ) :
    (ComplexShape.spectralSequenceNat (r,1-r)).Embedding (pageShape r) :=
  ComplexShape.Embedding.mk' _ _ castPair
    (by
      intro a b h
      have h1 : (a.1:ℤ)=(b.1:ℤ) := congrArg Prod.fst h
      have h2 : (a.2:ℤ)=(b.2:ℤ) := congrArg Prod.snd h
      exact Prod.ext (by omega) (by omega))
    (by intro a b; change _ ↔ castPair a + (r,1-r) = castPair b
        rw [ComplexShape.spectralSequenceNat_rel_iff]
        constructor
        · rintro ⟨h1,h2⟩; exact Prod.ext h1 h2
        · intro h; exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩)

instance quadrantEmbeddingRelIff (r : ℤ) : (quadrantEmbedding r).IsRelIff := by
  unfold quadrantEmbedding
  infer_instance

lemma quadrantOutside (r : ℤ) (z : ℤ×ℤ)
    (h : ∀ p : ℕ×ℕ, (quadrantEmbedding r).f p ≠ z) : z.1<0 ∨ z.2<0 := by
  by_contra! hn
  apply h (z.1.toNat,z.2.toNat)
  exact Prod.ext (Int.toNat_of_nonneg hn.1) (Int.toNat_of_nonneg hn.2)

section Pages
variable {D : Type*} [Category D] [Abelian D] (J : Bi D)

/-- The actual page is isomorphic to extension by zero of its genuine
quadrant restriction, using the already proved support, not a new page. -/
def pageRestrictionIso (r : ℤ) (hr : 1≤r) :
    Page J r hr ≅ ((Page J r hr).restriction (quadrantEmbedding r)).extend (quadrantEmbedding r) := by
  let K := Page J r hr
  let e := quadrantEmbedding r
  have hl : e.HasLift (𝟙 (K.restriction e)) := by
    intro y hy x hxy
    exact (page_first_quadrant J r hr x.1 x.2 (quadrantOutside r x (hy.notMem hxy))).eq_of_src _ _
  let φ := e.liftExtend (𝟙 (K.restriction e)) hl
  haveI : ∀ z, IsIso (φ.f z) := by
    intro z
    by_cases hz : ∃ p : ℕ×ℕ, e.f p=z
    · obtain ⟨p,hp⟩ := hz
      apply (e.isIso_liftExtend_f_iff (𝟙 (K.restriction e)) hl hp).2
      change IsIso (𝟙 ((K.restriction e).X p))
      infer_instance
    · let e' := (page_first_quadrant J r hr z.1 z.2 (quadrantOutside r z (by simpa using hz))).iso
        ((K.restriction e).isZero_extend_X e z (by simpa using hz))
      have hEq : φ.f z = e'.hom :=
        (page_first_quadrant J r hr z.1 z.2 (quadrantOutside r z (by simpa using hz))).eq_of_src _ _
      rw [hEq]
      infer_instance
  haveI : IsIso φ := HomologicalComplex.Hom.isIso_of_components φ
  exact asIso φ

def natPageSequence : GrothendieckDegenerateAxes.PageSequence D where
  page r hr := (Page J r (by omega)).restriction (quadrantEmbedding r)
  iso r r' p heq hr := by
    subst r'
    let K := Page J r (by omega)
    let e := quadrantEmbedding r
    exact ((K.restriction e).extendHomologyIso e (show e.f p=castPair p from rfl)).symm ≪≫
      homologyMapIso (pageRestrictionIso J r (by omega)).symm (castPair p) ≪≫
      nextPageIso J r (by omega) (castPair p)

end Pages

section Derived
variable {A B D : Type*} [Category A] [Abelian A] [EnoughInjectives A]
  [Category B] [Abelian B] [EnoughInjectives B] [Category D] [Abelian D]
  (F : A ⥤ B) (G : B ⥤ D) [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteLimits G]
  {X : A} (I : InjectiveResolution X)
  (acyclic : ∀ (Y:A), Injective Y → ∀ n : ℕ, IsZero ((G.rightDerived (n+1)).obj (F.obj Y)))

abbrev CE := mappedCE F G I
abbrev E := natPageSequence (CE F G I)

def filtrationObjNat (n i : ℕ) : D :=
  filtrationObject (CE F G I) (n:ℤ) (-(i:ℤ)) (by omega)

def filtrationInclNat (n i : ℕ) :
    filtrationObjNat F G I n (i+1) ⟶ filtrationObjNat F G I n i :=
  filtrationInclusion (CE F G I) (n:ℤ) (-((i+1:ℕ):ℤ)) (-(i:ℤ)) (by omega) (by omega)

instance filtrationInclNatMono (n i : ℕ) : Mono (filtrationInclNat F G I n i) := by
  unfold filtrationInclNat
  infer_instance

def filtrationGradeIso (n i : ℕ) (hi : i≤n) :
    ((E F G I).page (2+(n:ℤ)) (by omega)).X (i,n-i) ≅
      cokernel (filtrationInclNat F G I n i) := by
  let J := CE F G I
  have h : castPair (i,n-i) = ((i:ℤ),(n:ℤ)-(i:ℤ)) := Prod.ext rfl (by dsimp [castPair]; omega)
  have hh (t1 t2 : ℤ) (ht1 : t1≤-(i:ℤ)) (ht2 : t2≤-(i:ℤ)) (heq : t1=t2) :
      cokernel (filtrationInclusion J (n:ℤ) t1 (-(i:ℤ)) ht1 (by omega)) =
        cokernel (filtrationInclusion J (n:ℤ) t2 (-(i:ℤ)) ht2 (by omega)) := by subst t2; rfl
  exact eqToIso (congrArg ((Page J (2+(n:ℤ)) (by omega)).X) h) ≪≫
    stableAssociatedGradedIso J (n:ℤ) (i:ℤ) (2+(n:ℤ)) (by omega) (by omega) (by omega) ≪≫
      eqToIso (hh _ _ (by omega) (by omega) (by omega))

def filtrationProjNat (n i : ℕ) (hi : i≤n) :
    filtrationObjNat F G I n i ⟶ ((E F G I).page (2+(n:ℤ)) (by omega)).X (i,n-i) :=
  cokernel.π (filtrationInclNat F G I n i) ≫ (filtrationGradeIso F G I n i hi).inv

lemma filtrationZeroNat (n i : ℕ) (hi : i≤n) :
    filtrationInclNat F G I n i ≫ filtrationProjNat F G I n i hi=0 := by
  simp [filtrationProjNat,← assoc]

lemma filtrationShortExactNat (n i : ℕ) (hi : i≤n) :
    (ShortComplex.mk (filtrationInclNat F G I n i) (filtrationProjNat F G I n i hi)
      (filtrationZeroNat F G I n i hi)).ShortExact := by
  let u := filtrationInclNat F G I n i
  let h := filtrationGradeIso F G I n i hi
  let S := ShortComplex.mk u (cokernel.π u) (cokernel.condition u)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel u }
  let T := ShortComplex.mk (filtrationInclNat F G I n i) (filtrationProjNat F G I n i hi)
    (filtrationZeroNat F G I n i hi)
  let e : S ≅ T := ShortComplex.isoMk (Iso.refl _) (Iso.refl _) h.symm
    (by simp [S,T,u]) (by simp [filtrationProjNat,h,S,T,u])
  exact (ShortComplex.shortExact_iff_of_iso e).1 hS

/-- Every assumption of the previous degenerate-axes module is now
instantiated by the actual constructed spectral sequence, including
the chosen quotient morphisms and their actual short exactness. -/
def constructiveData : GrothendieckDegenerateAxes.GrothendieckData F G X where
  acyclic Y _ n := acyclic Y inferInstance n
  E := E F G I
  E2 := CESecondPageIso F G I
  convergence n :=
    { obj := filtrationObjNat F G I n
      start := (CEFiltrationTopIso F G I acyclic n).symm
      last := by
        have h := filtrationZero (CE F G I) n (-((n+1:ℕ):ℤ)) (by omega)
        exact h
      incl i _ := filtrationInclNat F G I n i
      proj := filtrationProjNat F G I n
      zero := filtrationZeroNat F G I n
      shortExact := filtrationShortExactNat F G I n }

/-- The prior actual exact-inner comparison now has constructed input,
not an assumed GrothendieckData witness. -/
def exactInnerComparison [PreservesFiniteColimits F] (n : ℕ) :
    ((F ⋙ G).rightDerived n).obj X ≅ (G.rightDerived n).obj (F.obj X) :=
  GrothendieckDegenerateAxes.exact_inner_comparison (constructiveData F G I acyclic) n

def exactOuterComparison [PreservesFiniteColimits G] (n : ℕ) :
    ((F ⋙ G).rightDerived n).obj X ≅ G.obj ((F.rightDerived n).obj X) :=
  GrothendieckDegenerateAxes.exact_outer_comparison_via_pages (constructiveData F G I acyclic) n


end Derived

section AugmentationKernel
open MathLibrary.HomologicalAlgebra.CartanEilenbergConstruction
variable {D : Type*} [Category D] [Abelian D]
  (K : CochainComplex D ℕ) (T : EndResolutions K)

abbrev ceDouble := bicomplex K T
abbrev ceAug := augmentation K T
abbrev ceV := (ceDouble K T).flip.d 0 1

lemma actualAugVerticalZero : ceAug K T ≫ ceV K T=0 := by
  ext q : 1
  exact augmentationVerticalZero K T q

abbrev augRowHomologyIso (q p : ℕ) :
    ((ceDouble K T).flip.X p).homology q ≅ (T.WR q).cocomplex.X p :=
  mappedHomologyIso K T (𝟭 D) q p

/-- The actual augmentation on horizontal cohomology is the prescribed
W-resolution augmentation, not merely an abstract isomorphism of objects. -/
lemma actualAugHomology (q : ℕ) :
    homologyMap (ceAug K T) q ≫ (augRowHomologyIso K T q 0).hom = (T.WR q).ι.f 0 := by
  apply (cancel_epi (K.homologyπ q)).mp
  rw [← assoc,homologyπ_naturality,assoc]
  change ((cyclesMap (ceAug K T) q) ≫
    ((mappedRow K T (𝟭 D) 0).homologyπ q ≫ (mappedHomologyIso K T (𝟭 D) q 0).hom)) =
      K.homologyπ q ≫ (T.WR q).ι.f 0
  rw [mappedHomologyIso_π]
  have hc : cyclesMap (ceAug K T) q ≫ (mappedCyclesIso K T (𝟭 D) q 0).hom =
      (ZR K T q).ι.f 0 := by
    apply (cancel_mono (zIn K T (𝟭 D) q 0)).mp
    rw [assoc,mappedCyclesIso_i]
    change cyclesMap (ceAug K T) q ≫ (row K T 0).iCycles q = _
    rw [cyclesMap_i]
    exact (ZtoJ_aug K T q).symm
  rw [← assoc,hc]
  exact ZtoW_aug K T q

lemma actualAugRowVerticalHomology (q : ℕ) :
    homologyMap (ceV K T) q ≫ (augRowHomologyIso K T q 1).hom =
      (augRowHomologyIso K T q 0).hom ≫ (T.WR q).cocomplex.d 0 1 :=
  vertical_homology K T (𝟭 D) q 0 1

lemma actualAugHVerticalZero (q : ℕ) :
    homologyMap (ceAug K T) q ≫ homologyMap (ceV K T) q=0 := by
  rw [← homologyMap_comp,actualAugVerticalZero,homologyMap_zero]

/-- The actual W-augmentation gives the genuine kernel of the actual
vertical differential on row homology, as required in Exercise 30.5. -/
def actualAugKernel (q : ℕ) :
    IsLimit (KernelFork.ofι (homologyMap (ceAug K T) q) (actualAugHVerticalZero K T q)) := by
  let a := homologyMap (ceAug K T) q
  let d := homologyMap (ceV K T) q
  let e0 := augRowHomologyIso K T q 0
  let e1 := augRowHomologyIso K T q 1
  let R := T.WR q
  have he0 : a ≫ e0.hom = R.ι.f 0 := actualAugHomology K T q
  have he1 : d ≫ e1.hom = e0.hom ≫ R.cocomplex.d 0 1 := actualAugRowVerticalHomology K T q
  haveI : Mono (a≫e0.hom) := by rw [he0]; exact Fork.IsLimit.mono R.isLimitKernelFork
  haveI : Mono a := mono_of_mono_fac (rfl : a ≫ e0.hom = a ≫ e0.hom)
  apply KernelFork.IsLimit.ofι' a (actualAugHVerticalZero K T q)
  intro Y k hk
  have hw : (k≫e0.hom)≫R.cocomplex.d 0 1=0 := by
    rw [assoc,← he1,← assoc,hk,zero_comp]
  obtain ⟨l,hl⟩ := KernelFork.IsLimit.lift' R.isLimitKernelFork (k≫e0.hom) hw
  refine ⟨l,?_⟩
  apply (cancel_mono e0.hom).mp
  rw [assoc,he0]
  exact hl

end AugmentationKernel

section EdgeInstantiation
open MathLibrary.HomologicalAlgebra.CartanEilenbergConstruction
open GrothendieckEdgeMap
universe u w
variable {R : Type u} [Ring R] {S : Type w} [Ring S]
  (G : ModuleCat.{u} R ⥤ ModuleCat.{w} S) [G.Additive] [PreservesFiniteLimits G]
  (K : CochainComplex (ModuleCat.{u} R) ℕ) (T : EndResolutions K)

/-- The exact kernel hypothesis in the prior edge-map module is now
instantiated from the constructed CE resolution. -/
def edgeKernelInput (n : ℕ) :
    IsLimit (KernelFork.ofι (homologyMap (augmentation K T) n)
      (GrothendieckEdgeMap.hAug_vertical (augmentation K T) (actualAugVerticalZero K T) n)) :=
  actualAugKernel K T n

/-- This still requires the specific augmentation-induced homology
isomorphism. The arbitrary derived-target isomorphism is not substituted
for that hypothesis. -/
def edgeWithActualKernel (n : ℕ)
    [IsIso (homologyMap (GrothendieckEdgeMap.augTotalG G (augmentation K T)
      (actualAugVerticalZero K T)) n)] :=
  GrothendieckEdgeMap.edge G (augmentation K T) (actualAugVerticalZero K T) n (edgeKernelInput K T n)

end EdgeInstantiation

end
end MathLibrary.HomologicalAlgebra.GrothendieckConstructiveIntegration
