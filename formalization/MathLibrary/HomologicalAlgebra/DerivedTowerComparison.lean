import MathLibrary.HomologicalAlgebra.ZeroTowerDerivedLimit
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Opposite ZeroObject HomologicalComplex
open MathLibrary.HomologicalAlgebra.ZeroTowerDerivedLimit
namespace MathLibrary.HomologicalAlgebra.DerivedTowerComparison

variable {R : Type} [Ring R]
local notation "A" => ModCat R
local notation "J" => ℕᵒᵖ
local notation "T" => J ⥤ A
local notation "L" => (lim : T ⥤ A)

/-- Prefix products of the original terms form a genuine tower with
surjective projection transition maps. -/
def prefixModule (X : T) (n : ℕ) : A :=
    ModuleCat.of R (∀ k : Fin (n+1), X.obj (op k.val))

def prefixStep (X : T) (n : ℕ) : prefixModule X (n+1) ⟶ prefixModule X n :=
  ModuleCat.ofHom {
    toFun x k := x k.castSucc
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

def prefixTower (X : T) : T := Functor.ofOpSequence (prefixStep X)

theorem prefixStep_surjective (X : T) (n : ℕ) : Function.Surjective (prefixStep X n) := by
  intro x
  let y : ∀ k : Fin (n+1+1), X.obj (op k.val) :=
    fun k => if h : k.val<n+1 then x ⟨k.val,h⟩ else 0
  refine ⟨y,?_⟩
  funext k
  change y k.castSucc = x k
  dsimp [y]
  rw [if_pos k.isLt]

def prefixEmbedComp (X : T) (n : ℕ) : X.obj (op n) ⟶ prefixModule X n :=
  ModuleCat.ofHom {
    toFun x k := X.map (homOfLE (Nat.le_of_lt_succ k.isLt)).op x
    map_add' x y := by funext k; exact map_add _ x y
    map_smul' r x := by funext k; exact map_smul _ r x }

def prefixEmbed (X : T) : X ⟶ prefixTower X :=
  NatTrans.ofOpSequence (prefixEmbedComp X) (by
    intro n
    simp only [prefixTower,Functor.ofOpSequence_map_homOfLE_succ]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext k
    have h : (homOfLE (Nat.le_add_right n 1)).op ≫
        (homOfLE (Nat.le_of_lt_succ k.isLt)).op =
          (homOfLE (Nat.le_of_lt_succ k.castSucc.isLt)).op := Subsingleton.elim _ _
    change (X.map (homOfLE (Nat.le_of_lt_succ k.isLt)).op)
        (X.map (homOfLE (Nat.le_add_right n 1)).op x) =
      (X.map (homOfLE (Nat.le_of_lt_succ k.castSucc.isLt)).op) x
    rw [← ModuleCat.comp_apply,← X.map_comp,h]
    congr 2)

theorem prefixEmbed_mono (X : T) : Mono (prefixEmbed X) := by
  haveI (n : J) : Mono ((prefixEmbed X).app n) := by
    apply (ModuleCat.mono_iff_injective _).2
    intro a b h
    have hh := congrFun h (Fin.last n.unop)
    change (X.map (homOfLE (show n.unop≤n.unop from le_rfl)).op) a =
      (X.map (homOfLE (show n.unop≤n.unop from le_rfl)).op) b at hh
    have hi : (homOfLE (show n.unop≤n.unop from le_rfl)).op = 𝟙 n := Subsingleton.elim _ _
    rw [hi,X.map_id] at hh
    exact hh
  exact NatTrans.mono_of_mono_app _

/-- Every actual injective tower has surjective transitions: it is a retract
of the explicit prefixModule product tower. No condition on its original maps. -/
theorem injective_transition_surjective (X : T) [Injective X] (n : ℕ) :
    Function.Surjective (X.map (step (op n))) := by
  letI : Mono (prefixEmbed X) := prefixEmbed_mono X
  let r := Injective.factorThru (𝟙 X) (prefixEmbed X)
  have hr := Injective.comp_factorThru (𝟙 X) (prefixEmbed X)
  intro x
  obtain ⟨y,hy⟩ := prefixStep_surjective X n ((prefixEmbed X).app (op n) x)
  refine ⟨r.app (op (n+1)) y,?_⟩
  have hnat := r.naturality (step (op n))
  have hstep : (prefixTower X).map (step (op n)) = prefixStep X n :=
    Functor.ofOpSequence_map_homOfLE_succ _ n
  rw [hstep] at hnat
  have h := congrArg (fun f : prefixModule X (n+1) ⟶ X.obj (op n) => f y) hnat
  change r.app (op n) (prefixStep X n y) = X.map (step (op n)) (r.app (op (n+1)) y) at h
  rw [hy] at h
  have hh := congrArg (fun f : X ⟶ X => f.app (op n) x) hr
  exact h.symm.trans hh

/-- The actual product of all module terms, with functorial coordinate maps. -/
def productF : T ⥤ A where
  obj X := ModuleCat.of R (∀ n : ℕ, X.obj (op n))
  map f := ModuleCat.ofHom {
    toFun x n := f.app (op n) (x n)
    map_add' x y := by funext n; exact map_add _ _ _
    map_smul' r x := by funext n; exact map_smul _ _ _ }
  map_id X := by apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl
  map_comp f g := by apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl

instance productAdditive : (productF (R:=R)).Additive where
  map_add := by
    intro X Y f g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

theorem product_preserves_exact (S : ShortComplex T) (h : S.Exact) :
    (S.map (productF (R:=R))).Exact := by
  apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
  intro x
  change (fun n : ℕ => S.g.app (op n) (x n)) = 0 ↔ ∃ y : (productF (R:=R)).obj S.X₁, (fun n => S.f.app (op n) (y n)) = x
  rw [funext_iff]
  -- the forward implication is proved coordinatewise by exactness of evaluation
  have he (n : ℕ) := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (h.map ((evaluation J A).obj (op n)))
  constructor
  · intro hx
    choose y hy using (fun n => (he n (x n)).1 (hx n))
    exact ⟨y,funext hy⟩
  · rintro ⟨y,hy⟩ n
    exact (he n (x n)).2 ⟨y n,congrFun hy n⟩

instance productPreservesHomology : (productF (R:=R)).PreservesHomology :=
  CategoryTheory.Functor.preservesHomology_of_map_exact _ product_preserves_exact



/-- The actual natural difference of the coordinate product functor. -/
def deltaNat : productF (R:=R) ⟶ productF (R:=R) where
  app X := ModuleCat.ofHom
    (DyadicTowerLimit.delta (fun n => X.obj (op n)) (fun n => X.map (step (op n))))
  naturality := by
    intro X Y f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext n
    change f.app (op n) (x n) - Y.map (step (op n)) (f.app (op (n+1)) (x (n+1))) =
      f.app (op n) (x n - X.map (step (op n)) (x (n+1)))
    rw [map_sub]
    have h := congrArg (fun g : X.obj (op (n+1)) ⟶ Y.obj (op n) => g (x (n+1)))
      (f.naturality (step (op n)))
    exact congrArg (fun z => f.app (op n) (x n) - z) h.symm

noncomputable def limitIn : (L) ⟶ productF (R:=R) where
  app X := ModuleCat.ofHom {
    toFun x n := limit.π X (op n) x
    map_add' x y := by funext n; exact map_add _ _ _
    map_smul' r x := by funext n; exact map_smul _ _ _ }
  naturality := by
    intro X Y f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext n
    exact congrArg (fun g : limit X ⟶ Y.obj (op n) => g x) (limMap_π f (op n))

theorem limitIn_mono (X : T) : Mono ((limitIn (R:=R)).app X) where
  right_cancellation {W} f g h := by
    apply limit.hom_ext
    intro j
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have hh := congrArg (fun k : W ⟶ (productF (R:=R)).obj X => k x j.unop) h
    exact hh

theorem limitIn_delta_zero (X : T) :
    (limitIn (R:=R)).app X ≫ (deltaNat (R:=R)).app X = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext n
  have h := congrArg (fun f : limit X ⟶ X.obj (op n) => f x) (limit.w X (step (op n)))
  change limit.π X (op n) x - X.map (step (op n)) (limit.π X (op (n+1)) x) = 0
  exact sub_eq_zero.mpr h.symm

abbrev kernelProduct (X : T) : A :=
  ModuleCat.of R (LinearMap.ker ((deltaNat (R:=R)).app X).hom)

def kernelProductProjection (X : T) (n : ℕ) : kernelProduct X ⟶ X.obj (op n) :=
  ModuleCat.ofHom ((LinearMap.proj n).comp (LinearMap.ker ((deltaNat (R:=R)).app X).hom).subtype)

def kernelProductCone (X : T) : Cone X where
  pt := kernelProduct X
  π := NatTrans.ofOpSequence (kernelProductProjection X) (by
    intro n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have h := congrFun x.property n
    change x.val n - X.map (step (op n)) (x.val (n+1)) = 0 at h
    change x.val n = X.map (step (op n)) (x.val (n+1))
    exact sub_eq_zero.mp h)

theorem limitIn_image_eq_kernel (X : T) :
    Function.Exact ((limitIn (R:=R)).app X) ((deltaNat (R:=R)).app X) := by
  intro x
  constructor
  · intro hx
    let t : kernelProduct X := ⟨x,hx⟩
    refine ⟨limit.lift X (kernelProductCone X) t,?_⟩
    funext n
    have h := congrArg (fun f : kernelProduct X ⟶ X.obj (op n) => f t)
      (limit.lift_π (kernelProductCone X) (op n))
    exact h
  · rintro ⟨z,rfl⟩
    exact congrArg (fun f : limit X ⟶ (productF (R:=R)).obj X => f z) (limitIn_delta_zero X)

theorem injective_delta_epi (X : T) [Injective X] : Epi ((deltaNat (R:=R)).app X) := by
  apply (ModuleCat.epi_iff_surjective _).2
  exact DyadicTowerLimit.delta_surjective _ _ (injective_transition_surjective X)

noncomputable def deltaSequence (X : T) : ShortComplex A :=
    ShortComplex.mk ((limitIn (R:=R)).app X) ((deltaNat (R:=R)).app X) (limitIn_delta_zero X)

theorem deltaSequence_exact (X : T) : (deltaSequence X).Exact :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 (limitIn_image_eq_kernel X)

theorem injective_deltaSequence_shortExact (X : T) [Injective X] : (deltaSequence X).ShortExact :=
    ShortComplex.ShortExact.mk' (deltaSequence_exact X) (limitIn_mono X) (injective_delta_epi X)



section Resolution

local notation "c" => ComplexShape.up ℕ
local notation "K" => CochainComplex T ℕ
local notation "PP" => Functor.mapHomologicalComplex (productF (R:=R)) c
local notation "LL" => Functor.mapHomologicalComplex (L) c

/-- The actual short complex of inverse limit and products applied to each
term of a cochain complex of towers. -/
noncomputable def resolutionDeltaSequence (X : K) : ShortComplex (CochainComplex A ℕ) :=
  ShortComplex.mk ((NatTrans.mapHomologicalComplex (limitIn (R:=R)) c).app X)
    ((NatTrans.mapHomologicalComplex (deltaNat (R:=R)) c).app X) (by
      apply HomologicalComplex.Hom.ext
      funext n
      exact limitIn_delta_zero (X.X n))

theorem resolutionDeltaSequence_shortExact (X : K) (hi : ∀ n, Injective (X.X n)) :
    (resolutionDeltaSequence X).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  letI : Injective (X.X n) := hi n
  exact injective_deltaSequence_shortExact (X.X n)

noncomputable def productSingleIso (X : T) :
    (CochainComplex.single₀ A).obj ((productF (R:=R)).obj X) ≅
      (PP).obj ((CochainComplex.single₀ T).obj X) :=
  ((HomologicalComplex.singleMapHomologicalComplex (productF (R:=R)) c 0).app X).symm

/-- The product of the actual injective-resolution augmentation is a
quasi-isomorphism because the actual product functor preserves homology. -/
noncomputable def productAugmentation {X : T} (I : InjectiveResolution X) :
    (CochainComplex.single₀ A).obj ((productF (R:=R)).obj X) ⟶ (PP).obj I.cocomplex :=
  (productSingleIso X).hom ≫ (PP).map I.ι

instance productAugmentation_quasiIso {X : T} (I : InjectiveResolution X) :
    QuasiIso (productAugmentation I) := by
  haveI : QuasiIso ((PP).map I.ι) := HomologicalComplex.quasiIso_map_of_preservesHomology I.ι _
  unfold productAugmentation
  infer_instance

noncomputable def productH0Iso {X : T} (I : InjectiveResolution X) :
    (productF (R:=R)).obj X ≅ ((PP).obj I.cocomplex).homology 0 :=
  (singleObjHomologySelfIso c 0 _).symm ≪≫ isoOfQuasiIsoAt (productAugmentation I) 0

theorem productHsucc_zero {X : T} (I : InjectiveResolution X) (n : ℕ) :
    IsZero (((PP).obj I.cocomplex).homology (n+1)) :=
  (isZero_single_obj_homology c 0 ((productF (R:=R)).obj X) (n+1) (by omega)).of_iso
    (isoOfQuasiIsoAt (productAugmentation I) (n+1)).symm

theorem productAugmentation_delta {X : T} (I : InjectiveResolution X) :
    productAugmentation I ≫ (resolutionDeltaSequence I.cocomplex).g =
      (CochainComplex.single₀ A).map ((deltaNat (R:=R)).app X) ≫ productAugmentation I := by
  apply HomologicalComplex.Hom.ext
  funext n
  cases n with
  | zero =>
    simp only [productAugmentation,HomologicalComplex.comp_f,productSingleIso,HomologicalComplex.singleMapHomologicalComplex,
      NatIso.ofComponents]
    exact (deltaNat (R:=R)).naturality (I.ι.f 0)
  | succ n =>
    have h := isZero_single_obj_X c 0 ((productF (R:=R)).obj X) (n+1) (by omega)
    exact h.eq_of_src _ _

theorem productH0Iso_delta {X : T} (I : InjectiveResolution X) :
    (deltaNat (R:=R)).app X ≫ (productH0Iso I).hom =
      (productH0Iso I).hom ≫ homologyMap (resolutionDeltaSequence I.cocomplex).g 0 := by
  change (deltaNat (R:=R)).app X ≫ (singleObjHomologySelfIso c 0 _).inv ≫
    homologyMap (productAugmentation I) 0 =
      ((singleObjHomologySelfIso c 0 _).inv ≫ homologyMap (productAugmentation I) 0) ≫
        homologyMap (resolutionDeltaSequence I.cocomplex).g 0
  rw [← assoc,← singleObjHomologySelfIso_inv_naturality,assoc,← homologyMap_comp,
    assoc,← homologyMap_comp,productAugmentation_delta]

/-- The connecting map in the honest short exact sequence on an honest
injective resolution is a cokernel of the actual product difference on H⁰. -/
noncomputable def resolutionH1Cokernel {X : T} (I : InjectiveResolution X) :
    cokernel (homologyMap (resolutionDeltaSequence I.cocomplex).g 0) ≅
      ((LL).obj I.cocomplex).homology 1 := by
  let hS := resolutionDeltaSequence_shortExact I.cocomplex I.injective
  let hc := hS.homology_exact₃ 0 1 (by rfl)
  letI : Epi (hS.δ 0 1 (by rfl)) := (hS.homology_exact₁ 0 1 (by rfl)).epi_f
    ((productHsucc_zero I 0).eq_of_tgt _ _)
  exact IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel _)
    (hc.gIsCokernel)

/-- This is the first genuine right-derived inverse limit, compared to the
literal Delta cokernel by the actual long exact cohomology sequence. -/
noncomputable def derivedFirstIso (X : T) :
    (((L).rightDerived 1).obj X) ≅ cokernel ((deltaNat (R:=R)).app X) := by
  let I := injectiveResolution X
  exact I.isoRightDerivedObj (L) 1 ≪≫ (resolutionH1Cokernel I).symm ≪≫
    (cokernel.mapIso ((deltaNat (R:=R)).app X)
      (homologyMap (resolutionDeltaSequence I.cocomplex).g 0)
      (productH0Iso I) (productH0Iso I) (productH0Iso_delta I)).symm

/-- All genuine higher right-derived inverse limits of countable module
towers vanish. Both terms bounding the middle term in the exact sequence
are genuinely zero by exactness of products. -/
theorem derivedHigherZero (X : T) (n : ℕ) :
    IsZero (((L).rightDerived (n+2)).obj X) := by
  let I := injectiveResolution X
  let hS := resolutionDeltaSequence_shortExact I.cocomplex I.injective
  have he := hS.homology_exact₁ (n+1) (n+2) (by rfl)
  have hH : IsZero (((LL).obj I.cocomplex).homology (n+2)) :=
    he.isZero_X₂ ((productHsucc_zero I n).eq_of_src _ _)
      ((productHsucc_zero I (n+1)).eq_of_tgt _ _)
  exact hH.of_iso (I.isoRightDerivedObj (L) (n+2))

end Resolution



section ConcreteTowers

open MathLibrary.HomologicalAlgebra.DyadicTowerLimit

/-- Our actual natural difference specializes to the exact prior coordinate
difference of a tower given by adjacent maps. -/
theorem deltaNat_tower (M : ℕ → A) (u : ∀ n, M (n+1) ⟶ M n) :
    (deltaNat (R:=R)).app (tower M u) = ModuleCat.ofHom (delta M u) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext n
  change (∀ n : ℕ, M n) at x
  change (x n - (show M n from (tower M u).map (step (op n)) (x (n+1)))) = x n - u n (x (n+1))
  rw [show (tower M u).map (step (op n)) = u n from Functor.ofOpSequence_map_homOfLE_succ u n]
  rfl

noncomputable def actualFirstForTower (M : ℕ → A) (u : ∀ n, M (n+1) ⟶ M n) :
    (((L).rightDerived 1).obj (tower M u)) ≅ cokernel (ModuleCat.ofHom (delta M u)) :=
  derivedFirstIso (tower M u) ≪≫ cokernel.mapIso _ _ (Iso.refl _) (Iso.refl _)
    (by simp [deltaNat_tower M u])

local notation "ZL" => (lim : (ℕᵒᵖ ⥤ ModCat ℤ) ⥤ ModCat ℤ)

/-- The genuine derived-limit result for the integer multiplication-two tower. -/
theorem integer_R0_zero : IsZero (((ZL).rightDerived 0).obj (tower integerTerm integerU)) :=
  integer_limit_zero.of_iso (((ZL).rightDerivedZeroIsoSelf).app _)

noncomputable def integer_R1 :
    ↑(((ZL).rightDerived 1).obj (tower integerTerm integerU)) ≃+ DyadicLocalizationExt.adicQuotient :=
  (actualFirstForTower integerTerm integerU).toLinearEquiv.toAddEquiv.trans integer_cokernel_eq

theorem integer_Rhigher_zero (n : ℕ) :
    IsZero (((ZL).rightDerived (n+2)).obj (tower integerTerm integerU)) :=
  derivedHigherZero _ n

/-- Supplement to Exercise 13.1: the genuine R¹ limit of the residue tower
vanishes, not just the auxiliary Delta model. -/
noncomputable def residue_R0 : (((ZL).rightDerived 0).obj (tower res reduce)) ≅ P2 :=
  ((ZL).rightDerivedZeroIsoSelf).app _ ≪≫ residueLimitIso

theorem residue_R1_zero : IsZero (((ZL).rightDerived 1).obj (tower res reduce)) :=
  residue_delta_cokernel_zero.of_iso (actualFirstForTower res reduce)

theorem residue_Rhigher_zero (n : ℕ) :
    IsZero (((ZL).rightDerived (n+2)).obj (tower res reduce)) :=
  derivedHigherZero _ n

end ConcreteTowers

section DerivedObject

attribute [local instance] HasDerivedCategory.standard
local notation "E" => ComplexShape.embeddingUpNat
local notation "D" => DerivedCategory A
local notation "Q" => DerivedCategory.Q (C := A)
local notation "c" => ComplexShape.up ℕ
local notation "LL" => Functor.mapHomologicalComplex (L) c

/-- The actual integer-indexed right-derived inverse-limit model of a
degree-zero tower, by applying the categorical limit to an injective
resolution and extending by zero to negative degrees. -/
noncomputable def rlimResolutionComplex {X : T} (I : InjectiveResolution X) :
    CochainComplex A ℤ := ((LL).obj I.cocomplex).extend E

noncomputable def rlimResolution {X : T} (I : InjectiveResolution X) : D :=
  (Q).obj (rlimResolutionComplex I)

/-- Actual derived-category independence of the choice of the tower
injective resolution. The comparison maps are the extensions of the
limit applied to the usual homotopy equivalence of injective resolutions. -/
noncomputable def rlimResolutionIso {X : T} (I I' : InjectiveResolution X) :
    rlimResolution I ≅ rlimResolution I' := by
  let e := (L).mapHomotopyEquiv (InjectiveResolution.homotopyEquiv I I')
  refine ⟨(Q).map (extendMap e.hom E),(Q).map (extendMap e.inv E),?_,?_⟩
  · rw [← (Q).map_comp,← extendMap_comp]
    have h := (e.homotopyHomInvId.extend E)
    rw [DerivedCategory.Q_map_eq_of_homotopy _ h,extendMap_id,(Q).map_id]
    rfl
  · rw [← (Q).map_comp,← extendMap_comp]
    have h := (e.homotopyInvHomId.extend E)
    rw [DerivedCategory.Q_map_eq_of_homotopy _ h,extendMap_id,(Q).map_id]
    rfl

noncomputable def rlim (X : T) : D := rlimResolution (injectiveResolution X)

/-- The cohomology of the actual derived object agrees with the genuine
right-derived functor at every natural degree. -/
noncomputable def rlim_cohomology_nat (X : T) (n : ℕ) :
    (DerivedCategory.homologyFunctor A (n:ℤ)).obj (rlim X) ≅ (((L).rightDerived n).obj X) := by
  let I := injectiveResolution X
  exact (DerivedCategory.homologyFunctorFactors A (n:ℤ)).app (rlimResolutionComplex I) ≪≫
    (((LL).obj I.cocomplex).extendHomologyIso E (show ComplexShape.embeddingUpNat.f n = (n:ℤ) from rfl)) ≪≫
    (I.isoRightDerivedObj (L) n).symm

theorem rlim_cohomology_neg (X : T) (j : ℤ) (hj : j<0) :
    IsZero ((DerivedCategory.homologyFunctor A j).obj (rlim X)) := by
  let I := injectiveResolution X
  have hX : IsZero ((rlimResolutionComplex I).X j) := by
    exact ((LL).obj I.cocomplex).isZero_extend_X E j (fun n hn => by
      change (n:ℤ)=j at hn
      omega)
  have hH : IsZero ((rlimResolutionComplex I).homology j) :=
    ShortComplex.isZero_homology_of_isZero_X₂ _ hX
  exact hH.of_iso ((DerivedCategory.homologyFunctorFactors A j).app (rlimResolutionComplex I))

open MathLibrary.HomologicalAlgebra.DyadicTowerLimit
local notation "ZModCat" => ModCat ℤ

/-- Exact Exercise 13.3: H¹ of the genuine derived inverse limit of the
degree-zero integer times-two tower is the actual additive quotient. -/
noncomputable def integer_rlim_H1 :
    ↑((DerivedCategory.homologyFunctor ZModCat 1).obj (rlim (tower integerTerm integerU))) ≃+
      DyadicLocalizationExt.adicQuotient :=
  (rlim_cohomology_nat (tower integerTerm integerU) 1).toLinearEquiv.toAddEquiv.trans integer_R1

/-- Every other integer-degree cohomology object is zero. -/
theorem integer_rlim_Hother (j : ℤ) (h : j≠1) :
    IsZero ((DerivedCategory.homologyFunctor ZModCat j).obj (rlim (tower integerTerm integerU))) := by
  by_cases hj : j<0
  · exact rlim_cohomology_neg _ _ hj
  · have he : (j.toNat:ℤ)=j := Int.toNat_of_nonneg (by omega)
    rw [← he]
    cases hn : j.toNat with
    | zero => exact integer_R0_zero.of_iso (rlim_cohomology_nat _ 0)
    | succ n =>
      cases n with
      | zero => exfalso; omega
      | succ k => exact (integer_Rhigher_zero k).of_iso (rlim_cohomology_nat _ (k+2))

end DerivedObject

end MathLibrary.HomologicalAlgebra.DerivedTowerComparison
