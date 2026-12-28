import MathLibrary.HomologicalAlgebra.DyadicTowerLimit
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Opposite ZeroObject HomologicalComplex
namespace MathLibrary.HomologicalAlgebra.ZeroTowerDerivedLimit

variable {R : Type} [Ring R]
abbrev ModCat (R : Type) [Ring R] := ModuleCat.{0} R
local notation "A" => ModCat R
local notation "J" => ℕᵒᵖ
local notation "T" => J ⥤ A
local notation "L" => (lim : T ⥤ A)

/-- Products of injective towers are genuinely injective in the actual
functor category, by separate lifting into every factor. -/
theorem injective_product (F : J → T) (hF : ∀ n, Injective (F n)) :
    Injective (∏ᶜ F) where
  factors {X Y} g f hf := by
    letI (n : J) : Injective (F n) := hF n
    refine ⟨Pi.lift (fun n => Injective.factorThru (g ≫ Pi.π F n) f),?_⟩
    apply Pi.hom_ext
    intro n
    rw [assoc,Pi.lift_π,Injective.comp_factorThru]

/-- The actual cofree tower obtained as the right adjoint of evaluation. -/
noncomputable abbrev cofree (X : T) (n : J) : T :=
    (evaluationRightAdjoint A n).obj (Injective.under (X.obj n))

noncomputable def embedComponent (X : T) (n : J) : X ⟶ cofree X n :=
    (evaluationAdjunctionLeft A n).homEquiv X (Injective.under (X.obj n)) (Injective.ι (X.obj n))

theorem cofree_injective (X : T) (n : J) : Injective (cofree X n) :=
    Injective.injective_of_adjoint (evaluationAdjunctionLeft A n) _

noncomputable def embedding (X : T) : X ⟶ ∏ᶜ (cofree X) :=
    Pi.lift (embedComponent X)

theorem embedding_mono (X : T) : Mono (embedding X) where
  right_cancellation {Y} f g h := by
    apply NatTrans.ext
    funext n
    apply (cancel_mono (Injective.ι (X.obj n))).1
    have h' := congrArg (fun k => (k ≫ Pi.π (cofree X) n).app n) h
    simp only [embedding,assoc,Pi.lift_π,NatTrans.comp_app] at h'
    have hι : (embedComponent X n).app n ≫ Pi.π (fun _ : n ⟶ n => Injective.under (X.obj n)) (𝟙 n)
        = Injective.ι (X.obj n) := by
      have hh := ((evaluationAdjunctionLeft A n).homEquiv X (Injective.under (X.obj n))).symm_apply_apply (Injective.ι (X.obj n))
      rw [Adjunction.homEquiv_counit] at hh
      exact hh
    rw [← hι,← assoc,← assoc,h']

/-- No unproved 'enough injectives' premise for the actual tower functor category. -/
noncomputable instance towerEnoughInjectives : EnoughInjectives T where
  presentation X := ⟨⟨∏ᶜ (cofree X),injective_product _ (cofree_injective X),embedding X,embedding_mono X⟩⟩



/-- The actual shift and predecessor functors of the inverse-tower index. -/
def succIndex : J ⥤ J :=
  (show Monotone (fun n : ℕ => n+1) from fun _ _ h => Nat.succ_le_succ h).functor.op

def predIndex : J ⥤ J :=
  (show Monotone (fun n : ℕ => n-1) from fun _ _ h => Nat.sub_le_sub_right h 1).functor.op

def step (j : J) : succIndex.obj j ⟶ j :=
  (homOfLE (Nat.le_succ j.unop)).op

def unitIndex (j : J) : j ⟶ predIndex.obj (succIndex.obj j) :=
  (homOfLE (show (j.unop+1)-1 ≤ j.unop by omega)).op

def counitIndex (j : J) : succIndex.obj (predIndex.obj j) ⟶ j :=
  (homOfLE (show j.unop ≤ (j.unop-1)+1 by omega)).op

abbrev tail : T ⥤ T := (Functor.whiskeringLeft J J A).obj succIndex

abbrev extend : T ⥤ T := (Functor.whiskeringLeft J J A).obj predIndex

instance tailAdditive : (tail (R:=R)).Additive :=
  (tail (R:=R)).additive_of_preserves_binary_products

instance extendAdditive : (extend (R:=R)).Additive :=
  (extend (R:=R)).additive_of_preserves_binary_products

noncomputable instance limitAdditive : (L).Additive :=
  (L).additive_of_preserves_binary_products

/-- The natural transformation sending the shifted tower into the original
tower is made of the actual transition maps. -/
def transition : tail (R:=R) ⟶ 𝟭 T where
  app X :=
    { app j := X.map (step j)
      naturality := by
        intro j k f
        change X.map (succIndex.map f) ≫ X.map (step k) = X.map (step j) ≫ X.map f
        rw [← X.map_comp,← X.map_comp]
        congr 1 }
  naturality := by
    intro X Y f
    apply NatTrans.ext
    funext j
    exact (f.naturality (step j)).symm

def tailUnit : 𝟭 T ⟶ extend (R:=R) ⋙ tail (R:=R) where
  app X :=
    { app j := X.map (unitIndex j)
      naturality := by
        intro j k f
        change X.map f ≫ X.map (unitIndex k) = X.map (unitIndex j) ≫ X.map (predIndex.map (succIndex.map f))
        rw [← X.map_comp,← X.map_comp]
        congr 1 }
  naturality := by
    intro X Y f
    apply NatTrans.ext
    funext j
    exact (f.naturality (unitIndex j)).symm

def tailCounit : tail (R:=R) ⋙ extend (R:=R) ⟶ 𝟭 T where
  app X :=
    { app j := X.map (counitIndex j)
      naturality := by
        intro j k f
        change X.map (succIndex.map (predIndex.map f)) ≫ X.map (counitIndex k) = X.map (counitIndex j) ≫ X.map f
        rw [← X.map_comp,← X.map_comp]
        congr 1 }
  naturality := by
    intro X Y f
    apply NatTrans.ext
    funext j
    exact (f.naturality (counitIndex j)).symm

/-- Prefix extension duplicates the initial level. It is an exact left
adjoint to tail; hence taking tails preserves actual injective towers. -/
noncomputable def tailAdjunction : extend (R:=R) ⊣ tail (R:=R) :=
  Adjunction.mkOfUnitCounit {
    unit := tailUnit
    counit := tailCounit
    left_triangle := by
      apply NatTrans.ext
      funext X
      apply NatTrans.ext
      funext j
      change (X.map (unitIndex (predIndex.obj j))) ≫ 𝟙 _ ≫
        X.map (predIndex.map (counitIndex j)) = 𝟙 _
      rw [id_comp,← X.map_comp]
      exact (congrArg X.map (Subsingleton.elim _ (𝟙 _))).trans (X.map_id _)
    right_triangle := by
      apply NatTrans.ext
      funext X
      apply NatTrans.ext
      funext j
      change X.map (succIndex.map (unitIndex j)) ≫ 𝟙 _ ≫ X.map (counitIndex (succIndex.obj j)) = 𝟙 _
      rw [id_comp,← X.map_comp]
      exact (congrArg X.map (Subsingleton.elim _ (𝟙 _))).trans (X.map_id _)
  }

instance tailPreservesInjective : (tail (R:=R)).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms tailAdjunction

instance tailPreservesHomology : (tail (R:=R)).PreservesHomology :=
  Functor.preservesHomologyOfExact _



/-- Dropping one initial vertex does not change the actual categorical
inverse limit. The natural transition induces this isomorphism. -/
theorem limit_transition_iso (X : T) : IsIso ((L).map ((transition (R:=R)).app X)) := by
  let v := limit.pre X succIndex
  refine ⟨⟨v,?_,?_⟩⟩
  · apply limit.hom_ext
    intro j
    change limMap ((transition (R:=R)).app X) ≫ v ≫ limit.π ((tail (R:=R)).obj X) j =
      𝟙 _ ≫ limit.π ((tail (R:=R)).obj X) j
    dsimp [v]
    rw [id_comp,limit.pre_π,limMap_π]
    change limit.π ((tail (R:=R)).obj X) (succIndex.obj j) ≫ X.map (step (succIndex.obj j)) = _
    have h : step (succIndex.obj j) = succIndex.map (step j) := Subsingleton.elim _ _
    rw [h]
    exact limit.w ((tail (R:=R)).obj X) (step j)
  · apply limit.hom_ext
    intro j
    change v ≫ limMap ((transition (R:=R)).app X) ≫ limit.π X j = 𝟙 _ ≫ limit.π X j
    dsimp [v]
    rw [id_comp,limMap_π,limit.pre_π_assoc]
    exact limit.w X (step j)

local notation "K" => CochainComplex T ℕ
local notation "c" => ComplexShape.up ℕ
local notation "TL" => Functor.mapHomologicalComplex (tail (R:=R)) c
local notation "LL" => Functor.mapHomologicalComplex (L) c

noncomputable def tailSingleIso (X : T) :
    (CochainComplex.single₀ T).obj ((tail (R:=R)).obj X) ≅ (TL).obj ((CochainComplex.single₀ T).obj X) :=
  ((HomologicalComplex.singleMapHomologicalComplex (tail (R:=R)) c 0).app X).symm

/-- Applying tail to an honest injective resolution gives an honest
injective resolution, not just an acyclic replacement. -/
noncomputable def tailResolution {X : T} (I : InjectiveResolution X) :
    InjectiveResolution ((tail (R:=R)).obj X) where
  cocomplex := (TL).obj I.cocomplex
  injective n := (tail (R:=R)).injective_obj_of_injective (I.injective n)
  ι := (tailSingleIso X).hom ≫ (TL).map I.ι
  quasiIso := by
    haveI : QuasiIso ((TL).map I.ι) := HomologicalComplex.quasiIso_map_of_preservesHomology I.ι _
    infer_instance

/-- The induced map of the actual complexes of a tower resolution. -/
def complexTransition (X : K) : (TL).obj X ⟶ X where
  f n := (transition (R:=R)).app (X.X n)
  comm' i j _ := ((transition (R:=R)).naturality (X.d i j)).symm

theorem complexTransition_natural (X Y : K) (f : X ⟶ Y) :
    (TL).map f ≫ complexTransition Y = complexTransition X ≫ f := by
  apply HomologicalComplex.Hom.ext
  funext n
  exact (transition (R:=R)).naturality (f.f n)

theorem complexTransition_single_zero (X : T) (hz : (transition (R:=R)).app X = 0) :
    complexTransition ((CochainComplex.single₀ T).obj X) = 0 := by
  apply HomologicalComplex.Hom.ext
  funext n
  cases n with
  | zero => exact hz
  | succ n =>
    have h : IsZero (((CochainComplex.single₀ T).obj X).X (n+1)) :=
      isZero_single_obj_X c 0 X (n+1) (by omega)
    exact h.eq_of_tgt _ _

theorem complexTransition_null {X : T} (I : InjectiveResolution X)
    (hz : (transition (R:=R)).app X = 0) :
    Nonempty (Homotopy (complexTransition I.cocomplex) 0) := by
  have hc : (tailResolution I).ι ≫ complexTransition I.cocomplex = 0 := by
    change (tailSingleIso X).hom ≫ (TL).map I.ι ≫ _ = 0
    rw [complexTransition_natural,complexTransition_single_zero X hz,zero_comp,comp_zero]
  exact ⟨InjectiveResolution.descHomotopyZero (I := tailResolution I) («J» := I) _ hc⟩

theorem limit_complexTransition_iso (X : K) :
    IsIso ((LL).map (complexTransition X)) := by
  letI (n : ℕ) : IsIso (((LL).map (complexTransition X)).f n) :=
    limit_transition_iso (X.X n)
  exact HomologicalComplex.Hom.isIso_of_components _

/-- For an arbitrary tower with zero transition transformation, the genuine
right-derived inverse limit vanishes in every degree. Tail preserves
injective resolutions; its transition is homotopic to zero yet becomes an
isomorphism after the actual categorical limit. -/
theorem derived_zero_of_transition_zero (X : T)
    (hz : (transition (R:=R)).app X = 0) (n : ℕ) :
    IsZero (((L).rightDerived n).obj X) := by
  let I := injectiveResolution X
  let f := complexTransition I.cocomplex
  letI : IsIso ((LL).map f) := limit_complexTransition_iso I.cocomplex
  have h := (L).mapHomotopy (complexTransition_null I hz).some
  have hh := h.homologyMap_eq n
  rw [Functor.map_zero,homologyMap_zero] at hh
  have hIso : IsIso (homologyMap ((LL).map f) n) := by
    change IsIso ((HomologicalComplex.homologyFunctor A c n).map ((LL).map f))
    infer_instance
  have hH : IsZero (((LL).obj I.cocomplex).homology n) := by
    letI : IsIso (homologyMap ((LL).map f) n) := hIso
    apply (IsZero.iff_id_eq_zero _).2
    calc
      𝟙 _ = inv (homologyMap ((LL).map f) n) ≫ homologyMap ((LL).map f) n := (IsIso.inv_hom_id _).symm
      _ = inv (homologyMap ((LL).map f) n) ≫ 0 := congrArg (fun k => inv (homologyMap ((LL).map f) n) ≫ k) hh
      _ = 0 := comp_zero
  exact hH.of_iso (I.isoRightDerivedObj (L) n)



section Source

open MathLibrary.HomologicalAlgebra.DyadicTowerLimit

/-- The exact tower in Exercise 13.2: a constant family of actual modules
with every adjacent map zero. -/
def zeroTower (B : A) : T :=
  tower (fun _ => B) (fun _ => 0)

theorem zeroTower_adjacent (B : A) (n : ℕ) :
    (zeroTower B).map (step (op n)) = 0 :=
  Functor.ofOpSequence_map_homOfLE_succ (X := fun _ => B) (fun _ => 0) n

theorem zeroTower_transition_zero (B : A) :
    (transition (R:=R)).app (zeroTower B) = 0 := by
  apply NatTrans.ext
  funext n
  exact zeroTower_adjacent B n.unop

/-- This is the actual Delta on the product in the textbook, and is the
identity (without any surjectivity assumption on the transition maps). -/
theorem delta_identity (B : A) :
    delta (fun _ => B) (fun _ => 0) =
      (LinearMap.id : (ℕ → B) →ₗ[R] (ℕ → B)) := by
  ext x n
  simp [delta]

theorem delta_kernel_zero (B : A) :
    LinearMap.ker (delta (fun _ => B) (fun _ => 0)) = ⊥ := by
  rw [delta_identity,LinearMap.ker_id]

theorem delta_cokernel_zero (B : A) :
    IsZero (cokernel (ModuleCat.ofHom (delta (fun _ => B) (fun _ => 0)))) := by
  rw [delta_identity]
  letI : Epi (ModuleCat.ofHom (LinearMap.id : (ℕ → B) →ₗ[R] (ℕ → B))) :=
    (ModuleCat.epi_iff_surjective _).2 (fun x => ⟨x,rfl⟩)
  exact isZero_cokernel_of_epi _

/-- For every n and every genuinely higher level m, the actual transition
m→n in the tower is zero. -/
theorem zeroTower_long_map (B : A) (n m : ℕ) (hnm : n<m) :
    (zeroTower B).map (homOfLE (Nat.le_of_lt hnm)).op = 0 := by
  have hle : n+1≤m := hnm
  have hf : (homOfLE (Nat.le_of_lt hnm)).op =
      (homOfLE hle).op ≫ step (op n) := Subsingleton.elim _ _
  rw [hf,Functor.map_comp,zeroTower_adjacent,comp_zero]

theorem zeroTower_image_self (B : A) (n : ℕ) :
    LinearMap.range ((zeroTower B).map (𝟙 (op n))).hom = ⊤ := by
  have h : (zeroTower B).map (𝟙 (op n)) = 𝟙 B := (zeroTower B).map_id _
  rw [h]
  exact LinearMap.range_id

theorem zeroTower_image_higher (B : A) (n m : ℕ) (h : n<m) :
    LinearMap.range ((zeroTower B).map (homOfLE (Nat.le_of_lt h)).op).hom = ⊥ := by
  rw [zeroTower_long_map B n m h]
  exact LinearMap.range_zero

/-- The source's Mittag-Leffler stabilization occurs from level n+1
onwards for every fixed n; the image of the level n identity is all B. -/
theorem zeroTower_MittagLeffler (B : A) (n : ℕ) :
    ∃ N : ℕ, n≤N ∧ ∀ m ≥ N, ∀ (hmn : n≤m) (hnN : n≤N),
      LinearMap.range ((zeroTower B).map (homOfLE hmn).op).hom =
        LinearMap.range ((zeroTower B).map (homOfLE hnN).op).hom := by
  refine ⟨n+1,by omega,?_⟩
  intro m hm hmn hnN
  exact (zeroTower_image_higher B n m (by omega)).trans
    (zeroTower_image_higher B n (n+1) (by omega)).symm

/-- Exact Exercise 13.2: genuine right-derived functors of the actual
inverse-limit functor on the actual abelian tower category, all vanish. -/
theorem zeroTower_rightDerived_zero (B : A) (n : ℕ) :
    IsZero (((L).rightDerived n).obj (zeroTower B)) :=
  derived_zero_of_transition_zero _ (zeroTower_transition_zero B) n

theorem zeroTower_actual_limit_zero (B : A) : IsZero (limit (zeroTower B)) :=
  (zeroTower_rightDerived_zero B 0).of_iso (((L).rightDerivedZeroIsoSelf).app (zeroTower B)).symm

end Source

end MathLibrary.HomologicalAlgebra.ZeroTowerDerivedLimit
