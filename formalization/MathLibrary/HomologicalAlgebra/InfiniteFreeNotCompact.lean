import MathLibrary.HomologicalAlgebra.NilpotentShiftTelescope
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open HomologicalComplex ZeroObject
open scoped DirectSum

namespace MathLibrary.HomologicalAlgebra.InfiniteFreeNotCompact

universe u
variable (R : Type u) [CommRing R]

local notation "A" => NilpotentShiftTelescope.ModCat R
local notation "K" => CochainComplex A ℤ

noncomputable abbrev unitModule := ModuleCat.of R R
noncomputable abbrev freeModule := ModuleCat.of R (⨁ _ : ℕ, R)
noncomputable abbrev singleC := HomologicalComplex.single A (ComplexShape.up ℤ) 0
noncomputable abbrev layer (_ : ℕ) : K := (singleC R).obj (unitModule R)

noncomputable abbrev total : K := NilpotentShiftTelescope.sumComplex (layer R)

noncomputable abbrev inclusion (n : ℕ) : layer R n ⟶ total R :=
  NilpotentShiftTelescope.inclusion (layer R) n

noncomputable def layerZero (n : ℕ) : (layer R n).X 0 ≅ unitModule R :=
  singleObjXSelf _ _ _

theorem layerOutside (n : ℕ) (i : ℤ) (hi : i ≠ 0) :
    IsZero ((layer R n).X i) :=
  isZero_single_obj_X _ _ _ _ hi

theorem totalOutside (i : ℤ) (hi : i ≠ 0) : IsZero ((total R).X i) := by
  apply NilpotentShiftTelescope.coproductFunctor.map_isZero
  apply Functor.isZero
  intro n
  exact layerOutside R n.as i hi

/-- At zero the actual degreewise coproduct is the finite support free module. -/
noncomputable def totalZero : (total R).X 0 ≅ freeModule R :=
  NilpotentShiftTelescope.coproductFunctor.mapIso (Discrete.natIso (fun n => layerZero R n.as) :
    (NilpotentShiftTelescope.family (layer R)).X 0 ≅ Discrete.functor (fun _ : ℕ => unitModule R)) ≪≫
    ModuleCat.coprodIsoDirectSum (fun _ : ℕ => unitModule R)

theorem totalDifferentialZero (i j : ℤ) : (total R).d i j = 0 := by
  by_cases hi : i = 0
  · by_cases hj : j = 0
    · subst i j; exact (total R).shape 0 0 (by decide)
    · exact (totalOutside R j hj).eq_of_tgt _ _
  · exact (totalOutside R i hi).eq_of_src _ _

/-- The actual degreewise complex coproduct is isomorphic to the literal
degree-zero complex of the free module of countably infinite rank. -/
noncomputable def totalIsoSingle : total R ≅ (singleC R).obj (freeModule R) :=
  HomologicalComplex.Hom.isoOfComponents (fun i =>
    if hi : i = 0 then by
      subst i
      exact totalZero R ≪≫ (singleObjXSelf _ _ _).symm
    else (totalOutside R i hi).iso (isZero_single_obj_X _ _ _ _ hi))
      (by intro i j h; rw [totalDifferentialZero,single_obj_d,zero_comp,comp_zero])

theorem unitProjective : Projective (unitModule R) := by
  infer_instance

theorem freeProjective : Projective (freeModule R) := by
  change Projective (ModuleCat.of R (Π₀ _ : ℕ, R))
  infer_instance

theorem layerKProjective (n : ℕ) : (layer R n).IsKProjective := by
  letI (i : ℤ) : Projective ((layer R n).X i) := by
    by_cases hi : i = 0
    · subst i; exact Projective.of_iso (layerZero R n).symm (unitProjective R)
    · exact (layerOutside R n i hi).projective
  exact CochainComplex.isKProjective_of_projective _ 0

theorem totalKProjective : (total R).IsKProjective := by
  letI : (total R).IsStrictlyLE 0 := by
    rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    exact totalOutside R i (by omega)
  letI (i : ℤ) : Projective ((total R).X i) := by
    by_cases hi : i = 0
    · subst i; exact Projective.of_iso (totalZero R).symm (freeProjective R)
    · exact (totalOutside R i hi).projective
  exact CochainComplex.isKProjective_of_projective _ 0

section Homotopies

variable {R}

/-- Glue genuine component homotopies across the actual degreewise coproduct. -/
noncomputable def sumHomotopy (X : ℕ → K) {Y : K}
    {f g : NilpotentShiftTelescope.sumComplex X ⟶ Y}
    (h : ∀ n, Homotopy (NilpotentShiftTelescope.inclusion X n ≫ f)
      (NilpotentShiftTelescope.inclusion X n ≫ g)) :
    Homotopy f g where
  hom i j := colimit.desc ((NilpotentShiftTelescope.family X).X i)
    (Cofan.mk (Y.X j) (fun n => (h n).hom i j))
  zero i j hij := by
    apply colimit.hom_ext
    intro n
    rw [colimit.ι_desc,comp_zero]
    exact (h n.as).zero _ _ hij
  comm i := by
    apply colimit.hom_ext
    intro n
    change (NilpotentShiftTelescope.inclusion X n.as).f i ≫ f.f i =
      (NilpotentShiftTelescope.inclusion X n.as).f i ≫ (dNext i _ + prevD i _ + g.f i)
    rw [Preadditive.comp_add,Preadditive.comp_add]
    rw [← dNext_comp_left,← prevD_comp_left]
    have hh : (fun (a b : ℤ) => (NilpotentShiftTelescope.inclusion X n.as).f a ≫
        colimit.desc ((NilpotentShiftTelescope.family X).X a)
          (Cofan.mk (Y.X b) (fun k => (h k).hom a b))) = (h n.as).hom := by
      funext a b
      exact colimit.ι_desc _ _
    rw [hh]
    exact (h n.as).comm i

end Homotopies

attribute [local instance] HasDerivedCategory.standard
local notation "D" => DerivedCategory A
local notation "HK" => HomotopyCategory A (ComplexShape.up ℤ)
local notation "q" => HomotopyCategory.quotient A (ComplexShape.up ℤ)

noncomputable abbrev derivedLayer (n : ℕ) : D := DerivedCategory.Qh.obj ((q).obj (layer R n))
noncomputable abbrev derivedTotal : D := DerivedCategory.Qh.obj ((q).obj (total R))
noncomputable abbrev derivedInclusion (n : ℕ) : derivedLayer R n ⟶ derivedTotal R :=
  DerivedCategory.Qh.map ((q).map (inclusion R n))

/-- The actual derived object underlying the degreewise sum is exactly the
single complex of the infinite rank free module, up to derived isomorphism. -/
noncomputable def derivedTotalIsoSingle :
    derivedTotal R ≅ (DerivedCategory.singleFunctor A 0).obj (freeModule R) :=
  (DerivedCategory.quotientCompQhIso A).app (total R) ≪≫
    DerivedCategory.Q.mapIso (totalIsoSingle R) ≪≫
    ((DerivedCategory.singleFunctorIsoCompQ A 0).app (freeModule R)).symm

/-- All derived morphisms out of such a K-projective object have actual
chain-map representatives. -/
theorem representative (P L : K) [P.IsKProjective]
    (f : DerivedCategory.Qh.obj ((q).obj P) ⟶ DerivedCategory.Qh.obj ((q).obj L)) :
    ∃ g : P ⟶ L, DerivedCategory.Qh.map ((q).map g) = f := by
  obtain ⟨a,ha⟩ := (CochainComplex.IsKProjective.Qh_map_bijective P ((q).obj L)).2 f
  obtain ⟨b,hb⟩ := (q).map_surjective a
  exact ⟨b,by rw [hb,ha]⟩

/-- Chain maps from K-projective objects represent the same derived arrow
if and only if they are genuinely chain homotopic. -/
theorem derived_homotopic (P L : K) [P.IsKProjective]
    (f g : P ⟶ L) (h : DerivedCategory.Qh.map ((q).map f) = DerivedCategory.Qh.map ((q).map g)) :
    Nonempty (Homotopy f g) :=
  ⟨HomotopyCategory.homotopyOfEq f g
    ((CochainComplex.IsKProjective.Qh_map_bijective P ((q).obj L)).1 h)⟩

/-- The derived inclusions have the coproduct existence property. -/
theorem derivedDesc_exists (Y : D) (f : ∀ n, derivedLayer R n ⟶ Y) :
    ∃ t : derivedTotal R ⟶ Y, ∀ n, derivedInclusion R n ≫ t = f n := by
  let L : HK := DerivedCategory.Qh.objPreimage Y
  let e : DerivedCategory.Qh.obj L ≅ Y := DerivedCategory.Qh.objObjPreimageIso Y
  letI (n : ℕ) : (layer R n).IsKProjective := layerKProjective R n
  have h (n : ℕ) : ∃ g : layer R n ⟶ L.as,
      DerivedCategory.Qh.map ((q).map g) = f n ≫ e.inv := representative R _ _ _
  choose g hg using h
  refine ⟨DerivedCategory.Qh.map ((q).map (NilpotentShiftTelescope.sumDesc (layer R) g)) ≫ e.hom, ?_⟩
  intro n
  rw [← assoc,← Functor.map_comp,← Functor.map_comp,
    NilpotentShiftTelescope.inclusion_desc,hg,assoc,e.inv_hom_id,comp_id]

/-- The derived inclusions jointly determine a derived morphism, using
gluing of genuine chain homotopies rather than equality of representatives. -/
theorem derivedHom_ext (Y : D) (f g : derivedTotal R ⟶ Y)
    (h : ∀ n, derivedInclusion R n ≫ f = derivedInclusion R n ≫ g) : f = g := by
  let L : HK := DerivedCategory.Qh.objPreimage Y
  let e : DerivedCategory.Qh.obj L ≅ Y := DerivedCategory.Qh.objObjPreimageIso Y
  letI : (total R).IsKProjective := totalKProjective R
  letI (n : ℕ) : (layer R n).IsKProjective := layerKProjective R n
  obtain ⟨a,ha⟩ := representative R (total R) L.as (f ≫ e.inv)
  obtain ⟨b,hb⟩ := representative R (total R) L.as (g ≫ e.inv)
  have hh (n : ℕ) : Nonempty (Homotopy (inclusion R n ≫ a) (inclusion R n ≫ b)) := by
    apply derived_homotopic R _ _
    rw [Functor.map_comp,Functor.map_comp,Functor.map_comp,Functor.map_comp,ha,hb,← assoc,← assoc,h]
  let h' (n : ℕ) := (hh n).some
  have hq := HomotopyCategory.eq_of_homotopy a b (sumHomotopy (layer R) h')
  apply (cancel_mono e.inv).1
  rw [← ha,← hb,hq]

noncomputable def derivedCofan : Cofan (derivedLayer R) :=
  Cofan.mk (derivedTotal R) (derivedInclusion R)

/-- The true colimit witness in the actual derived category, not an
assumption that localization preserves arbitrary coproducts. -/
noncomputable def derivedIsColimit : IsColimit (derivedCofan R) :=
  mkCofanColimit _ (fun c => (derivedDesc_exists R c.pt c.inj).choose)
    (fun c n => (derivedDesc_exists R c.pt c.inj).choose_spec n)
    (fun c f h => derivedHom_ext R c.pt f _ (fun n =>
      (h n).trans ((derivedDesc_exists R c.pt c.inj).choose_spec n).symm))



noncomputable def projection (m : ℕ) : total R ⟶ layer R m :=
  NilpotentShiftTelescope.sumDesc (layer R) (fun n =>
    if n = m then 𝟙 (layer R m) else 0)

theorem inclusion_projection (n m : ℕ) :
    inclusion R n ≫ projection R m = (if n = m then 𝟙 (layer R m) else 0) :=
  NilpotentShiftTelescope.inclusion_desc (layer R) _ n

noncomputable def derivedProjection (m : ℕ) : derivedTotal R ⟶ derivedLayer R m :=
  DerivedCategory.Qh.map ((q).map (projection R m))

theorem derivedInclusion_projection (n m : ℕ) :
    derivedInclusion R n ≫ derivedProjection R m =
      (if n = m then 𝟙 (derivedLayer R m) else 0) := by
  change DerivedCategory.Qh.map ((q).map (inclusion R n)) ≫
    DerivedCategory.Qh.map ((q).map (projection R m)) = _
  rw [← Functor.map_comp,← Functor.map_comp,inclusion_projection]
  split_ifs <;> simp

/-- The natural finite-support Hom comparison for any countable cofan. -/
noncomputable def cofanComparison (P : D) {Y : ℕ → D} (c : Cofan Y) :
    (⨁ n, P ⟶ Y n) →+ (P ⟶ c.pt) :=
  DirectSum.toAddMonoid (fun n =>
    { toFun := fun f => f ≫ c.inj n
      map_zero' := by simp
      map_add' := fun f g => by rw [Preadditive.add_comp] })

/-- The genuinely finite support Hom direct sum and its natural map. -/
noncomputable abbrev comparison (P : D) :=
  cofanComparison R P (derivedCofan R)

theorem comparison_of (P : D) (n : ℕ) (f : P ⟶ derivedLayer R n) :
    comparison R P (DirectSum.of (fun j => P ⟶ derivedLayer R j) n f) =
      f ≫ derivedInclusion R n :=
  DirectSum.toAddMonoid_of _ _ _

theorem comparison_projection (P : D) (m : ℕ) (x : ⨁ n, P ⟶ derivedLayer R n) :
    comparison R P x ≫ derivedProjection R m = x m := by
  refine DirectSum.induction_on x ?_ ?_ ?_
  · rw [map_zero,zero_comp]
    rfl
  · intro n f
    rw [comparison_of,assoc,derivedInclusion_projection]
    by_cases hn : n = m
    · subst n; rw [if_pos rfl,comp_id,DirectSum.of_eq_same]
    · rw [if_neg hn,comp_zero,DirectSum.of_eq_of_ne _ _ _ (Ne.symm hn)]
  · intro x y hx hy
    rw [map_add,Preadditive.add_comp,hx,hy]
    rfl

noncomputable def derivedLayerIsoSingle (n : ℕ) :
    derivedLayer R n ≅ (DerivedCategory.singleFunctor A 0).obj (unitModule R) :=
  (DerivedCategory.quotientCompQhIso A).app (layer R n) ≪≫
    ((DerivedCategory.singleFunctorIsoCompQ A 0).app (unitModule R)).symm

theorem derivedLayer_id_ne_zero [Nontrivial R] (n : ℕ) :
    𝟙 (derivedLayer R n) ≠ 0 := by
  intro h
  have hzero := (IsZero.iff_id_eq_zero _).2 h
  have hzero' := hzero.of_iso (derivedLayerIsoSingle R n).symm
  have hz := (IsZero.iff_id_eq_zero _).1 hzero'
  have hunit : 𝟙 (unitModule R) = 0 := by
    apply (DerivedCategory.singleFunctor A 0).map_injective
    rw [CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_zero]
    exact hz
  have e := congrArg (fun f : unitModule R ⟶ unitModule R => f (1 : R)) hunit
  change (1 : R) = 0 at e
  exact one_ne_zero e

theorem derivedProjection_ne_zero [Nontrivial R] (n : ℕ) :
    derivedProjection R n ≠ 0 := by
  intro h
  have e := derivedInclusion_projection R n n
  rw [h,comp_zero,if_pos rfl] at e
  exact derivedLayer_id_ne_zero R n e.symm

/-- The actual identity has no preimage in the finite support Hom sum. -/
theorem identity_not_in_range [Nontrivial R] :
    𝟙 (derivedTotal R) ∉ Set.range (comparison R (derivedTotal R)) := by
  rintro ⟨x,hx⟩
  classical
  obtain ⟨n,hn⟩ := Finset.exists_notMem x.support
  have hx0 : x n = 0 := DFinsupp.notMem_support_iff.mp hn
  have hproj := comparison_projection R (derivedTotal R) n x
  rw [hx,id_comp,hx0] at hproj
  exact derivedProjection_ne_zero R n hproj

theorem comparison_not_surjective [Nontrivial R] :
    ¬ Function.Surjective (comparison R (derivedTotal R)) := by
  intro h
  exact identity_not_in_range R (h (𝟙 _))



/-- Even the countable instance of the standard compactness property fails. -/
def CountablyCompact (P : D) : Prop :=
  ∀ (Y : ℕ → D) (c : Cofan Y), IsColimit c → Function.Bijective (cofanComparison R P c)

theorem total_not_compact [Nontrivial R] : ¬ CountablyCompact R (derivedTotal R) := by
  intro h
  exact comparison_not_surjective R (h _ _ (derivedIsColimit R)).2

/-- Literal F = (⊕ₙ R)[0], not just the isomorphic degreewise sum model. -/
noncomputable abbrev literalF : D :=
  (DerivedCategory.singleFunctor A 0).obj (freeModule R)

theorem literalF_not_compact [Nontrivial R] : ¬ CountablyCompact R (literalF R) := by
  intro h
  have hs := (h _ _ (derivedIsColimit R)).2
  obtain ⟨x,hx⟩ := hs (derivedTotalIsoSingle R).inv
  classical
  obtain ⟨n,hn⟩ := Finset.exists_notMem x.support
  have hx0 : x n = 0 := DFinsupp.notMem_support_iff.mp hn
  have hproj := comparison_projection R (literalF R) n x
  rw [show comparison R (literalF R) x = (derivedTotalIsoSingle R).inv from hx, hx0] at hproj
  apply derivedProjection_ne_zero R n
  exact (cancel_epi (derivedTotalIsoSingle R).inv).1 (by simpa only [comp_zero] using hproj)

end MathLibrary.HomologicalAlgebra.InfiniteFreeNotCompact
