import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.Topology.Sheaves.SheafCondition.Sites
import Mathlib.CategoryTheory.Functor.Const

/-! # Restriction families and unique gluing for presheaves of types -/

namespace MathLibrary.SheafTheory

open CategoryTheory Opposite TopCat TopologicalSpace

universe u v w

variable {X : TopCat.{u}} {ι : Type w}

/-- Restrict a section on the union to the members of the cover.

Math Workspace anchor: h-5770698b103f4c11 -/
noncomputable def coverRestrictions (F : X.Presheaf (Type v)) (U : ι → Opens X)
    (s : F.obj (op (iSup U))) (i : ι) : F.obj (op (U i)) :=
  F.map (Opens.leSupr U i).op s

/-- Restrictions of a single section give an element of the set-theoretic equalizer.

Math Workspace anchor: h-5770698b103f4c11 -/
noncomputable def restrictionToMatching (F : X.Presheaf (Type v)) (U : ι → Opens X)
    (s : F.obj (op (iSup U))) : {sf : ∀ i, F.obj (op (U i)) // F.IsCompatible U sf} :=
  ⟨coverRestrictions F U s, fun i j => by
    change F.map (Opens.infLELeft (U i) (U j)).op (F.map (Opens.leSupr U i).op s) =
      F.map (Opens.infLERight (U i) (U j)).op (F.map (Opens.leSupr U j).op s)
    have h : Opens.infLELeft (U i) (U j) ≫ Opens.leSupr U i =
        Opens.infLERight (U i) (U j) ≫ Opens.leSupr U j := Subsingleton.elim _ _
    rw [← FunctorToTypes.map_comp_apply, ← FunctorToTypes.map_comp_apply, ← op_comp, ← op_comp, h]⟩

/-- The fiber over a matching family is the type of its gluings.

Math Workspace anchor: h-5770698b103f4c11 -/
theorem restrictionToMatching_eq_iff (F : X.Presheaf (Type v)) (U : ι → Opens X)
    {sf : {sf : ∀ i, F.obj (op (U i)) // F.IsCompatible U sf}}
    (s : F.obj (op (iSup U))) :
    restrictionToMatching F U s = sf ↔ F.IsGluing U sf.1 s := by
  constructor
  · intro h i
    exact congrArg (fun f => f.1 i) h
  · intro h
    exact Subtype.ext (funext h)

/-- A presheaf of types is a sheaf precisely when restriction is bijective onto matching
families for each cover.

Math Workspace anchor: h-5770698b103f4c11 -/
theorem isSheaf_iff_restrictionToMatching_bijective (F : X.Presheaf (Type v)) :
    F.IsSheaf ↔ ∀ ⦃ι : Type u⦄ (U : ι → Opens X),
      Function.Bijective (restrictionToMatching F U) := by
  rw [F.isSheaf_iff_isSheafUniqueGluing_types]
  constructor
  · intro h ι U
    apply (Function.bijective_iff_existsUnique _).mpr
    intro sf
    exact (existsUnique_congr fun s => restrictionToMatching_eq_iff F U s).mpr
      (h U sf.1 sf.2)
  · intro h ι U sf hs
    exact (existsUnique_congr fun s => restrictionToMatching_eq_iff F U s).mp
      ((Function.bijective_iff_existsUnique _).mp (h U) ⟨sf, hs⟩)

/-- Separation for the topology of opens is equivalent to injectivity of the restriction
map on each indexed open cover.

Math Workspace anchor: h-5770698b103f4c11 -/
theorem isSeparated_iff_coverRestrictions_injective (F : X.Presheaf (Type v)) :
    Presieve.IsSeparated (Opens.grothendieckTopology X) F ↔
      ∀ ⦃ι : Type u⦄ (U : ι → Opens X), Function.Injective (coverRestrictions F U) := by
  constructor
  · intro h ι U s t hst
    have hsep := h (Sieve.generate (Presheaf.presieveOfCovering U))
      (Presheaf.presieveOfCovering.mem_grothendieckTopology U)
    refine ((Presieve.isSeparatedFor_iff_generate).mpr hsep).ext ?_
    rintro V f ⟨i, rfl⟩
    rw [Subsingleton.elim f (Opens.leSupr U i)]
    exact congrFun hst i
  · intro h W S hS sf s t hs ht
    let U := Presheaf.coveringOfPresieve W (S : Presieve W)
    have hu : iSup U = W := by
      apply Presheaf.coveringOfPresieve.iSup_eq_of_mem_grothendieck
      simpa using hS
    let f : iSup U ⟶ W := eqToHom hu
    letI : IsIso (F.map f.op) := by dsimp [f]; infer_instance
    apply ((CategoryTheory.isIso_iff_bijective (F.map f.op)).mp inferInstance).1
    apply h U
    funext i
    change F.map (Opens.leSupr U i).op (F.map f.op s) =
      F.map (Opens.leSupr U i).op (F.map f.op t)
    have heq : Opens.leSupr U i ≫ f = i.2.1 := Subsingleton.elim _ _
    rw [← FunctorToTypes.map_comp_apply, ← FunctorToTypes.map_comp_apply, ← op_comp, heq]
    exact (hs i.2.1 i.2.2).trans (ht i.2.1 i.2.2).symm

/-- The empty open has at most one section in a separated presheaf of types.

Math Workspace anchor: h-3fbed2e052fde902 -/
theorem subsingleton_empty_of_isSeparated {F : X.Presheaf (Type v)}
    (h : Presieve.IsSeparated (Opens.grothendieckTopology X) F) :
    Subsingleton (F.obj (op (⊥ : Opens X))) := by
  let U : PEmpty.{u + 1} → Opens X := isEmptyElim
  have hinj := (isSeparated_iff_coverRestrictions_injective F).mp h U
  have hs : Subsingleton (F.obj (op (iSup U))) :=
    ⟨fun s t => hinj (funext fun i => isEmptyElim i)⟩
  simpa only [iSup_of_empty] using hs

/-- Exercise 1.2. On any nonempty union, compatible sections of the ordinary constant
presheaf have one common value, which is their unique gluing.

Math Workspace anchor: h-5501ff3b24d04b80 -/
theorem ordinaryConstant_uniqueGluing {A : Type v} (U : ι → Opens X) (hne : iSup U ≠ ⊥)
    (sf : ι → A)
    (hs : TopCat.Presheaf.IsCompatible ((Functor.const (Opens X)ᵒᵖ).obj A) U sf) :
    ∃! s : A, TopCat.Presheaf.IsGluing ((Functor.const (Opens X)ᵒᵖ).obj A) U sf s := by
  classical
  have hι : Nonempty ι := by
    by_contra hempty
    haveI : IsEmpty ι := not_nonempty_iff.mp hempty
    exact hne (iSup_of_empty U)
  obtain ⟨i⟩ := hι
  exact ⟨sf i, fun j => hs i j, fun s hg => hg i⟩

/-- Exercise 1.2. Both Boolean values and only those values glue the empty matching family
in the ordinary constant presheaf.

Math Workspace anchor: h-5501ff3b24d04b80 -/
theorem boolConstant_empty_gluings (X : TopCat.{u}) :
    {a : Bool | TopCat.Presheaf.IsGluing ((Functor.const (Opens X)ᵒᵖ).obj Bool)
      (fun i : PEmpty.{u + 1} => isEmptyElim i) (fun i => isEmptyElim i) a} =
      ({false, true} : Set Bool) := by
  ext a
  cases a <;> simp [TopCat.Presheaf.IsGluing]

/-- Exercise 1.4. Sections of the product are pairs, with componentwise restriction.

Math Workspace anchor: h-a4790f0438d46441 -/
def pointwiseProduct (F G : X.Presheaf (Type v)) : X.Presheaf (Type v) where
  obj U := F.obj U × G.obj U
  map f p := (F.map f p.1, G.map f p.2)
  map_id U := by
    funext p
    exact Prod.ext (FunctorToTypes.map_id_apply F p.1) (FunctorToTypes.map_id_apply G p.2)
  map_comp f g := by
    funext p
    exact Prod.ext (FunctorToTypes.map_comp_apply F f g p.1)
      (FunctorToTypes.map_comp_apply G f g p.2)

/-- Exercise 1.4. The first pointwise projection is a presheaf morphism.

Math Workspace anchor: h-a4790f0438d46441 -/
def pointwiseProductFst (F G : X.Presheaf (Type v)) : pointwiseProduct F G ⟶ F where
  app _ := Prod.fst
  naturality _ _ _ := rfl

/-- Exercise 1.4. The second pointwise projection is a presheaf morphism.

Math Workspace anchor: h-a4790f0438d46441 -/
def pointwiseProductSnd (F G : X.Presheaf (Type v)) : pointwiseProduct F G ⟶ G where
  app _ := Prod.snd
  naturality _ _ _ := rfl

/-- Exercise 1.4. Products of two sheaves glue componentwise, also for the empty cover.

Math Workspace anchor: h-a4790f0438d46441 -/
theorem pointwiseProduct_isSheaf {F G : X.Presheaf (Type v)}
    (hF : F.IsSheaf) (hG : G.IsSheaf) : (pointwiseProduct F G).IsSheaf := by
  apply Presheaf.isSheaf_of_isSheafUniqueGluing_types
  intro ι U sf hs
  obtain ⟨s, hsg, hsu⟩ := hF.isSheafUniqueGluing_types
    (fun i => (sf i).1) (fun i j => congrArg Prod.fst (hs i j))
  obtain ⟨t, htg, htu⟩ := hG.isSheafUniqueGluing_types
    (fun i => (sf i).2) (fun i j => congrArg Prod.snd (hs i j))
  refine ⟨(s, t), fun i => Prod.ext (hsg i) (htg i), ?_⟩
  intro p hp
  exact Prod.ext (hsu p.1 (fun i => congrArg Prod.fst (hp i)))
    (htu p.2 (fun i => congrArg Prod.snd (hp i)))

end MathLibrary.SheafTheory
