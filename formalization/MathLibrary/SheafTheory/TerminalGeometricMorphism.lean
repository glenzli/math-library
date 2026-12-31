import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Sheaves.Functors
import Mathlib.Topology.Sheaves.LocalPredicate
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-! # The geometric morphism to the one-point space -/

namespace MathLibrary.SheafTheory

open CategoryTheory CategoryTheory.Limits Opposite TopCat TopologicalSpace

universe u

noncomputable section

variable {X : TopCat.{u}}

/-- The sheaf of locally constant functions with values in a set.

Math Workspace anchor: h-23f551702ac55d54 -/
abbrev locallyConstantSectionSheaf (X : TopCat.{u}) (A : Type u) : X.Sheaf (Type u) :=
  TopCat.sheafToTop (TopCat.discrete.obj A)

private abbrev LocSections (A : Type u) (U : Opens X) :=
  (Opens.toTopCat X).obj U ⟶ TopCat.discrete.obj A

private abbrev GlobalSections (F : X.Sheaf (Type u)) := F.presheaf.obj (op ⊤)

private def toTop {U : Opens X} : U ⟶ (⊤ : Opens X) :=
  homOfLE (fun _ _ => trivial)

private def locConst {A : Type u} {U : Opens X} (a : A) : LocSections A U :=
  TopCat.const (Y := TopCat.discrete.obj A) a

/-- The functor sending a set to its locally constant sheaf on the space.

Math Workspace anchor: h-23f551702ac55d54 -/
def locallyConstantSectionSheafFunctor (X : TopCat.{u}) : Type u ⥤ X.Sheaf (Type u) where
  obj := locallyConstantSectionSheaf X
  map f := ⟨{
    app _ s := s ≫ TopCat.discrete.map f
    naturality := by
      intro U V i
      funext s
      apply TopCat.ext
      intro x
      rfl }⟩
  map_id A := by
    apply CategoryTheory.Sheaf.hom_ext
    ext U s
    rfl
  map_comp f g := by
    apply CategoryTheory.Sheaf.hom_ext
    ext U s
    rfl

/-- The global sections functor is evaluation at the full open set.

Math Workspace anchor: h-23f551702ac55d54 -/
abbrev terminalGlobalSections (X : TopCat.{u}) : X.Sheaf (Type u) ⥤ Type u :=
  (CategoryTheory.sheafSections (Opens.grothendieckTopology X) (Type u)).obj (op ⊤)

/-- Each fiber of a locally constant section is an open subset of the ambient space.

Math Workspace anchor: h-23f551702ac55d54 -/
def locallyConstantSectionFiber {A : Type u} {U : Opens X} (s : LocSections A U) (a : A) : Opens X :=
  ⟨Subtype.val '' {x : U | s x = a},
    U.isOpen.isOpenMap_subtype_val _
      (((IsLocallyConstant.iff_continuous s).mpr s.hom.continuous).isOpen_fiber a)⟩

private theorem memFiber {A : Type u} {U : Opens X} (s : LocSections A U) (a : A) {x : X} :
    x ∈ locallyConstantSectionFiber s a ↔ ∃ y : U, s y = a ∧ y.1 = x :=
  Iff.rfl

private def fiberInclusion {A : Type u} {U : Opens X} (s : LocSections A U) (a : A) :
    locallyConstantSectionFiber s a ⟶ U :=
  homOfLE (by
    intro _ h
    obtain ⟨x, _, rfl⟩ := (memFiber s a).mp h
    exact x.2)

private theorem fiberCover {A : Type u} {U : Opens X} (s : LocSections A U) :
    U ≤ iSup (locallyConstantSectionFiber s) := by
  intro x hx
  exact Opens.mem_iSup.mpr ⟨s ⟨x, hx⟩, (memFiber s _).mpr ⟨⟨x, hx⟩, rfl, rfl⟩⟩

private theorem differentFibers_disjoint {A : Type u} {U : Opens X} (s : LocSections A U)
    {a b : A} (hab : a ≠ b) :
    locallyConstantSectionFiber s a ⊓ locallyConstantSectionFiber s b = ⊥ := by
  ext x
  refine ⟨?_, False.elim⟩
  rintro ⟨ha, hb⟩
  obtain ⟨y, hy, hyx⟩ := (memFiber s a).mp ha
  obtain ⟨z, hz, hzx⟩ := (memFiber s b).mp hb
  have h : y = z := Subtype.ext (hyx.trans hzx.symm)
  exact hab (hy.symm.trans ((congrArg (fun w : U => s w) h).trans hz))

private theorem restrict_comp (F : X.Presheaf (Type u)) {U V W : Opens X}
    (i : W ⟶ V) (j : V ⟶ U) (s : F.obj (op U)) :
    F.map i.op (F.map j.op s) = F.map (i ≫ j).op s :=
  (congr_fun (F.map_comp j.op i.op) s).symm

private def fiberValue {A : Type u} {F : X.Sheaf (Type u)} (g : A → GlobalSections F)
    {U : Opens X} (s : LocSections A U) (a : A) :
    F.presheaf.obj (op (locallyConstantSectionFiber s a)) :=
  F.presheaf.map toTop.op (g a)

private theorem fiberValuesCompatible {A : Type u} {F : X.Sheaf (Type u)}
    (g : A → GlobalSections F) {U : Opens X} (s : LocSections A U) :
    F.presheaf.IsCompatible (locallyConstantSectionFiber s) (fiberValue g s) := by
  intro a b
  by_cases h : a = b
  · subst b
    rw [Subsingleton.elim (Opens.infLELeft (locallyConstantSectionFiber s a) (locallyConstantSectionFiber s a))
      (Opens.infLERight (locallyConstantSectionFiber s a) (locallyConstantSectionFiber s a))]
  · letI := (Types.isTerminalEquivUnique _) (F.isTerminalOfEqEmpty (differentFibers_disjoint s h))
    exact Subsingleton.elim _ _

private theorem existsFiberGluing {A : Type u} {F : X.Sheaf (Type u)}
    (g : A → GlobalSections F) {U : Opens X} (s : LocSections A U) :
    ∃ t : F.presheaf.obj (op U), ∀ a, F.presheaf.map (fiberInclusion s a).op t = fiberValue g s a :=
  (F.existsUnique_gluing' (locallyConstantSectionFiber s) U (fiberInclusion s)
    (fiberCover s) _ (fiberValuesCompatible g s)).exists

private def gluedSection {A : Type u} {F : X.Sheaf (Type u)}
    (g : A → GlobalSections F) {U : Opens X} (s : LocSections A U) :
    F.presheaf.obj (op U) :=
  (existsFiberGluing g s).choose

private theorem gluedSection_fiber {A : Type u} {F : X.Sheaf (Type u)}
    (g : A → GlobalSections F) {U : Opens X} (s : LocSections A U) (a : A) :
    F.presheaf.map (fiberInclusion s a).op (gluedSection g s) = fiberValue g s a :=
  (existsFiberGluing g s).choose_spec a

private theorem gluedSection_restrict {A : Type u} {F : X.Sheaf (Type u)} (g : A → GlobalSections F)
    {U V : Opens X} (i : V ⟶ U) (s : LocSections A U) :
    F.presheaf.map i.op (gluedSection g s) =
      gluedSection g ((locallyConstantSectionSheaf X A).presheaf.map i.op s) := by
  let sV := (locallyConstantSectionSheaf X A).presheaf.map i.op s
  apply F.eq_of_locally_eq' (locallyConstantSectionFiber sV) V (fiberInclusion sV) (fiberCover sV)
  intro a
  let j : locallyConstantSectionFiber sV a ⟶ locallyConstantSectionFiber s a :=
    homOfLE (by
      intro _ h
      obtain ⟨y, hy, rfl⟩ := (memFiber sV a).mp h
      exact (memFiber s a).mpr ⟨⟨y.1, i.le y.2⟩, hy, rfl⟩)
  calc
    F.presheaf.map (fiberInclusion sV a).op (F.presheaf.map i.op (gluedSection g s)) =
        F.presheaf.map (fiberInclusion sV a ≫ i).op (gluedSection g s) :=
      restrict_comp F.presheaf _ _ _
    _ = F.presheaf.map j.op (F.presheaf.map (fiberInclusion s a).op (gluedSection g s)) := by
      rw [restrict_comp, Subsingleton.elim (fiberInclusion sV a ≫ i) (j ≫ fiberInclusion s a)]
    _ = F.presheaf.map j.op (fiberValue g s a) := congrArg _ (gluedSection_fiber g s a)
    _ = fiberValue g sV a := by
      change F.presheaf.map j.op (F.presheaf.map toTop.op (g a)) = F.presheaf.map toTop.op (g a)
      rw [restrict_comp, Subsingleton.elim (j ≫ toTop) toTop]
    _ = F.presheaf.map (fiberInclusion sV a).op (gluedSection g sV) := (gluedSection_fiber g sV a).symm

/-- Send a map on labels to the sheaf morphism obtained by gluing along the open fibers.

Math Workspace anchor: h-23f551702ac55d54 -/
def locallyConstantHomOfGlobal {A : Type u} {F : X.Sheaf (Type u)} (g : A → GlobalSections F) :
    locallyConstantSectionSheaf X A ⟶ F :=
  ⟨{ app := fun _ s => gluedSection g s
     naturality := by
       intro U V i
       funext s
       exact (gluedSection_restrict g i.unop s).symm }⟩

/-- The constructed morphism restricts on each open fiber to the specified global section.

Math Workspace anchor: h-23f551702ac55d54 -/
theorem locallyConstantHomOfGlobal_onFiber {A : Type u} {F : X.Sheaf (Type u)}
    (g : A → GlobalSections F) {U : Opens X} (s : LocSections A U) (a : A) :
    F.presheaf.map (fiberInclusion s a).op ((locallyConstantHomOfGlobal g).hom.app (op U) s) =
      F.presheaf.map toTop.op (g a) :=
  gluedSection_fiber g s a

private theorem restrict_to_fiber_const {A : Type u} {U : Opens X} (s : LocSections A U) (a : A) :
    (locallyConstantSectionSheaf X A).presheaf.map (fiberInclusion s a).op s = locConst a := by
  apply TopCat.ext
  intro x
  obtain ⟨y, hy, hyx⟩ := (memFiber s a).mp x.2
  have e : (⟨x.1, (fiberInclusion s a).le x.2⟩ : U) = y := Subtype.ext hyx.symm
  exact (congrArg (fun t : U => s t) e).trans hy

private def evaluateOnConstants {A : Type u} {F : X.Sheaf (Type u)}
    (φ : locallyConstantSectionSheaf X A ⟶ F) (a : A) : GlobalSections F :=
  φ.hom.app (op ⊤) (locConst a)

private theorem evaluateOnConstants_fiber {A : Type u} {F : X.Sheaf (Type u)}
    (φ : locallyConstantSectionSheaf X A ⟶ F) {U : Opens X} (s : LocSections A U) (a : A) :
    F.presheaf.map (fiberInclusion s a).op (φ.hom.app (op U) s) =
      fiberValue (evaluateOnConstants φ) s a := by
  have h₁ := NatTrans.naturality_apply φ.hom (fiberInclusion s a).op s
  have h₂ := NatTrans.naturality_apply φ.hom (toTop (U := locallyConstantSectionFiber s a)).op (locConst a)
  exact h₁.symm.trans ((congrArg (φ.hom.app (op (locallyConstantSectionFiber s a)))
    (restrict_to_fiber_const s a)).trans h₂)

/-- A morphism from the locally constant sheaf is equivalent to a map into global sections.

Math Workspace anchor: h-23f551702ac55d54 -/
def locallyConstantGlobalHomEquiv (X : TopCat.{u}) (A : Type u) (F : X.Sheaf (Type u)) :
    (locallyConstantSectionSheaf X A ⟶ F) ≃ (A → GlobalSections F) where
  toFun := evaluateOnConstants
  invFun := locallyConstantHomOfGlobal
  left_inv φ := by
    apply CategoryTheory.Sheaf.hom_ext
    ext U s
    change gluedSection (evaluateOnConstants φ) s = φ.hom.app U s
    apply F.eq_of_locally_eq' (locallyConstantSectionFiber s) U.unop (fiberInclusion s) (fiberCover s)
    intro a
    exact (gluedSection_fiber _ s a).trans (evaluateOnConstants_fiber φ s a).symm
  right_inv g := by
    funext a
    let s : LocSections A (⊤ : Opens X) := locConst a
    change gluedSection g s = g a
    apply F.eq_of_locally_eq' (locallyConstantSectionFiber s) ⊤ (fiberInclusion s) (fiberCover s)
    intro b
    by_cases h : a = b
    · subst b
      exact gluedSection_fiber g s a
    · have hb : locallyConstantSectionFiber s b = ⊥ := by
        ext x
        refine ⟨?_, False.elim⟩
        intro hm
        obtain ⟨y, hy, _⟩ := (memFiber s b).mp hm
        exact h hy
      letI := (Types.isTerminalEquivUnique _) (F.isTerminalOfEqEmpty hb)
      exact Subsingleton.elim _ _

/-- The explicit natural hom equivalence gives the constant-sheaf and global-sections adjunction.

Math Workspace anchor: h-23f551702ac55d54 -/
def locallyConstantGlobalAdjunction (X : TopCat.{u}) :
    locallyConstantSectionSheafFunctor X ⊣ terminalGlobalSections X :=
  Adjunction.mkOfHomEquiv {
    homEquiv := locallyConstantGlobalHomEquiv X
    homEquiv_naturality_left_symm := by
      intro A' A F f g
      apply (locallyConstantGlobalHomEquiv X A' F).injective
      refine (Equiv.apply_symm_apply _ _).trans ?_
      funext a
      change g (f a) = locallyConstantGlobalHomEquiv X A F
        ((locallyConstantGlobalHomEquiv X A F).symm g) (f a)
      exact (congrFun ((locallyConstantGlobalHomEquiv X A F).apply_symm_apply g) (f a)).symm
    homEquiv_naturality_right := by
      intro A F G f g
      rfl }

/-- Evaluation at the unique point identifies the global sections of its `A`-valued sheaf with `A`.

Math Workspace anchor: h-23f551702ac55d54 -/
def pointLocallyConstantGlobalEquiv (A : Type u) :
    GlobalSections (locallyConstantSectionSheaf (TopCat.of PUnit.{u + 1}) A) ≃ A where
  toFun s := (show LocSections A ⊤ from s) ⟨PUnit.unit, trivial⟩
  invFun := locConst
  left_inv s := by
    apply TopCat.ext
    intro x
    have hx : (⟨PUnit.unit, trivial⟩ : (⊤ : Opens (TopCat.of PUnit.{u + 1}))) = x :=
      Subtype.ext (Subsingleton.elim PUnit.unit x.1)
    exact congrArg (fun y => (show LocSections A ⊤ from s) y) hx
  right_inv _ := rfl

/-- The unique map from a space to a point.

Math Workspace anchor: h-23f551702ac55d54 -/
def mapToSheafPoint (X : TopCat.{u}) : X ⟶ TopCat.of PUnit.{u + 1} :=
  TopCat.const PUnit.unit

/-- Direct image along the terminal map, evaluated on the point, is global sections.

Math Workspace anchor: h-23f551702ac55d54 -/
def terminalPushforwardSectionsIso (X : TopCat.{u}) :
    TopCat.Sheaf.pushforward (Type u) (mapToSheafPoint X) ⋙
      terminalGlobalSections (TopCat.of PUnit.{u + 1}) ≅ terminalGlobalSections X :=
  Iso.refl _

/-- The actual inverse-image functor along the terminal map sends a point sheaf to its locally constant sheaf.

Math Workspace anchor: h-23f551702ac55d54 -/
def terminalPullbackLocallyConstantIso (X : TopCat.{u}) :
    locallyConstantSectionSheafFunctor (TopCat.of PUnit.{u + 1}) ⋙
      TopCat.Sheaf.pullback (Type u) (mapToSheafPoint X) ≅ locallyConstantSectionSheafFunctor X :=
  (((locallyConstantGlobalAdjunction (TopCat.of PUnit.{u + 1})).comp
    (TopCat.Sheaf.pullbackPushforwardAdjunction (Type u) (mapToSheafPoint X))).ofNatIsoRight
    (terminalPushforwardSectionsIso X)).leftAdjointUniq (locallyConstantGlobalAdjunction X)

end

end MathLibrary.SheafTheory
