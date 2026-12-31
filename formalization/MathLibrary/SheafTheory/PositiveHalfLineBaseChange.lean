import MathLibrary.SheafTheory.PositiveHalfLineImages
import MathLibrary.SheafTheory.TerminalGeometricMorphism
import MathLibrary.SheafTheory.PullbackStalks
import Mathlib.Topology.Category.TopCat.Limits.Pullbacks

/-! # Base change of the positive-half-line inclusion along a point -/

namespace MathLibrary.SheafTheory

open CategoryTheory CategoryTheory.Limits Opposite TopCat TopologicalSpace

noncomputable section

private abbrev Direct {X Y : TopCat} (f : X ⟶ Y) := TopCat.Sheaf.pushforward (Type) f
private abbrev Inverse {X Y : TopCat} (f : X ⟶ Y) := TopCat.Sheaf.pullback (Type) f
private abbrev imageAdj {X Y : TopCat} (f : X ⟶ Y) :=
  TopCat.Sheaf.pullbackPushforwardAdjunction (Type) f

private def directMapIso {X Y : TopCat} {a b : X ⟶ Y} (e : a = b) : Direct a ≅ Direct b :=
  eqToIso (congrArg Direct e)

private theorem directMapIso_inv_app_top {X Y : TopCat} {a b : X ⟶ Y}
    (e : a = b) (F : X.Sheaf (Type)) :
    ((directMapIso e).inv.app F).1.app (op (⊤ : Opens Y)) = id := by
  subst b
  rfl

section Square

variable {X X' Y Y' : TopCat}
  {f : X ⟶ Y} {g : X' ⟶ Y'} {h : Y' ⟶ Y} {k : X' ⟶ X}

private def directSquareIso (e : g ≫ h = k ≫ f) :
    Direct g ⋙ Direct h ≅ Direct k ⋙ Direct f :=
  directMapIso e

private def inverseSquareIso (e : g ≫ h = k ≫ f) :
    Inverse h ⋙ Inverse g ≅ Inverse f ⋙ Inverse k :=
  (((imageAdj h).comp (imageAdj g)).ofNatIsoRight (directSquareIso e)).leftAdjointUniq
    ((imageAdj f).comp (imageAdj k))

private def comparison (e : g ≫ h = k ≫ f) (F : X.Sheaf (Type)) :
    (Inverse h).obj ((Direct f).obj F) ⟶ (Direct g).obj ((Inverse k).obj F) :=
  ((imageAdj g).homEquiv _ _)
    ((inverseSquareIso e).hom.app _ ≫ (Inverse k).map ((imageAdj f).counit.app F))

-- Transposing the comparison across the horizontal adjunction gives the original
-- direct-image square applied to the horizontal unit.
private theorem comparison_unit (e : g ≫ h = k ≫ f) (F : X.Sheaf (Type)) :
    (imageAdj h).unit.app ((Direct f).obj F) ≫ (Direct h).map (comparison e F) =
      (Direct f).map ((imageAdj k).unit.app F) ≫
        (directSquareIso e).inv.app ((Inverse k).obj F) := by
  let a := (imageAdj h).comp (imageAdj g)
  let b := (imageAdj f).comp (imageAdj k)
  let d := directSquareIso e
  let u := (inverseSquareIso e).hom.app ((Direct f).obj F)
  let v := (Inverse k).map ((imageAdj f).counit.app F)
  have h₁ : b.homEquiv _ _ v = (Direct f).map ((imageAdj k).unit.app F) := by
    rw [Adjunction.comp_homEquiv]
    change (imageAdj f).homEquiv _ _ ((imageAdj k).homEquiv _ _ v) = _
    have hunit : (imageAdj k).homEquiv _ _ v =
        (imageAdj f).counit.app F ≫ (imageAdj k).unit.app F := by
      simpa only [v, Category.comp_id, Adjunction.homEquiv_id] using
        (imageAdj k).homEquiv_naturality_left ((imageAdj f).counit.app F)
          (𝟙 ((Inverse k).obj F))
    apply (congrArg ((imageAdj f).homEquiv ((Direct f).obj F)
      ((Direct k).obj ((Inverse k).obj F))) hunit).trans
    have hε : (imageAdj f).homEquiv _ _ ((imageAdj f).counit.app F) = 𝟙 ((Direct f).obj F) :=
      (congrArg ((imageAdj f).homEquiv _ _) ((imageAdj f).homEquiv_symm_id F)).symm.trans
        (Equiv.apply_symm_apply _ _)
    exact ((imageAdj f).homEquiv_naturality_right ((imageAdj f).counit.app F)
      ((imageAdj k).unit.app F)).trans (by rw [hε]; exact Category.id_comp _)
  have h₂ : (a.ofNatIsoRight d).homEquiv _ _ (u ≫ v) = b.homEquiv _ _ v := by
    rw [Adjunction.homEquiv_naturality_right]
    change (a.ofNatIsoRight d).homEquiv _ _ ((Adjunction.leftAdjointUniq
      (a.ofNatIsoRight d) b).hom.app _) ≫ (Direct k ⋙ Direct f).map v = _
    rw [Adjunction.homEquiv_leftAdjointUniq_hom_app, Adjunction.homEquiv_unit]
    rfl
  calc
    _ = a.homEquiv _ _ (u ≫ v) := by
      rw [Adjunction.comp_homEquiv]
      exact (Adjunction.homEquiv_unit _ _ _ _).symm
    _ = (a.ofNatIsoRight d).homEquiv _ _ (u ≫ v) ≫ d.inv.app _ := by
      rw [Adjunction.homEquiv_ofNatIsoRight_apply, Category.assoc, d.hom_inv_id_app,
        Category.comp_id]
    _ = _ := by rw [h₂, h₁]; rfl

private theorem comparison_on_global (e : g ≫ h = k ≫ f) (F : X.Sheaf (Type))
    (s : ((Direct f).obj F).presheaf.obj (op (⊤ : Opens Y))) :
    (comparison e F).1.app (op (⊤ : Opens Y'))
      (((imageAdj h).unit.app ((Direct f).obj F)).1.app (op (⊤ : Opens Y)) s) =
      ((imageAdj k).unit.app F).1.app (op (⊤ : Opens X)) s := by
  have hu := congrArg (fun t => t.1.app (op (⊤ : Opens Y)) s) (comparison_unit e F)
  change _ = ((directMapIso e).inv.app ((Inverse k).obj F)).1.app
    (op (⊤ : Opens Y)) (((imageAdj k).unit.app F).1.app (op (⊤ : Opens X)) s) at hu
  rw [directMapIso_inv_app_top] at hu
  exact hu

end Square

-- Compare the abstract inverse image unit with the unit of its presheaf construction
-- followed by sheafification.
private theorem pullbackUnit_fac {X Y : TopCat} (f : X ⟶ Y) (F : Y.Sheaf Type) :
    ((imageAdj f).unit.app F).1 ≫ (Presheaf.pushforward (Type) f).map
      (((TopCat.Sheaf.pullbackIso (Type) f).hom.app F).1) =
      (Presheaf.pullbackPushforwardAdjunction (Type) f).unit.app F.presheaf ≫
        (Presheaf.pushforward (Type) f).map (toSheafify (Opens.grothendieckTopology X)
          ((Presheaf.pullback (Type) f).obj F.presheaf)) := by
  let J := Opens.grothendieckTopology Y
  let K := Opens.grothendieckTopology X
  let O := Opens.map f
  let adj := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous O (Type) J K
  have he := congrArg (fun t => t.1)
    (Adjunction.unit_leftAdjointUniq_hom_app (imageAdj f) adj F)
  refine he.trans ?_
  change (sheafToPresheaf J (Type)).map (adj.unit.app F) = _
  unfold adj Functor.sheafPullbackConstruction.sheafAdjunctionContinuous
  simp only [Adjunction.map_restrictFullyFaithful_unit_app, Iso.refl_hom, NatTrans.id_app,
    Adjunction.comp_unit_app]
  rfl

private theorem open_eq_top_of_mem {X : TopCat} [Subsingleton X] {U : Opens X} {x : X}
    (hx : x ∈ U) : U = ⊤ := by
  ext z
  exact ⟨fun _ => trivial, fun _ => (Subsingleton.elim x z) ▸ hx⟩

private def globalGermEquiv {X : TopCat} [Subsingleton X] (F : X.Presheaf (Type)) (x : X) :
    F.obj (op (⊤ : Opens X)) ≃ F.stalk x :=
  Equiv.ofBijective (F.germ ⊤ x (by trivial)) ⟨by
    intro s t h
    obtain ⟨W, hx, i, j, he⟩ := F.germ_eq x (by trivial) (by trivial) s t h
    obtain rfl : W = ⊤ := open_eq_top_of_mem hx
    have hi : i = 𝟙 _ := Subsingleton.elim _ _
    have hj : j = 𝟙 _ := Subsingleton.elim _ _
    simpa [hi, hj] using he, by
    intro t
    obtain ⟨W, hx, s, rfl⟩ := F.germ_exist x t
    obtain rfl : W = ⊤ := open_eq_top_of_mem hx
    exact ⟨s, rfl⟩⟩

private def pullbackGlobalEquiv {X Y : TopCat} [Subsingleton X] (f : X ⟶ Y)
    (F : Y.Sheaf Type) (x : X) :
    ((Inverse f).obj F).presheaf.obj (op (⊤ : Opens X)) ≃ F.presheaf.stalk (f x) :=
  let P := (Presheaf.pullback (Type) f).obj F.presheaf
  let Q : X.Presheaf (Type) := sheafify (Opens.grothendieckTopology X) P
  let iso := (TopCat.Sheaf.pullbackIso (Type) f).app F
  let underlying := (TopCat.Sheaf.forget (Type) X).mapIso iso
  let comparison := (underlying.app (op (⊤ : Opens X))).toEquiv
  let sheafification := ((sheafificationStalkNatIso (Type) x).app P).toEquiv
  let stalk := (Presheaf.stalkPullbackIso (Type) f F.presheaf x).toEquiv
  comparison.trans ((globalGermEquiv Q x).trans (sheafification.symm.trans stalk.symm))

private theorem pullbackGlobalEquiv_unit {X Y : TopCat} [Subsingleton X] (f : X ⟶ Y)
    (F : Y.Sheaf Type) (x : X) (s : F.presheaf.obj (op (⊤ : Opens Y))) :
    pullbackGlobalEquiv f F x (((imageAdj f).unit.app F).1.app (op (⊤ : Opens Y)) s) =
      F.presheaf.germ ⊤ (f x) (by trivial) s := by
  let P := (Presheaf.pullback (Type) f).obj F.presheaf
  let Q : X.Presheaf Type := sheafify (Opens.grothendieckTopology X) P
  let η : P ⟶ Q := toSheafify (Opens.grothendieckTopology X) P
  let i := ((TopCat.Sheaf.pullbackIso (Type) f).hom.app F).1
  let a := (Presheaf.stalkPullbackIso (Type) f F.presheaf x).toEquiv
  let b := ((sheafificationStalkNatIso (Type) x).app P).toEquiv
  let t := ((imageAdj f).unit.app F).1.app (op (⊤ : Opens Y)) s
  let u := ((Presheaf.pullbackPushforwardAdjunction (Type) f).unit.app F.presheaf).app
    (op (⊤ : Opens Y)) s
  change a.symm (b.symm (Q.germ ⊤ x (by trivial) (i.app (op (⊤ : Opens X)) t))) =
    F.presheaf.germ ⊤ (f x) (by trivial) s
  have ht : i.app (op (⊤ : Opens X)) t = η.app (op (⊤ : Opens X)) u :=
    congrArg (fun l => l.app (op (⊤ : Opens Y)) s) (pullbackUnit_fac f F)
  have hs : a (F.presheaf.germ ⊤ (f x) (by trivial) s) = P.germ ⊤ x (by trivial) u :=
    congrFun (Presheaf.germ_stalkPullbackHom (Type) f F.presheaf x ⊤ (by trivial)) s
  have hη : b (P.germ ⊤ x (by trivial) u) = Q.germ ⊤ x (by trivial) (η.app (op ⊤) u) :=
    Presheaf.stalkFunctor_map_germ_apply _ x (by trivial) η u
  rw [ht, ← hη, ← hs, b.symm_apply_apply, a.symm_apply_apply]

private abbrev RealLine := TopCat.of ℝ
private abbrev PositiveLine := (Opens.toTopCat RealLine).obj positiveHalfLine
private abbrev Point := TopCat.of PUnit.{1}
private abbrev inclusion : PositiveLine ⟶ RealLine := positiveHalfLine.inclusion'
private abbrev atPoint (y : ℝ) : Point ⟶ RealLine := TopCat.const y
private abbrev PositivePart (U : Opens RealLine) := (Opens.map inclusion).obj U

private abbrev PositiveLocallyConstant (A : Type) := locallyConstantSectionSheaf PositiveLine A
private abbrev HalfLineDirect (A : Type) := (Direct inclusion).obj (PositiveLocallyConstant A)
private abbrev HalfLineSections (A : Type) (U : Opens RealLine) :=
  (Opens.toTopCat PositiveLine).obj (PositivePart U) ⟶ TopCat.discrete.obj A

private def halfLineConstant (A : Type) (U : Opens RealLine) (a : A) :
    (HalfLineDirect A).presheaf.obj (op U) :=
  TopCat.const (Y := TopCat.discrete.obj A) a

private theorem positivePart_nonempty {y : ℝ} (hy : 0 ≤ y) {U : Opens RealLine}
    (hU : y ∈ U) : Nonempty (PositivePart U) := by
  obtain ⟨l, r, ⟨hl, hr⟩, hsub⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (U.isOpen.mem_nhds hU)
  obtain ⟨t, hyt, htr⟩ := exists_between hr
  exact ⟨⟨⟨t, hy.trans_lt hyt⟩, hsub ⟨hl.trans hyt, htr⟩⟩⟩

private def realInterval (l r : ℝ) : Opens RealLine := ⟨Set.Ioo l r, isOpen_Ioo⟩

private theorem positivePart_interval_preconnected (l r : ℝ) :
    PreconnectedSpace (PositivePart (realInterval l r)) := by
  let J := Set.Ioo (max 0 l) r
  letI : PreconnectedSpace J := Subtype.preconnectedSpace isPreconnected_Ioo
  let e : J → PositivePart (realInterval l r) := fun t =>
    ⟨⟨t.1, (le_max_left _ _).trans_lt t.2.1⟩, ⟨(le_max_right _ _).trans_lt t.2.1, t.2.2⟩⟩
  have hc : Continuous e :=
    (continuous_subtype_val.subtype_mk (fun t : J => (le_max_left _ _).trans_lt t.2.1)).subtype_mk _
  have hs : Function.Surjective e := by
    intro t
    have ht : t.1.1 ∈ Set.Ioo l r := t.2
    exact ⟨⟨t.1.1, max_lt_iff.mpr ⟨t.1.2, ht.1⟩, ht.2⟩,
      Subtype.ext (Subtype.ext rfl)⟩
  exact hs.denseRange.preconnectedSpace hc

private def halfLineConstantGerm (A : Type) (y : ℝ) (a : A) :
    (HalfLineDirect A).presheaf.stalk y :=
  (HalfLineDirect A).presheaf.germ ⊤ y (by trivial) (halfLineConstant A ⊤ a)

private def halfLineStalkEquiv (A : Type) (y : ℝ) (hy : 0 ≤ y) :
    (HalfLineDirect A).presheaf.stalk y ≃ A :=
  (Equiv.ofBijective (halfLineConstantGerm A y) ⟨by
    intro a b h
    let P := (HalfLineDirect A).presheaf
    obtain ⟨W, hW, _, _, he⟩ :=
      P.germ_eq y (by trivial) (by trivial) (halfLineConstant A ⊤ a) (halfLineConstant A ⊤ b) h
    obtain ⟨z⟩ := positivePart_nonempty hy hW
    exact congrArg (fun s : HalfLineSections A W => s z) he, by
    intro t
    let P := (HalfLineDirect A).presheaf
    obtain ⟨U, hU, s, rfl⟩ := P.germ_exist y t
    obtain ⟨l, r, hInterval, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (U.isOpen.mem_nhds hU)
    let W := realInterval l r
    let i : W ⟶ U := homOfLE hsub
    let j : W ⟶ (⊤ : Opens RealLine) := homOfLE (fun _ _ => trivial)
    let sW : HalfLineSections A W := P.map i.op s
    obtain ⟨z⟩ := positivePart_nonempty hy (show y ∈ W from hInterval)
    letI := positivePart_interval_preconnected l r
    have hc : IsLocallyConstant (fun t : PositivePart W => sW t) :=
      (IsLocallyConstant.iff_continuous _).mpr sW.hom.continuous
    refine ⟨sW z, ?_⟩
    change P.germ ⊤ y (by trivial) (halfLineConstant A ⊤ (sW z)) = P.germ U y hU s
    apply P.germ_ext W hInterval j i
    exact TopCat.ext (fun t => hc.apply_eq_of_preconnectedSpace z t)⟩).symm

private def negativeOpen : Opens RealLine := ⟨Set.Iio 0, isOpen_Iio⟩

private theorem positivePart_eq_bot {U : Opens RealLine} (hU : U ≤ negativeOpen) :
    PositivePart U = ⊥ := by
  ext z
  refine ⟨fun hz => ?_, False.elim⟩
  have hz' : (z.1 : ℝ) < 0 := hU hz
  exact (lt_asymm z.2 hz').elim

private def negativeStalkEquiv (A : Type) (y : ℝ) (hy : y < 0) :
    (HalfLineDirect A).presheaf.stalk y ≃ PUnit.{1} := by
  let P := (HalfLineDirect A).presheaf
  letI : Unique (P.obj (op negativeOpen)) := Types.isTerminalEquivUnique _
    ((PositiveLocallyConstant A).isTerminalOfEqEmpty (positivePart_eq_bot le_rfl))
  let g : P.stalk y := P.germ negativeOpen y hy default
  letI : Unique (P.stalk y) := {
    default := g
    uniq := fun t => by
      obtain ⟨U, hU, s, rfl⟩ := P.germ_exist y t
      let W := U ⊓ negativeOpen
      let i : W ⟶ U := homOfLE inf_le_left
      let j : W ⟶ negativeOpen := homOfLE inf_le_right
      letI : Unique (P.obj (op W)) := Types.isTerminalEquivUnique _
        ((PositiveLocallyConstant A).isTerminalOfEqEmpty (positivePart_eq_bot inf_le_right))
      exact P.germ_ext W ⟨hU, hy⟩ i j (Subsingleton.elim _ _) }
  exact Equiv.ofUnique _ _

/-- The point fiber of the positive half-line inclusion, as a subspace of the product.

Math Workspace anchor: h-e2e00235d6c181e3 -/
abbrev PositiveHalfLinePointFiber (y : ℝ) :=
  TopCat.of {z : PositiveLine × Point // inclusion z.1 = atPoint y z.2}

private abbrev fiberToPositive (y : ℝ) : PositiveHalfLinePointFiber y ⟶ PositiveLine :=
  TopCat.pullbackFst inclusion (atPoint y)
private abbrev fiberToPoint (y : ℝ) : PositiveHalfLinePointFiber y ⟶ Point :=
  TopCat.pullbackSnd inclusion (atPoint y)
private theorem fiber_commutes (y : ℝ) : fiberToPoint y ≫ atPoint y = fiberToPositive y ≫ inclusion :=
  (TopCat.pullbackCone inclusion (atPoint y)).condition.symm

/-- The product-subspace model is the topological pullback along the chosen point.

Math Workspace anchor: h-e2e00235d6c181e3 -/
theorem positiveHalfLinePointFiber_isPullback (y : ℝ) :
    IsPullback (fiberToPositive y) (fiberToPoint y) inclusion (atPoint y) :=
  IsPullback.of_isLimit (TopCat.pullbackConeIsLimit inclusion (atPoint y))

private def positiveFiberPoint (y : ℝ) (hy : 0 < y) : PositiveHalfLinePointFiber y :=
  ⟨⟨⟨y, hy⟩, PUnit.unit⟩, rfl⟩

private instance fiberSubsingleton (y : ℝ) : Subsingleton (PositiveHalfLinePointFiber y) where
  allEq a b := Subtype.ext (Prod.ext (Subtype.ext (a.2.trans b.2.symm)) (Subsingleton.elim _ _))

private theorem fiberIsEmpty (y : ℝ) (hy : y ≤ 0) : IsEmpty (PositiveHalfLinePointFiber y) :=
  ⟨fun x => by
    have hx : x.1.1.1 = y := x.2
    exact (not_lt_of_ge hy) (hx ▸ x.1.1.2)⟩

private abbrev PointSource (A : Type) (y : ℝ) :=
  (Inverse (atPoint y)).obj (HalfLineDirect A)
private abbrev PointTarget (A : Type) (y : ℝ) :=
  (Direct (fiberToPoint y)).obj ((Inverse (fiberToPositive y)).obj (PositiveLocallyConstant A))

/-- The comparison is the adjoint transpose of inverse-image composition followed by
the pullback of the counit of the half-line inclusion.

Math Workspace anchor: h-e2e00235d6c181e3 -/
def positiveHalfLinePointBaseChange (A : Type) (y : ℝ) : PointSource A y ⟶ PointTarget A y :=
  comparison (fiber_commutes y) (PositiveLocallyConstant A)

private abbrev global {X : TopCat} (F : X.Sheaf Type) := F.presheaf.obj (op (⊤ : Opens X))
private abbrev pointCompare (A : Type) (y : ℝ) :
    global (PointSource A y) → global (PointTarget A y) :=
  (positiveHalfLinePointBaseChange A y).1.app (op (⊤ : Opens Point))

private def stalkToPositiveLine (A : Type) (y : ℝ) (hy : 0 < y) :
    (HalfLineDirect A).presheaf.stalk y ≃ (PositiveLocallyConstant A).presheaf.stalk
      (⟨y, hy⟩ : PositiveLine) := by
  let F := (PositiveLocallyConstant A).presheaf
  letI := Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing (Type)
    positiveHalfLine.isOpenEmbedding.isInducing F (⟨y, hy⟩ : PositiveLine)
  exact (asIso (F.stalkPushforward (Type) inclusion ⟨y, hy⟩)).toEquiv

/-- At a nonnegative point, the source sections are identified with the values of
constant sections on the positive half-line.

Math Workspace anchor: h-e2e00235d6c181e3 -/
def positiveHalfLineNonnegativeSourceEquiv (A : Type) (y : ℝ) (hy : 0 ≤ y) :
    global (PointSource A y) ≃ A :=
  (pullbackGlobalEquiv (atPoint y) (HalfLineDirect A) PUnit.unit).trans (halfLineStalkEquiv A y hy)

/-- At a positive point, restriction to the unique point of the fiber identifies
the target sections with their values in the original locally constant sheaf.

Math Workspace anchor: h-e2e00235d6c181e3 -/
def positiveHalfLinePositiveTargetEquiv (A : Type) (y : ℝ) (hy : 0 < y) :
    global (PointTarget A y) ≃ A :=
  (pullbackGlobalEquiv (fiberToPositive y) (PositiveLocallyConstant A)
    (positiveFiberPoint y hy)).trans
      ((stalkToPositiveLine A y hy).symm.trans (halfLineStalkEquiv A y hy.le))

/-- At a negative point the source is a singleton, by restriction to an open disjoint
from the half-line.

Math Workspace anchor: h-e2e00235d6c181e3 -/
def positiveHalfLineNegativeSourceEquiv (A : Type) (y : ℝ) (hy : y < 0) :
    global (PointSource A y) ≃ PUnit.{1} :=
  (pullbackGlobalEquiv (atPoint y) (HalfLineDirect A) PUnit.unit).trans (negativeStalkEquiv A y hy)

/-- At a nonpositive point the target has just the empty section.

Math Workspace anchor: h-e2e00235d6c181e3 -/
def positiveHalfLineNonpositiveTargetEquiv (A : Type) (y : ℝ) (hy : y ≤ 0) :
    global (PointTarget A y) ≃ PUnit.{1} := by
  let G := (Inverse (fiberToPositive y)).obj (PositiveLocallyConstant A)
  have he : (⊤ : Opens (PositiveHalfLinePointFiber y)) = ⊥ := by
    ext z
    exact ((fiberIsEmpty y hy).false z).elim
  letI : Unique (global G) := Types.isTerminalEquivUnique _ (G.isTerminalOfEqEmpty he)
  change global G ≃ PUnit.{1}
  exact Equiv.ofUnique _ _

/-- Exercise 13.2, positive point. In the constant-section coordinates the actual
comparison acts by the identity on the coefficient set.

Math Workspace anchor: h-e2e00235d6c181e3 -/
theorem positiveHalfLinePointBaseChange_pos (A : Type) (y : ℝ) (hy : 0 < y) (a : A) :
    positiveHalfLinePositiveTargetEquiv A y hy
      (pointCompare A y ((positiveHalfLineNonnegativeSourceEquiv A y hy.le).symm a)) = a := by
  let F := PositiveLocallyConstant A
  let s := halfLineConstant A ⊤ a
  let p := atPoint y
  let g := fiberToPositive y
  let x := positiveFiberPoint y hy
  let ls := ((imageAdj p).unit.app (HalfLineDirect A)).1.app (op (⊤ : Opens RealLine)) s
  let rs := ((imageAdj g).unit.app F).1.app (op (⊤ : Opens PositiveLine)) s
  have hl : positiveHalfLineNonnegativeSourceEquiv A y hy.le ls = a := by
    change halfLineStalkEquiv A y hy.le (pullbackGlobalEquiv p (HalfLineDirect A) PUnit.unit ls) = a
    rw [show pullbackGlobalEquiv p (HalfLineDirect A) PUnit.unit ls =
      halfLineConstantGerm A y a from pullbackGlobalEquiv_unit p (HalfLineDirect A) PUnit.unit s]
    exact (halfLineStalkEquiv A y hy.le).apply_symm_apply a
  have hc : pointCompare A y ls = rs := comparison_on_global (fiber_commutes y) F s
  rw [(positiveHalfLineNonnegativeSourceEquiv A y hy.le).symm_apply_eq.mpr hl.symm, hc]
  change halfLineStalkEquiv A y hy.le
    ((stalkToPositiveLine A y hy).symm (pullbackGlobalEquiv g F x rs)) = a
  have hr : pullbackGlobalEquiv g F x rs =
      stalkToPositiveLine A y hy (halfLineConstantGerm A y a) := by
    calc
      _ = F.presheaf.germ ⊤ (⟨y, hy⟩ : PositiveLine) (by trivial) s :=
        pullbackGlobalEquiv_unit g F x s
      _ = _ := (congrFun (Presheaf.stalkPushforward_germ (Type) inclusion F.presheaf ⊤
        (⟨y, hy⟩ : PositiveLine) (by trivial)) s).symm
  rw [hr, Equiv.symm_apply_apply]
  exact (halfLineStalkEquiv A y hy.le).apply_symm_apply a

/-- Exercise 13.2, negative point. The comparison is the unique map between singleton
sets, hence a bijection.

Math Workspace anchor: h-e2e00235d6c181e3 -/
theorem positiveHalfLinePointBaseChange_neg (A : Type) (y : ℝ) (hy : y < 0) :
    (fun t => positiveHalfLineNonpositiveTargetEquiv A y hy.le
      (pointCompare A y ((positiveHalfLineNegativeSourceEquiv A y hy).symm t))) = id :=
  funext fun _ => Subsingleton.elim _ _

/-- Exercise 13.2, origin. The comparison sends each coefficient value to the unique
empty section.

Math Workspace anchor: h-e2e00235d6c181e3 -/
theorem positiveHalfLinePointBaseChange_zero (A : Type) (a : A) :
    positiveHalfLineNonpositiveTargetEquiv A 0 le_rfl
      (pointCompare A 0 ((positiveHalfLineNonnegativeSourceEquiv A 0 le_rfl).symm a)) =
        PUnit.unit :=
  Subsingleton.elim _ _

end

end MathLibrary.SheafTheory
