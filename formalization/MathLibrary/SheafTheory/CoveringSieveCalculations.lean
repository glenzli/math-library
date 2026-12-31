import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Mathlib.CategoryTheory.Sites.Spaces
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Logic.Equiv.Prod

/-! # Finite intersections of covering sieves and the plus construction on two points -/

namespace MathLibrary.SheafTheory

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u v

/-- The intersection of a finite family of covering sieves again covers, including the empty family.

Math Workspace anchor: h-94501f2c6c981ef1 -/
theorem finiteCoveringSieve_inf_mem {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) {U : C} {ι : Type*} (indices : Finset ι) (S : ι → Sieve U)
    (h : ∀ i ∈ indices, S i ∈ J U) : indices.inf S ∈ J U :=
  Finset.inf_mem (J U) (J.top_mem U) (fun _ hR _ hT => J.intersection_covering hR hT) indices S h

noncomputable section

variable [TopologicalSpace Bool] [DiscreteTopology Bool]

local notation "J₂" => Opens.grothendieckTopology Bool

/-- The open singleton in the discrete two-point space.

Math Workspace anchor: h-2771882eb1ebbe66 -/
def twoPointSingletonOpen (x : Bool) : Opens Bool := ⟨{x}, isOpen_discrete _⟩

/-- The constant presheaf on the two-point space, whose restriction maps are identities.

Math Workspace anchor: h-2771882eb1ebbe66 -/
abbrev twoPointConstantPresheaf (A : Type) : (Opens Bool)ᵒᵖ ⥤ Type :=
  (Functor.const _).obj A

private abbrev OpenPoint (U : Opens Bool) := {x : Bool // x ∈ U}

private def singletonInclusion {U : Opens Bool} (x : OpenPoint U) : twoPointSingletonOpen x ⟶ U :=
  homOfLE (fun _ hy => (Set.mem_singleton_iff.mp hy).symm ▸ x.2)

private abbrev pointSieve (U : Opens Bool) : Sieve U :=
  Sieve.ofArrows (fun x : OpenPoint U => twoPointSingletonOpen x) singletonInclusion

private theorem singletonInclusion_mem {U : Opens Bool} (x : OpenPoint U) :
    pointSieve U (singletonInclusion x) :=
  Sieve.ofArrows_mk _ _ x

private def pointCover (U : Opens Bool) : (J₂).Cover U where
  val := pointSieve U
  property := fun x hx =>
    ⟨twoPointSingletonOpen x, singletonInclusion ⟨x, hx⟩, singletonInclusion_mem ⟨x, hx⟩,
      Set.mem_singleton x⟩

private theorem pointCover_le (U : Opens Bool) (S : (J₂).Cover U) : pointCover U ≤ S := by
  intro V f hf
  obtain ⟨x, g, rfl⟩ := (Sieve.mem_ofArrows_iff _ _ f).mp hf
  obtain ⟨W, w, hw, hx⟩ := S.condition x x.2
  let i : twoPointSingletonOpen x ⟶ W :=
    homOfLE (fun _ hy => (Set.mem_singleton_iff.mp hy).symm ▸ hx)
  have hi : i ≫ w = singletonInclusion x := Subsingleton.elim _ _
  have hg := S.1.downward_closed hw (g ≫ i)
  simpa only [Category.assoc, hi] using hg

private def pointArrow {U : Opens Bool} (x : OpenPoint U) : (pointCover U).Arrow :=
  ⟨twoPointSingletonOpen x, singletonInclusion x, singletonInclusion_mem x⟩

/-- A singleton open has only the maximal covering sieve.

Math Workspace anchor: h-2771882eb1ebbe66 -/
theorem twoPointSingletonCover_eq_top (x : Bool) (S : (J₂).Cover (twoPointSingletonOpen x)) :
    S.1 = ⊤ := by
  apply Sieve.id_mem_iff_eq_top.mp
  let p : OpenPoint (twoPointSingletonOpen x) := ⟨x, Set.mem_singleton x⟩
  have h : (𝟙 (twoPointSingletonOpen x)) = singletonInclusion p := Subsingleton.elim _ _
  rw [h]
  exact pointCover_le _ S _ (singletonInclusion_mem p)

private def plusPointCoverEquiv (P : (Opens Bool)ᵒᵖ ⥤ Type) (U : Opens Bool) :
    ((J₂).plusObj P).obj (op U) ≃ Meq P (pointCover U) := by
  let S := pointCover U
  have hS : IsTerminal (op S) :=
    IsTerminal.ofUniqueHom
      (fun T : ((J₂).Cover U)ᵒᵖ => (homOfLE (pointCover_le U T.unop)).op)
      (fun _ _ => Subsingleton.elim _ _)
  letI := isIso_ι_of_isTerminal hS ((J₂).diagram P U)
  exact (asIso (colimit.ι ((J₂).diagram P U) (op S))).symm.toEquiv.trans (Meq.equiv P S)

private theorem pointCoverBot_noArrow (I : (pointCover (⊥ : Opens Bool)).Arrow) : False := by
  obtain ⟨x, _⟩ := (Sieve.mem_ofArrows_iff _ _ I.f).mp I.hf
  exact x.2

/-- The empty sieve covers the empty open, so the plus value there is a singleton.

Math Workspace anchor: h-2771882eb1ebbe66 -/
def twoPointPlus_empty (P : (Opens Bool)ᵒᵖ ⥤ Type) :
    ((J₂).plusObj P).obj (op ⊥) ≃ PUnit.{1} :=
  (plusPointCoverEquiv P ⊥).trans
    { toFun := fun _ => PUnit.unit
      invFun := fun _ =>
        ⟨fun I => (pointCoverBot_noArrow I).elim, fun r => (pointCoverBot_noArrow r.fst).elim⟩
      left_inv := fun _ => Meq.ext _ _ (fun I => (pointCoverBot_noArrow I).elim)
      right_inv := fun _ => Subsingleton.elim _ _ }

omit [DiscreteTopology Bool] in
private theorem emptyOpen_le (U : Opens Bool) : (⊥ : Opens Bool) ≤ U :=
  fun _ h => False.elim h

private def constantMeqEquiv (A : Type) {U : Opens Bool} (x : OpenPoint U) :
    Meq (twoPointConstantPresheaf A) (pointCover U) ≃ A where
  toFun m := m (pointArrow x)
  invFun a := ⟨fun _ => a, fun _ => rfl⟩
  left_inv m := by
    refine Meq.ext _ _ fun I => ?_
    let r := GrothendieckTopology.Cover.Relation.mk' (fst := pointArrow x) (snd := I)
      ⟨⊥, homOfLE (emptyOpen_le _), homOfLE (emptyOpen_le _), Subsingleton.elim _ _⟩
    exact m.condition r
  right_inv _ := rfl

/-- The first plus of the constant presheaf has value `A` on each singleton open.

Math Workspace anchor: h-2771882eb1ebbe66 -/
def twoPointConstantPlus_singleton (A : Type) (x : Bool) :
    ((J₂).plusObj (twoPointConstantPresheaf A)).obj (op (twoPointSingletonOpen x)) ≃ A :=
  (plusPointCoverEquiv _ _).trans (constantMeqEquiv A ⟨x, Set.mem_singleton x⟩)

/-- On the whole space, the two first-plus labels agree along the empty open.

Math Workspace anchor: h-2771882eb1ebbe66 -/
def twoPointConstantPlus_top (A : Type) :
    ((J₂).plusObj (twoPointConstantPresheaf A)).obj (op ⊤) ≃ A :=
  (plusPointCoverEquiv _ _).trans (constantMeqEquiv A ⟨false, trivial⟩)

private def meqPointValues (P : (Opens Bool)ᵒᵖ ⥤ Type) (U : Opens Bool)
    (m : Meq P (pointCover U)) (x : OpenPoint U) : P.obj (op (twoPointSingletonOpen x)) :=
  m (pointArrow x)

private theorem meqPointValues_injective (P : (Opens Bool)ᵒᵖ ⥤ Type) (U : Opens Bool) :
    Function.Injective (meqPointValues P U) := by
  intro m n h
  refine Meq.ext _ _ fun I => ?_
  obtain ⟨x, g, hg⟩ := (Sieve.mem_ofArrows_iff _ _ I.f).mp I.hf
  let r := GrothendieckTopology.Cover.Relation.mk' (fst := I) (snd := pointArrow x)
    ⟨I.Y, 𝟙 _, g, (Category.id_comp _).trans hg⟩
  have eqn (s : Meq P (pointCover U)) : s I = P.map g.op (s (pointArrow x)) := by
    have hr := s.condition r
    change P.map (𝟙 _).op (s I) = P.map g.op (s (pointArrow x)) at hr
    simpa using hr
  exact (eqn m).trans ((congrArg (P.map g.op) (congrFun h x)).trans (eqn n).symm)

private theorem pointValues_compatible (P : (Opens Bool)ᵒᵖ ⥤ Type) (U : Opens Bool)
    [Subsingleton (P.obj (op ⊥))] (values : (x : OpenPoint U) → P.obj (op (twoPointSingletonOpen x))) :
    Presieve.Arrows.Compatible P singletonInclusion values := by
  intro x y W g h _
  by_cases hxy : x = y
  · subst y
    rw [Subsingleton.elim g h]
  · have hempty : W = ⊥ := by
      apply le_antisymm ?_ (emptyOpen_le _)
      intro z hz
      have hx : z = x.val := Set.mem_singleton_iff.mp (g.le hz)
      have hy : z = y.val := Set.mem_singleton_iff.mp (h.le hz)
      exact (hxy (Subtype.ext (hx.symm.trans hy))).elim
    subst W
    exact Subsingleton.elim _ _

private def pointValuesEquiv (P : (Opens Bool)ᵒᵖ ⥤ Type) (U : Opens Bool)
    [Subsingleton (P.obj (op ⊥))] :
    Meq P (pointCover U) ≃ ((x : OpenPoint U) → P.obj (op (twoPointSingletonOpen x))) :=
  Equiv.ofBijective (meqPointValues P U) ⟨meqPointValues_injective P U, by
    intro values
    have h := pointValues_compatible P U values
    let family := h.familyOfElements.sieveExtend
    have hf := h.familyOfElements_compatible.sieveExtend
    let m : Meq P (pointCover U) :=
      ⟨fun I => family I.f I.hf, fun r => hf r.r.g₁ r.r.g₂ r.fst.hf r.snd.hf r.r.w⟩
    refine ⟨m, funext fun x => ?_⟩
    exact (Presieve.extend_agrees h.familyOfElements_compatible (Presieve.ofArrows.mk x)).trans
      (h.familyOfElements_ofArrows_mk x)⟩

/-- The second plus allows independent labels at the two points.

Math Workspace anchor: h-2771882eb1ebbe66 -/
def twoPointConstantPlusPlus_top (A : Type) :
    ((J₂).plusObj ((J₂).plusObj (twoPointConstantPresheaf A))).obj (op ⊤) ≃ A × A := by
  let P := (J₂).plusObj (twoPointConstantPresheaf A)
  letI : Subsingleton (P.obj (op ⊥)) := (twoPointPlus_empty (twoPointConstantPresheaf A)).injective.subsingleton
  exact (plusPointCoverEquiv P ⊤).trans <|
    (pointValuesEquiv P ⊤).trans <|
    (Equiv.piCongrRight fun (x : OpenPoint (⊤ : Opens Bool)) => twoPointConstantPlus_singleton A x.val).trans <|
    (Equiv.arrowCongr (Equiv.Set.univ Bool) (Equiv.refl A)).trans (Equiv.boolArrowEquivProd A)

end

end MathLibrary.SheafTheory
