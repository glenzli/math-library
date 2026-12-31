import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-! # Extension from the empty and singleton opens of a discrete space -/

namespace MathLibrary.SheafTheory

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

noncomputable section

variable (X : Type u) [TopologicalSpace X] [DiscreteTopology X]

/-- The basic opens are indexed by an optional point. The missing point labels the empty open.

Math Workspace anchor: h-c0fc567246028c9b -/
def discreteBasisOpen : Option X → Opens X
  | none => ⊥
  | some x => ⟨{x}, isOpen_discrete _⟩

/-- The full basis category uses the morphisms between the corresponding opens.

Math Workspace anchor: h-c0fc567246028c9b -/
abbrev DiscreteOpenBasis := InducedCategory (Opens X) (discreteBasisOpen X)

/-- The inclusion of the basis into the site of opens.

Math Workspace anchor: h-c0fc567246028c9b -/
abbrev discreteBasisInclusion : DiscreteOpenBasis X ⥤ Opens X :=
  inducedFunctor (discreteBasisOpen X)

private def basisEmpty : DiscreteOpenBasis X := none

variable {X}

private def basisPointOp (x : X) : (DiscreteOpenBasis X)ᵒᵖ :=
  @op (DiscreteOpenBasis X) (some x)

private def singletonInclusion {U : Opens X} (x : U) : discreteBasisOpen X (some x.1) ⟶ U :=
  homOfLE (fun _ hy => (Set.mem_singleton_iff.mp hy).symm ▸ x.2)

/-- The basis is cover-dense, since the points in any open cover it by their singleton opens.

Math Workspace anchor: h-c0fc567246028c9b -/
instance discreteBasisCoverDense :
    (discreteBasisInclusion X).IsCoverDense (Opens.grothendieckTopology X) where
  is_cover U x hx := by
    let f := singletonInclusion (U := U) ⟨x, hx⟩
    exact ⟨_, f, Presieve.in_coverByImage (discreteBasisInclusion X) f, Set.mem_singleton x⟩

variable (X)

/-- The Grothendieck topology on the full basis is induced from the topology of open covers.

Math Workspace anchor: h-c0fc567246028c9b -/
abbrev discreteBasisTopology : GrothendieckTopology (DiscreteOpenBasis X) :=
  (discreteBasisInclusion X).inducedTopology (Opens.grothendieckTopology X)

/-- A set-valued sheaf on the empty and singleton opens.

Math Workspace anchor: h-c0fc567246028c9b -/
abbrev DiscreteBasisSheaf := Sheaf (discreteBasisTopology X) (Type u)

variable {X}

private theorem emptyBasisOpen_bot_cover :
    (⊥ : Sieve (basisEmpty X)) ∈ discreteBasisTopology X (basisEmpty X) := by
  rw [Functor.mem_inducedTopology_sieves_iff, Sieve.functorPushforward_bot]
  intro x hx
  exact False.elim hx

/-- The empty basis open has exactly one section.

Math Workspace anchor: h-c0fc567246028c9b -/
abbrev discreteBasisEmptyUnique (G : DiscreteBasisSheaf X) :
    Unique (G.obj.obj (op (basisEmpty X))) :=
  (Types.isTerminalEquivUnique _) (G.isTerminalOfBotCover _ emptyBasisOpen_bot_cover)

/-- Extension to the site of all opens is the right Kan extension along the basis inclusion.

Math Workspace anchor: h-c0fc567246028c9b -/
abbrev discreteBasisExtension (G : DiscreteBasisSheaf X) :
    Sheaf (Opens.grothendieckTopology X) (Type u) :=
  ((discreteBasisInclusion X).sheafPushforwardCocontinuous (Type u) (discreteBasisTopology X)
    (Opens.grothendieckTopology X)).obj G

private abbrev BasisArrow (U : Opens X) :=
  StructuredArrow (op U) (discreteBasisInclusion X).op

private abbrev basisExtensionDiagram (G : DiscreteBasisSheaf X) (U : Opens X) :
    BasisArrow U ⥤ Type u :=
  StructuredArrow.proj (op U) (discreteBasisInclusion X).op ⋙ G.obj

private def pointBasisArrow {U : Opens X} (x : U) : BasisArrow U :=
  StructuredArrow.mk (T := (discreteBasisInclusion X).op) (Y := basisPointOp x.1) (singletonInclusion x).op

/-- The product of singleton sections indexed by the points of an open.

Math Workspace anchor: h-c0fc567246028c9b -/
abbrev DiscreteBasisPointSections (G : DiscreteBasisSheaf X) (U : Opens X) :=
  (x : U) → G.obj.obj (basisPointOp x.1)

private def basisValue (G : DiscreteBasisSheaf X) {U : Opens X} (s : DiscreteBasisPointSections G U) :
    {D : DiscreteOpenBasis X} → ((discreteBasisInclusion X).obj D ⟶ U) → G.obj.obj (op D) :=
  fun {D} =>
    match D with
    | none => fun _ => (discreteBasisEmptyUnique G).default
    | some x => fun a => s ⟨x, a.le (Set.mem_singleton x)⟩

private def basisCompatibleFamily (G : DiscreteBasisSheaf X) (U : Opens X)
    (s : DiscreteBasisPointSections G U) : (basisExtensionDiagram G U).sections := by
  refine ⟨fun j => basisValue G s j.hom.unop, ?_⟩
  intro j k f
  obtain ⟨⟨j⟩, a, rfl⟩ := StructuredArrow.mk_surjective j
  obtain ⟨⟨k⟩, b, rfl⟩ := StructuredArrow.mk_surjective k
  change G.obj.map f.right (basisValue G s a.unop) = basisValue G s b.unop
  cases k with
  | none =>
    letI := discreteBasisEmptyUnique G
    change _ = (_ : G.obj.obj (op (basisEmpty X)))
    exact Subsingleton.elim _ _
  | some x =>
    have hx := f.right.unop.hom.le (Set.mem_singleton x)
    cases j with
    | none => exact False.elim hx
    | some y =>
      change x = y at hx
      subst y
      have hi : f.right = 𝟙 (basisPointOp x) :=
        Quiver.Hom.unop_inj (InducedCategory.hom_ext (Subsingleton.elim _ _))
      have hmap := (congrArg (fun f : basisPointOp x ⟶ basisPointOp x => G.obj.map f) hi).trans
        (G.obj.map_id (basisPointOp x))
      exact (congr_fun hmap _).trans rfl

private def compatibleFamiliesEquiv (G : DiscreteBasisSheaf X) (U : Opens X) :
    (basisExtensionDiagram G U).sections ≃ DiscreteBasisPointSections G U where
  toFun s x := s.val (pointBasisArrow x)
  invFun := basisCompatibleFamily G U
  left_inv s := by
    apply Subtype.ext
    funext j
    obtain ⟨⟨D⟩, a, rfl⟩ := StructuredArrow.mk_surjective j
    cases D with
    | none =>
      letI := discreteBasisEmptyUnique G
      change _ = (_ : G.obj.obj (op (basisEmpty X)))
      exact Subsingleton.elim _ _
    | some x =>
      let y : U := ⟨x, a.unop.le (Set.mem_singleton x)⟩
      let read (f : op U ⟶ (discreteBasisInclusion X).op.obj (basisPointOp x)) :
          G.obj.obj (basisPointOp x) :=
        s.val (StructuredArrow.mk (T := (discreteBasisInclusion X).op) (Y := basisPointOp x) f)
      exact congrArg read (Subsingleton.elim (singletonInclusion y).op a)
  right_inv s := by
    funext x
    rfl

/-- The actual extension on an open is the product of its singleton sections.

Math Workspace anchor: h-c0fc567246028c9b -/
def discreteBasisSectionsEquiv (G : DiscreteBasisSheaf X) (U : Opens X) :
    (discreteBasisExtension G).obj.obj (op U) ≃ DiscreteBasisPointSections G U :=
  (((discreteBasisInclusion X).op.ranObjObjIsoLimit G.obj (op U)).toEquiv.trans
    (Types.limitEquivSections _)).trans (compatibleFamiliesEquiv G U)

private theorem discreteBasisSectionsEquiv_apply (G : DiscreteBasisSheaf X) (U : Opens X)
    (s : (discreteBasisExtension G).obj.obj (op U)) (x : U) :
    discreteBasisSectionsEquiv G U s x =
      (((discreteBasisInclusion X).op.ranCounit.app G.obj).app (basisPointOp x.1))
        ((discreteBasisExtension G).obj.map (singletonInclusion x).op s) :=
  congr_fun ((discreteBasisInclusion X).op.ranObjObjIsoLimit_hom_π G.obj (op U) (pointBasisArrow x)) s

/-- Restriction to a smaller open is projection onto the coordinates indexed by its points.

Math Workspace anchor: h-c0fc567246028c9b -/
theorem discreteBasisSectionsEquiv_restrict (G : DiscreteBasisSheaf X) {U V : Opens X}
    (h : V ≤ U) (s : (discreteBasisExtension G).obj.obj (op U)) (x : V) :
    discreteBasisSectionsEquiv G V ((discreteBasisExtension G).obj.map (homOfLE h).op s) x =
      discreteBasisSectionsEquiv G U s ⟨x.1, h x.2⟩ := by
  rw [discreteBasisSectionsEquiv_apply, discreteBasisSectionsEquiv_apply]
  have hcomp : (homOfLE h).op ≫ (singletonInclusion x).op =
      (singletonInclusion (U := U) ⟨x.1, h x.2⟩).op := Subsingleton.elim _ _
  let F := (discreteBasisExtension G).obj
  have hmap : F.map (homOfLE h).op ≫ F.map (singletonInclusion x).op =
      F.map (singletonInclusion (U := U) ⟨x.1, h x.2⟩).op := by
    rw [← Functor.map_comp, hcomp]
  exact congrArg (((discreteBasisInclusion X).op.ranCounit.app G.obj).app (basisPointOp x.1))
    (congr_fun hmap s)

end

end MathLibrary.SheafTheory
