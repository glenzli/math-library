import MathLibrary.CategoryTheory.EquivariantSliceAdjunctions
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Mathlib.Logic.Equiv.Basic

/-!
# Adjoints along the map from the empty action to a point

The dependent sum has empty carrier and the dependent product has one empty
section. The two slice adjunctions give the initial and terminal properties.
-/

open CategoryTheory CategoryTheory.Limits

namespace MathLibrary.CategoryTheory.EmptySliceAdjoints

open EquivariantSliceAdjunctions ExponentialDiagrams

noncomputable section

universe u

variable (G : Type u) [Group G]

abbrev EmptyAction : Action FintypeCat.{0} G :=
  Action.trivial G (FintypeCat.of PEmpty.{1})

abbrev PointAction : Action FintypeCat.{0} G :=
  Action.trivial G (FintypeCat.of PUnit.{1})

private def from_empty_action {M N : Action FintypeCat.{0} G} (hM : IsEmpty M.V) :
    M ⟶ N where
  hom := FintypeCat.homMk fun x => (hM.false x).elim
  comm _ := FintypeCat.hom_ext _ _ fun x => (hM.false x).elim

private theorem empty_action_hom_eq {M N : Action FintypeCat.{0} G}
    (hM : IsEmpty M.V) (m n : M ⟶ N) : m = n :=
  Action.hom_ext m n (FintypeCat.hom_ext _ _ fun x => (hM.false x).elim)

def empty_to_point : EmptyAction G ⟶ PointAction G :=
  from_empty_action G ⟨PEmpty.elim⟩

/-- There is a unique equivariant map from the empty action to the point.

Math Workspace anchor: h-c983065515dc4912
-/
theorem empty_to_point_unique (m : EmptyAction G ⟶ PointAction G) :
    m = empty_to_point G :=
  empty_action_hom_eq G ⟨PEmpty.elim⟩ m (empty_to_point G)

def empty_object : Over (EmptyAction G) := Over.mk (𝟙 (EmptyAction G))

private theorem empty_slice_carrier (A : Over (EmptyAction G)) : IsEmpty A.left.V :=
  ⟨fun a => PEmpty.elim (A.hom.hom a)⟩

@[implicit_reducible]
private def empty_source_morphism_unique {X : Action FintypeCat.{0} G}
    (A B : Over X) (hA : IsEmpty A.left.V) : Unique (A ⟶ B) where
  default := Over.homMk (from_empty_action G hA) (empty_action_hom_eq G hA _ _)
  uniq _ := Over.OverMorphism.ext (empty_action_hom_eq G hA _ _)

/-- The structure maps to the empty base force both carriers to be empty.

Math Workspace anchor: h-c983065515dc4912
-/
@[implicit_reducible]
def empty_slice_hom_unique (A B : Over (EmptyAction G)) : Unique (A ⟶ B) :=
  empty_source_morphism_unique G A B (empty_slice_carrier G A)

private def empty_slice_initial (A : Over (EmptyAction G)) : IsInitial A :=
  letI : ∀ B : Over (EmptyAction G), Unique (A ⟶ B) := empty_slice_hom_unique G A
  IsInitial.ofUnique A

/-- Every object over the empty action is isomorphic to its identity object.

Math Workspace anchor: h-c983065515dc4912
-/
def empty_slice_iso (A : Over (EmptyAction G)) : A ≅ empty_object G :=
  (empty_slice_initial G A).uniqueUpToIso (empty_slice_initial G (empty_object G))

/-- Pulling back any object on the point gives an empty carrier.

Math Workspace anchor: h-c983065515dc4912
-/
theorem reindex_carrier_empty (B : Over (PointAction G)) :
    IsEmpty (((reindex (empty_to_point G)).obj B).left.V) :=
  empty_slice_carrier G ((reindex (empty_to_point G)).obj B)

/-- Postcomposing the structure map preserves the empty carrier.

Math Workspace anchor: h-c983065515dc4912
-/
theorem sum_carrier_empty (A : Over (EmptyAction G)) :
    IsEmpty (((Over.map (empty_to_point G)).obj A).left.V) :=
  empty_slice_carrier G A

/-- The unique section over the sole target point is the empty section.

Math Workspace anchor: h-c983065515dc4912
-/
@[implicit_reducible]
def product_carrier_unique (A : Over (EmptyAction G)) :
    Unique (((fiber_product (empty_to_point G)).obj A).left.V) where
  default := ⟨PUnit.unit, fun x => PEmpty.elim x.val⟩
  uniq s := sections_ext (@Subsingleton.elim PUnit.{1} inferInstance s.1 PUnit.unit)
    fun x => PEmpty.elim x.val

/-- Every group element fixes the empty section.

Math Workspace anchor: h-c983065515dc4912
-/
theorem product_smul_trivial (A : Over (EmptyAction G)) (g : G)
    (s : ((fiber_product (empty_to_point G)).obj A).left.V) : g • s = s :=
  letI := product_carrier_unique G A
  Subsingleton.elim _ _

/-- The left slice adjunction transports uniqueness of maps to initiality.

Math Workspace anchor: h-c983065515dc4912
-/
def sum_is_initial (A : Over (EmptyAction G)) :
    IsInitial ((Over.map (empty_to_point G)).obj A) :=
  letI : ∀ B : Over (PointAction G), Unique ((Over.map (empty_to_point G)).obj A ⟶ B) :=
    fun B => ((sum_reindex_adjoint (empty_to_point G)).homEquiv A B).symm.uniqueCongr
      (empty_slice_hom_unique G A ((reindex (empty_to_point G)).obj B))
  IsInitial.ofUnique _

/-- The right slice adjunction transports uniqueness of maps to terminality.

Math Workspace anchor: h-c983065515dc4912
-/
def product_is_terminal (A : Over (EmptyAction G)) :
    IsTerminal ((fiber_product (empty_to_point G)).obj A) :=
  letI : ∀ B : Over (PointAction G), Unique (B ⟶ (fiber_product (empty_to_point G)).obj A) :=
    fun B => ((reindex_product_adjoint (empty_to_point G)).homEquiv B A).uniqueCongr
      (empty_slice_hom_unique G ((reindex (empty_to_point G)).obj B) A)
  IsTerminal.ofUnique _

/-- The sum is the empty object in the target slice, up to isomorphism.

Math Workspace anchor: h-c983065515dc4912
-/
def sum_iso_empty (A : Over (EmptyAction G)) :
    (Over.map (empty_to_point G)).obj A ≅ Over.mk (empty_to_point G) :=
  letI : ∀ B : Over (PointAction G), Unique (Over.mk (empty_to_point G) ⟶ B) :=
    fun B => empty_source_morphism_unique G _ B ⟨PEmpty.elim⟩
  (sum_is_initial G A).uniqueUpToIso (IsInitial.ofUnique _)

/-- The product is the one-point object in the target slice, up to isomorphism.

Math Workspace anchor: h-c983065515dc4912
-/
def product_iso_point (A : Over (EmptyAction G)) :
    (fiber_product (empty_to_point G)).obj A ≅ Over.mk (𝟙 (PointAction G)) :=
  (product_is_terminal G A).uniqueUpToIso Over.mkIdTerminal

/-- A slice isomorphism would send the sole section back to an element of
the empty sum.

Math Workspace anchor: h-c983065515dc4912
-/
theorem sum_product_not_isomorphic (A : Over (EmptyAction G)) :
    ¬ Nonempty (((Over.map (empty_to_point G)).obj A) ≅
      ((fiber_product (empty_to_point G)).obj A)) := by
  rintro ⟨e⟩
  exact (sum_carrier_empty G A).false (e.inv.left.hom (product_carrier_unique G A).default)

end

end MathLibrary.CategoryTheory.EmptySliceAdjoints
