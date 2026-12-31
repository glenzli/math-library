import MathLibrary.CategoryTheory.ExponentialDiagrams
import Mathlib.CategoryTheory.Action.Concrete
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Adjoints on slices of finite equivariant sets

The categories are the actual Mathlib slices of finite (G)-sets.
Pullback uses pairs over the base and dependent product uses sections.
-/

open CategoryTheory

namespace MathLibrary.CategoryTheory.EquivariantSliceAdjunctions

open ExponentialDiagrams

noncomputable section

universe u v

variable {G : Type v} [Group G]

private abbrev FiniteAction (G : Type v) [Monoid G] := Action FintypeCat.{u} G

variable {X Y : FiniteAction.{u} G}

private def equivariant_map {A B : FiniteAction.{u} G} (k : A ⟶ B) :
    MulActionHom (@id G) A.V B.V :=
  ⟨k.hom, fun g a => congrArg (fun t : A.V ⟶ B.V => t a) (k.comm g)⟩

private def action_hom {A B : FiniteAction.{u} G}
    (k : MulActionHom (@id G) A.V B.V) : A ⟶ B where
  hom := FintypeCat.homMk k
  comm g := FintypeCat.hom_ext _ _ (k.map_smul g)

private def finite_action (A : Type u) [Finite A] [MulAction G A] : FiniteAction.{u} G :=
  letI := Fintype.ofFinite A
  Action.FintypeCat.ofMulAction G (FintypeCat.of A)

private theorem action_ext {A B : FiniteAction.{u} G} {m n : A ⟶ B}
    (h : ∀ a, equivariant_map m a = equivariant_map n a) : m = n :=
  Action.hom_ext _ _ (FintypeCat.hom_ext _ _ h)

private theorem slice_ext {A B : Over X} {m n : A ⟶ B}
    (h : ∀ a, equivariant_map m.left a = equivariant_map n.left a) : m = n :=
  Over.OverMorphism.ext (action_ext h)

private theorem slice_commutes {A B : Over X} (m : A ⟶ B) (a : A.left.V) :
    equivariant_map B.hom (equivariant_map m.left a) = equivariant_map A.hom a :=
  congrArg (fun t : A.left ⟶ X => equivariant_map t a) (Over.w m)

private def slice_hom {A B : Over X} (m : MulActionHom (@id G) A.left.V B.left.V)
    (h : ∀ a, equivariant_map B.hom (m a) = equivariant_map A.hom a) : A ⟶ B :=
  Over.homMk (action_hom m) (action_ext h)

private def pullback_object (f : X ⟶ Y) (B : Over Y) : Over X :=
  let r := equivariant_map f
  let q := equivariant_map B.hom
  Over.mk (action_hom (A := finite_action (G := G) (Pullback r q)) (pullback_projection r q))

/-- Change the base of a finite action using the concrete pullback of labels. -/
def reindex (f : X ⟶ Y) : Over Y ⥤ Over X where
  obj := pullback_object f
  map {B B'} m := slice_hom
    (pullback_map (equivariant_map f) (equivariant_map B.hom) (equivariant_map B'.hom)
      (equivariant_map m.left) (slice_commutes m)) (fun _ => rfl)
  map_id _ := slice_ext fun _ => pullback_ext rfl rfl
  map_comp _ _ := slice_ext fun _ => pullback_ext rfl rfl

private def product_object (f : X ⟶ Y) (A : Over X) : Over Y :=
  let r := equivariant_map f
  let p := equivariant_map A.hom
  Over.mk (action_hom (A := finite_action (G := G) (Sections r p)) (section_projection r p))

/-- The dependent product over the original fibers, with the transported action
on sections. -/
def fiber_product (f : X ⟶ Y) : Over X ⥤ Over Y where
  obj := product_object f
  map {A A'} m := slice_hom
    (section_map (equivariant_map f) (equivariant_map A.hom) (equivariant_map A'.hom)
      (equivariant_map m.left) (slice_commutes m)) (fun _ => rfl)
  map_id _ := slice_ext fun _ => sections_ext rfl fun _ => rfl
  map_comp _ _ := slice_ext fun _ => sections_ext rfl fun _ => rfl

/-- A map out of the dependent sum is the same as a map into the pullback.
The forward direction attaches the original position.

Math Workspace anchor: h-86bddd7d093cebac
-/
def sum_hom_equiv (f : X ⟶ Y) (A : Over X) (B : Over Y) :
    ((Over.map f).obj A ⟶ B) ≃ (A ⟶ (reindex f).obj B) where
  toFun m := slice_hom
    ⟨fun a => ⟨equivariant_map A.hom a, ⟨equivariant_map m.left a, slice_commutes m a⟩⟩,
      fun k a => pullback_ext ((equivariant_map A.hom).map_smul k a)
        ((equivariant_map m.left).map_smul k a)⟩ (fun _ => rfl)
  invFun m := slice_hom
    ⟨fun a => (equivariant_map m.left a).2.val, fun k a =>
      congrArg (fun t : Pullback (equivariant_map f) (equivariant_map B.hom) => t.2.val)
        ((equivariant_map m.left).map_smul k a)⟩
    (fun a => (equivariant_map m.left a).2.property.trans
      (congrArg (fun x : X.V => equivariant_map f x) (slice_commutes m a)))
  left_inv _ := slice_ext fun _ => rfl
  right_inv m := slice_ext fun a => pullback_ext (slice_commutes m a).symm rfl

private def section_at (f : X ⟶ Y) (A : Over X) (B : Over Y)
    (m : (reindex f).obj B ⟶ A) (b : B.left.V) :
    Sections (equivariant_map f) (equivariant_map A.hom) :=
  ⟨equivariant_map B.hom b, fun x =>
    let w : Pullback (equivariant_map f) (equivariant_map B.hom) := ⟨x.val, ⟨b, x.property.symm⟩⟩
    ⟨equivariant_map m.left w, slice_commutes m w⟩⟩

private theorem section_at_smul (f : X ⟶ Y) (A : Over X) (B : Over Y)
    (m : (reindex f).obj B ⟶ A) (k : G) (b : B.left.V) :
    section_at f A B m (k • b) = k • section_at f A B m b := by
  have base := (equivariant_map B.hom).map_smul k b
  refine sections_ext base ?_
  intro x
  let old := back (equivariant_map f) k ⟨x.val, x.property.trans base⟩
  let w : Pullback (equivariant_map f) (equivariant_map B.hom) :=
    ⟨old.val, ⟨b, old.property.symm⟩⟩
  have same : (⟨x.val, ⟨k • b, x.property.symm⟩⟩ :
      Pullback (equivariant_map f) (equivariant_map B.hom)) = k • w :=
    pullback_ext (smul_inv_smul k x.val).symm rfl
  exact (congrArg (fun t => equivariant_map m.left t) same).trans
    ((equivariant_map m.left).map_smul k w)

private def section_position (f : X ⟶ Y) (A : Over X) (B : Over Y)
    (s : B ⟶ (fiber_product f).obj A)
    (w : Pullback (equivariant_map f) (equivariant_map B.hom)) :
    Fiber (equivariant_map f) (equivariant_map s.left w.2.val).1 :=
  ⟨w.1, w.2.property.symm.trans (slice_commutes s w.2.val).symm⟩

private def evaluate_section (f : X ⟶ Y) (A : Over X) (B : Over Y)
    (s : B ⟶ (fiber_product f).obj A)
    (w : Pullback (equivariant_map f) (equivariant_map B.hom)) :
    Fiber (equivariant_map A.hom) w.1 :=
  (equivariant_map s.left w.2.val).2 (section_position f A B s w)

private theorem equal_section_values {f : X ⟶ Y} {A : Over X}
    {s t : Sections (equivariant_map f) (equivariant_map A.hom)} (h : s = t)
    (x : Fiber (equivariant_map f) s.1) :
    (s.2 x).val = (t.2 ⟨x.val, x.property.trans (congrArg Sigma.fst h)⟩).val := by
  subst t
  rfl

private theorem evaluate_section_smul (f : X ⟶ Y) (A : Over X) (B : Over Y)
    (s : B ⟶ (fiber_product f).obj A) (k : G)
    (w : Pullback (equivariant_map f) (equivariant_map B.hom)) :
    (evaluate_section f A B s (k • w)).val = k • (evaluate_section f A B s w).val := by
  have h := (equivariant_map s.left).map_smul k w.2.val
  let x := section_position f A B s (k • w)
  have same : back (equivariant_map f) k
      ⟨x.val, x.property.trans (congrArg Sigma.fst h)⟩ = section_position f A B s w :=
    Subtype.ext (inv_smul_smul k w.1)
  exact (equal_section_values h x).trans
    (congrArg (fun t : Fiber (equivariant_map f) (equivariant_map s.left w.2.val).1 =>
      k • ((equivariant_map s.left w.2.val).2 t).val) same)

/-- A map out of the pullback corresponds to its family of sections.
The inverse evaluates the section belonging to the specified label.

Math Workspace anchor: h-86bddd7d093cebac
-/
def product_hom_equiv (f : X ⟶ Y) (A : Over X) (B : Over Y) :
    ((reindex f).obj B ⟶ A) ≃ (B ⟶ (fiber_product f).obj A) where
  toFun m := slice_hom ⟨section_at f A B m, section_at_smul f A B m⟩ (fun _ => rfl)
  invFun s := slice_hom
    ⟨fun w => (evaluate_section f A B s w).val, evaluate_section_smul f A B s⟩
    (fun w => (evaluate_section f A B s w).property)
  left_inv _ := slice_ext fun _ => rfl
  right_inv s := slice_ext fun b => sections_ext (slice_commutes s b).symm fun _ => rfl

/-- Dependent sum is left adjoint to reindexing on finite equivariant slices.

Math Workspace anchor: h-86bddd7d093cebac
-/
def sum_reindex_adjoint (f : X ⟶ Y) : Over.map f ⊣ reindex f :=
  Adjunction.mkOfHomEquiv
    { homEquiv := sum_hom_equiv f
      homEquiv_naturality_left_symm := fun _ _ => slice_ext fun _ => rfl
      homEquiv_naturality_right := fun _ _ => slice_ext fun _ => pullback_ext rfl rfl }

/-- Reindexing is left adjoint to the concrete dependent product.

Math Workspace anchor: h-86bddd7d093cebac
-/
def reindex_product_adjoint (f : X ⟶ Y) : reindex f ⊣ fiber_product f :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun B A => product_hom_equiv f A B
      homEquiv_naturality_left_symm := fun _ _ => slice_ext fun _ => rfl
      homEquiv_naturality_right := fun _ _ => slice_ext fun _ => sections_ext rfl fun _ => rfl }

end

end MathLibrary.CategoryTheory.EquivariantSliceAdjunctions
