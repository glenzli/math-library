import MathLibrary.CategoryTheory.ExponentialDiagrams
import Mathlib.Logic.Unique

/-!
# Grouping fibers of composable equivariant maps

The middle position (f(x)) indexes each group of choices. The same
index equivalence controls dependent products and dependent sums.
-/

namespace MathLibrary.CategoryTheory.CompositeFibers

open ExponentialDiagrams

variable {G X Y Z A : Type*} [Group G]
variable [MulAction G X] [MulAction G Y] [MulAction G Z] [MulAction G A]

/-- The composite fiber groups positions by their value in the middle set.

Math Workspace anchor: h-8c2db9e43c19aabe
-/
def fiber_positions (f : X →[G] Y) (g : Y →[G] Z) (z : Z) :
    Fiber (g.comp f) z ≃ Σ y : Fiber g z, Fiber f y.val where
  toFun x := ⟨⟨f x.val, x.property⟩, ⟨x.val, rfl⟩⟩
  invFun x := ⟨x.2.val, (congrArg (fun y : Y => g y) x.2.property).trans x.1.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv := by
    rintro ⟨⟨y, _⟩, ⟨x, hx⟩⟩
    change f x = y at hx
    subst y
    rfl

private def section_fiber_equiv (f : X →[G] Y) (p : A →[G] X) (y : Y) :
    Fiber (section_projection f p) y ≃ ((x : Fiber f y) → Fiber p x.val) :=
  Equiv.sigmaSubtype (β := fun y : Y => (x : Fiber f y) → Fiber p x.val) y

/-- The iterated product is the section space of the structure map of the first product. -/
abbrev IteratedProduct (f : X →[G] Y) (g : Y →[G] Z) (p : A →[G] X) :=
  Sections g (section_projection f p)

private def group_product_fiber (f : X →[G] Y) (g : Y →[G] Z) (p : A →[G] X) (z : Z) :
    ((x : Fiber (g.comp f) z) → Fiber p x.val) ≃
    ((y : Fiber g z) → Fiber (section_projection f p) y.val) :=
  (Equiv.piCongrLeft' (fun x : Fiber (g.comp f) z => Fiber p x.val) (fiber_positions f g z)).trans <|
    (Equiv.piCurry (fun (y : Fiber g z) (x : Fiber f y.val) => Fiber p x.val)).trans <|
      Equiv.piCongrRight fun y => (section_fiber_equiv f p y.val).symm

/-- Group the choices of a composite section by their middle positions.

Math Workspace anchor: h-8c2db9e43c19aabe
-/
def product_group (f : X →[G] Y) (g : Y →[G] Z) (p : A →[G] X) :
    Sections (g.comp f) p ≃ IteratedProduct f g p :=
  Equiv.sigmaCongrRight (group_product_fiber f g p)

/-- The grouped product retains the chosen label at each original position.

Math Workspace anchor: h-8c2db9e43c19aabe
-/
theorem product_group_value (f : X →[G] Y) (g : Y →[G] Z) (p : A →[G] X)
    (s : Sections (g.comp f) p) (y : Fiber g s.1) (x : Fiber f y.val) :
    ((product_group f g p s).2 y).val.2 x = s.2 ((fiber_positions f g s.1).symm ⟨y, x⟩) :=
  rfl

/-- Flatten a nested section by selecting the group at the original middle position.

Math Workspace anchor: h-8c2db9e43c19aabe
-/
theorem product_flatten (f : X →[G] Y) (g : Y →[G] Z) (p : A →[G] X)
    (s : IteratedProduct f g p) :
    (product_group f g p).symm s =
      ⟨s.1, fun x =>
        let y : Fiber g s.1 := ⟨f x.val, x.property⟩
        let c := s.2 y
        c.val.2 ⟨x.val, c.property.symm⟩⟩ := by
  apply (product_group f g p).injective
  rw [Equiv.apply_symm_apply]
  symm
  refine sections_ext rfl ?_
  intro y
  refine sections_ext (s.2 y).property.symm ?_
  intro x
  rcases y with ⟨y, _⟩
  rcases x with ⟨x, hx⟩
  change f x = y at hx
  subst y
  rfl

/-- Grouping lies over the original target base point.

Math Workspace anchor: h-8c2db9e43c19aabe
-/
theorem product_over_base (f : X →[G] Y) (g : Y →[G] Z) (p : A →[G] X)
    (s : Sections (g.comp f) p) :
    section_projection g (section_projection f p) (product_group f g p s) =
      section_projection (g.comp f) p s := rfl

/-- Moving a composite section commutes with grouping its choices.

Math Workspace anchor: h-8c2db9e43c19aabe
-/
theorem product_group_equivariant (f : X →[G] Y) (g : Y →[G] Z) (p : A →[G] X)
    (k : G) (s : Sections (g.comp f) p) :
    product_group f g p (k • s) = k • product_group f g p s := by
  refine sections_ext rfl ?_
  intro y
  refine sections_ext (smul_inv_smul k y.val).symm ?_
  intro x
  rfl

/-- An empty position fiber contributes its unique empty section.

Math Workspace anchor: h-8c2db9e43c19aabe
-/
def empty_product_fiber (f : X →[G] Y) (p : A →[G] X) (y : Y) [IsEmpty (Fiber f y)] :
    Fiber (section_projection f p) y ≃ PUnit.{1} :=
  (section_fiber_equiv f p y).trans (Equiv.ofUnique _ _)

/-- If the outer fiber is empty, both the single product and the iterated product
have a unique section.

Math Workspace anchor: h-8c2db9e43c19aabe
-/
def empty_outer_products (f : X →[G] Y) (g : Y →[G] Z) (p : A →[G] X)
    (z : Z) [IsEmpty (Fiber g z)] :
    (Fiber (section_projection (g.comp f) p) z ≃ PUnit.{1}) ×
    (Fiber (section_projection g (section_projection f p)) z ≃ PUnit.{1}) := by
  letI : IsEmpty (Fiber (g.comp f) z) := ⟨fun x => isEmptyElim ((fiber_positions f g z x).1)⟩
  exact ⟨empty_product_fiber (g.comp f) p z, empty_product_fiber g (section_projection f p) z⟩

/-- The two iterated structure maps for the sum agree on the common label carrier. -/
theorem sum_projection (f : X →[G] Y) (g : Y →[G] Z) (p : A →[G] X) :
    (g.comp f).comp p = g.comp (f.comp p) :=
  MulActionHom.ext fun _ => rfl

/-- A sum fiber records the middle position, the original position, and the label.

Math Workspace anchor: h-8c2db9e43c19aabe
-/
def sum_group (f : X →[G] Y) (g : Y →[G] Z) (p : A →[G] X) (z : Z) :
    Fiber ((g.comp f).comp p) z ≃ Σ y : Fiber g z, Σ x : Fiber f y.val, Fiber p x.val :=
  (fiber_positions p (g.comp f) z).trans <|
    (Equiv.sigmaCongrLeft
      (β := fun w : Σ y : Fiber g z, Fiber f y.val => Fiber p w.2.val)
      (fiber_positions f g z)).trans
        (Equiv.sigmaAssoc (fun (y : Fiber g z) (x : Fiber f y.val) => Fiber p x.val))

/-- Grouping a label gives exactly the two positions prescribed by its structure map.

Math Workspace anchor: h-8c2db9e43c19aabe
-/
theorem sum_group_value (f : X →[G] Y) (g : Y →[G] Z) (p : A →[G] X) (z : Z)
    (a : Fiber ((g.comp f).comp p) z) :
    sum_group f g p z a = ⟨⟨f (p a.val), a.property⟩, ⟨⟨p a.val, rfl⟩, ⟨a.val, rfl⟩⟩⟩ :=
  rfl

/-- The inverse of sum grouping forgets the two position tags.

Math Workspace anchor: h-8c2db9e43c19aabe
-/
theorem sum_flatten_value (f : X →[G] Y) (g : Y →[G] Z) (p : A →[G] X) (z : Z)
    (s : Σ y : Fiber g z, Σ x : Fiber f y.val, Fiber p x.val) :
    ((sum_group f g p z).symm s).val = s.2.2.val := by
  rcases s with ⟨⟨y, _⟩, ⟨⟨x, hx⟩, ⟨a, ha⟩⟩⟩
  change p a = x at ha
  change f x = y at hx
  subst x
  subst y
  rfl

/-- The sum regrouping intertwines transport of the two positions and the label.

Math Workspace anchor: h-8c2db9e43c19aabe
-/
theorem sum_group_equivariant (f : X →[G] Y) (g : Y →[G] Z) (p : A →[G] X)
    (z : Z) (k : G) (a : Fiber ((g.comp f).comp p) z) :
    sum_group f g p (k • z) (move ((g.comp f).comp p) k a) =
      let s := sum_group f g p z a
      ⟨move g k s.1, ⟨move f k s.2.1, move p k s.2.2⟩⟩ := by
  let s := sum_group f g p z a
  let shifted : Σ y : Fiber g (k • z), Σ x : Fiber f y.val, Fiber p x.val :=
    ⟨move g k s.1, ⟨move f k s.2.1, move p k s.2.2⟩⟩
  change sum_group f g p (k • z) (move ((g.comp f).comp p) k a) = shifted
  apply (sum_group f g p (k • z)).symm.injective
  apply Subtype.ext
  calc
    _ = (move ((g.comp f).comp p) k a).val :=
      congrArg Subtype.val ((sum_group f g p (k • z)).symm_apply_apply _)
    _ = shifted.2.2.val :=
      congrArg (fun t : Σ y : Fiber g z, Σ x : Fiber f y.val, Fiber p x.val => k • t.2.2.val)
        (sum_group_value f g p z a).symm
    _ = ((sum_group f g p (k • z)).symm shifted).val :=
      (sum_flatten_value f g p (k • z) shifted).symm

end MathLibrary.CategoryTheory.CompositeFibers
