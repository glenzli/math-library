import MathLibrary.CategoryTheory.ExponentialDiagrams

/-!
# Base change of sums and products of equivariant fibers

For the pullback of `f` along `u`, the point over a new base point `w`
keeps the original position and records `w` as an extra coordinate.
-/

namespace MathLibrary.CategoryTheory.EquivariantBaseChange

open ExponentialDiagrams

variable {G X Y W A A' : Type*} [Group G]
variable [MulAction G X] [MulAction G Y] [MulAction G W]
variable [MulAction G A] [MulAction G A']

/-- The projection of the changed position set to the original positions. -/
def position_to_old (u : W →[G] Y) (f : X →[G] Y) : Pullback u f →[G] X :=
  ⟨fun x => x.2.val, fun _ _ => rfl⟩

/-- The projection of the changed position set to the new base. -/
abbrev position_to_new (u : W →[G] Y) (f : X →[G] Y) := pullback_projection u f

/-- The two position projections form the base-change square.

Math Workspace anchor: h-5e638fe5f95f4464
-/
theorem square_commutes (u : W →[G] Y) (f : X →[G] Y) :
    f.comp (position_to_old u f) = u.comp (position_to_new u f) :=
  MulActionHom.ext fun x => x.2.property

/-- The structure map of the pulled-back label object. -/
abbrev label_to_position (u : W →[G] Y) (f : X →[G] Y) (p : A →[G] X) :=
  pullback_projection (position_to_old u f) p

abbrev SumSource (u : W →[G] Y) (f : X →[G] Y) (p : A →[G] X) := Pullback u (f.comp p)

abbrev SumTarget (u : W →[G] Y) (f : X →[G] Y) (p : A →[G] X) :=
  Pullback (position_to_old u f) p

/-- Compose the two projections to take the sum over the new base. -/
def sum_target_projection (u : W →[G] Y) (f : X →[G] Y) (p : A →[G] X) :
    SumTarget u f p →[G] W :=
  (position_to_new u f).comp (label_to_position u f p)

/-- The equivariant sum comparison keeps the label and attaches its new position.

Math Workspace anchor: h-5e638fe5f95f4464
-/
def sum_base_change (u : W →[G] Y) (f : X →[G] Y) (p : A →[G] X) :
    SumSource u f p ≃ SumTarget u f p where
  toFun a := ⟨⟨a.1, ⟨p a.2.val, a.2.property⟩⟩, ⟨a.2.val, rfl⟩⟩
  invFun a := ⟨a.1.1, ⟨a.2.val,
    (congrArg (fun x : X => f x) a.2.property).trans a.1.2.property⟩⟩
  left_inv _ := pullback_ext rfl rfl
  right_inv a := pullback_ext (pullback_ext rfl a.2.property) rfl

/-- The sum comparison preserves the new base point.

Math Workspace anchor: h-5e638fe5f95f4464
-/
theorem sum_over_base (u : W →[G] Y) (f : X →[G] Y) (p : A →[G] X)
    (a : SumSource u f p) :
    sum_target_projection u f p (sum_base_change u f p a) =
      pullback_projection u (f.comp p) a := rfl

/-- The sum comparison commutes with the actions on positions and labels.

Math Workspace anchor: h-5e638fe5f95f4464
-/
theorem sum_equivariant (u : W →[G] Y) (f : X →[G] Y) (p : A →[G] X)
    (g : G) (a : SumSource u f p) :
    sum_base_change u f p (g • a) = g • sum_base_change u f p a :=
  pullback_ext (pullback_ext rfl (p.map_smul g a.2.val)) rfl

/-- Changing the label object on the source of the sum comparison. -/
def sum_source_map (u : W →[G] Y) (f : X →[G] Y) (p : A →[G] X) (p' : A' →[G] X)
    (m : A →[G] A') (hm : ∀ a, p' (m a) = p a) : SumSource u f p →[G] SumSource u f p' :=
  pullback_map u (f.comp p) (f.comp p') m (fun a => congrArg (fun x : X => f x) (hm a))

/-- Changing the label object on the target of the sum comparison. -/
def sum_target_map (u : W →[G] Y) (f : X →[G] Y) (p : A →[G] X) (p' : A' →[G] X)
    (m : A →[G] A') (hm : ∀ a, p' (m a) = p a) : SumTarget u f p →[G] SumTarget u f p' :=
  pullback_map (position_to_old u f) p p' m hm

/-- The sum comparison is natural for every morphism over the old positions.

Math Workspace anchor: h-5e638fe5f95f4464
-/
theorem sum_natural (u : W →[G] Y) (f : X →[G] Y) (p : A →[G] X) (p' : A' →[G] X)
    (m : A →[G] A') (hm : ∀ a, p' (m a) = p a) (a : SumSource u f p) :
    sum_base_change u f p' (sum_source_map u f p p' m hm a) =
      sum_target_map u f p p' m hm (sum_base_change u f p a) :=
  pullback_ext (pullback_ext rfl (hm a.2.val)) rfl

abbrev ProductSource (u : W →[G] Y) (f : X →[G] Y) (p : A →[G] X) :=
  Pullback u (section_projection f p)

abbrev ProductTarget (u : W →[G] Y) (f : X →[G] Y) (p : A →[G] X) :=
  Sections (position_to_new u f) (label_to_position u f p)

private def old_position {u : W →[G] Y} {f : X →[G] Y} {p : A →[G] X}
    (s : ProductSource u f p) (x : Fiber (position_to_new u f) s.1) : Fiber f s.2.val.1 :=
  ⟨x.val.2.val, x.val.2.property.trans
    ((congrArg (fun w : W => u w) x.property).trans s.2.property.symm)⟩

private def product_attach (u : W →[G] Y) (f : X →[G] Y) (p : A →[G] X)
    (s : ProductSource u f p) : ProductTarget u f p :=
  ⟨s.1, fun x => ⟨⟨x.val, s.2.val.2 (old_position s x)⟩, rfl⟩⟩

private def product_forget (u : W →[G] Y) (f : X →[G] Y) (p : A →[G] X)
    (s : ProductTarget u f p) : ProductSource u f p :=
  ⟨s.1, ⟨⟨u s.1, fun x =>
    let a := s.2 ((pullback_fiber u f s.1).symm x)
    ⟨a.val.2.val, a.val.2.property.trans
      (congrArg (fun d : Pullback u f => d.2.val) a.property)⟩⟩, rfl⟩⟩

/-- The product comparison reindexes a section over the original fiber
by the pullback fiber over the new base point.

Math Workspace anchor: h-5e638fe5f95f4464
-/
def product_base_change (u : W →[G] Y) (f : X →[G] Y) (p : A →[G] X) :
    ProductSource u f p ≃ ProductTarget u f p where
  toFun := product_attach u f p
  invFun := product_forget u f p
  left_inv s :=
    pullback_ext rfl (sections_ext s.2.property.symm fun _ => rfl)
  right_inv s := by
    refine sections_ext rfl ?_
    intro x
    have same : (pullback_fiber u f s.1).symm (old_position (product_forget u f p s) x) = x :=
      Subtype.ext (pullback_ext x.property.symm rfl)
    refine pullback_ext (s.2 x).property.symm ?_
    exact congrArg (fun y : Fiber (position_to_new u f) s.1 => (s.2 y).val.2.val) same

/-- A value of the product comparison retains the original label at the new position.

Math Workspace anchor: h-5e638fe5f95f4464
-/
theorem product_at_position (u : W →[G] Y) (f : X →[G] Y) (p : A →[G] X) (w : W)
    (s : (x : Fiber f (u w)) → Fiber p x.val) (x : Fiber f (u w)) :
    ((product_base_change u f p ⟨w, ⟨⟨u w, s⟩, rfl⟩⟩).2 ⟨⟨w, x⟩, rfl⟩).val =
      ⟨⟨w, x⟩, s x⟩ := rfl

/-- The product comparison preserves the new base point.

Math Workspace anchor: h-5e638fe5f95f4464
-/
theorem product_over_base (u : W →[G] Y) (f : X →[G] Y) (p : A →[G] X)
    (s : ProductSource u f p) :
    section_projection (position_to_new u f) (label_to_position u f p)
      (product_base_change u f p s) = pullback_projection u (section_projection f p) s := rfl

/-- The product comparison intertwines the actions on the two section spaces.

Math Workspace anchor: h-5e638fe5f95f4464
-/
theorem product_equivariant (u : W →[G] Y) (f : X →[G] Y) (p : A →[G] X)
    (g : G) (s : ProductSource u f p) :
    product_base_change u f p (g • s) = g • product_base_change u f p s := by
  refine sections_ext rfl ?_
  intro x
  let hx : Fiber (position_to_new u f) (g • product_base_change u f p s).1 :=
    ⟨x.val, x.property⟩
  have left_position := ((product_base_change u f p (g • s)).2 x).property
  have right_position := ((g • product_base_change u f p s).2 hx).property
  refine pullback_ext (left_position.trans right_position.symm) ?_
  have same : back f g (old_position (g • s) x) =
      old_position s (back (position_to_new u f) g hx) := Subtype.ext rfl
  exact congrArg (fun y : Fiber f s.2.val.1 => g • (s.2.val.2 y).val) same

/-- Changing the label object on the source of the product comparison. -/
def product_source_map (u : W →[G] Y) (f : X →[G] Y) (p : A →[G] X) (p' : A' →[G] X)
    (m : A →[G] A') (hm : ∀ a, p' (m a) = p a) :
    ProductSource u f p →[G] ProductSource u f p' :=
  pullback_map u (section_projection f p) (section_projection f p')
    (section_map f p p' m hm) (fun _ => rfl)

/-- Changing the label object on the target of the product comparison. -/
def product_target_map (u : W →[G] Y) (f : X →[G] Y) (p : A →[G] X) (p' : A' →[G] X)
    (m : A →[G] A') (hm : ∀ a, p' (m a) = p a) :
    ProductTarget u f p →[G] ProductTarget u f p' :=
  section_map (position_to_new u f) (label_to_position u f p) (label_to_position u f p')
    (pullback_map (position_to_old u f) p p' m hm) (fun _ => rfl)

/-- The product comparison is natural for every morphism over the old positions.

Math Workspace anchor: h-5e638fe5f95f4464
-/
theorem product_natural (u : W →[G] Y) (f : X →[G] Y) (p : A →[G] X) (p' : A' →[G] X)
    (m : A →[G] A') (hm : ∀ a, p' (m a) = p a) (s : ProductSource u f p) :
    product_base_change u f p' (product_source_map u f p p' m hm s) =
      product_target_map u f p p' m hm (product_base_change u f p s) :=
  sections_ext rfl fun _ => pullback_ext rfl rfl

end MathLibrary.CategoryTheory.EquivariantBaseChange
