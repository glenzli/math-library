import Mathlib.GroupTheory.GroupAction.Hom
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.ExistsUnique
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma

/-!
# Dependent distributivity for group actions

Objects over a fixed (G)-set are equivariant maps. Pullbacks and dependent products
use their actual fibers and their induced group actions.
-/

namespace MathLibrary.CategoryTheory.ExponentialDiagrams

variable {G X Y A Z Z' : Type*} [Group G]
variable [MulAction G X] [MulAction G Y] [MulAction G A]
variable [MulAction G Z] [MulAction G Z']

/-- The fiber of an equivariant map over a specified point. -/
abbrev Fiber (f : X →[G] Y) (y : Y) := {x : X // f x = y}

/-- Forward transport of a point in a fiber. -/
def move (f : X →[G] Y) (g : G) {y : Y} (x : Fiber f y) : Fiber f (g • y) :=
  ⟨g • x.val, (f.map_smul g x.val).trans (congrArg (g • ·) x.property)⟩

/-- Inverse transport of a point in a fiber. -/
def back (f : X →[G] Y) (g : G) {y : Y} (x : Fiber f (g • y)) : Fiber f y :=
  ⟨g⁻¹ • x.val, by rw [f.map_smul, x.property, inv_smul_smul]⟩

/-- The total space of the dependent product, with its section in each fiber. -/
def Sections (f : X →[G] Y) (p : A →[G] X) :=
  Σ y : Y, (x : Fiber f y) → Fiber p x.val

theorem sections_ext {f : X →[G] Y} {p : A →[G] X} {s t : Sections f p}
    (h : s.1 = t.1)
    (hval : ∀ x : Fiber f s.1, (s.2 x).val = (t.2 ⟨x.val, x.property.trans h⟩).val) :
    s = t := by
  rcases s with ⟨y, s⟩
  rcases t with ⟨y', t⟩
  change y = y' at h
  subst y'
  apply congrArg (Sigma.mk y)
  funext x
  exact Subtype.ext (hval x)

private def move_sections {f : X →[G] Y} {p : A →[G] X} (g : G) (s : Sections f p) :
    Sections f p :=
  ⟨g • s.1, fun x =>
    ⟨g • (s.2 (back f g x)).val, by
      rw [p.map_smul, (s.2 (back f g x)).property]
      exact smul_inv_smul g x.val⟩⟩

instance (f : X →[G] Y) (p : A →[G] X) : MulAction G (Sections f p) where
  smul := move_sections
  one_smul s := by
    refine sections_ext (one_smul G s.1) ?_
    intro x
    have same : back f 1 x = ⟨x.val, x.property.trans (one_smul G s.1)⟩ := by
      apply Subtype.ext
      simp [back]
    change (1 : G) • (s.2 (back f 1 x)).val = _
    rw [same, one_smul]
  mul_smul g h s := by
    refine sections_ext (mul_smul g h s.1) ?_
    intro x
    have same : back f (g * h) x =
        back f h (back f g ⟨x.val, x.property.trans (mul_smul g h s.1)⟩) := by
      apply Subtype.ext
      simp [back, mul_smul]
    change (g * h) • (s.2 (back f (g * h) x)).val =
      g • h • (s.2 (back f h (back f g ⟨x.val, x.property.trans (mul_smul g h s.1)⟩))).val
    rw [same, mul_smul]

@[simp] theorem base_smul {f : X →[G] Y} {p : A →[G] X} (g : G) (s : Sections f p) :
    (g • s).1 = g • s.1 := rfl

theorem section_value_smul {f : X →[G] Y} {p : A →[G] X} (g : G) (s : Sections f p)
    (x : Fiber f (g • s).1) :
    ((g • s).2 x).val = g • (s.2 (back f g x)).val := rfl

/-- The structure map of the dependent product. -/
def section_projection (f : X →[G] Y) (p : A →[G] X) : Sections f p →[G] Y :=
  ⟨Sigma.fst, fun _ _ => rfl⟩

/-- Applying a morphism over the base to all section values. -/
def section_map (f : X →[G] Y) (p : A →[G] X) (p' : Z →[G] X)
    (m : A →[G] Z) (hm : ∀ a, p' (m a) = p a) : Sections f p →[G] Sections f p' where
  toFun s := ⟨s.1, fun x => ⟨m (s.2 x).val, (hm _).trans (s.2 x).property⟩⟩
  map_smul' g s := by
    refine sections_ext rfl ?_
    intro x
    exact m.map_smul g (s.2 (back f g x)).val

/-- The pullback of two equivariant maps, projected to the first domain. -/
def Pullback (r : X →[G] Y) (t : A →[G] Y) := Σ x : X, Fiber t (r x)

theorem pullback_ext {r : X →[G] Y} {t : A →[G] Y} {a b : Pullback r t}
    (hbase : a.1 = b.1) (hvalue : a.2.val = b.2.val) : a = b := by
  rcases a with ⟨x, a⟩
  rcases b with ⟨y, b⟩
  change x = y at hbase
  subst y
  exact congrArg (Sigma.mk x) (Subtype.ext hvalue)

private def move_pullback {r : X →[G] Y} {t : A →[G] Y}
    (g : G) (w : Pullback r t) : Pullback r t :=
  ⟨g • w.1, ⟨g • w.2.val, by rw [t.map_smul, w.2.property, r.map_smul]⟩⟩

instance (r : X →[G] Y) (t : A →[G] Y) : MulAction G (Pullback r t) where
  smul := move_pullback
  one_smul w := pullback_ext (one_smul G w.1) (one_smul G w.2.val)
  mul_smul g h w := pullback_ext (mul_smul g h w.1) (mul_smul g h w.2.val)

/-- The projection to the first domain of a pullback. -/
def pullback_projection (r : X →[G] Y) (t : A →[G] Y) : Pullback r t →[G] X :=
  ⟨Sigma.fst, fun _ _ => rfl⟩

/-- Any pair of compatible equivariant maps factors uniquely through this pullback. -/
theorem pullback_universal {W : Type*} [MulAction G W] (r : X →[G] Y) (t : A →[G] Y)
    (l : W →[G] X) (k : W →[G] A) (h : ∀ w, t (k w) = r (l w)) :
    ∃! m : W →[G] Pullback r t, (∀ w, (m w).1 = l w) ∧ (∀ w, (m w).2.val = k w) := by
  let m : W →[G] Pullback r t :=
    ⟨fun w => ⟨l w, ⟨k w, h w⟩⟩, fun g w => pullback_ext (l.map_smul g w) (k.map_smul g w)⟩
  refine ⟨m, ⟨fun _ => rfl, fun _ => rfl⟩, ?_⟩
  intro u hu
  exact MulActionHom.ext fun w => pullback_ext (hu.1 w) (hu.2 w)

/-- A pullback fiber retains the other coordinate and its equality to the base. -/
def pullback_fiber (r : X →[G] Y) (t : A →[G] Y) (x : X) :
    Fiber (pullback_projection r t) x ≃ Fiber t (r x) where
  toFun w := show Fiber t (r x) from w.property ▸ w.val.2
  invFun a := ⟨⟨x, a⟩, rfl⟩
  left_inv w := by
    rcases w with ⟨⟨x', a⟩, h⟩
    change x' = x at h
    subst x'
    rfl
  right_inv _ := rfl

@[simp] theorem pullback_fiber_val (r : X →[G] Y) (t : A →[G] Y) (x : X)
    (w : Fiber (pullback_projection r t) x) :
    (pullback_fiber r t x w).val = w.val.2.val := by
  rcases w with ⟨⟨x', a⟩, h⟩
  change x' = x at h
  subst x'
  rfl

/-- Pulling back a morphism over the common codomain. -/
def pullback_map (r : X →[G] Y) (t : A →[G] Y) (t' : Z →[G] Y)
    (m : A →[G] Z) (hm : ∀ a, t' (m a) = t a) : Pullback r t →[G] Pullback r t' where
  toFun w := ⟨w.1, ⟨m w.2.val, (hm _).trans w.2.property⟩⟩
  map_smul' g w := pullback_ext rfl (m.map_smul g w.2.val)

/-- The evaluation pullback of the exponential diagram. -/
abbrev EvaluationSpace (f : X →[G] Y) (p : A →[G] X) :=
  Pullback (section_projection f p) f

/-- Evaluation sends a point and a section over its base to the chosen label.

Math Workspace anchor: h-39983514601dbdec
-/
def evaluation (f : X →[G] Y) (p : A →[G] X) : EvaluationSpace f p →[G] A where
  toFun w := (w.1.2 w.2).val
  map_smul' g w := by
    have same : back f g (move f g w.2) = w.2 := Subtype.ext (inv_smul_smul g w.2.val)
    change g • (w.1.2 (back f g (move f g w.2))).val = g • (w.1.2 w.2).val
    exact congrArg (fun x : Fiber f w.1.1 => g • (w.1.2 x).val) same

@[simp] theorem evaluation_over_x (f : X →[G] Y) (p : A →[G] X) (w : EvaluationSpace f p) :
    p (evaluation f p w) = w.2.val := (w.1.2 w.2).property

/-- The projection of the evaluation pullback to the set of label sections. -/
abbrev evaluation_projection (f : X →[G] Y) (p : A →[G] X) :=
  pullback_projection (section_projection f p) f

/-- The dependent product of the pullback of the object over (A). -/
abbrev Right (f : X →[G] Y) (p : A →[G] X) (t : Z →[G] A) :=
  Sections (evaluation_projection f p) (pullback_projection (evaluation f p) t)

/-- The structure map after taking the dependent sum along the section projection. -/
def right_projection (f : X →[G] Y) (p : A →[G] X) (t : Z →[G] A) : Right f p t →[G] Y :=
  (section_projection f p).comp
    (section_projection (evaluation_projection f p) (pullback_projection (evaluation f p) t))

/-- A section of the pullback can be evaluated at the original position (x). -/
private def right_fiber_equiv (f : X →[G] Y) (p : A →[G] X) (t : Z →[G] A)
    (b : Sections f p) :
    ((w : Fiber (evaluation_projection f p) b) →
        Fiber (pullback_projection (evaluation f p) t) w.val) ≃
    ((x : Fiber f b.1) → Fiber t (b.2 x).val) :=
  (pullback_fiber (section_projection f p) f b).piCongr' fun x =>
    pullback_fiber (evaluation f p) t (⟨b, x⟩ : EvaluationSpace f p)

private def normalize_right (f : X →[G] Y) (p : A →[G] X) (t : Z →[G] A) :
    Right f p t ≃ Σ b : Sections f p, (x : Fiber f b.1) → Fiber t (b.2 x).val :=
  Equiv.sigmaCongrRight (right_fiber_equiv f p t)

private theorem normalize_right_value (f : X →[G] Y) (p : A →[G] X) (t : Z →[G] A)
    (r : Right f p t) (x : Fiber f r.1.1) :
    ((normalize_right f p t r).2 x).val = (r.2 ⟨⟨r.1, x⟩, rfl⟩).val.2.val :=
  pullback_fiber_val (evaluation f p) t ⟨r.1, x⟩ (r.2 ⟨⟨r.1, x⟩, rfl⟩)

/-- The label section of an element of the dependent product of the composite. -/
def label_section (f : X →[G] Y) (p : A →[G] X) (t : Z →[G] A)
    (s : Sections f (p.comp t)) : Sections f p :=
  section_map f (p.comp t) p t (fun _ => rfl) s

/-- Factor a family of choices into its family of tags and the tagged values. -/
def fiberwise_distribute {ι : Type*} (I : ι → Type*) (V : (i : ι) → I i → Type*) :
    ((i : ι) → Σ a : I i, V i a) ≃ (Σ s : (i : ι) → I i, (i : ι) → V i (s i)) where
  toFun u := ⟨fun i => (u i).1, fun i => (u i).2⟩
  invFun u i := ⟨u.1 i, u.2 i⟩
  left_inv u := funext fun i => Sigma.eta (u i)
  right_inv := fun ⟨_, _⟩ => rfl

private def composite_fiber (p : A →[G] X) (t : Z →[G] A) (x : X) :
    Fiber (p.comp t) x ≃ Σ a : Fiber p x, Fiber t a.val where
  toFun z := ⟨⟨t z.val, z.property⟩, ⟨z.val, rfl⟩⟩
  invFun w := ⟨w.2.val, (congrArg (fun a : A => p a) w.2.property).trans w.1.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv := by
    rintro ⟨⟨a, ha⟩, ⟨z, hz⟩⟩
    change t z = a at hz
    subst a
    rfl

private def split_section (f : X →[G] Y) (p : A →[G] X) (t : Z →[G] A) :
    Sections f (p.comp t) ≃ Σ b : Sections f p, (x : Fiber f b.1) → Fiber t (b.2 x).val :=
  (Equiv.sigmaCongrRight fun y =>
    (Equiv.piCongrRight fun x : Fiber f y => composite_fiber p t x.val).trans
      (fiberwise_distribute _ _)).trans (Equiv.sigmaAssoc _).symm

/-- The source exponential-diagram bijection. The label section is extracted from the
composite section and the original lifts are retained as the inner dependent product.

Math Workspace anchor: h-39983514601dbdec
-/
def distribute (f : X →[G] Y) (p : A →[G] X) (t : Z →[G] A) :
    Sections f (p.comp t) ≃ Right f p t :=
  (split_section f p t).trans (normalize_right f p t).symm

/-- The exponential-diagram equivalence lies over the original base.

Math Workspace anchor: h-39983514601dbdec
-/
@[simp] theorem distribute_over_y (f : X →[G] Y) (p : A →[G] X) (t : Z →[G] A)
    (s : Sections f (p.comp t)) :
    right_projection f p t (distribute f p t s) = section_projection f (p.comp t) s := rfl

@[simp] theorem distribute_label (f : X →[G] Y) (p : A →[G] X) (t : Z →[G] A)
    (s : Sections f (p.comp t)) :
    (distribute f p t s).1 = label_section f p t s := rfl

/-- Evaluation at the canonical point of the evaluation fiber keeps the original lift. -/
theorem distribute_value (f : X →[G] Y) (p : A →[G] X) (t : Z →[G] A)
    (s : Sections f (p.comp t)) (x : Fiber f s.1) :
    ((distribute f p t s).2 ⟨⟨(distribute f p t s).1, x⟩, rfl⟩).val.2.val = (s.2 x).val := by
  let b := label_section f p t s
  let positions := pullback_fiber (section_projection f p) f b
  let fibers (x : Fiber f b.1) :=
    pullback_fiber (evaluation f p) t (⟨b, x⟩ : EvaluationSpace f p)
  let values (x : Fiber f b.1) : Fiber t (b.2 x).val := ⟨(s.2 x).val, rfl⟩
  have h := Equiv.piCongr'_symm_apply_symm_apply
    (W := fun w : Fiber (evaluation_projection f p) b =>
      Fiber (pullback_projection (evaluation f p) t) w.val)
    (Z := fun x : Fiber f b.1 => Fiber t (b.2 x).val)
    positions fibers values x
  exact congrArg (fun w : Fiber (pullback_projection (evaluation f p) t)
    (positions.symm x).val => w.val.2.val) h

private theorem right_ext {f : X →[G] Y} {p : A →[G] X} {t : Z →[G] A}
    {l r : Right f p t} (h : l.1 = r.1)
    (hv : ∀ x : Fiber f l.1.1,
      (l.2 ⟨⟨l.1, x⟩, rfl⟩).val.2.val =
        (r.2 ⟨⟨r.1, ⟨x.val, x.property.trans (congrArg Sigma.fst h)⟩⟩, rfl⟩).val.2.val) :
    l = r := by
  apply (normalize_right f p t).injective
  rcases l with ⟨b, l⟩
  rcases r with ⟨b', r⟩
  change b = b' at h
  subst b'
  apply congrArg (Sigma.mk b)
  funext x
  apply Subtype.ext
  change ((normalize_right f p t (⟨b, l⟩ : Right f p t)).2 x).val =
    ((normalize_right f p t (⟨b, r⟩ : Right f p t)).2 x).val
  rw [normalize_right_value, normalize_right_value]
  exact hv x

private theorem right_value_smul {f : X →[G] Y} {p : A →[G] X} {t : Z →[G] A}
    (g : G) (r : Right f p t) (x : Fiber f (g • r).1.1) :
    ((g • r).2 ⟨⟨(g • r).1, x⟩, rfl⟩).val.2.val =
        g • (r.2 ⟨⟨r.1, back f g x⟩, rfl⟩).val.2.val := by
  let w : Fiber (evaluation_projection f p) (g • r).1 := ⟨⟨(g • r).1, x⟩, rfl⟩
  have same : back (evaluation_projection f p) g w = ⟨⟨r.1, back f g x⟩, rfl⟩ :=
    Subtype.ext (pullback_ext (inv_smul_smul g r.1) rfl)
  exact congrArg
    (fun w' : Fiber (evaluation_projection f p) r.1 => g • (r.2 w').val.2.val) same

/-- The equivalence intertwines the original section action and the action on the
pullback and dependent product.

Math Workspace anchor: h-39983514601dbdec
-/
theorem distribute_equivariant (f : X →[G] Y) (p : A →[G] X) (t : Z →[G] A)
    (g : G) (s : Sections f (p.comp t)) :
    distribute f p t (g • s) = g • distribute f p t s := by
  have hb : (distribute f p t (g • s)).1 = (g • distribute f p t s).1 :=
    (section_map f (p.comp t) p t (fun _ => rfl)).map_smul g s
  apply right_ext hb
  intro x
  rw [distribute_value, section_value_smul, right_value_smul, distribute_value]
  rfl

/-- The induced arrow on the right side for a morphism over (A). -/
def right_map (f : X →[G] Y) (p : A →[G] X) (t : Z →[G] A) (t' : Z' →[G] A)
    (m : Z →[G] Z') (hm : ∀ z, t' (m z) = t z) : Right f p t →[G] Right f p t' :=
  section_map (evaluation_projection f p)
    (pullback_projection (evaluation f p) t) (pullback_projection (evaluation f p) t')
    (pullback_map (evaluation f p) t t' m hm) (fun _ => rfl)

/-- Naturality for every equivariant morphism over the object of labels.

Math Workspace anchor: h-39983514601dbdec
-/
theorem distribute_natural (f : X →[G] Y) (p : A →[G] X) (t : Z →[G] A)
    (t' : Z' →[G] A) (m : Z →[G] Z') (hm : ∀ z, t' (m z) = t z)
    (s : Sections f (p.comp t)) :
    distribute f p t' (section_map f (p.comp t) (p.comp t') m
      (fun z => congrArg p (hm z)) s) =
    right_map f p t t' m hm (distribute f p t s) := by
  have hb : (distribute f p t' (section_map f (p.comp t) (p.comp t') m
      (fun z => congrArg p (hm z)) s)).1 = (right_map f p t t' m hm (distribute f p t s)).1 :=
    sections_ext rfl fun x => hm (s.2 x).val
  apply right_ext hb
  intro x
  rw [distribute_value]
  change m (s.2 x).val =
    m ((distribute f p t s).2 ⟨⟨(distribute f p t s).1, x⟩, rfl⟩).val.2.val
  rw [distribute_value]

instance (f : X →[G] Y) (p : A →[G] X) [Finite X] [Finite Y] [Finite A] :
    Finite (Sections f p) := by
  change Finite (Σ y : Y, (x : Fiber f y) → Fiber p x.val)
  infer_instance

instance (r : X →[G] Y) (t : A →[G] Y) [Finite X] [Finite A] : Finite (Pullback r t) := by
  change Finite (Σ x : X, Fiber t (r x))
  infer_instance

end MathLibrary.CategoryTheory.ExponentialDiagrams
