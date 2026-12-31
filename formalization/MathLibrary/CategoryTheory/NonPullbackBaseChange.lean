import MathLibrary.CategoryTheory.ExponentialDiagrams
import Mathlib.Algebra.Module.PUnit
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Sum
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Base change along a square missing a position

The old fibers have two and three labels. The vertical maps take values in the
one-point base. Only the old position with two labels lies in the top-left corner.
-/

namespace MathLibrary.CategoryTheory.NonPullbackBaseChange

open MathLibrary.CategoryTheory.ExponentialDiagrams

abbrev TrivialGroup := PUnit.{1}
abbrev Point := PUnit.{1}
abbrev Labels := Fin 2 ⊕ Fin 3
abbrev TrivialMap (X Y : Type*) :=
  MulActionHom (@id TrivialGroup) X Y

/-- The unique map from the old two-point position set. -/
def positions_to_base : TrivialMap Bool Point := ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩

/-- The bottom edge and the left edge are both identities on the one-point set. -/
abbrev point_id : TrivialMap Point Point := MulActionHom.id TrivialGroup

private def select_position (b : Bool) : TrivialMap Point Bool :=
  ⟨fun _ => b, fun _ _ => rfl⟩

/-- The upper edge retains only position zero. -/
abbrev first_position : TrivialMap Point Bool := select_position false

/-- The old object has two labels over zero and three over one. -/
def labels_over : TrivialMap Labels Bool :=
  ⟨Sum.elim (fun _ => false) (fun _ => true), fun _ _ => rfl⟩

abbrev SumLeft := Pullback point_id (positions_to_base.comp labels_over)
abbrev SumRight := Pullback first_position labels_over
abbrev ProductLeft := Pullback point_id (section_projection positions_to_base labels_over)
abbrev ProductRight := Sections point_id (pullback_projection first_position labels_over)

/-- The two paths in the chosen square agree as equivariant maps.

Math Workspace anchor: h-88b54f1f4ea5f737
-/
theorem square_commutes :
    positions_to_base.comp first_position = point_id.comp point_id :=
  MulActionHom.ext fun _ => Subsingleton.elim _ _

/-- A cone selecting position one satisfies the compatibility equation and has
no lift through the chosen top-left point.

Math Workspace anchor: h-88b54f1f4ea5f737
-/
theorem square_has_unliftable_cone :
    ∃ k : TrivialMap Point Bool, positions_to_base.comp k = point_id ∧
      ¬ ∃ l : TrivialMap Point Point,
        first_position.comp l = k ∧ point_id.comp l = point_id := by
  refine ⟨select_position true, MulActionHom.ext (fun _ => Subsingleton.elim _ _), ?_⟩
  rintro ⟨_, hl, _⟩
  have impossible : false = true :=
    congrArg (fun h : TrivialMap Point Bool => h PUnit.unit) hl
  cases impossible

private def identity_pullback_equiv {A : Type*}
    (p : TrivialMap A Point) : Pullback point_id p ≃ A :=
  Equiv.sigmaFiberEquiv (fun a : A => p a)

/-- The actual pullback along the bottom identity has two positions.

Math Workspace anchor: h-88b54f1f4ea5f737
-/
theorem pullback_position_counts :
    Nat.card (Pullback point_id positions_to_base) = 2 ∧ Nat.card Point = 1 := by
  refine ⟨(Nat.card_congr (identity_pullback_equiv positions_to_base)).trans ?_, Nat.card_unique⟩
  exact Nat.card_eq_fintype_card.trans Fintype.card_bool

private def fiber_zero : Fiber labels_over false ≃ Fin 2 where
  toFun
    | ⟨Sum.inl a, _⟩ => a
    | ⟨Sum.inr _, impossible⟩ => by
        change true = false at impossible
        cases impossible
  invFun a := ⟨Sum.inl a, rfl⟩
  left_inv z := by
    rcases z with ⟨z, h⟩
    cases z with
    | inl _ => rfl
    | inr _ =>
      change true = false at h
      cases h
  right_inv _ := rfl

private def fiber_one : Fiber labels_over true ≃ Fin 3 where
  toFun
    | ⟨Sum.inl _, impossible⟩ => by
        change false = true at impossible
        cases impossible
    | ⟨Sum.inr a, _⟩ => a
  invFun a := ⟨Sum.inr a, rfl⟩
  left_inv z := by
    rcases z with ⟨z, h⟩
    cases z with
    | inl _ =>
      change false = true at h
      cases h
    | inr _ => rfl
  right_inv _ := rfl

/-- The two old fibers have the prescribed sizes.

Math Workspace anchor: h-88b54f1f4ea5f737
-/
theorem old_fiber_sizes :
    Nat.card (Fiber labels_over false) = 2 ∧ Nat.card (Fiber labels_over true) = 3 :=
  ⟨(Nat.card_congr fiber_zero).trans (Nat.card_fin 2),
    (Nat.card_congr fiber_one).trans (Nat.card_fin 3)⟩

private def sections_over_point {X A : Type*}
    (f : TrivialMap X Point) (p : TrivialMap A X) :
    Sections f p ≃ ((x : X) → Fiber p x) where
  toFun s x := s.2 ⟨x, Subsingleton.elim _ _⟩
  invFun s := ⟨PUnit.unit, fun x => s x.val⟩
  left_inv _ := sections_ext (Subsingleton.elim _ _) fun _ => rfl
  right_inv _ := rfl

private def two_position_product (A : Bool → Type*) :
    ((b : Bool) → A b) ≃ A false × A true where
  toFun s := (s false, s true)
  invFun s b := match b with
    | false => s.1
    | true => s.2
  left_inv s := funext fun b => by cases b <;> rfl
  right_inv _ := rfl

/-- The right sum retains precisely the labels at position zero. -/
def sum_right_equiv : SumRight ≃ Fin 2 :=
  (Equiv.uniqueSigma (fun x : Point => Fiber labels_over (first_position x))).trans fiber_zero

/-- The left product chooses one label from each of the two old fibers. -/
def product_left_equiv : ProductLeft ≃ Fin 2 × Fin 3 :=
  (identity_pullback_equiv (section_projection positions_to_base labels_over)).trans <|
    (sections_over_point positions_to_base labels_over).trans <|
      (two_position_product (Fiber labels_over)).trans (Equiv.prodCongr fiber_zero fiber_one)

/-- A section over the one-point position set is determined by its sole value. -/
def product_right_equiv : ProductRight ≃ Fin 2 :=
  (sections_over_point point_id (pullback_projection first_position labels_over)).trans <|
    (Equiv.piUnique (Fiber (pullback_projection first_position labels_over))).trans <|
      (Equiv.subtypeUnivEquiv (fun _ => Subsingleton.elim _ _)).trans sum_right_equiv

/-- The two base-change comparisons have different cardinalities on their two sides.

Math Workspace anchor: h-88b54f1f4ea5f737
-/
theorem comparison_cardinalities :
    Nat.card SumLeft = 5 ∧ Nat.card SumRight = 2 ∧
      Nat.card ProductLeft = 6 ∧ Nat.card ProductRight = 2 := by
  refine ⟨(Nat.card_congr (identity_pullback_equiv (positions_to_base.comp labels_over))).trans ?_,
    (Nat.card_congr sum_right_equiv).trans (Nat.card_fin 2),
    (Nat.card_congr product_left_equiv).trans ?_,
    (Nat.card_congr product_right_equiv).trans (Nat.card_fin 2)⟩
  · change Nat.card (Fin 2 ⊕ Fin 3) = 5
    simp
  · simp

/-- The cardinalities obstruct bijections for both base-change comparisons.

Math Workspace anchor: h-88b54f1f4ea5f737
-/
theorem comparisons_have_no_iso :
    IsEmpty (SumLeft ≃ SumRight) ∧ IsEmpty (ProductLeft ≃ ProductRight) := by
  rcases comparison_cardinalities with ⟨hls, hrs, hlp, hrp⟩
  exact ⟨⟨fun e => (by decide : (5 : Nat) ≠ 2)
      (hls.symm.trans ((Nat.card_congr e).trans hrs))⟩,
    ⟨fun e => (by decide : (6 : Nat) ≠ 2)
      (hlp.symm.trans ((Nat.card_congr e).trans hrp))⟩⟩

end MathLibrary.CategoryTheory.NonPullbackBaseChange
