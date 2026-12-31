import MathLibrary.CategoryTheory.EquivariantBaseChange
import Mathlib.Algebra.Module.PUnit
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Base change along two points over the same old point

The old positions (a) and (b) have one and two labels. The third position
(c) has no labels and lies over the old base point outside the image.
-/

namespace MathLibrary.CategoryTheory.TwoPointBaseChange

open ExponentialDiagrams EquivariantBaseChange

abbrev Positions := Option (Fin 2)
abbrev Labels := PUnit.{1} ⊕ Fin 2

variable (G : Type*) [Group G]

private abbrev trivial_action (T : Type*) : MulAction G T :=
  MulAction.compHom T (1 : G →* PUnit.{1})

local instance bool_action : MulAction G Bool := trivial_action G Bool
local instance position_action : MulAction G Positions := trivial_action G Positions
local instance label_action : MulAction G Labels := trivial_action G Labels

/-- Positions (a) and (b) lie over zero and (c) lies over one. -/
def position_base : Positions →[G] Bool :=
  ⟨fun x => x.isNone, fun _ _ => rfl⟩

/-- The sole label of (a) and the two labels of (b) are separate summands. -/
def label_position : Labels →[G] Positions :=
  ⟨Sum.elim (fun _ => some 0) (fun _ => some 1), fun _ _ => rfl⟩

/-- Both new base points map to the old point zero. -/
def new_to_old : Bool →[G] Bool :=
  ⟨fun _ => false, fun _ _ => rfl⟩

abbrev ChangedPositions := Pullback (new_to_old G) (position_base G)

def changed_position (w : Bool) (i : Fin 2) : ChangedPositions G :=
  ⟨w, ⟨some i, rfl⟩⟩

private def old_zero_positions : Fiber (position_base G) false ≃ Fin 2 where
  toFun x := x.val.getD 0
  invFun i := ⟨some i, rfl⟩
  left_inv := by
    rintro ⟨x, hx⟩
    cases x with
    | none =>
        change true = false at hx
        cases hx
    | some _ => rfl
  right_inv _ := rfl

/-- Pullback positions are the two possible old positions at each new point.

Math Workspace anchor: h-c0dfa9a4ba6f9b1e
-/
def pullback_positions : ChangedPositions G ≃ Bool × Fin 2 :=
  Equiv.sigmaEquivProdOfEquiv (fun _ : Bool => old_zero_positions G)

/-- The inverse assigns exactly the four pairs of a new point and an old position.

Math Workspace anchor: h-c0dfa9a4ba6f9b1e
-/
theorem pullback_position_at (w : Bool) (i : Fin 2) :
    (pullback_positions G).symm (w, i) = changed_position G w i :=
  rfl

/-- The pullback has four points, corresponding to the four named pairs.

Math Workspace anchor: h-c0dfa9a4ba6f9b1e
-/
theorem pullback_cardinality : Nat.card (ChangedPositions G) = 4 := by
  refine (Nat.card_congr (pullback_positions G)).trans ?_
  rw [Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- The old position above one has no representative in the pullback.

Math Workspace anchor: h-c0dfa9a4ba6f9b1e
-/
theorem pullback_excludes_c (x : ChangedPositions G) :
    position_to_old (new_to_old G) (position_base G) x ≠ none := by
  intro hx
  have h := x.2.property
  change position_base G (position_to_old (new_to_old G) (position_base G) x) = false at h
  rw [hx] at h
  change true = false at h
  cases h

private def labels_at_a : Fiber (label_position G) (some 0) ≃ PUnit.{1} where
  toFun _ := PUnit.unit
  invFun _ := ⟨Sum.inl PUnit.unit, rfl⟩
  left_inv := by
    rintro ⟨a, ha⟩
    cases a with
    | inl u => cases u; rfl
    | inr _ =>
        change some (1 : Fin 2) = some 0 at ha
        have h : (1 : Fin 2) = 0 := Option.some.inj ha
        exact ((by decide : (1 : Fin 2) ≠ 0) h).elim
  right_inv u := by cases u; rfl

private def labels_at_b : Fiber (label_position G) (some 1) ≃ Fin 2 where
  toFun a := a.val.elim (fun _ => 0) id
  invFun a := ⟨Sum.inr a, rfl⟩
  left_inv := by
    rintro ⟨a, ha⟩
    cases a with
    | inl _ =>
        change some (0 : Fin 2) = some 1 at ha
        have h : (0 : Fin 2) = 1 := Option.some.inj ha
        exact ((by decide : (0 : Fin 2) ≠ 1) h).elim
    | inr _ => rfl
  right_inv _ := rfl

private theorem label_sum_base (a : Labels) :
    ((position_base G).comp (label_position G)) a = false := by
  cases a <;> rfl

private theorem label_c_empty : IsEmpty (Fiber (label_position G) none) := by
  refine ⟨fun a => ?_⟩
  have h : false = true := (label_sum_base G a.val).symm.trans
    (congrArg (fun x : Positions => position_base G x) a.property)
  cases h

/-- The two pulled-back positions at each new point inherit one and two labels.

Math Workspace anchor: h-c0dfa9a4ba6f9b1e
-/
theorem changed_label_sizes (w : Bool) :
    Nat.card (Fiber (label_to_position (new_to_old G) (position_base G) (label_position G))
      (changed_position G w 0)) = 1 ∧
    Nat.card (Fiber (label_to_position (new_to_old G) (position_base G) (label_position G))
      (changed_position G w 1)) = 2 := by
  let v := position_to_old (new_to_old G) (position_base G)
  exact ⟨(Nat.card_congr ((pullback_fiber v (label_position G) (changed_position G w 0)).trans
    (labels_at_a G))).trans Nat.card_unique,
    (Nat.card_congr ((pullback_fiber v (label_position G) (changed_position G w 1)).trans
      (labels_at_b G))).trans (Nat.card_fin 2)⟩

private def sections_in_fiber (y : Bool) :
    Fiber (section_projection (position_base G) (label_position G)) y ≃
      ((x : Fiber (position_base G) y) → Fiber (label_position G) x.val) :=
  Equiv.sigmaSubtype (β := fun b : Bool =>
    (x : Fiber (position_base G) b) → Fiber (label_position G) x.val) y

private def product_zero_choices :
    Fiber (section_projection (position_base G) (label_position G)) false ≃ PUnit.{1} × Fin 2 :=
  (sections_in_fiber G false).trans <|
    (Equiv.piCongrLeft' (fun x : Fiber (position_base G) false => Fiber (label_position G) x.val)
      (old_zero_positions G)).trans <|
    (piFinTwoEquiv (fun i => Fiber (label_position G) (some i))).trans <|
    Equiv.prodCongr (labels_at_a G) (labels_at_b G)

/-- At the old point zero, the sum is one plus two and the product is one times two.

Math Workspace anchor: h-c0dfa9a4ba6f9b1e
-/
theorem old_zero_fiber_sizes :
    Nat.card (Fiber ((position_base G).comp (label_position G)) false) = 3 ∧
      Nat.card (Fiber (section_projection (position_base G) (label_position G)) false) = 2 := by
  refine ⟨(Nat.card_congr (Equiv.subtypeUnivEquiv (label_sum_base G))).trans ?_,
    (Nat.card_congr (product_zero_choices G)).trans ?_⟩
  · change Nat.card (PUnit.{1} ⊕ Fin 2) = 3
    rw [Nat.card_sum, (Nat.card_unique : Nat.card PUnit.{1} = 1), Nat.card_fin]
  · rw [Nat.card_prod, (Nat.card_unique : Nat.card PUnit.{1} = 1), Nat.card_fin]

/-- The old point one has exactly the position (c).

Math Workspace anchor: h-c0dfa9a4ba6f9b1e
-/
@[implicit_reducible]
def old_one_position : Unique (Fiber (position_base G) true) where
  default := ⟨none, rfl⟩
  uniq := by
    rintro ⟨x, hx⟩
    apply Subtype.ext
    cases x with
    | none => rfl
    | some _ =>
        change false = true at hx
        cases hx

/-- The single position above one has no labels, so both fibers are empty.

Math Workspace anchor: h-c0dfa9a4ba6f9b1e
-/
theorem old_one_fiber_sizes :
    Nat.card (Fiber ((position_base G).comp (label_position G)) true) = 0 ∧
      Nat.card (Fiber (section_projection (position_base G) (label_position G)) true) = 0 := by
  letI : IsEmpty (Fiber ((position_base G).comp (label_position G)) true) :=
    ⟨fun a => by
      have h : false = true := (label_sum_base G a.val).symm.trans a.property
      cases h⟩
  letI : IsEmpty (Fiber (section_projection (position_base G) (label_position G)) true) :=
    ⟨fun s => (label_c_empty G).false ((sections_in_fiber G true s) ⟨none, rfl⟩)⟩
  exact ⟨Nat.card_of_isEmpty, Nat.card_of_isEmpty⟩

abbrev changed_sum_left :=
  pullback_projection (new_to_old G) ((position_base G).comp (label_position G))
abbrev changed_sum_right := sum_target_projection (new_to_old G) (position_base G) (label_position G)
abbrev changed_product_left := pullback_projection (new_to_old G)
  (section_projection (position_base G) (label_position G))
abbrev changed_product_right := section_projection (position_to_new (new_to_old G) (position_base G))
  (label_to_position (new_to_old G) (position_base G) (label_position G))

/-- The sum comparison of the base-change theorem restricts to each new fiber.

Math Workspace anchor: h-c0dfa9a4ba6f9b1e
-/
def changed_sum_fiber_equiv (w : Bool) :
    Fiber (changed_sum_left G) w ≃ Fiber (changed_sum_right G) w :=
  (sum_base_change (new_to_old G) (position_base G) (label_position G)).subtypeEquiv fun x => by
    rw [sum_over_base (new_to_old G) (position_base G) (label_position G) x]

/-- The product comparison of the base-change theorem restricts to each new fiber.

Math Workspace anchor: h-c0dfa9a4ba6f9b1e
-/
def changed_product_fiber_equiv (w : Bool) :
    Fiber (changed_product_left G) w ≃ Fiber (changed_product_right G) w :=
  (product_base_change (new_to_old G) (position_base G) (label_position G)).subtypeEquiv fun s => by
    rw [product_over_base (new_to_old G) (position_base G) (label_position G) s]

/-- Both sides of the sum comparison have size three and both sides of the
product comparison have size two, at each of the two new points.

Math Workspace anchor: h-c0dfa9a4ba6f9b1e
-/
theorem both_base_change_fiber_sizes (w : Bool) :
    Nat.card (Fiber (changed_sum_left G) w) = 3 ∧
      Nat.card (Fiber (changed_sum_right G) w) = 3 ∧
      Nat.card (Fiber (changed_product_left G) w) = 2 ∧
      Nat.card (Fiber (changed_product_right G) w) = 2 := by
  have hsum : Nat.card (Fiber (changed_sum_left G) w) = 3 :=
    (Nat.card_congr (pullback_fiber (new_to_old G)
      ((position_base G).comp (label_position G)) w)).trans (old_zero_fiber_sizes G).1
  have hproduct : Nat.card (Fiber (changed_product_left G) w) = 2 :=
    (Nat.card_congr (pullback_fiber (new_to_old G) (section_projection (position_base G)
      (label_position G)) w)).trans (old_zero_fiber_sizes G).2
  exact ⟨hsum, (Nat.card_congr (changed_sum_fiber_equiv G w).symm).trans hsum,
    hproduct, (Nat.card_congr (changed_product_fiber_equiv G w).symm).trans hproduct⟩

end MathLibrary.CategoryTheory.TwoPointBaseChange
