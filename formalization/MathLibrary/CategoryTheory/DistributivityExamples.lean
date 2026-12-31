import MathLibrary.CategoryTheory.ExponentialDiagrams
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.IsEmpty.Basic

namespace MathLibrary.CategoryTheory.ExponentialDiagrams

/-- Exact sizes indexed by the position and the label, both numbered (0,1). -/
def choice_size : Bool → Bool → Nat
  | false, false => 2
  | false, true => 3
  | true, false => 5
  | true, true => 7

/-- A pair of labels gives a section by evaluation at the two positions. -/
def two_position_sections : Bool × Bool ≃ (Bool → Bool) where
  toFun labels i := if i then labels.2 else labels.1
  invFun labels := (labels false, labels true)
  left_inv _ := rfl
  right_inv labels := by
    funext i
    cases i <;> rfl

/-- Choices in the tagged lifting fiber. -/
abbrev Choice (i a : Bool) := Fin (choice_size i a)

/-- Choices associated with a particular section. -/
abbrev SectionChoices (s : Bool → Bool) := (i : Bool) → Choice i (s i)

/-- All choices before the section is extracted. -/
abbrev TwoPositionLeft := (i : Bool) → Σ a : Bool, Choice i a

/-- The disjoint union over the four sections. -/
abbrev TwoPositionRight := Σ s : Bool → Bool, SectionChoices s

/-- The four ordered pairs, with their corresponding product fiber sizes.

Math Workspace anchor: h-7d8faf171e98f2b2
-/
theorem two_position_sizes :
    Fintype.card (SectionChoices (two_position_sections (false, false))) = 10 ∧
    Fintype.card (SectionChoices (two_position_sections (false, true))) = 14 ∧
    Fintype.card (SectionChoices (two_position_sections (true, false))) = 15 ∧
    Fintype.card (SectionChoices (two_position_sections (true, true))) = 21 := by
  simp only [Fintype.card_pi, Fintype.prod_bool, Fintype.card_fin]
  decide

private theorem position_total (i : Bool) :
    Fintype.card (Σ a : Bool, Choice i a) = choice_size i false + choice_size i true := by
  rw [Fintype.card_sigma, Fintype.sum_bool]
  simp only [Fintype.card_fin, add_comm]

/-- Taking either the product of the two local sums or the disjoint sum of the four
product fibers gives the same total, with the local-sum arithmetic made explicit.

Math Workspace anchor: h-7d8faf171e98f2b2
-/
theorem two_position_total :
    Fintype.card TwoPositionLeft = (2 + 3) * (5 + 7) ∧
    Fintype.card TwoPositionLeft = 60 ∧ Fintype.card TwoPositionRight = 60 := by
  have left : Fintype.card TwoPositionLeft = 60 := by
    simp only [Fintype.card_pi, Fintype.prod_bool, position_total]
    decide
  have right : Fintype.card TwoPositionRight = 60 := by
    calc
      Fintype.card TwoPositionRight = ∑ s : Bool → Bool, Fintype.card (SectionChoices s) :=
        Fintype.card_sigma
      _ = ∑ labels : Bool × Bool,
          Fintype.card (SectionChoices (two_position_sections labels)) :=
        (Fintype.sum_equiv two_position_sections _ _ (fun _ => rfl)).symm
      _ = 60 := by
        rw [Fintype.sum_prod_type]
        rcases two_position_sizes with ⟨h00, h01, h10, h11⟩
        simp only [Fintype.sum_bool, h00, h01, h10, h11]
        decide
  exact ⟨left, left, right⟩

section Boundaries

variable {ι : Type*} (I : ι → Type*) (V : (i : ι) → I i → Type*)

private abbrev unique_empty_product (W : ι → Type*) [IsEmpty ι] : Unique ((i : ι) → W i) where
  default i := isEmptyElim i
  uniq _ := funext fun i => isEmptyElim i

/-- With an empty position set, there is exactly one left-hand choice, one label
section, one lift over each section, and one right-hand choice.

Math Workspace anchor: h-7c5f20f4ae0b3577
-/
def empty_position_choices [IsEmpty ι] :
    Unique ((i : ι) → Σ a : I i, V i a) ×
    Unique ((i : ι) → I i) ×
    ((s : (i : ι) → I i) → Unique ((i : ι) → V i (s i))) ×
    Unique (Σ s : (i : ι) → I i, (i : ι) → V i (s i)) := by
  letI := unique_empty_product (fun i => Σ a : I i, V i a)
  exact ⟨inferInstance, unique_empty_product _, fun _ => unique_empty_product _,
    (fiberwise_distribute I V).symm.unique⟩

/-- If any position has no labels, neither side has choices. This includes the
one-position case.

Math Workspace anchor: h-7c5f20f4ae0b3577
-/
theorem no_label_choices (i : ι) (h : IsEmpty (I i)) :
    IsEmpty ((i : ι) → Σ a : I i, V i a) ∧
    IsEmpty ((i : ι) → I i) ∧
    IsEmpty (Σ s : (i : ι) → I i, (i : ι) → V i (s i)) :=
  ⟨⟨fun u => h.false (u i).1⟩, ⟨fun s => h.false (s i)⟩, ⟨fun r => h.false (r.1 i)⟩⟩

/-- Exactly the sections using an empty lift fiber fail to contribute.

Math Workspace anchor: h-7c5f20f4ae0b3577
-/
theorem empty_lift_iff (s : (i : ι) → I i) :
    IsEmpty ((i : ι) → V i (s i)) ↔ ∃ i, IsEmpty (V i (s i)) := by
  classical
  constructor
  · intro h
    by_contra none
    apply h.false
    intro i
    exact Classical.choice (not_isEmpty_iff.mp (fun hi => none ⟨i, hi⟩))
  · rintro ⟨i, hi⟩
    exact ⟨fun z => hi.false (z i)⟩

end Boundaries

/-- If the original position fiber is empty, evaluation has no positions over the
corresponding label section.

Math Workspace anchor: h-7c5f20f4ae0b3577
-/
theorem evaluation_fiber_is_empty {G X Y A : Type*} [Group G]
    [MulAction G X] [MulAction G Y] [MulAction G A]
    {f : X →[G] Y} {p : A →[G] X} (b : Sections f p) (h : IsEmpty (Fiber f b.1)) :
    IsEmpty (Fiber (evaluation_projection f p) b) :=
  ⟨fun w => h.false (pullback_fiber (section_projection f p) f b w)⟩

end MathLibrary.CategoryTheory.ExponentialDiagrams
