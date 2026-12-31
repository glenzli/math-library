import MathLibrary.CategoryTheory.FixedLabelSections
import Mathlib.Algebra.Group.Action.Prod
import Mathlib.Algebra.Module.PUnit
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Prod

/-!
# Sections under simultaneous swaps of positions and labels

The two coordinates of the label object both carry the regular action
of the cyclic group of order two.
-/

namespace MathLibrary.CategoryTheory.DiagonalSwapSections

abbrev C₂ := ExponentialDiagrams.C₂

/-- The generator sends both positions and both labels to their other value. -/
abbrev exchange : C₂ := Multiplicative.ofAdd (1 : ZMod 2)

private abbrev bit : C₂ ≃ Bool := finTwoEquiv

private theorem two_positions (x : C₂) : x = 1 ∨ x = exchange := by
  cases hx : bit x with
  | false => exact Or.inl (bit.injective hx)
  | true => exact Or.inr (bit.injective hx)

private theorem exchange_inv : exchange⁻¹ = exchange := by decide
private theorem exchange_square : exchange * exchange = 1 := by decide

private theorem bit_after_exchange (x : C₂) : bit (exchange * x) = !(bit x) := by
  rcases two_positions x with rfl | rfl
  · exact (congrArg (fun a : C₂ => bit a) (mul_one exchange)).trans (by decide)
  · exact (congrArg (fun a : C₂ => bit a) exchange_square).trans (by decide)

/-- Collapse the two positions to the one-point base. -/
def collapse : MulActionHom (@id C₂) C₂ (PUnit.{1}) := ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩

/-- Project the two-coordinate label object to the position coordinate. -/
def position_projection : MulActionHom (@id C₂) (C₂ × C₂) C₂ :=
  ⟨Prod.fst, fun _ _ => rfl⟩

abbrev SwapSections := ExponentialDiagrams.Sections collapse position_projection

/-- The second coordinate of a section at an original position. -/
def value_at (s : SwapSections) (x : C₂) : C₂ :=
  (s.2 ⟨x, Subsingleton.elim _ _⟩).val.2

private def label_function_equiv : SwapSections ≃ (C₂ → C₂) where
  toFun := value_at
  invFun l := ⟨PUnit.unit, fun x => ⟨(x.val, l x.val), rfl⟩⟩
  left_inv s := by
    refine ExponentialDiagrams.sections_ext (Subsingleton.elim _ _) ?_
    intro x
    exact Prod.ext (s.2 ⟨x.val, Subsingleton.elim _ _⟩).property.symm rfl
  right_inv _ := rfl

/-- Each pair records the second coordinates at positions zero and one, so every
pair of Boolean labels gives exactly one section.

Math Workspace anchor: h-6a04fa8408ffbd55
-/
def section_pairs : SwapSections ≃ Bool × Bool :=
  label_function_equiv.trans ((bit.arrowCongr bit).trans (Equiv.boolArrowEquivProd Bool))

/-- The nontrivial element reverses the position order and complements both labels.

Math Workspace anchor: h-6a04fa8408ffbd55
-/
theorem exchange_on_pairs (s : SwapSections) :
    section_pairs (exchange • s) = (!(section_pairs s).2, !(section_pairs s).1) := by
  apply Prod.ext
  · change bit (exchange * value_at s (exchange⁻¹ * 1)) = !(bit (value_at s exchange))
    rw [mul_one, exchange_inv, bit_after_exchange]
  · change bit (exchange * value_at s (exchange⁻¹ * exchange)) = !(bit (value_at s 1))
    rw [inv_mul_cancel, bit_after_exchange]

private theorem exchanged_pair_iff (q : Bool × Bool) :
    (!q.2, !q.1) = q ↔ q = (false, true) ∨ q = (true, false) := by
  rcases q with ⟨a, b⟩
  cases a <;> cases b <;> decide

/-- The two mixed pairs are precisely the fixed sections.

Math Workspace anchor: h-6a04fa8408ffbd55
-/
theorem fixed_pairs (s : SwapSections) :
    s ∈ MulAction.fixedPoints C₂ SwapSections ↔
      section_pairs s = (false, true) ∨ section_pairs s = (true, false) := by
  rw [MulAction.mem_fixedPoints]
  constructor
  · intro fixed
    have h := congrArg section_pairs (fixed exchange)
    rw [exchange_on_pairs] at h
    exact (exchanged_pair_iff _).mp h
  · intro h k
    rcases two_positions k with rfl | rfl
    · exact one_smul C₂ s
    · apply section_pairs.injective
      rw [exchange_on_pairs]
      exact (exchanged_pair_iff _).mpr h

/-- The two constant pairs are exchanged by the generator.

Math Workspace anchor: h-6a04fa8408ffbd55
-/
theorem exchange_constant_pairs (s : SwapSections) :
    (section_pairs s = (false, false) → section_pairs (exchange • s) = (true, true)) ∧
    (section_pairs s = (true, true) → section_pairs (exchange • s) = (false, false)) := by
  constructor
  · intro h
    rw [exchange_on_pairs, h]
    rfl
  · intro h
    rw [exchange_on_pairs, h]
    rfl

private def mixed_pairs :
    {q : Bool × Bool // q = (false, true) ∨ q = (true, false)} ≃ Bool where
  toFun q := q.val.1
  invFun b := ⟨(b, !b), by cases b <;> decide⟩
  left_inv := by rintro ⟨_, rfl | rfl⟩ <;> rfl
  right_inv _ := rfl

/-- Fixed sections are parametrized by the first label. -/
def fixed_first_label : ↥(MulAction.fixedPoints C₂ SwapSections) ≃ Bool :=
  (section_pairs.subtypeEquiv fixed_pairs).trans mixed_pairs

/-- There are four sections and two fixed sections.

Math Workspace anchor: h-6a04fa8408ffbd55
-/
theorem section_counts :
    Nat.card SwapSections = 4 ∧ Nat.card ↥(MulAction.fixedPoints C₂ SwapSections) = 2 :=
  ⟨(Nat.card_congr section_pairs).trans (Nat.card_eq_fintype_card.trans (by decide)),
    (Nat.card_congr fixed_first_label).trans (Nat.card_eq_fintype_card.trans Fintype.card_bool)⟩

/-- A fixed section transports its second coordinate along the moved position.

Math Workspace anchor: h-6a04fa8408ffbd55
-/
theorem fixed_section_transports (s : ↥(MulAction.fixedPoints C₂ SwapSections)) (k x : C₂) :
    value_at s.val (k * x) = k * value_at s.val x :=
  congrArg Prod.snd ((ExponentialDiagrams.fixed_iff_equivariant s.val
    (fun _ => Subsingleton.elim _ _)).mp s.property k ⟨x, Subsingleton.elim _ _⟩)

/-- Even in a fixed section the generator changes the label at each held position.

Math Workspace anchor: h-6a04fa8408ffbd55
-/
theorem fixed_section_labels_move (s : ↥(MulAction.fixedPoints C₂ SwapSections)) (x : C₂) :
    exchange • value_at s.val x ≠ value_at s.val x :=
  ExponentialDiagrams.generator_moves_every_position _

end MathLibrary.CategoryTheory.DiagonalSwapSections
